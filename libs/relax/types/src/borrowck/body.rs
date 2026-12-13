//! Borrow-checking owners. Item roots are scheduled by every driver; typeck children
//! are checked with their root, even when the parent's CFG cannot reach their use.
//! Mirrors rustc_interface::passes::analysis and rustc_mir_build::builder.
use crate::ast::{ExprId, ExprKind, ItemKind};
use crate::program::{DefId, DefKind, Program};
use crate::tcx::Tcx;
use crate::typeck::Body;
use crate::types::TyId;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyKind {
    Function,
    Const,
    Static,
    AssocConst,
    InlineConst(ExprId),
    AnonConst(ExprId),
    Closure(ExprId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedBody {
    /// Item typeck root, including the generic environment inherited by children.
    pub owner: DefId,
    pub kind: BodyKind,
}

impl CheckedBody {
    pub fn item(prog: &Program, owner: DefId) -> Option<Self> {
        let d = prog.def(owner);
        if !matches!(d.kind, DefKind::Fn | DefKind::AssocFn | DefKind::Const | DefKind::Static | DefKind::AssocConst) {
            return None;
        }
        let ast = &prog.files[d.file as usize].ast;
        let kind = match (&d.kind, &ast.item(d.item).kind) {
            (DefKind::Fn | DefKind::AssocFn, ItemKind::Fn(s, b, _))
                if b.is_some() || ast.fn_sig(*s).lazy_body.is_some() => BodyKind::Function,
            (DefKind::Const, ItemKind::Const(_, init)) if init.is_some() => BodyKind::Const,
            (DefKind::AssocConst, ItemKind::Const(_, init)) if init.is_some() => BodyKind::AssocConst,
            (DefKind::Static, ItemKind::Static(_, _, init)) if init.is_some() => BodyKind::Static,
            _ => return None,
        };
        Some(Self { owner, kind })
    }

    pub fn identity_args(self, prog: &Program, tcx: &Tcx) -> Vec<TyId> {
        tcx.generic_indices_of(prog, self.owner).identity_types_consts(&tcx.tys)
    }
}

/// The single item-owner enumeration used by synchronous and background drivers.
pub fn owners(prog: &Program) -> impl Iterator<Item = CheckedBody> + '_ {
    (0..prog.defs.len()).filter_map(|i| CheckedBody::item(prog, DefId(i as u32)))
}

/// typeck-audit 1.27: anonymous constants outside every body -- array lengths and const
/// arguments in signatures and types, enum discriminants -- are typeck roots of their own
/// (rustc_interface passes.rs analysis type-checks every body owner). Those inside a body
/// (repeat counts) are checked with that body.
pub fn signature_anon_consts(prog: &Program, tcx: &Tcx, krate: u32) -> Vec<DefId> {
    anon_consts(prog, tcx, krate, false)
}

/// The anonymous constants written inside a body (const arguments of its paths, repeat counts),
/// with the item owner whose body holds them: nested bodies of their own in rustc, whose late
/// lints run on them (rustc_lint late.rs visit_nested_body). The owner's typeck has fed their types.
pub fn body_anon_consts(prog: &Program, tcx: &Tcx, krate: u32) -> Vec<(DefId, DefId, ExprId)> {
    use crate::def_collector::NodeId;
    anon_consts(prog, tcx, krate, true).into_iter().filter_map(|def| {
        let (_, NodeId::AnonConst(e)) = prog.def_node(def)? else { return None };
        Some((def, root_owner(prog, def), e))
    }).collect()
}

pub(crate) fn root_owner(prog: &Program, def: DefId) -> DefId {
    let mut owner = prog.def(def).parent;
    while matches!(prog.def(owner).kind, DefKind::Closure | DefKind::AnonConst | DefKind::OpaqueTy) { owner = prog.def(owner).parent; }
    owner
}

fn anon_consts(prog: &Program, tcx: &Tcx, krate: u32, inside: bool) -> Vec<DefId> {
    use crate::def_collector::NodeId;
    let mut out = Vec::new();
    for (def, (file, node)) in prog.def_nodes() {
        let NodeId::AnonConst(e) = node else { continue };
        let d = prog.def(def);
        if d.krate != krate || d.kind != DefKind::AnonConst || !prog.is_current_version(file) { continue; }
        // rustc_ast_lowering/src/lib.rs:3005-3022: a trivial parameter path
        // lowers directly to Param, so it has no anonymous body to type-check.
        if tcx.const_ty(prog, def).is_none() { continue; }
        let lo = prog.files[file as usize].ast.expr(e).lo;
        if in_body(prog, root_owner(prog, def), file, lo) == inside { out.push(def); }
    }
    // a lazily parsed body's are body-local: those of the bodies opened (every body checked
    // here was: Providers::check_body), after the skeleton's, by owner and ordinal
    if inside {
        for (owner, b) in prog.body_defs.owners() {
            if prog.def(owner).krate != krate || !prog.is_current_version(b.file) { continue; }
            for (i, node) in b.nodes.iter().enumerate() {
                if !matches!(node, NodeId::AnonConst(_)) || b.defs[i].kind != DefKind::AnonConst { continue; }
                let def = DefId::body_local(owner, i as u16);
                if tcx.const_ty(prog, def).is_some() { out.push(def); }
            }
        }
    }
    out.sort_unstable_by_key(|d| d.0);
    out
}

pub(crate) fn in_body(prog: &Program, owner: DefId, file: u32, lo: u32) -> bool {
    let d = prog.def(owner);
    if d.file != file || !matches!(d.kind, DefKind::Fn | DefKind::AssocFn | DefKind::Const | DefKind::AssocConst | DefKind::Static) { return false; }
    let pf = &prog.files[file as usize];
    let ast = &pf.ast;
    match ast.item(d.item).kind {
        ItemKind::Fn(_, body, _) if let Some(b) = body.get() => { let b = ast.block(b); pf.expands_within(lo, b.lo, b.hi) }
        ItemKind::Fn(s, body, _) if body.is_none() => match ast.fn_sig(s).lazy_body.get() {
            Some(r) if r.hi > r.lo => { let src = prog.src(file); pf.expands_within(lo, src.tok(r.lo as usize).lo, src.tok(r.hi as usize - 1).hi) }
            _ => false,
        },
        ItemKind::Const(_, init) | ItemKind::Static(_, _, init) if init.is_some() => { let (start, end) = ast.expr_span(init.get().unwrap()); pf.expands_within(lo, start, end) }
        _ => false,
    }
}

/// All nested child bodies of a typeck root discovered in a single pass over `body.expr_ty`:
/// closure-like children (including an async fn's synthesized coroutine body), typed inline
/// constants, and anonymous array-length constants.
pub struct NestedChildren {
    pub closures: Vec<u32>,
    pub inline_consts: Vec<u32>,
    pub anon_consts: Vec<CheckedBody>,
}

/// Discovers closures/async bodies, typed inline constants, and anonymous array-length constants
/// in one traversal of `body.expr_ty`.
pub fn nested_children(prog: &Program, tcx: &Tcx, body: &Body) -> NestedChildren {
    let ast = &prog.files[body.file as usize].ast;
    let mut closures = Vec::new();
    let mut inline_consts = Vec::new();
    let mut anon_consts = Vec::new();
    // An async fn's body is a coroutine of its own, identified by `ASYNC_FN_BODY | body block`.
    if let ItemKind::Fn(sig, _, _) = ast.item(prog.def(body.def).item).kind {
        if let (true, Some(block)) = (ast.fn_sig(sig).asyncness, body.body) {
            closures.push(crate::tcx::ASYNC_FN_BODY | block.0);
        }
    }
    let error = tcx.tys.error;
    let has_inline_consts = !body.inline_const_types.is_empty();
    let n = body.expr_ty.len();
    let split = (body.expr_n1 as usize).min(n);
    for (base, tys) in [(body.expr_lo, &body.expr_ty[..split]), (body.expr_lo2, &body.expr_ty[split..])] {
        for (j, &ty) in tys.iter().enumerate() {
            // Nested item ranges can share the arena; their facts belong to their
            // own typeck root, not this body.
            if ty == error { continue; }
            let e = ExprId(base + j as u32);
            match ast.expr(e).kind() {
                // Closures, async blocks, and an async closure's coroutine are bodies of their own.
                ExprKind::Closure(_) | ExprKind::Async(..) => closures.push(e.0),
                ExprKind::ConstBlock(_) if has_inline_consts && body.inline_const_types.contains_key(&e.0) => {
                    inline_consts.push(e.0);
                }
                ExprKind::Repeat(_, len) if !matches!(ast.expr(len).kind(), ExprKind::ConstBlock(_))
                    && !crate::tcx::is_infer_len(ast, len) => {
                    anon_consts.push(CheckedBody { owner: body.def, kind: BodyKind::AnonConst(len) });
                }
                _ => {}
            }
        }
    }
    NestedChildren { closures, inline_consts, anon_consts }
}

/// The inline constants of a typeck root (closures' included): nested bodies that are borrow-checked with
/// the root (rustc nested_bodies_within).
pub fn inline_const_children(prog: &Program, tcx: &Tcx, body: &Body) -> Vec<u32> {
    nested_children(prog, tcx, body).inline_consts
}

/// Anonymous const children for which typeck retained expression facts (inline consts are
/// nested bodies of the root instead: `inline_const_children`).
pub fn const_children(prog: &Program, tcx: &Tcx, body: &Body) -> Vec<CheckedBody> {
    nested_children(prog, tcx, body).anon_consts
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::borrowck::check::chk1_tests::{def, load};

    fn ref_closures(prog: &Program, tcx: &Tcx, body: &Body) -> Vec<u32> {
        let ast = &prog.files[body.file as usize].ast;
        let mut out = Vec::new();
        if let ItemKind::Fn(sig, _, _) = ast.item(prog.def(body.def).item).kind {
            if let (true, Some(block)) = (ast.fn_sig(sig).asyncness, body.body) {
                out.push(crate::tcx::ASYNC_FN_BODY | block.0);
            }
        }
        for i in 0..body.expr_ty.len() {
            if body.expr_ty[i] == tcx.tys.error { continue; }
            let e = ExprId(if i < body.expr_n1 as usize { body.expr_lo + i as u32 } else { body.expr_lo2 + i as u32 - body.expr_n1 });
            if matches!(ast.expr(e).kind(), ExprKind::Closure(_) | ExprKind::Async(..)) { out.push(e.0); }
        }
        out
    }

    fn ref_inline_consts(prog: &Program, tcx: &Tcx, body: &Body) -> Vec<u32> {
        let ast = &prog.files[body.file as usize].ast;
        let mut out = Vec::new();
        for i in 0..body.expr_ty.len() {
            if body.expr_ty[i] == tcx.tys.error { continue; }
            let e = ExprId(if i < body.expr_n1 as usize { body.expr_lo + i as u32 } else { body.expr_lo2 + i as u32 - body.expr_n1 });
            if matches!(ast.expr(e).kind(), ExprKind::ConstBlock(_)) && body.inline_const_types.get(&e.0).is_some() { out.push(e.0); }
        }
        out
    }

    fn ref_anon_consts(prog: &Program, tcx: &Tcx, body: &Body) -> Vec<CheckedBody> {
        let ast = &prog.files[body.file as usize].ast;
        let mut out = Vec::new();
        for i in 0..body.expr_ty.len() {
            if body.expr_ty[i] == tcx.tys.error { continue; }
            let e = ExprId(if i < body.expr_n1 as usize { body.expr_lo + i as u32 } else { body.expr_lo2 + i as u32 - body.expr_n1 });
            if let ExprKind::Repeat(_, n) = ast.expr(e).kind() {
                if !matches!(ast.expr(n).kind(), ExprKind::ConstBlock(_)) && !crate::tcx::is_infer_len(ast, n) {
                    out.push(CheckedBody { owner: body.def, kind: BodyKind::AnonConst(n) });
                }
            }
        }
        out
    }

    #[test]
    fn nested_children_matches_three_separate_passes() {
        let (prog, tcx, _) = load(r#"
            pub fn mixed(x: u32) -> u32 {
                let c1 = |a: u32| a + x;
                let arr1 = [0u32; 4];
                let arr2 = [1u32; const { 2 + 1 }];
                let v = const { 10u32 };
                let _fut = async { c1(v) + arr1[0] + arr2[0] };
                c1(v)
            }
            pub async fn async_mixed(x: u32) -> u32 {
                let c = |a: u32| a + x;
                let arr = [0u8; 3];
                let v = const { 7u32 };
                c(v) + arr[0] as u32
            }
        "#, None);
        for name in ["mixed", "async_mixed"] {
            let mut body = (*tcx.typeck(&prog, def(&prog, name))).clone();
            let got = nested_children(&prog, &tcx, &body);
            assert_eq!(got.closures, ref_closures(&prog, &tcx, &body), "{name}: closures");
            assert_eq!(got.inline_consts, ref_inline_consts(&prog, &tcx, &body), "{name}: inline_consts");
            assert_eq!(got.anon_consts, ref_anon_consts(&prog, &tcx, &body), "{name}: anon_consts");
            assert!(!got.closures.is_empty(), "{name}: expected closures/async bodies");
            assert!(!got.inline_consts.is_empty(), "{name}: expected inline consts");
            assert!(!got.anon_consts.is_empty(), "{name}: expected anon consts");

            // Also verify two-range split (`expr_lo` + `expr_lo2`) and error-type skipping.
            if body.expr_ty.len() > 2 {
                let mid = body.expr_ty.len() / 2;
                body.expr_n1 = mid as u32;
                body.expr_lo2 = body.expr_lo + mid as u32;
                body.expr_ty[0] = tcx.tys.error;
                let got2 = nested_children(&prog, &tcx, &body);
                assert_eq!(got2.closures, ref_closures(&prog, &tcx, &body), "{name}: split closures");
                assert_eq!(got2.inline_consts, ref_inline_consts(&prog, &tcx, &body), "{name}: split inline_consts");
                assert_eq!(got2.anon_consts, ref_anon_consts(&prog, &tcx, &body), "{name}: split anon_consts");
            }
        }
    }
}
