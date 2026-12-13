// ported from N:rustc_hir_typeck/src/writeback.rs @8d1a764
use super::*;

struct WritebackCx<'a, 'tcx> {
    infcx: &'a crate::infer::InferCtxt<'tcx>,
    prog: &'a Program,
    param_env: crate::next_solver::ParamEnvId,
    normalize: bool,
    unresolved: bool,
}
impl WritebackCx<'_, '_> {
    fn resolve(&mut self, ty: &mut TyId) {
        use crate::types::TypeFlags;
        let tys = &self.infcx.tcx.tys;
        let mut flags = tys.flags(*ty);
        let norm_flags = crate::next_solver::normalize_at::norm_bail_flags();
        if !flags.intersects(norm_flags | TypeFlags::HAS_RE_INFER | TypeFlags::HAS_ERROR) {
            debug_assert!(!ty.is_scratch(), "relax: scratch TyId survived writeback");
            return;
        }
        // writeback.rs:968-992: fulfillment may have unlocked projections.
        if self.normalize {
            if flags.intersects(norm_flags) {
                let mut ocx = crate::next_solver::fulfill::ObligationCtxt::new(self.infcx, self.prog);
                *ty = match ocx.deeply_normalize_ty(&self.param_env, *ty) {
                    Ok(ty) => ty,
                    Err(_) => { self.unresolved = true; tys.error }
                };
                flags = tys.flags(*ty);
            }
        } else if flags.intersects(TypeFlags::HAS_NON_REGION_INFER) {
            *ty = self.infcx.deeply_resolve_ignoring_regions(*ty);
            flags = tys.flags(*ty);
        }
        // writeback.rs Resolver::fold_region: the typeck's region variables mean nothing outside it; they are erased, and
        // borrowck takes each erased region of a closure's signature as an external universal region of the closure.
        if flags.intersects(TypeFlags::HAS_RE_INFER) {
            struct EraseReVars;
            impl crate::types::fold::TypeFolder for EraseReVars {
                fn fold_flags(&self) -> Option<TypeFlags> { Some(TypeFlags::HAS_RE_INFER) }
                fn fold_region(&mut self, tys: &crate::types::Types, r: crate::types::RegionId, _: u32) -> crate::types::RegionId {
                    if matches!(tys.region_kind(r), crate::types::RegionKind::ReVar(_)) {
                        crate::types::RegionId::ERASED
                    } else { r }
                }
            }
            *ty = tys.fold_with(*ty, &mut EraseReVars);
        }
        if flags.intersects(TypeFlags::HAS_NON_REGION_INFER) {
            self.unresolved = true;
            *ty = tys.error;
            flags = tys.flags(*ty);
        }
        debug_assert!(!ty.is_scratch(), "relax: scratch TyId survived writeback");
        // rustc_hir_typeck/src/writeback.rs:868-872: taint final results containing errors.
        if flags.intersects(TypeFlags::HAS_ERROR) { self.infcx.set_tainted_by_errors(); }
    }
    fn resolve_args(&mut self, args: &mut [TyId]) { for ty in args { self.resolve(ty); } }
    fn resolve_list(&mut self, args: &mut crate::types::TyList) {
        if args.is_empty() { return; }
        let tys = &self.infcx.tcx.tys;
        let old = tys.list(*args);
        let mut changed: Option<Vec<TyId>> = None;
        for (i, &orig) in old.iter().enumerate() {
            let mut resolved = orig;
            self.resolve(&mut resolved);
            match &mut changed {
                Some(v) => v.push(resolved),
                None if resolved != orig => {
                    let mut v = Vec::with_capacity(old.len());
                    v.extend_from_slice(&old[..i]);
                    v.push(resolved);
                    changed = Some(v);
                }
                None => {}
            }
        }
        if let Some(v) = changed {
            *args = tys.mk_list(&v);
        } else if args.is_scratch() {
            *args = tys.mk_list(old);
        }
        debug_assert!(!args.is_scratch(), "relax: scratch TyList survived writeback");
    }
    fn resolve_place(&mut self, place: &mut crate::expr_use::Place) {
        self.resolve(&mut place.root_ty);
        for (_, ty) in &mut place.projections { self.resolve(ty); }
    }
}
impl Fcx<'_> {
    /// Resolve after fulfillment. Body regions belong to borrowck and remain
    /// in typeck(def) for the BIR borrowck consumer (round 28 D6). Nightly
    /// writeback.rs:997-1006 erases these; Relax erases the codegen copy in
    /// instantiate_mir_and_normalize_erasing_regions, never the borrowck input.
    pub(super) fn resolve_type_vars_in_body(&mut self) {
        let mut wbcx = WritebackCx { infcx: &self.infcx, prog: self.prog, param_env: self.param_env, normalize: self.b.errors.is_empty(), unresolved: false };
        let body = &mut self.b;
        wbcx.resolve_args(&mut body.args);
        // Nightly writeback visits populated node_types, not untyped AST arena slots.
        for i in 0..body.expr_ty.len() { if body.expr_typed.get(i) { wbcx.resolve(&mut body.expr_ty[i]); } }
        for i in 0..body.pat_ty.len() { if body.pat_typed.get(i) { wbcx.resolve(&mut body.pat_ty[i]); } }
        wbcx.resolve(&mut body.ret);
        for ty in body.hidden_types.values_mut() { wbcx.resolve(ty); }
        for (_, ty, _) in body.awaits.iter_mut() { wbcx.resolve(ty); }
        for local in &mut body.locals { wbcx.resolve(&mut local.ty); }
        for args in body.res_args.values_mut() { wbcx.resolve_list(args); }
        for method in body.methods.values_mut().chain(body.binops.values_mut()) { wbcx.resolve_list(&mut method.args); }
        for (_, args) in body.ov_index.values_mut().chain(body.mutable_index.values_mut()).chain(body.std_index.values_mut()).chain(body.for_next.values_mut()) { wbcx.resolve_list(args); }
        for (_, args, ty) in body.for_into.values_mut() { wbcx.resolve_list(args); wbcx.resolve(ty); }
        for (_, args, ty) in body.try_branch.values_mut() { wbcx.resolve_list(args); wbcx.resolve(ty); }
        for (_, args) in body.try_from_residual.values_mut() { wbcx.resolve_list(args); }
        for adjust in body.adjust_payloads_mut() {
            wbcx.resolve(&mut adjust.target);
            match &mut adjust.kind {
                adjustments::Adjust::Deref(Some((_, args))) => wbcx.resolve_list(args),
                adjustments::Adjust::Coerce(Coerce::ToDyn(a, b) | Coerce::Upcast(a, b)) => { wbcx.resolve(a); wbcx.resolve(b); }
                _ => {}
            }
        }
        for sig in body.closure_sigs.values_mut() {
            wbcx.resolve(&mut sig.bound); wbcx.resolve(&mut sig.liberated);
            if let Some((a, b)) = &mut sig.annotation_eq { wbcx.resolve(a); wbcx.resolve(b); }
        }
        for call in body.call_traits.values_mut() { wbcx.resolve(&mut call.self_ty); wbcx.resolve(&mut call.tupled_args); }
        for ty in body.inline_const_types.values_mut() { wbcx.resolve(ty); }
        for captures in body.min_captures.values_mut() {
            for capture in &mut captures.captures { wbcx.resolve_place(&mut capture.place); }
            for (place, _, _) in &mut captures.fake_reads { wbcx.resolve_place(place); }
            if let Some(coroutine) = &mut captures.coroutine {
                for capture in &mut coroutine.by_move { wbcx.resolve_place(&mut capture.place); }
                for capture in &mut coroutine.child_captures {
                    for (_, ty) in &mut capture.projections { wbcx.resolve(ty); }
                }
            }
        }
        // (writeback.rs Resolver::report_error: none when the context is tainted, by an error already
        // reported elsewhere -- collection's -- or a deduplicated one)
        if wbcx.unresolved && self.b.errors.is_empty() && !self.infcx.tainted_by_errors() { self.err(self.last_lo, "E0282: type annotations needed".into()); }
    }
}
