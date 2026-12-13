//! Rust outlines. Tokens retain source offsets; no expression, function body,
//! macro expansion or derive is parsed to build an outline.
use crate::cfg::CfgSet;
use crate::lexer::{Tok, T};
use crate::pm_tokens::{Span as TokSpan, TokenStream};
use crate::rs_index::{IndexImpl, IndexItem, IndexMacro, IndexMod, IndexUse, ItemKind, NameIndex, Vis};

/// What declaration discovery keeps of a file: its name index. The tokens it is built from
/// (the file's lex, its cfg-active tokens) belong to the scan that needs them.
pub struct Outline {
    pub index: NameIndex,
}

impl Outline {
    pub fn build(src: &[u8], edition: u16, cfg: &CfgSet) -> Option<Self> {
        let mut tokens = Vec::with_capacity(src.len() / 4);
        crate::lexer::lex(src, edition, &mut tokens).ok()?;
        Self::of_tokens(src, &tokens, cfg).map(|(outline, _)| outline)
    }

    /// The outline of a file from its (complete, successful) lex, and its cfg-active tokens
    /// (the file's tokens with cfg'd-out items and attributes removed).
    pub fn of_tokens(src: &[u8], tokens: &[Tok], cfg: &CfgSet) -> Option<(Self, Vec<Tok>)> {
        // Validate delimiters before the cfg walker, whose inputs normally come
        // from a successfully lowered file. Collection reports malformed input.
        pairs(tokens, None)?;
        let active = crate::preload::configured_tokens(src, tokens, cfg);
        let ends = matching(&active)?;
        let index = index_direct(src, &active, &ends)?;
        verify_elision(src, &active, &index);
        Some((Self { index }, active))
    }
}

pub(crate) fn expanded_index(src: &[u8], tokens: &[Tok]) -> Option<NameIndex> {
    let ends = matching(tokens)?;
    let index = index_direct(src, tokens, &ends)?;
    verify_elision(src, tokens, &index);
    Some(index)
}

/// RELAX_VERIFY_OUTLINE: the direct token indexer agrees with the full `TokenStream` indexer.
fn verify_elision(src: &[u8], tokens: &[Tok], got: &NameIndex) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*ON.get_or_init(|| std::env::var_os("RELAX_VERIFY_OUTLINE").is_some()) { return; }
    let want = index_via_stream(src, tokens).expect("whole surface indexes");
    assert_eq!(want, *got, "outline index differs from TokenStream index");
}

fn index_via_stream(src: &[u8], tokens: &[Tok]) -> Option<NameIndex> {
    let stream = crate::pm_tokens::from_toks_no_docs(src, tokens, &|lo, hi| TokSpan {
        lo, hi, ..TokSpan::DUMMY
    }).ok()?;
    Some(crate::rs_index::of_tokens(&stream))
}

/// The closing index of each opening delimiter (u32: a file's token indexes fit), None when the
/// delimiters do not pair.
fn matching(tokens: &[Tok]) -> Option<Vec<u32>> {
    let mut ends = vec![0u32; tokens.len()];
    pairs(tokens, Some(&mut ends))?;
    Some(ends)
}

/// Whether the delimiters pair; fills `ends` (open index -> close index) when given one.
fn pairs(tokens: &[Tok], mut ends: Option<&mut Vec<u32>>) -> Option<()> {
    let mut stack = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match t.kind {
            T::OpenBrace | T::OpenParen | T::OpenBracket => stack.push((i, t.kind)),
            T::CloseBrace | T::CloseParen | T::CloseBracket => {
                let (open, kind) = stack.pop()?;
                if !matches!((kind, t.kind), (T::OpenBrace, T::CloseBrace)
                    | (T::OpenParen, T::CloseParen) | (T::OpenBracket, T::CloseBracket)) { return None; }
                if let Some(ends) = ends.as_deref_mut() { ends[open] = i as u32; }
            }
            _ => {}
        }
    }
    stack.is_empty().then_some(())
}

// ---------------------------------------------------------------- direct (&[Tok], &ends) indexer

#[inline]
fn is_keyword(k: T) -> bool {
    (k as u8) >= (T::KwAs as u8) && (k as u8) <= (T::KwTry as u8)
}

#[inline]
fn is_literal(k: T) -> bool {
    matches!(k, T::Int | T::Float | T::Str | T::ByteStr | T::CStr | T::RawStr | T::Char | T::Byte)
}

#[inline]
fn is_open_delim(k: T) -> bool {
    matches!(k, T::OpenParen | T::OpenBracket | T::OpenBrace)
}

#[inline]
fn skip_trivia(tokens: &[Tok], mut at: usize, hi: usize) -> usize {
    while at < hi && matches!(tokens[at].kind, T::Comment | T::DocComment) {
        at += 1;
    }
    at
}

#[inline]
fn next_tree(tokens: &[Tok], ends: &[u32], at: usize, hi: usize) -> usize {
    let next = if is_open_delim(tokens[at].kind) { ends[at] as usize + 1 } else { at + 1 };
    skip_trivia(tokens, next, hi)
}

#[inline]
fn raw_str<'a>(src: &'a [u8], t: Tok) -> &'a str {
    std::str::from_utf8(&src[t.lo as usize..t.hi as usize]).unwrap_or("?")
}

#[inline]
fn ident_info<'a>(src: &'a [u8], t: Tok) -> Option<(&'a str, bool)> {
    match t.kind {
        T::Ident => Some((raw_str(src, t), false)),
        T::RawIdent => {
            let s = raw_str(src, t);
            Some((s.strip_prefix("r#").unwrap_or(s), true))
        }
        k if is_keyword(k) => Some((raw_str(src, t), false)),
        _ => None,
    }
}

#[inline]
fn is_word(src: &[u8], t: Tok, expected: &str) -> bool {
    matches!(ident_info(src, t), Some((s, false)) if s == expected)
}

#[inline]
fn span_of(t: Tok) -> TokSpan {
    TokSpan { lo: t.lo, hi: t.hi, ..TokSpan::DUMMY }
}

#[inline]
fn tree_span(tokens: &[Tok], ends: &[u32], at: usize) -> TokSpan {
    let t = tokens[at];
    if is_open_delim(t.kind) {
        TokSpan { lo: t.lo, hi: tokens[ends[at] as usize].hi, ..TokSpan::DUMMY }
    } else {
        span_of(t)
    }
}

fn index_direct(src: &[u8], tokens: &[Tok], ends: &[u32]) -> Option<NameIndex> {
    let hi = tokens.iter().position(|t| t.kind == T::Eof).unwrap_or(tokens.len());
    // Rare raw macro bodies embedded in token slices fall back to the full TokenStream path.
    if tokens[..hi].iter().any(|t| t.kind == T::RawBody) {
        return index_via_stream(src, &tokens[..hi]);
    }
    let mut index = NameIndex::default();
    let mut order = 0;
    index_items_direct(src, tokens, ends, 0, hi, &mut index, &mut order, &None)?;
    Some(index)
}

#[derive(Default)]
struct DirectAttrs {
    cfg: Option<TokenStream>,
    path: Option<String>,
    macro_export: bool,
}

fn parse_attrs(src: &[u8], tokens: &[Tok], ends: &[u32], at: &mut usize, hi: usize, index: &mut NameIndex) -> Option<DirectAttrs> {
    let mut attrs = DirectAttrs::default();
    while *at < hi && tokens[*at].kind == T::Pound && raw_str(src, tokens[*at]) == "#" {
        let start = *at;
        let n1 = skip_trivia(tokens, start + 1, hi);
        // `from_toks_no_docs` reads punctuation characters from `src[lo..hi]`, so a synthetic
        // `T::Not` token reusing `#`'s span behaves as `#` rather than `!` (matching `rs_index`).
        let (inner, br) = if n1 < hi && tokens[n1].kind == T::Not && raw_str(src, tokens[n1]) == "!" {
            (true, skip_trivia(tokens, n1 + 1, hi))
        } else {
            (false, n1)
        };
        if br >= hi || tokens[br].kind != T::OpenBracket { break; }
        let close = ends[br] as usize;
        let body_lo = skip_trivia(tokens, br + 1, close);
        if body_lo < close {
            if let Some((first, _)) = ident_info(src, tokens[body_lo]) {
                match first {
                    "cfg" | "cfg_attr" => {
                        let cfg = crate::pm_tokens::from_toks_no_docs(src, &tokens[start..=close], &|lo, hi| TokSpan {
                            lo, hi, ..TokSpan::DUMMY
                        }).ok()?;
                        if inner {
                            index.cfgs.push(cfg);
                        } else {
                            attrs.cfg.get_or_insert_with(TokenStream::new).trees.extend(cfg.trees);
                        }
                    }
                    "macro_export" if !inner => attrs.macro_export = true,
                    "path" if !inner => {
                        let eq = skip_trivia(tokens, body_lo + 1, close);
                        if eq < close && tokens[eq].kind == T::Eq {
                            let val = skip_trivia(tokens, eq + 1, close);
                            if val < close && is_literal(tokens[val].kind) {
                                attrs.path = Some(String::from_utf8_lossy(&src[tokens[val].lo as usize..tokens[val].hi as usize]).into_owned());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        *at = skip_trivia(tokens, close + 1, hi);
    }
    Some(attrs)
}

fn parse_visibility(src: &[u8], tokens: &[Tok], ends: &[u32], at: &mut usize, hi: usize) -> Option<Vis> {
    if *at >= hi || tokens[*at].kind != T::KwPub { return Some(Vis::Private); }
    *at = skip_trivia(tokens, *at + 1, hi);
    if *at < hi && tokens[*at].kind == T::OpenParen {
        let close = ends[*at] as usize;
        let inner_lo = skip_trivia(tokens, *at + 1, close);
        let restricted = if inner_lo < close && skip_trivia(tokens, inner_lo + 1, close) == close
            && matches!(tokens[inner_lo].kind, T::KwCrate | T::KwSuper | T::KwSelfValue) {
            raw_str(src, tokens[inner_lo]).to_owned()
        } else {
            crate::pm_tokens::from_toks_no_docs(src, &tokens[*at + 1..close], &|lo, hi| TokSpan {
                lo, hi, ..TokSpan::DUMMY
            }).ok()?.to_string()
        };
        *at = skip_trivia(tokens, close + 1, hi);
        Some(Vis::Restricted(restricted))
    } else {
        Some(Vis::Public)
    }
}

fn combine_cfg(inherited: &Option<TokenStream>, cfg: Option<TokenStream>) -> Option<TokenStream> {
    match (inherited, cfg) {
        (None, cfg) => cfg,
        (Some(inherited), cfg) => {
            let mut inherited = inherited.clone();
            if let Some(cfg) = cfg { inherited.trees.extend(cfg.trees); }
            Some(inherited)
        }
    }
}

fn index_items_direct(
    src: &[u8],
    tokens: &[Tok],
    ends: &[u32],
    lo: usize,
    hi: usize,
    index: &mut NameIndex,
    order: &mut usize,
    inherited: &Option<TokenStream>,
) -> Option<()> {
    let mut at = skip_trivia(tokens, lo, hi);
    'items: while at < hi {
        if tokens[at].kind == T::Semi {
            at = skip_trivia(tokens, at + 1, hi);
            continue;
        }
        let mut attrs = parse_attrs(src, tokens, ends, &mut at, hi, index)?;
        attrs.cfg = combine_cfg(inherited, attrs.cfg);
        if at >= hi { break; }
        let vis = parse_visibility(src, tokens, ends, &mut at, hi)?;
        // Item modifiers, including foreign ABI strings. `const` followed by
        // an identifier is a declaration, whereas `const unsafe fn` is not.
        loop {
            if at >= hi { break; }
            let next = skip_trivia(tokens, at + 1, hi);
            let modifier = matches!(
                ident_info(src, tokens[at]),
                Some(("unsafe" | "async" | "default" | "auto" | "safe", false))
            );
            if modifier || (is_word(src, tokens[at], "const") && next < hi
                && matches!(ident_info(src, tokens[next]), Some(("fn" | "unsafe" | "async" | "extern", false)))) {
                at = next;
            } else if is_word(src, tokens[at], "extern") && !(next < hi && is_word(src, tokens[next], "crate")) {
                at = next;
                if at < hi && is_literal(tokens[at].kind) {
                    at = skip_trivia(tokens, at + 1, hi);
                }
                if at < hi && tokens[at].kind == T::OpenBrace {
                    let close = ends[at] as usize;
                    index_items_direct(src, tokens, ends, at + 1, close, index, order, &attrs.cfg)?;
                    at = skip_trivia(tokens, close + 1, hi);
                    continue 'items;
                }
            } else {
                break;
            }
        }
        if at >= hi { break; }
        let start = at;
        let ordinal = *order;
        *order += 1;
        if is_word(src, tokens[at], "impl") {
            let hdr_lo = skip_trivia(tokens, at + 1, hi);
            let end = header_end(tokens, ends, hdr_lo, hi);
            index.impls.push(parse_impl(src, tokens, ends, hdr_lo, end, span_of(tokens[at]), attrs.cfg));
            at = if end < hi { next_tree(tokens, ends, end, hi) } else { hi };
            continue;
        }
        if is_word(src, tokens[at], "use") {
            let body_lo = skip_trivia(tokens, at + 1, hi);
            let end = semicolon(tokens, ends, body_lo, hi);
            parse_use_tree(src, tokens, ends, body_lo, end, "", &vis, ordinal, &attrs.cfg, index);
            at = if end < hi { skip_trivia(tokens, end + 1, hi) } else { hi };
            continue;
        }
        let next1 = skip_trivia(tokens, at + 1, hi);
        if is_word(src, tokens[at], "macro_rules") && next1 < hi && tokens[next1].kind == T::Not {
            let name_at = skip_trivia(tokens, next1 + 1, hi);
            if name_at < hi {
                if let Some((name, _)) = ident_info(src, tokens[name_at]) {
                    let sp = span_of(tokens[name_at]);
                    index.macros.push(IndexMacro { name: name.to_owned(), macro_export: attrs.macro_export,
                        order: ordinal, span: sp, cfg: attrs.cfg.clone() });
                    index.items.push(IndexItem { name: name.to_owned(), kind: ItemKind::Macro,
                        vis, span: sp, cfg: attrs.cfg });
                }
            }
            let after_name = if name_at < hi { next_tree(tokens, ends, name_at, hi) } else { hi };
            at = macro_end(tokens, ends, after_name, hi);
            continue;
        }
        if is_word(src, tokens[at], "extern") && next1 < hi && is_word(src, tokens[next1], "crate") {
            let t2 = skip_trivia(tokens, next1 + 1, hi);
            let end = semicolon(tokens, ends, t2, hi);
            let t3 = if t2 < hi { next_tree(tokens, ends, t2, hi) } else { hi };
            let name_at = if t3 < hi && is_word(src, tokens[t3], "as") {
                skip_trivia(tokens, t3 + 1, hi)
            } else {
                t2
            };
            if name_at < hi {
                if let Some((name, _)) = ident_info(src, tokens[name_at]) {
                    index.items.push(IndexItem { name: name.to_owned(), kind: ItemKind::Mod,
                        vis, span: span_of(tokens[name_at]), cfg: attrs.cfg });
                }
            }
            at = if end < hi { skip_trivia(tokens, end + 1, hi) } else { hi };
            continue;
        }
        let kind = match ident_info(src, tokens[at]) {
            Some(("struct", false)) => Some(ItemKind::Struct),
            Some(("enum", false)) => Some(ItemKind::Enum),
            Some(("union", false)) => Some(ItemKind::Union),
            Some(("trait", false)) => Some(ItemKind::Trait),
            Some(("fn", false)) => Some(ItemKind::Fn),
            Some(("const", false)) => Some(ItemKind::Const),
            Some(("static", false)) => Some(ItemKind::Static),
            Some(("type", false)) => Some(ItemKind::Type),
            Some(("mod", false)) => Some(ItemKind::Mod),
            Some(("macro", false)) => Some(ItemKind::Macro),
            _ => None,
        };
        if let Some(kind) = kind {
            if matches!(kind, ItemKind::Const | ItemKind::Static) {
                let end = semicolon(tokens, ends, next1, hi);
                let mut cur = next1;
                while cur < end {
                    if tokens[cur].kind == T::OpenBrace {
                        let close = ends[cur] as usize;
                        let mut nested = NameIndex::default();
                        index_items_direct(src, tokens, ends, cur + 1, close, &mut nested, &mut 0, &attrs.cfg)?;
                        let locals = nested.items.iter().filter(|item| matches!(item.kind,
                            ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait | ItemKind::Type))
                            .map(|item| item.name.as_str()).collect::<Vec<_>>();
                        index.impls.extend(nested.impls.iter().filter(|head| {
                            let local = |path: &str| locals.contains(&path.split([':', '<']).next().unwrap_or(path));
                            !local(&head.self_path) && !head.trait_path.as_deref().is_some_and(local)
                        }).cloned().map(|mut head| {
                            let resolve = |path: &mut String| {
                                for import in &nested.uses {
                                    let name = import.alias.as_deref().unwrap_or_else(|| import.path.rsplit("::").next().unwrap_or(""));
                                    if path == name { *path = import.path.clone(); break; }
                                    if let Some(rest) = path.strip_prefix(&format!("{name}::")) {
                                        *path = format!("{}::{rest}", import.path); break;
                                    }
                                }
                            };
                            resolve(&mut head.self_path);
                            if let Some(path) = &mut head.trait_path { resolve(path); }
                            head
                        }));
                        cur = skip_trivia(tokens, close + 1, end);
                    } else {
                        cur = next_tree(tokens, ends, cur, end);
                    }
                }
            }
            at = next1;
            if kind == ItemKind::Static && at < hi && is_word(src, tokens[at], "mut") {
                at = skip_trivia(tokens, at + 1, hi);
            }
            if at < hi {
                if let Some((name, _)) = ident_info(src, tokens[at]) {
                    let sp = span_of(tokens[at]);
                    index.items.push(IndexItem { name: name.to_owned(), kind, vis: vis.clone(),
                        span: sp, cfg: attrs.cfg.clone() });
                    if kind == ItemKind::Mod {
                        let body_at = skip_trivia(tokens, at + 1, hi);
                        let inline = if body_at < hi && tokens[body_at].kind == T::OpenBrace {
                            let mut sub = NameIndex::default();
                            index_items_direct(src, tokens, ends, body_at + 1, ends[body_at] as usize, &mut sub, &mut 0, &None)?;
                            Some(Box::new(sub))
                        } else {
                            None
                        };
                        index.modules.push(IndexMod { name: name.to_owned(), path: attrs.path, inline,
                            vis, order: ordinal, span: sp, cfg: attrs.cfg });
                    }
                }
            }
            let after_name = if at < hi { next_tree(tokens, ends, at, hi) } else { hi };
            at = match kind {
                ItemKind::Const | ItemKind::Static | ItemKind::Type => {
                    let e = semicolon(tokens, ends, after_name, hi);
                    if e < hi { skip_trivia(tokens, e + 1, hi) } else { hi }
                }
                ItemKind::Macro => macro_end(tokens, ends, after_name, hi),
                _ => {
                    let e = header_end(tokens, ends, after_name, hi);
                    if e < hi { next_tree(tokens, ends, e, hi) } else { hi }
                }
            };
        } else {
            at = macro_end(tokens, ends, start, hi);
        }
    }
    Some(())
}

fn semicolon(tokens: &[Tok], ends: &[u32], mut at: usize, hi: usize) -> usize {
    at = skip_trivia(tokens, at, hi);
    while at < hi {
        if tokens[at].kind == T::Semi { return at; }
        at = next_tree(tokens, ends, at, hi);
    }
    hi
}

fn header_end(tokens: &[Tok], ends: &[u32], mut at: usize, hi: usize) -> usize {
    let mut angles = 0usize;
    let mut prev_kind = None;
    at = skip_trivia(tokens, at, hi);
    while at < hi {
        let k = tokens[at].kind;
        match k {
            T::Semi => return at,
            T::Lt | T::Le | T::LArrow => angles += 1,
            T::Shl | T::ShlEq => angles += 2,
            T::Gt | T::Ge if prev_kind != Some(T::Minus) => angles = angles.saturating_sub(1),
            T::FatArrow => angles = angles.saturating_sub(1),
            T::Shr | T::ShrEq => angles = angles.saturating_sub(2),
            T::OpenBrace if angles == 0 && prev_kind != Some(T::Not) => return at,
            _ => {}
        }
        prev_kind = Some(k);
        at = next_tree(tokens, ends, at, hi);
    }
    hi
}

fn macro_end(tokens: &[Tok], ends: &[u32], mut at: usize, hi: usize) -> usize {
    at = skip_trivia(tokens, at, hi);
    while at < hi {
        match tokens[at].kind {
            T::Semi => return skip_trivia(tokens, at + 1, hi),
            T::OpenParen => {
                let after = skip_trivia(tokens, ends[at] as usize + 1, hi);
                let next = if after < hi && tokens[after].kind == T::OpenBrace {
                    skip_trivia(tokens, ends[after] as usize + 1, hi)
                } else {
                    after
                };
                return if next < hi && tokens[next].kind == T::Semi {
                    skip_trivia(tokens, next + 1, hi)
                } else {
                    next
                };
            }
            T::OpenBracket | T::OpenBrace => {
                let next = skip_trivia(tokens, ends[at] as usize + 1, hi);
                return if next < hi && tokens[next].kind == T::Semi {
                    skip_trivia(tokens, next + 1, hi)
                } else {
                    next
                };
            }
            _ => at = skip_trivia(tokens, at + 1, hi),
        }
    }
    hi
}

fn parse_use_tree(
    src: &[u8],
    tokens: &[Tok],
    ends: &[u32],
    lo: usize,
    hi: usize,
    prefix: &str,
    vis: &Vis,
    order: usize,
    cfg: &Option<TokenStream>,
    index: &mut NameIndex,
) {
    let mut branch_lo = skip_trivia(tokens, lo, hi);
    let mut scan = branch_lo;
    while scan <= hi {
        if scan < hi && tokens[scan].kind != T::Comma {
            scan = next_tree(tokens, ends, scan, hi);
            continue;
        }
        let branch_hi = scan;
        if branch_lo < branch_hi {
            let mut path = prefix.to_owned();
            let mut alias = None;
            let mut span = tree_span(tokens, ends, branch_lo);
            let mut glob = false;
            let mut nested = false;
            let mut at = branch_lo;
            while at < branch_hi {
                let t = tokens[at];
                if t.kind == T::OpenBrace {
                    parse_use_tree(src, tokens, ends, at + 1, ends[at] as usize, &path, vis, order, cfg, index);
                    nested = true;
                    break;
                }
                if is_word(src, t, "as") {
                    let name_at = skip_trivia(tokens, at + 1, branch_hi);
                    if name_at < branch_hi {
                        let name = ident_info(src, tokens[name_at]).map_or("", |(s, _)| s);
                        alias = Some(name.to_owned());
                        span = tree_span(tokens, ends, name_at);
                    }
                    break;
                }
                let next = next_tree(tokens, ends, at, branch_hi);
                if is_word(src, t, "self") && !path.is_empty()
                    && (next >= branch_hi || is_word(src, tokens[next], "as")) {
                    path = path.trim_end_matches("::").to_owned();
                } else {
                    path.push_str(raw_str(src, t));
                }
                if !matches!(t.kind, T::Colon | T::PathSep) {
                    span = tree_span(tokens, ends, at);
                }
                glob |= t.kind == T::Star;
                at = next;
            }
            if !nested {
                if *vis != Vis::Private {
                    let name = alias.clone().unwrap_or_else(|| path.rsplit("::").next().unwrap_or("").trim_start_matches("r#").into());
                    index.items.push(IndexItem { name, kind: ItemKind::UseReexport, vis: vis.clone(), span, cfg: cfg.clone() });
                }
                index.uses.push(IndexUse { path, alias, glob, vis: vis.clone(), order, span, cfg: cfg.clone() });
            }
        }
        if scan >= hi { break; }
        branch_lo = skip_trivia(tokens, scan + 1, hi);
        scan = branch_lo;
    }
}

fn angle_end_toks(tokens: &[Tok], ends: &[u32], open: usize, hi: usize) -> usize {
    let mut depth = 0usize;
    let mut prev_kind = None;
    let mut at = open;
    while at < hi {
        let k = tokens[at].kind;
        match k {
            T::Lt | T::Le | T::LArrow => depth += 1,
            T::Shl | T::ShlEq => depth += 2,
            T::Gt | T::Ge if prev_kind != Some(T::Minus) => {
                depth = depth.saturating_sub(1);
                if depth == 0 { return skip_trivia(tokens, at + 1, hi); }
            }
            T::FatArrow => {
                depth = depth.saturating_sub(1);
                if depth == 0 { return skip_trivia(tokens, at + 1, hi); }
            }
            T::Shr | T::ShrEq => {
                depth = depth.saturating_sub(2);
                if depth == 0 { return skip_trivia(tokens, at + 1, hi); }
            }
            _ => {}
        }
        prev_kind = Some(k);
        at = next_tree(tokens, ends, at, hi);
    }
    hi
}

fn parse_impl(
    src: &[u8],
    tokens: &[Tok],
    ends: &[u32],
    lo: usize,
    hi: usize,
    span: TokSpan,
    cfg: Option<TokenStream>,
) -> IndexImpl {
    let mut start = skip_trivia(tokens, lo, hi);
    if start < hi && matches!(tokens[start].kind, T::Lt | T::Shl | T::Le | T::LArrow | T::ShlEq) {
        start = angle_end_toks(tokens, ends, start, hi).min(hi);
    }
    let mut end = hi;
    let mut split = None;
    let mut at = start;
    while at < end {
        if is_word(src, tokens[at], "where") { end = at; break; }
        if is_word(src, tokens[at], "for") { split = Some(at); }
        if matches!(tokens[at].kind, T::Lt | T::Shl | T::Le | T::LArrow | T::ShlEq) {
            at = angle_end_toks(tokens, ends, at, end);
        } else {
            at = next_tree(tokens, ends, at, end);
        }
    }
    if let Some(split) = split {
        let trait_path = Some(erased_path_direct(src, tokens, ends, start, split));
        let self_lo = skip_trivia(tokens, split + 1, end);
        IndexImpl { trait_path, self_path: erased_path_direct(src, tokens, ends, self_lo, end), span, cfg }
    } else {
        IndexImpl { trait_path: None, self_path: erased_path_direct(src, tokens, ends, start, end), span, cfg }
    }
}

fn erased_path_direct(src: &[u8], tokens: &[Tok], ends: &[u32], lo: usize, hi: usize) -> String {
    let mut out = String::new();
    let mut at = skip_trivia(tokens, lo, hi);
    while at < hi {
        let t = tokens[at];
        match t.kind {
            T::Lt | T::Shl => {
                let mut depth = if t.kind == T::Shl { 2usize } else { 1usize };
                let mut count = 0usize;
                let mut value = t.kind == T::Shl;
                let mut prev_kind = Some(t.kind);
                let mut arg = skip_trivia(tokens, at + 1, hi);
                while arg < hi && depth > 0 {
                    let k = tokens[arg].kind;
                    if is_open_delim(k) {
                        value = true;
                        prev_kind = Some(k);
                        arg = skip_trivia(tokens, ends[arg] as usize + 1, hi);
                        continue;
                    }
                    match k {
                        T::Comma if depth == 1 => { count += usize::from(value); value = false; }
                        T::Lt | T::Le | T::LArrow => { value = true; depth += 1; }
                        T::Shl | T::ShlEq => { value = true; depth += 2; }
                        T::Gt if prev_kind != Some(T::Minus) => {
                            if depth > 1 { value = true; }
                            depth -= 1;
                        }
                        T::Ge if prev_kind != Some(T::Minus) => {
                            if depth > 1 { value = true; }
                            depth -= 1;
                            if depth > 0 { value = true; }
                        }
                        T::FatArrow => {
                            if depth > 1 { value = true; }
                            depth = depth.saturating_sub(1);
                        }
                        T::Shr => {
                            if depth > 1 { value = true; }
                            depth = depth.saturating_sub(2);
                        }
                        T::ShrEq => {
                            if depth > 1 { value = true; }
                            depth = depth.saturating_sub(2);
                            if depth > 0 { value = true; }
                        }
                        _ => { value = true; }
                    }
                    prev_kind = Some(k);
                    arg = skip_trivia(tokens, arg + 1, hi);
                }
                count += usize::from(value);
                out.push('<');
                for j in 0..count {
                    if j > 0 { out.push(','); }
                    out.push('_');
                }
                out.push('>');
                at = arg;
            }
            T::OpenParen => {
                let close = ends[at] as usize;
                let mut cur = skip_trivia(tokens, at + 1, close);
                let mut count = 0usize;
                let mut any = false;
                let mut last_comma = false;
                while cur < close {
                    any = true;
                    last_comma = tokens[cur].kind == T::Comma;
                    if last_comma { count += 1; }
                    cur = next_tree(tokens, ends, cur, close);
                }
                if any && !last_comma { count += 1; }
                out.push('(');
                for j in 0..count {
                    if j > 0 { out.push(','); }
                    out.push('_');
                }
                if count == 1 { out.push(','); }
                out.push(')');
                at = skip_trivia(tokens, close + 1, hi);
            }
            T::OpenBracket => {
                let close = ends[at] as usize;
                let mut cur = skip_trivia(tokens, at + 1, close);
                let mut has_semi = false;
                while cur < close {
                    if tokens[cur].kind == T::Semi { has_semi = true; break; }
                    cur = next_tree(tokens, ends, cur, close);
                }
                out.push_str(if has_semi { "[_;_]" } else { "[_]" });
                at = skip_trivia(tokens, close + 1, hi);
            }
            T::OpenBrace => {
                out.push('_');
                at = skip_trivia(tokens, ends[at] as usize + 1, hi);
            }
            _ => {
                append_spelling(&mut out, raw_str(src, t));
                at = skip_trivia(tokens, at + 1, hi);
            }
        }
    }
    out
}

fn append_spelling(out: &mut String, text: &str) {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    if out.chars().last().is_some_and(word) && text.chars().next().is_some_and(word) {
        out.push(' ');
    }
    out.push_str(text);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expanded_index_preserves_items_after_interleaved_macros_with_comments() {
        let src = br#"
            macro_rules! m1 { () => { pub fn first() {} }; }
            m1!();
            // Between the first expansion and the next declaration.
            pub fn middle() {}
            macro_rules! m1 { () => { pub fn second() {} }; }
            m1!();
            // After the second expansion.
            /// A documented source item.
            pub fn tail() {}
        "#;
        let mut toks = Vec::new();
        assert!(crate::lexer::lex(src, 2021, &mut toks).is_ok());
        let cfg = CfgSet::host(&Default::default(), &[]);
        let ctx = crate::builtins::FileCtx::new("app", "lib.rs", "app", &cfg);
        let surface = crate::parser::rs_expand::expand(src, toks, 2021, ctx.into(), Default::default());
        assert!(surface.unknown.is_empty(), "{:?}", surface.unknown);
        let index = expanded_index(&surface.text(src), &surface.toks).unwrap();
        let names: Vec<_> = index.items.iter().map(|item| item.name.as_str()).collect();
        assert_eq!(names, ["m1", "first", "middle", "m1", "second", "tail"]);
    }

    #[test]
    fn from_toks_no_docs_matches_rs_index_with_doc_comments() {
        use crate::lexer::{lex_with, LexOptions};
        use crate::pm_tokens::{from_toks, from_toks_no_docs, Span};

        let src = br#"mod documented {
            //! Inner docs
            /// Line docs
            #[cfg(feature = "one")]
            pub fn first() {}
            /** Block docs */
            #[doc = "explicit"]
            pub struct Second;
        }"#;
        let span = |lo, hi| Span { lo, hi, ..Span::DUMMY };
        for trivia in [false, true] {
            let mut toks = Vec::new();
            lex_with(src, &LexOptions { edition: 2021, trivia }, &mut toks).unwrap();
            let full = from_toks(src, &toks, &span).unwrap();
            let bare = from_toks_no_docs(src, &toks, &span).unwrap();
            assert_eq!(full.to_string().matches("doc =").count(), 4);
            assert_eq!(bare.to_string().matches("doc =").count(), 1);
            assert_eq!(crate::rs_index::of_tokens(&bare), crate::rs_index::of_tokens(&full));
        }
    }

    #[test]
    fn direct_outline_matches_token_stream_index() {
        use crate::lexer::{lex_with, LexOptions};

        let src = br#"
            #![cfg(all(unix, not(windows)))]
            //! Inner doc comment

            extern crate core as my_core;
            extern crate alloc;

            #[cfg(feature = "a")]
            pub use crate::foo::{self, bar as r#type, baz::*, qux::{self as q, leaf}};

            pub(crate) struct S<T>(T);
            pub(in crate::foo::bar) enum E { A, B }
            pub union U { a: u32, b: f32 }
            pub trait Tr<A, B> { fn m(&self); }
            pub const unsafe fn cf(a: u32, b: u32) -> u32 { a + b }
            pub static mut ST: usize = 0;
            pub type Alias<T> = Option<Vec<T>>;

            #[macro_export]
            macro_rules! my_mac {
                ($x:expr) => { $x };
            }

            pub macro m2($x:ident) { struct $x; }

            extern "C" {
                #[cfg(unix)]
                pub fn ext_fn(x: i32) -> i32;
                pub static EXT_STAT: u8;
            }

            #[path = "other/file.rs"]
            pub mod external_mod;

            pub mod inline_mod {
                #![cfg_attr(test, allow(dead_code))]
                pub struct Inner;
                impl<T> super::Tr<Option<Vec<T>>, [u8; 4]> for &'static mut (T,) where T: Copy {}
            }

            const _: () = {
                use crate::foo::Bar;
                struct Local;
                impl Bar for Local {}
                impl Bar for crate::S<Option<Vec<u8>>> {}
                impl crate::Tr<u8, [u8]> for () {}
            };

            impl<T: Iterator<Item = Option<Vec<T>>>> S<Option<Vec<T>>> {
                fn method(&self) {}
            }
            impl S<fn(u32) -> u32> {}
            impl S<(&str, u32)> {}
            impl S<(u32,)> {}
            impl S<r#type> {}
            impl<T: Tr<u8, u8>> S<<T as Tr<u8, u8>>::Assoc> {}
            impl<T: Tr<u8, u8>> S<u8, <<T as Tr<u8, u8>>::Assoc as Tr<u8, u8>>::Assoc> {}
            some_macro! { struct Ignored; }
            other_macro!(ignored);
        "#;
        for trivia in [false, true] {
            let mut toks = Vec::new();
            lex_with(src, &LexOptions { edition: 2021, trivia }, &mut toks).unwrap();
            let ends = matching(&toks).unwrap();
            let direct = index_direct(src, &toks, &ends).unwrap();
            let via_stream = index_via_stream(src, &toks).unwrap();
            assert_eq!(direct, via_stream, "mismatch with trivia={trivia}");
        }
    }
}
