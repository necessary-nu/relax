// ported from N:rustc_borrowck/src/type_check/free_region_relations.rs @8d1a764
use crate::borrowck::constraints::RegionVid;
use crate::borrowck::universal_regions::UniversalRegions;
use crate::mir::dataflow::bitset::BitMatrix;

#[derive(Clone, Debug)]
pub struct UniversalRegionRelations {
    pub universal_regions: UniversalRegions,
    indices: Vec<RegionVid>,
    index: Vec<Option<usize>>,
    outlives: BitMatrix,
    inverse_outlives: BitMatrix,
    outlives_order: Vec<usize>,
    inverse_order: Vec<usize>,
}
impl UniversalRegionRelations {
    /// All of `known` is explicit (inserted before the universal regions).
    pub fn create(universal_regions: UniversalRegions, num_regions: usize, known: &[(RegionVid, RegionVid)]) -> Self {
        Self::create_with(universal_regions, num_regions, known, known.len())
    }
    /// `known[..explicit]` are the param-env's outlives clauses; the rest are implied bounds.
    pub fn create_with(universal_regions: UniversalRegions, _num_regions: usize, known: &[(RegionVid, RegionVid)], explicit: usize) -> Self {
        let indices: Vec<_> = universal_regions.universal_regions_iter().collect();
        let index_len = indices.iter().copied().max().map_or(0, |m| m as usize + 1);
        let mut index = vec![None; index_len];
        for (i,&r) in indices.iter().enumerate() { index[r as usize] = Some(i); }
        let at = |r: RegionVid| index.get(r as usize).copied().flatten().expect("relation on non-universal region");
        let n = indices.len();
        if known.is_empty() {
            let static_idx = if n == 0 { 0 } else { at(universal_regions.fr_static) };
            let body_idx = universal_regions.fr_fn_body.map(at);
            // If the body is 'static every universal is equal; let the closure below handle that case.
            if n == 0 || body_idx != Some(static_idx) {
                let mut outlives = BitMatrix::new(n, n);
                let mut inverse_outlives = BitMatrix::new(n, n);
                let mut outlives_order = Vec::with_capacity(n);
                if n > 0 {
                    outlives_order.push(0);
                    if static_idx != 0 { outlives_order.push(static_idx); }
                    if let Some(b) = body_idx.filter(|&b| b != 0 && b != static_idx) { outlives_order.push(b); }
                }
                for i in 0..n {
                    if i != 0 && i != static_idx && Some(i) != body_idx { outlives_order.push(i); }
                    outlives.insert(i, i);
                    outlives.insert(static_idx, i);
                    inverse_outlives.insert(i, i);
                    inverse_outlives.insert(i, static_idx);
                    if let Some(b) = body_idx { outlives.insert(i, b); inverse_outlives.insert(b, i); }
                }
                return Self { universal_regions, indices, index, outlives, inverse_outlives,
                    inverse_order: outlives_order.clone(), outlives_order };
            }
        }
        // Insertion order is the elements' index order (`minimal_scc_representative` picks the lowest),
        // as rustc's build: the param-env's outlives clauses, then every universal region (reflexive,
        // outlived by 'static, outliving the fn body), then the implied bounds.
        let mut edges = vec![];
        let known_edge = |edges: &mut Vec<(usize, usize)>, &(a, b): &(RegionVid, RegionVid)| {
            if let (Some(a), Some(b)) = (index.get(a as usize).copied().flatten(), index.get(b as usize).copied().flatten()) {
                edges.push((a, b));
            }
        };
        for k in &known[..explicit.min(known.len())] { known_edge(&mut edges, k); }
        for &fr in &indices {
            edges.push((at(fr),at(fr)));
            edges.push((at(universal_regions.fr_static),at(fr)));
            if let Some(body) = universal_regions.fr_fn_body { edges.push((at(fr),at(body))); }
        }
        for k in &known[explicit.min(known.len())..] { known_edge(&mut edges, k); }
        let mut outlives_order = vec![];
        let mut inverse_order = vec![];
        for &(a,b) in &edges {
            for i in [a,b] { if !outlives_order.contains(&i) { outlives_order.push(i); } }
            for i in [b,a] { if !inverse_order.contains(&i) { inverse_order.push(i); } }
        }
        // ported from N:rustc_data_structures/src/transitive_relation.rs @8d1a764
        let mut outlives = BitMatrix::new(n,n);
        let mut changed = true;
        while changed {
            changed = false;
            for &(a,b) in &edges {
                changed |= outlives.insert(a,b);
                changed |= outlives.union_rows(b,a);
            }
        }
        let mut inverse_outlives = BitMatrix::new(n,n);
        for i in 0..n { for j in outlives.iter(i) { inverse_outlives.insert(j,i); } }
        Self { universal_regions, indices, index, outlives, inverse_outlives, outlives_order, inverse_order }
    }
    /// Variables created after the relations were built (existentials) are not universal.
    fn idx(&self, r: RegionVid) -> Option<usize> { self.index.get(r as usize).copied().flatten() }
    pub fn outlives(&self, a: RegionVid, b: RegionVid) -> bool {
        match (self.idx(a),self.idx(b)) { (Some(a),Some(b)) => self.outlives.contains(a,b), _ => false }
    }
    pub fn equal(&self, a: RegionVid, b: RegionVid) -> bool { self.outlives(a,b) && self.outlives(b,a) }
    pub fn regions_outlived_by(&self, r: RegionVid) -> impl Iterator<Item=RegionVid> + '_ {
        self.idx(r).into_iter().flat_map(move |i| self.outlives_order.iter().copied().filter(move |&j| self.outlives.contains(i,j))).map(|i| self.indices[i])
    }
    pub fn non_local_upper_bounds(&self, r: RegionVid) -> Vec<RegionVid> { self.non_local_bounds(&self.inverse_outlives, &self.inverse_order, r) }
    pub fn non_local_lower_bounds(&self, r: RegionVid) -> Vec<RegionVid> { self.non_local_bounds(&self.outlives, &self.outlives_order, r) }
    fn non_local_bounds(&self, relation: &BitMatrix, order: &[usize], r: RegionVid) -> Vec<RegionVid> {
        let representative = |r| order.iter().copied().find(|&s| relation.contains(r,s) && relation.contains(s,r)).unwrap_or(r);
        let mut queue = vec![representative(self.idx(r).unwrap())];
        let mut visited = vec![false; self.indices.len()];
        let mut external_parents = vec![];
        while let Some(fr) = queue.pop() {
            if std::mem::replace(&mut visited[fr], true) { continue; }
            if !self.universal_regions.is_local_free_region(self.indices[fr]) { external_parents.push(self.indices[fr]); continue; }
            // Parents of the SCC in the transitive relation's reduction.
            let candidates: Vec<_> = order.iter().copied().filter(|s| relation.contains(fr,*s) && !relation.contains(*s,fr) && representative(*s) == *s).collect();
            for &p in &candidates {
                if !visited[p] && !candidates.iter().any(|&q| q != p && relation.contains(q,p)) { queue.push(p); }
            }
        }
        external_parents
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::borrowck::universal_regions::RegionClassification as Class;

    fn compare(fast: UniversalRegionRelations, general: UniversalRegionRelations) {
        assert_eq!(fast.outlives, general.outlives);
        assert_eq!(fast.inverse_outlives, general.inverse_outlives);
        assert_eq!(fast.outlives_order, general.outlives_order);
        assert_eq!(fast.inverse_order, general.inverse_order);
    }

    #[test]
    fn universal_region_relations_empty_known_matches_general() {
        let empty = UniversalRegions::empty_for_test();
        // A known pair outside the universal set contributes no edge but selects the general builder.
        compare(UniversalRegionRelations::create(empty.clone(), 1, &[]), UniversalRegionRelations::create(empty, 1, &[(0, 0)]));
        for n in 1..=20 {
            for s in 0..n {
                for b in std::iter::once(None).chain((0..n).map(Some)) {
                    let regions = (0..n).map(|i| (i, if i == s { Class::Global } else { Class::Local })).collect();
                    let u = UniversalRegions::new(s, b, regions);
                    compare(UniversalRegionRelations::create(u.clone(), n as usize + 1, &[]),
                        UniversalRegionRelations::create(u, n as usize + 1, &[(n, n)]));
                }
            }
        }
    }

    #[test]
    fn non_local_bounds_deduplicates_diamonds_and_handles_cycles() {
        // 20-stage diamond chain: r0 -> {a_k, b_k} -> r_{k+1} -> ... -> ext1, ext2.
        // Without visited deduplication, traversing from r0 visits 2^20 paths.
        const DEPTH: RegionVid = 20;
        let fr_static = 0;
        let ext1 = 1;
        let ext2 = 2;
        let first_local = 3;
        let mut regions = vec![(fr_static, Class::Global), (ext1, Class::External), (ext2, Class::External)];
        let mut known = vec![];
        for k in 0..DEPTH {
            let base = first_local + k * 3;
            let (node, left, right, next) = (base, base + 1, base + 2, base + 3);
            regions.push((node, Class::Local));
            regions.push((left, Class::Local));
            regions.push((right, Class::Local));
            // Lower-bound edges: node: left, node: right, left: next, right: next.
            known.push((node, left));
            known.push((node, right));
            known.push((left, next));
            known.push((right, next));
        }
        let sink = first_local + DEPTH * 3;
        regions.push((sink, Class::Local));
        known.push((sink, ext1));
        known.push((sink, ext2));
        let rel = UniversalRegionRelations::create(UniversalRegions::new(fr_static, None, regions), sink as usize + 1, &known);
        // First-seen DFS order over the transitive reduction: ext2 is pushed after ext1 so popped first.
        assert_eq!(rel.non_local_lower_bounds(first_local), vec![ext2, ext1]);
        assert_eq!(rel.non_local_upper_bounds(sink), vec![fr_static]);

        // Converging DAG with direct + shared paths to distinct external bounds, preserving first-seen order:
        // r(3) -> a(4), b(5); a -> ext1(1), c(6); b -> ext1(1), c(6); c -> ext2(2).
        let dag_regions = vec![
            (0, Class::Global), (1, Class::External), (2, Class::External),
            (3, Class::Local), (4, Class::Local), (5, Class::Local), (6, Class::Local),
        ];
        let dag_known = vec![(3, 4), (3, 5), (4, 1), (4, 6), (5, 1), (5, 6), (6, 2)];
        let dag = UniversalRegionRelations::create(UniversalRegions::new(0, None, dag_regions), 7, &dag_known);
        // Stack pops b(5) before a(4); b pushes [ext1(1), c(6)] so c -> ext2(2) is seen before ext1(1); a's duplicates are skipped.
        assert_eq!(dag.non_local_lower_bounds(3), vec![2, 1]);

        // Cycle (SCC) of local regions (c1(4) <-> c2(5)) reachable from r(3) and converging on ext1(1), ext2(2).
        let cyc_regions = vec![
            (0, Class::Global), (1, Class::External), (2, Class::External),
            (3, Class::Local), (4, Class::Local), (5, Class::Local),
        ];
        let cyc_known = vec![(3, 4), (4, 5), (5, 4), (4, 1), (5, 1), (5, 2)];
        let cyc = UniversalRegionRelations::create(UniversalRegions::new(0, None, cyc_regions), 6, &cyc_known);
        assert_eq!(cyc.non_local_lower_bounds(3), vec![2, 1]);
        assert_eq!(cyc.non_local_lower_bounds(4), vec![2, 1]);
        assert_eq!(cyc.non_local_lower_bounds(5), vec![2, 1]);
        assert_eq!(cyc.non_local_upper_bounds(4), vec![0]);
    }

    #[test]
    fn universal_region_index_sized_to_max_universal_id() {
        let u = UniversalRegions::new(
            0,
            Some(5),
            vec![(0, Class::Global), (2, Class::External), (5, Class::Local), (9, Class::Local)],
        );
        // Large num_regions with existential/non-universal region IDs in `known` must not inflate `index` or panic.
        let rel = UniversalRegionRelations::create(
            u,
            100_000,
            &[(2, 9), (500, 9), (9, 50_000), (99_999, 100_000)],
        );
        assert_eq!(rel.index.len(), 10);
        assert!(rel.outlives(0, 9));
        assert!(rel.outlives(2, 9));
        assert!(rel.outlives(9, 5));
        assert!(!rel.outlives(500, 9));
        assert!(!rel.outlives(9, 50_000));
        assert!(!rel.outlives(99_999, 100_000));
    }
}
