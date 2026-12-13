// ported from N:rustc_infer/src/infer/canonical/query_response.rs @8d1a764
// ported from N:rustc_hir_typeck/src/method/probe.rs @8d1a764
use super::*;
use crate::infer::opaque_types::{OpaqueTypeStorageEntries, ProvisionalHiddenType};

#[derive(Clone)]
pub struct MethodAutoderefSteps { pub param_env: ParamEnvId, pub self_ty: TyId, pub predefined_opaques_in_body: Vec<(OpaqueTypeKey, TyId)> }
#[derive(Clone)]
pub struct QueryResponse { pub response: Response, pub value: TyId }
fn fold_goal(tcx: &crate::tcx::Tcx, goal: &MethodAutoderefSteps, f: &mut dyn TypeFolder) -> MethodAutoderefSteps {
    let tys = &tcx.tys;
    let param_env = crate::next_solver::fold::fold_param_env(tcx, goal.param_env, f);
    let self_ty = f.fold_ty(tys, goal.self_ty, 0);
    let mut predefined_opaques_in_body = Vec::new();
    for (key, ty) in &goal.predefined_opaques_in_body {
        let mut args = Vec::new();
        for &arg in tys.list(key.args) { args.push(crate::next_solver::fold::fold_arg(tys, arg, f, 0)); }
        predefined_opaques_in_body.push((OpaqueTypeKey { def_id: key.def_id, args: tys.mk_list(&args) }, f.fold_ty(tys, *ty, 0)));
    }
    MethodAutoderefSteps { param_env, self_ty, predefined_opaques_in_body }
}
pub fn canonicalize_method_autoderef_goal(infcx: &InferCtxt<'_>, param_env: ParamEnvId, self_ty: TyId) -> (Canonical<MethodAutoderefSteps>, Vec<GenericArg>) {
    let opaques = infcx.inner.borrow_mut().opaque_types().iter_lookup_table().to_vec();
    let goal = MethodAutoderefSteps { param_env, self_ty, predefined_opaques_in_body: opaques.into_iter().map(|(k,v)| (k,v.ty)).collect() };
    // rustc_infer canonicalizer.rs:38-80,251-286,424: method queries keep
    // parameters rigid and canonicalize free regions as existential variables.
    // The next-solver goal canonicalizer instead turns parameters into placeholders.
    let mut f = Canonicalizer::new(infcx, CanonicalizeMode::Input { in_param_env: true });
    f.infer_query = true;
    let mut clauses = Vec::new();
    for p in &*infcx.tcx.param_env_by_id(goal.param_env).clauses { clauses.push(fold_predicate(&infcx.tcx.tys, p, &mut f)); }
    f.mode = CanonicalizeMode::Input { in_param_env: false }; f.state.cache.clear();
    let mut goal = goal; goal.param_env = ParamEnvId::EMPTY;
    let mut value = fold_goal(infcx.tcx, &goal, &mut f);
    value.param_env = infcx.tcx.intern_param_env(ParamEnv { clauses: clauses.into() });
    let (max_universe, values, var_kinds) = f.finalize();
    (Canonical { value, max_universe, var_kinds }, values)
}
pub fn instantiate_method_autoderef_goal(infcx: &InferCtxt<'_>, goal: &Canonical<MethodAutoderefSteps>) -> (MethodAutoderefSteps, Vec<GenericArg>) {
    let values = instantiate_canonical_vars(infcx, goal.max_universe, infcx.tcx.tys.list(goal.var_kinds));
    (fold_goal(infcx.tcx, &goal.value, &mut CanonicalInstantiator { values: &values }), values)
}
/// query_response.rs:83-121 deliberately ignores region constraints and pending
/// goals, but retains new opaque entries so unconstrained opaques stay identifiable.
pub fn make_query_response_ignoring_pending_obligations(infcx: &InferCtxt<'_>, values: &[GenericArg], ty: TyId, previous: OpaqueTypeStorageEntries) -> Canonical<QueryResponse> {
    let tys = &infcx.tcx.tys;
    let mut resolver = DeepVariableResolver { infcx };
    let mut stack_vars = [GenericArg::Type(TyId(0)); 8];
    let mut heap_vars = Vec::new();
    let resolved_vars: &mut [GenericArg] = if values.len() <= 8 {
        for (dst, &src) in stack_vars.iter_mut().zip(values) {
            *dst = crate::next_solver::fold::fold_arg(tys, src, &mut resolver, 0);
        }
        &mut stack_vars[..values.len()]
    } else {
        heap_vars.reserve_exact(values.len());
        for &src in values {
            heap_vars.push(crate::next_solver::fold::fold_arg(tys, src, &mut resolver, 0));
        }
        &mut heap_vars[..]
    };
    let mut opaque_types = Vec::new();
    for (key, hidden) in infcx.inner.borrow_mut().opaque_types().opaque_types_added_since(previous) {
        let args = crate::next_solver::fold::fold_generic_args(tys, key.args, &mut resolver, 0);
        opaque_types.push((OpaqueTypeKey { def_id: key.def_id, args }, resolver.fold_ty(tys, hidden.ty, 0)));
    }
    let resolved_ty = resolver.fold_ty(tys, ty, 0);
    let mut f = Canonicalizer::new(infcx, CanonicalizeMode::Response { max_input_universe: UniverseIndex::ROOT });
    f.infer_query = true;
    for arg in resolved_vars.iter_mut() {
        *arg = crate::next_solver::fold::fold_arg(tys, *arg, &mut f, 0);
    }
    let var_values = tys.mk_list(resolved_vars);
    let external_constraints = if opaque_types.is_empty() {
        ExternalConstraints::EMPTY
    } else {
        for (key, ty) in &mut opaque_types {
            key.args = crate::next_solver::fold::fold_generic_args(tys, key.args, &mut f, 0);
            *ty = f.fold_ty(tys, *ty, 0);
        }
        ExternalConstraints::new(ExternalConstraintsData {
            region_constraints: Vec::new(),
            opaque_types,
            normalization_nested_goals: Vec::new(),
        })
    };
    let value_ty = f.fold_ty(tys, resolved_ty, 0);
    let (max_universe, _, var_kinds) = f.finalize();
    Canonical {
        value: QueryResponse {
            response: Response { var_values, certainty: Certainty::Yes, external_constraints },
            value: value_ty,
        },
        max_universe,
        var_kinds,
    }
}
/// probe.rs:895-907: generalize without relating the query's input assignments.
pub fn generalize_response(infcx: &InferCtxt<'_>, response: &Canonical<QueryResponse>) -> TyId {
    let values = instantiate_canonical_vars(infcx, response.max_universe, infcx.tcx.tys.list(response.var_kinds));
    CanonicalInstantiator { values: &values }.fold_ty(&infcx.tcx.tys, response.value.value, 0)
}
pub fn probe_instantiate_query_response(infcx: &InferCtxt<'_>, prog: &crate::program::Program, env: &ParamEnvId, original: &[GenericArg], response: &Canonical<QueryResponse>) -> Result<(TyId, Vec<Goal>), NoSolution> {
    let tys = &infcx.tcx.tys;
    let resp_vars = tys.list(response.value.response.var_values);
    let values = response::compute_query_response_instantiation_values_in_universe(
        infcx,
        original,
        response.max_universe,
        response.var_kinds,
        resp_vars,
        infcx.universe(),
    );
    let mut inst = CanonicalInstantiator { values: &values };
    let mut stack_vars = [GenericArg::Type(TyId(0)); 8];
    let mut heap_vars = Vec::new();
    let instantiated_vars: &[GenericArg] = if resp_vars.len() <= 8 {
        for (dst, &src) in stack_vars.iter_mut().zip(resp_vars) {
            *dst = crate::next_solver::fold::fold_arg(tys, src, &mut inst, 0);
        }
        &stack_vars[..resp_vars.len()]
    } else {
        heap_vars.reserve_exact(resp_vars.len());
        for &src in resp_vars {
            heap_vars.push(crate::next_solver::fold::fold_arg(tys, src, &mut inst, 0));
        }
        &heap_vars[..]
    };
    let mut relation = crate::infer::relate::solver_relating::SolverRelating::new(infcx, prog, crate::types::variance::V::Inv, env.clone());
    crate::infer::relate::relate_args(&mut relation, original, instantiated_vars).map_err(|_| NoSolution)?;
    let mut goals = relation.goals;
    if let Some(ec) = response.value.response.external_constraints.as_data() {
        for &(key, ty) in &ec.opaque_types {
            let args = crate::next_solver::fold::fold_generic_args(tys, key.args, &mut inst, 0);
            let key = OpaqueTypeKey { def_id: key.def_id, args };
            let ty = inst.fold_ty(tys, ty, 0);
            let previous = infcx.inner.borrow_mut().opaque_types().register(key, ProvisionalHiddenType::new(ty));
            if let Some(previous) = previous { goals.extend(infcx.at(prog, env.clone()).eq(previous, ty).map_err(|_| NoSolution)?); }
        }
    }
    let value = inst.fold_ty(tys, response.value.value, 0);
    Ok((value, goals))
}
