import ExponentialEnergyKernel.CriticalImplicitLogEquation

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Exact source implicit equation transport: negligible log corrections force L/R to one. -/
theorem critical_log_ratio_equation_limit {L R u : ℝ → ℝ} {l : Filter ℝ}
    (hR : Tendsto R l atTop)
    (hlogL : Tendsto (fun q : ℝ => Real.log (L q)/R q) l (nhds 0))
    (hlogu : Tendsto (fun q : ℝ => Real.log (u q)/R q) l (nhds 0))
    (hEq : ∀ᶠ q : ℝ in l, L q = R q-Real.log (L q)-Real.log (u q)) :
    Tendsto (fun q : ℝ => L q/R q) l (nhds 1) := by
  have hRpos : ∀ᶠ q : ℝ in l, 0 < R q := hR.eventually (eventually_gt_atTop 0)
  have hId : (fun q : ℝ => L q/R q) =ᶠ[l]
      (fun q : ℝ => 1-Real.log (L q)/R q-Real.log (u q)/R q) := by
    filter_upwards [hEq,hRpos] with q hEq hRq
    calc
      L q/R q = (R q-Real.log (L q)-Real.log (u q))/R q := congrArg (fun x : ℝ => x/R q) hEq
      _ = 1-Real.log (L q)/R q-Real.log (u q)/R q := by
        field_simp [ne_of_gt hRq]
        <;> ring
  have hconst : Tendsto (fun _q : ℝ => (1 : ℝ)) l (nhds 1) := tendsto_const_nhds
  have hlim0 := (hconst.sub hlogL).sub hlogu
  have hlim : Tendsto (fun q : ℝ => 1-Real.log (L q)/R q-Real.log (u q)/R q) l (nhds 1) := by
    simpa only [sub_zero,sub_self] using hlim0
  exact hlim.congr' hId.symm

#print axioms critical_log_ratio_equation_limit

run_cmd do
  for name in [``critical_log_ratio_equation_limit] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_LOG_RATIO_EQUATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
