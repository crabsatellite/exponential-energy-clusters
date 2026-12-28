import ExponentialEnergyKernel.PowerPointStationarity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem critical_source_summand_identity {q a : ℝ} (hq1 : q < 1) (ha : 0 < a) :
    powerPairWeight q a = Real.exp ((1-q)*Real.log (1/a)-a*Real.exp ((1-q)*Real.log (1/a))) := by
  unfold powerPairWeight
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos ha]
  rw [← Real.exp_add]
  congr 1
  rw [one_div,Real.log_inv]
  have hpow : a*Real.exp ((1-q)*(-Real.log a)) = Real.exp (Real.log a*q) := by
    rw [← Real.exp_log ha,← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  rw [hpow]
  ring

theorem critical_source_summand_tendsto_one {a t : ℝ → ℝ}
    (ha : Tendsto a (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (ht : Tendsto t (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (hapos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < a q)
    (hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1) :
    Tendsto (fun q : ℝ => Real.exp (t q-a q*Real.exp (t q)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have harg := ht.sub (ha.mul (Real.continuous_exp.continuousAt.tendsto.comp ht))
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
  convert hexp using 1 <;> simp [Function.comp_apply]

#print axioms critical_source_summand_identity

run_cmd do
  for name in [``critical_source_summand_identity, ``critical_source_summand_tendsto_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_SOURCE_SUMMAND_IDENTITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
