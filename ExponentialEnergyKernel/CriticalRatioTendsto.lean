import ExponentialEnergyKernel.CriticalRatioAlgebra

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem critical_ratio_tendsto_of_absorbed_balance
    {a t eps : ℝ → ℝ} {D r C M : ℝ}
    (hD : 0 < D) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (htpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < t q)
    (hapos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 ≤ a q)
    (hAM : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), a q ≤ M*t q)
    (hbal : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |D*a q-r*t q| ≤ C*(eps q+(a q)^2+(t q)^2))
    (ht : Tendsto t (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (heps : Tendsto (fun q : ℝ => eps q/t q) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    Tendsto (fun q : ℝ => a q/t q) (nhdsWithin 1 (Set.Iio 1)) (nhds (r/D)) := by
  let delta : ℝ → ℝ := fun q => max (eps q/t q) (t q)
  have hdelta : Tendsto delta (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    change Tendsto (fun q : ℝ => max (eps q/t q) (t q)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
    convert heps.max ht using 1 <;> simp
  have hbound : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |a q/t q-r/D| ≤ (C/D)*(delta q*(1+M^2+1)) := by
    filter_upwards [htpos,hapos,hAM,hbal] with q htp hap hAMq hbalq
    have hd0 : 0 ≤ delta q := le_trans (le_of_lt htp) (le_max_right _ _)
    have hepsq : eps q ≤ delta q*t q := by
      apply (div_le_iff₀ htp).mp
      exact le_max_left _ _
    have htq : t q ≤ delta q := le_max_right _ _
    exact critical_ratio_error_bound htp hD hC hM hd0 hbalq hepsq hap hAMq htq
  have hupper : Tendsto (fun q : ℝ => (C/D)*(delta q*(1+M^2+1)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : Tendsto (fun _q : ℝ => (C/D)*(1+M^2+1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (C/D*(1+M^2+1))) := tendsto_const_nhds
    have hm := hdelta.const_mul (C/D*(1+M^2+1))
    simpa only [mul_assoc,mul_comm,mul_left_comm,zero_mul,mul_zero] using hm
  have habs := squeeze_zero' (Eventually.of_forall fun q => abs_nonneg (a q/t q-r/D)) hbound hupper
  have hdiff : Tendsto (fun q : ℝ => a q/t q-r/D)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using habs
  have hadd := hdiff.add_const (r/D)
  simpa only [sub_add_cancel,zero_add] using hadd

#print axioms critical_ratio_tendsto_of_absorbed_balance

run_cmd do
  for name in [``critical_ratio_tendsto_of_absorbed_balance] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_RATIO_TENDSTO_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
