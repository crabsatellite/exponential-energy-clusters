import ExponentialEnergyKernel.ActualCriticalRatioFinal
import ExponentialEnergyKernel.CriticalLogScaleComparison

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal normalization R=log(1/(1-q)) diverges as q approaches one from below. -/
theorem critical_epsilon_log_inv_tendsto_atTop :
    Tendsto (fun q : ℝ => Real.log (1/(1-q))) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have he0 : Tendsto (fun q : ℝ => 1-q) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [sub_self] using hq.const_sub 1
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hepos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < 1-q :=
    hlt.mono (fun _ h => sub_pos.mpr h)
  have heWithin : Tendsto (fun q : ℝ => 1-q) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he0,hepos⟩
  simpa only [Function.comp_apply,one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp heWithin)

/-- The true critical outer logarithm has the source normalization L/R tending to one. -/
theorem actualCritical_outer_log_normalization {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    Tendsto (fun q : ℝ => Real.log (1/actualCriticalOuterCoordinate hN hT q)/Real.log (1/(1-q)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  let L : ℝ → ℝ := fun q => Real.log (1/actualCriticalOuterCoordinate hN hT q)
  let R : ℝ → ℝ := fun q => Real.log (1/(1-q))
  let u : ℝ → ℝ := fun q => actualCriticalOuterCoordinate hN hT q/((1-q)*L q)
  have hL : Tendsto L (nhdsWithin 1 (Set.Iio 1)) atTop :=
    actualCriticalOuter_log_inv_tendsto_atTop hN hT hm
  have hR : Tendsto R (nhdsWithin 1 (Set.Iio 1)) atTop := critical_epsilon_log_inv_tendsto_atTop
  have hu : Tendsto u (nhdsWithin 1 (Set.Iio 1))
      (nhds (((criticalMultiplicity N T : ℝ)-1)/criticalResidualSlope N T)) :=
    actualCritical_outer_ratio_tendsto_final hN hT hm hlength
  have hu₀ : 0 < ((criticalMultiplicity N T : ℝ)-1)/criticalResidualSlope N T := by
    have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
    exact div_pos (by linarith) (criticalResidualSlope_positive hN hm)
  have hEq : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      L q = R q-Real.log (L q)-Real.log (u q) :=
    actualCritical_implicit_log_equation hN hT hm hlength
  exact critical_log_ratio_equation_limit hR
    (critical_log_scale_correction_tendsto_zero hL hR hu hu₀ hEq)
    (critical_log_over_diverging_scale_tendsto_zero hu hu₀ hR) hEq

/-- The original r/D is precisely the displayed coefficient, with n=N+1. -/
theorem critical_source_coefficient {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hm : 2 ≤ criticalMultiplicity N T) :
    ((criticalMultiplicity N T : ℝ)-1)/criticalResidualSlope N T =
      (criticalMultiplicity N T : ℝ)*(((N+1 : ℕ) : ℝ)-1)/
        ((2*(criticalMultiplicity N T : ℝ)-1)*(((N+1 : ℕ) : ℝ)+1)) := by
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hnreal : (2 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N+1 by omega)
  unfold criticalResidualSlope
  field_simp [show (criticalMultiplicity N T : ℝ)-1 ≠ 0 by linarith,
    show (criticalMultiplicity N T : ℝ) ≠ 0 by linarith,
    show 2*(criticalMultiplicity N T : ℝ)-1 ≠ 0 by linarith,
    show ((N+1 : ℕ) : ℝ)-1 ≠ 0 by linarith,
    show ((N+1 : ℕ) : ℝ)+1 ≠ 0 by linarith]
  <;> ring

/-- Exact Theorem 5.1 outer coefficient on the original true minimizing configuration. -/
theorem actualCritical_outer_source_normalization {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    Tendsto (fun q : ℝ => actualCriticalOuterCoordinate hN hT q/((1-q)*Real.log (1/(1-q))))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((criticalMultiplicity N T : ℝ)*(((N+1 : ℕ) : ℝ)-1)/
        ((2*(criticalMultiplicity N T : ℝ)-1)*(((N+1 : ℕ) : ℝ)+1)))) := by
  have hmul := (actualCritical_outer_ratio_tendsto_final hN hT hm hlength).mul
    (actualCritical_outer_log_normalization hN hT hm hlength)
  rw [mul_one,critical_source_coefficient hN hm] at hmul
  apply hmul.congr'
  have hLpos := (actualCriticalOuter_log_inv_tendsto_atTop hN hT hm).eventually (eventually_gt_atTop 0)
  have hRpos := critical_epsilon_log_inv_tendsto_atTop.eventually (eventually_gt_atTop 0)
  filter_upwards [hLpos,hRpos,self_mem_nhdsWithin] with q hL hR hq
  have he : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  field_simp [he,ne_of_gt hL,ne_of_gt hR]
  <;> ring

#print axioms actualCritical_outer_source_normalization

run_cmd do
  for name in [``critical_epsilon_log_inv_tendsto_atTop, ``actualCritical_outer_log_normalization,
      ``critical_source_coefficient, ``actualCritical_outer_source_normalization] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_NORMALIZATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
