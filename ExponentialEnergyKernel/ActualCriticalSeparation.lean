import ExponentialEnergyKernel.CriticalInnerRadius
import ExponentialEnergyKernel.SourceZeroRateSeparation
import Mathlib.Analysis.Asymptotics.Lemmas

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem actualCriticalInnerRadius_exponential_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    SourceExponentialError (actualCriticalInnerRadius hN hT) := by
  obtain ⟨c,hc,hbound⟩ := actualCriticalInnerRadius_eventual_exponential_bound hN hT hm hlength
  refine ⟨c,1,hc,by norm_num,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hbound,hq0] with q hbound hq
  have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hrho0 : 0 ≤ actualCriticalInnerRadius hN hT q := by
    unfold actualCriticalInnerRadius
    split_ifs
    · exact (hmin.1.1 _).1
    · exact le_rfl
  rwa [abs_of_nonneg hrho0,one_mul]

/-- Exact source separation for actual rho and actual outer a, from original critical length. -/
theorem actualCriticalInnerRadius_over_outer_power_negligible {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (k : ℝ) (hk : 0 < k) :
    Tendsto (fun q : ℝ => (actualCriticalInnerRadius hN hT q/(actualCriticalOuterCoordinate hN hT q)^k)/(1-q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hapos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < actualCriticalOuterCoordinate hN hT q := by
    have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    filter_upwards [hq0,hq1] with q hq hq1
    exact actual_coordinate_positive hN hT hq hq1 _ (criticalOuterIndex_positive hN hT hm)
  exact source_zero_rate_inner_negligibility (actualCriticalInnerRadius_exponential_error hN hT hm hlength) hapos
    (actual_original_critical_outer_scales hN hT hm hlength).2.2 k hk

/-- The literal source little-o statement, including m=2 and every fixed real k>0. -/
theorem actualCriticalInnerRadius_over_outer_power_isLittleO {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (k : ℝ) (hk : 0 < k) :
    Asymptotics.IsLittleO (nhdsWithin 1 (Set.Iio 1))
      (fun q : ℝ => actualCriticalInnerRadius hN hT q/(actualCriticalOuterCoordinate hN hT q)^k)
      (fun q : ℝ => 1-q) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
    (actualCriticalInnerRadius_over_outer_power_negligible hN hT hm hlength k hk)
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hq1] with q hq1 hzero
  exfalso
  exact (ne_of_gt (sub_pos.mpr hq1)) hzero

#print axioms actualCriticalInnerRadius_over_outer_power_isLittleO

run_cmd do
  for name in [``actualCriticalInnerRadius_exponential_error, ``actualCriticalInnerRadius_over_outer_power_negligible,
      ``actualCriticalInnerRadius_over_outer_power_isLittleO] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_SEPARATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
