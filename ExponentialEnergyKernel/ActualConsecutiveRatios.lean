import ExponentialEnergyKernel.ActualLogarithmicRates
import ExponentialEnergyKernel.SourceRateRatio

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem criticalLambda_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : 0 < criticalLambda hN hT := by
  rw [criticalLambda_eq_m_mul_B hN hT]
  have hm : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
  exact mul_pos hm (criticalExternalForce_positive hN hT)

theorem actual_coordinate_positive {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (i : Fin (N+1)) (hi : 0 < i) :
    0 < actualPowerMinimizer N T q i := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hs := positionalPower_minimizer_strictMono hN hT hq hq1 h.1 h.2 hi
  rw [(positionalPower_minimizer_full_span hN hq h.1 h.2).1] at hs
  exact hs

theorem actualPairDistance_from_zero {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (i : Fin (N+1)) : actualPairDistance N T q 0 i = actualPowerMinimizer N T q i := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  unfold actualPairDistance
  rw [(positionalPower_minimizer_full_span hN hq h.1 h.2).1, sub_zero]

/-- Literal source difference log(j/(j-2)) for consecutive original nonzero distances from zero. -/
theorem actual_consecutive_normalized_ratio_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (r : Fin N) (hr : 1 ≤ r.val) (hrM : r.succ.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => -(1-q)*Real.log
      (actualPowerMinimizer N T q r.castSucc/actualPowerMinimizer N T q r.succ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log (((r.val+2 : ℕ) : ℝ)/(r.val : ℝ)))) := by
  have hp : (0 : Fin (N+1)) < r.castSucc := by change 0 < r.val; omega
  have hn : (0 : Fin (N+1)) < r.succ := by change 0 < r.val+1; omega
  have hpM : r.castSucc.val < criticalMultiplicity N T :=
    lt_trans (show r.castSucc.val < r.succ.val by simp) hrM
  have hprev := actual_logarithmic_rate_tendsto hN hT 0 r.castSucc hp hpM
  have hnext := actual_logarithmic_rate_tendsto hN hT 0 r.succ hn hrM
  have hlim := hprev.sub hnext
  have hrreal : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast (show 0 < r.val by omega)
  have hconstant : Real.log (criticalLambda hN hT/(((r.castSucc.val+1 : ℕ) : ℝ)*(r.castSucc.val : ℝ)))-
      Real.log (criticalLambda hN hT/(((r.succ.val+1 : ℕ) : ℝ)*(r.succ.val : ℝ))) =
      Real.log (((r.val+2 : ℕ) : ℝ)/(r.val : ℝ)) := by
    have h := source_consecutive_rate_difference (criticalLambda_positive hN hT) hrreal
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show (r.val : ℝ)+1+1 = (r.val : ℝ)+2 by ring]
    exact h
  rw [hconstant] at hlim
  apply hlim.congr'
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hpos, hlt] with q hq hq1
  rw [actualPairDistance_from_zero hN hT hq, actualPairDistance_from_zero hN hT hq,
    Real.log_div (ne_of_gt (actual_coordinate_positive hN hT hq hq1 r.castSucc hp))
      (ne_of_gt (actual_coordinate_positive hN hT hq hq1 r.succ hn))]
  ring

/-- Source consecutive-distance ratio, for every actual original cluster level j>=3. -/
theorem actual_consecutive_ratio_tendsto_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (r : Fin N) (hr : 1 ≤ r.val) (hrM : r.succ.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => actualPowerMinimizer N T q r.castSucc/actualPowerMinimizer N T q r.succ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hrreal : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast (show 0 < r.val by omega)
  have hC : 0 < Real.log (((r.val+2 : ℕ) : ℝ)/(r.val : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using source_consecutive_rate_difference_positive hrreal
  have hratio : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      0 < actualPowerMinimizer N T q r.castSucc/actualPowerMinimizer N T q r.succ := by
    have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    filter_upwards [hpos, hlt] with q hq hq1
    have hp : (0 : Fin (N+1)) < r.castSucc := by change 0 < r.val; omega
    have hn : (0 : Fin (N+1)) < r.succ := by change 0 < r.val+1; omega
    exact div_pos (actual_coordinate_positive hN hT hq hq1 r.castSucc hp)
      (actual_coordinate_positive hN hT hq hq1 r.succ hn)
  exact source_positive_rate_ratio_tendsto_zero hC hratio
    (actual_consecutive_normalized_ratio_tendsto hN hT r hr hrM)

#print axioms actual_consecutive_ratio_tendsto_zero

run_cmd do
  for name in [``criticalLambda_positive, ``actual_coordinate_positive, ``actualPairDistance_from_zero,
      ``actual_consecutive_normalized_ratio_tendsto, ``actual_consecutive_ratio_tendsto_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CONSECUTIVE_RATIOS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
