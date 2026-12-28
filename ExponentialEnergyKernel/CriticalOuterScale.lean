import ExponentialEnergyKernel.PositiveRateExponentialBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal source outer critical cluster point x_m, on the original point carrier. -/
def criticalOuterIndex {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : Fin (N+1) :=
  ⟨criticalMultiplicity N T-1,by have hM := (criticalMultiplicity_bounds hN hT).2; omega⟩

def actualCriticalOuterCoordinate {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (q : ℝ) : ℝ :=
  actualPowerMinimizer N T q (criticalOuterIndex hN hT)

theorem criticalOuterIndex_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) : (0 : Fin (N+1)) < criticalOuterIndex hN hT := by
  change 0 < criticalMultiplicity N T-1
  omega

theorem criticalOuterIndex_in_cluster {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (criticalOuterIndex hN hT).val < criticalMultiplicity N T := by
  have hm := (criticalMultiplicity_bounds hN hT).1
  change criticalMultiplicity N T-1 < criticalMultiplicity N T
  omega

theorem criticalOuterIndex_denominator {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    (((criticalOuterIndex hN hT).val+1 : ℕ) : ℝ)*((criticalOuterIndex hN hT).val : ℝ) =
      (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) := by
  have hsucc : (criticalOuterIndex hN hT).val+1 = criticalMultiplicity N T := by dsimp [criticalOuterIndex]; omega
  rw [hsucc]
  dsimp [criticalOuterIndex]
  rw [Nat.cast_sub (by omega : 1 ≤ criticalMultiplicity N T),Nat.cast_one]

theorem actualCriticalOuterCoordinate_tendsto_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualCriticalOuterCoordinate hN hT) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h := actualPowerMinimizer_coordinate_tendsto hN hT (criticalOuterIndex hN hT)
  rw [(actualCritical_zero_iff hN hT _).mpr (criticalOuterIndex_in_cluster hN hT)] at h
  exact h

/-- Original actual outer inverse power tends to one at the true zero-rate coefficient. -/
theorem actualCriticalOuterCoordinate_inverse_power_tendsto_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hcritical : criticalLambda hN hT = (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1)) :
    Tendsto (fun q : ℝ => (actualCriticalOuterCoordinate hN hT q)^(q-1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hj := criticalOuterIndex_positive hN hT hm
  have h := actual_inverse_power_tendsto_Lambda hN hT 0 (criticalOuterIndex hN hT) hj (criticalOuterIndex_in_cluster hN hT)
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hd : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  rw [criticalOuterIndex_denominator hN hT hm,hcritical,div_self hd] at h
  apply h.congr'
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hq0] with q hq
  rw [actualPairDistance_from_zero hN hT hq]
  rfl

/-- Literal critical source t=epsilon*log(1/a) tends to zero, without substituting a strict rate. -/
theorem actualCriticalOuterCoordinate_log_rate_tendsto_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hcritical : criticalLambda hN hT = (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1)) :
    Tendsto (fun q : ℝ => (1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h := actual_logarithmic_rate_tendsto hN hT 0 (criticalOuterIndex hN hT)
    (criticalOuterIndex_positive hN hT hm) (criticalOuterIndex_in_cluster hN hT)
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hd : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  rw [criticalOuterIndex_denominator hN hT hm,hcritical,div_self hd,Real.log_one] at h
  apply h.congr'
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hq0] with q hq
  rw [actualPairDistance_from_zero hN hT hq]
  simp only [actualCriticalOuterCoordinate,one_div,Real.log_inv,mul_neg,neg_mul]

#print axioms actualCriticalOuterCoordinate_log_rate_tendsto_zero

run_cmd do
  for name in [``criticalOuterIndex_positive, ``criticalOuterIndex_in_cluster,
      ``criticalOuterIndex_denominator, ``actualCriticalOuterCoordinate_tendsto_zero,
      ``actualCriticalOuterCoordinate_inverse_power_tendsto_one, ``actualCriticalOuterCoordinate_log_rate_tendsto_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_OUTER_SCALE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
