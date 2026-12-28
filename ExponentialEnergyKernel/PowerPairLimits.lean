import ExponentialEnergyKernel.ActualPowerMinimizer
import ExponentialEnergyKernel.PowerPointStationarity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original pair distance, with original named point indices. -/
def actualPairDistance (N : ℕ) (T q : ℝ) (i j : Fin (N+1)) : ℝ :=
  actualPowerMinimizer N T q j-actualPowerMinimizer N T q i

theorem actualPairDistance_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) :
    Tendsto (fun q : ℝ => actualPairDistance N T q i j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (actualPairDistance N T 1 i j)) :=
  (actualPowerMinimizer_coordinate_tendsto hN hT j).sub (actualPowerMinimizer_coordinate_tendsto hN hT i)

theorem actualPairDistance_positive {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (i j : Fin (N+1)) (hij : i < j) :
    0 < actualPairDistance N T q i j := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  exact sub_pos.mpr (positionalPower_minimizer_strictMono hN hT hq hq1 h.1 h.2 hij)

theorem powerPairWeight_continuousAt_positive {d : ℝ} (hd : 0 < d) :
    ContinuousAt (fun p : ℝ×ℝ => powerPairWeight p.1 p.2) (1, d) := by
  have hr₁ : ContinuousAt (fun p : ℝ×ℝ => p.2^(p.1-1)) (1,d) :=
    continuousAt_snd.rpow (continuousAt_fst.sub continuousAt_const) (Or.inl (ne_of_gt hd))
  have hr₂ : ContinuousAt (fun p : ℝ×ℝ => p.2^p.1) (1,d) :=
    continuousAt_snd.rpow continuousAt_fst (Or.inl (ne_of_gt hd))
  exact hr₁.mul (Real.continuous_exp.continuousAt.comp hr₂.neg)

/-- Every actual pair with positive critical separation has its original source force limit. -/
theorem actual_positive_pair_weight_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hd : 0 < actualPairDistance N T 1 i j) :
    Tendsto (fun q : ℝ => powerPairWeight q (actualPairDistance N T q i j))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp (-actualPairDistance N T 1 i j))) := by
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hdist := actualPairDistance_tendsto hN hT i j
  have h := (powerPairWeight_continuousAt_positive hd).tendsto.comp (hq.prodMk_nhds hdist)
  simpa only [powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using h

#print axioms actual_positive_pair_weight_tendsto

run_cmd do
  for name in [``actualPairDistance_tendsto, ``actualPairDistance_positive,
      ``powerPairWeight_continuousAt_positive, ``actual_positive_pair_weight_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_POWER_PAIR_LIMITS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
