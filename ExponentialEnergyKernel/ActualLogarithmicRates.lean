import ExponentialEnergyKernel.ActualCollisionLimits

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The manuscript sign and normalization are exactly the logarithm of the actual inverse power. -/
theorem actual_logarithmic_rate_identity {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (i j : Fin (N+1)) (hij : i < j) :
    -(1-q)*Real.log (actualPairDistance N T q i j) =
      Real.log ((actualPairDistance N T q i j)^(q-1)) := by
  rw [Real.log_rpow (actualPairDistance_positive hN hT hq hq1 i j hij)]
  ring

/-- Full source pairwise logarithmic rates, with actual Lambda and all original endpoint-cluster pairs. -/
theorem actual_logarithmic_rate_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPairDistance N T q i j))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.log (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))))) := by
  have hpositive := actual_collision_limit_positive hN hT i j hij
  have hlim := (Real.continuousAt_log (ne_of_gt hpositive)).tendsto.comp
    (actual_inverse_power_tendsto_Lambda hN hT i j hij hj)
  apply hlim.congr'
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hpos, hlt] with q hq hq1
  exact (actual_logarithmic_rate_identity hN hT hq hq1 i j hij).symm

theorem actualPairDistance_reflected {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (i j : Fin (N+1)) :
    actualPairDistance N T q j.rev i.rev = actualPairDistance N T q i j := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hi := positionalPower_minimizer_coordinate_symmetry hN hq (le_of_lt hq1) h.1 h.2 i
  have hj := positionalPower_minimizer_coordinate_symmetry hN hq (le_of_lt hq1) h.1 h.2 j
  unfold actualPairDistance
  linarith

/-- The same source rate applies to each actual reflected original pair at the right endpoint. -/
theorem actual_right_logarithmic_rate_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPairDistance N T q j.rev i.rev))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.log (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))))) := by
  have hlim := actual_logarithmic_rate_tendsto hN hT i j hij hj
  apply hlim.congr'
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hpos, hlt] with q hq hq1
  rw [actualPairDistance_reflected hN hT hq hq1 i j]

#print axioms actual_logarithmic_rate_tendsto

run_cmd do
  for name in [``actual_logarithmic_rate_identity, ``actual_logarithmic_rate_tendsto,
      ``actualPairDistance_reflected, ``actual_right_logarithmic_rate_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_LOGARITHMIC_RATES_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
