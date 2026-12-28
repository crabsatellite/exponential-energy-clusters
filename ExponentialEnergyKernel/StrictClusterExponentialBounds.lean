import ExponentialEnergyKernel.PositiveRateExponentialBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original source strict-rate assumption makes every actual cluster-pair logarithmic rate positive. -/
theorem actual_strict_collision_rate_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    0 < Real.log (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))) := by
  have hjpos : 0 < j.val := by have h := (show i.val < j.val from hij); omega
  have hjreal : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast hjpos
  have hm : 0 < criticalMultiplicity N T := (criticalMultiplicity_bounds hN hT).1
  have hleft : ((j.val+1 : ℕ) : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by
    exact_mod_cast (show j.val+1 ≤ criticalMultiplicity N T by omega)
  have hright : (j.val : ℝ) ≤ (criticalMultiplicity N T : ℝ)-1 := by
    have h := (show (j.val : ℝ)+1 ≤ (criticalMultiplicity N T : ℝ) by exact_mod_cast (show j.val+1 ≤ criticalMultiplicity N T by omega))
    linarith
  have hprod := mul_le_mul hleft hright (le_of_lt hjreal) (Nat.cast_nonneg (criticalMultiplicity N T))
  apply Real.log_pos
  apply (lt_div_iff₀ (show 0 < ((j.val+1 : ℕ) : ℝ)*(j.val : ℝ) by positivity)).mpr
  simpa only [one_mul] using lt_of_le_of_lt hprod hstrict

theorem actual_strict_cluster_pair_eventual_exponential_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), actualPairDistance N T q i j ≤ Real.exp (-c/(1-q)) := by
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < actualPairDistance N T q i j := by
    have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    filter_upwards [hq0, hq1] with q hq hq1
    exact actualPairDistance_positive hN hT hq hq1 i j hij
  exact positive_rate_eventual_exponential_bound (actual_strict_collision_rate_positive hN hT hstrict i j hij hj)
    hpos (actual_logarithmic_rate_tendsto hN hT i j hij hj)

/-- Source cluster diameter bound from its actual outer original point, not a substitute scale. -/
theorem actual_strict_cluster_diameter_eventual_exponential_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT) :
    ∃ j : Fin (N+1), j.val = criticalMultiplicity N T-1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
        actualPowerMinimizer N T q j ≤ Real.exp (-c/(1-q)) := by
  have hM := (criticalMultiplicity_bounds hN hT).2
  let j : Fin (N+1) := ⟨criticalMultiplicity N T-1, by omega⟩
  have hj : (0 : Fin (N+1)) < j := by change 0 < criticalMultiplicity N T-1; omega
  have hjM : j.val < criticalMultiplicity N T := by dsimp [j]; omega
  obtain ⟨c, hc, hbound⟩ := actual_strict_cluster_pair_eventual_exponential_bound hN hT hstrict 0 j hj hjM
  refine ⟨j, rfl, c, hc, ?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hbound, hq0] with q hbound hq
  rwa [actualPairDistance_from_zero hN hT hq j] at hbound

#print axioms actual_strict_cluster_diameter_eventual_exponential_bound

run_cmd do
  for name in [``actual_strict_collision_rate_positive, ``actual_strict_cluster_pair_eventual_exponential_bound,
      ``actual_strict_cluster_diameter_eventual_exponential_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_STRICT_CLUSTER_EXPONENTIAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
