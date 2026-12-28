import ExponentialEnergyKernel.ActualClusterPairForceError
import ExponentialEnergyKernel.ActualExternalPointForceError
import ExponentialEnergyKernel.SourcePowerForceIncidence

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

def actualLaterClusterPointForce (N : ℕ) (T q : ℝ) (j : Fin (N+1)) : ℝ :=
  ∑ k : Fin (N+1), if j < k ∧ k.val < criticalMultiplicity N T then
    powerPairWeight q (actualPairDistance N T q j k) else 0

def actualLaterClusterInversePowerSum (N : ℕ) (T q : ℝ) (j : Fin (N+1)) : ℝ :=
  ∑ k : Fin (N+1), if j < k ∧ k.val < criticalMultiplicity N T then actualClusterLevelInversePower N T q k else 0

theorem actual_left_cluster_force_eventual_exponential_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (j : Fin (N+1)) (hjM : j.val < criticalMultiplicity N T) :
    SourceExponentialError (fun q : ℝ => powerLeftForce q (actualPowerMinimizer N T q) j-
      (j.val : ℝ)*actualClusterLevelInversePower N T q j) := by
  classical
  let f : Fin (N+1) → ℝ → ℝ := fun k q => if k < j then
    powerPairWeight q (actualPairDistance N T q k j)-actualClusterLevelInversePower N T q j else 0
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin (N+1))), SourceExponentialError (f k) := by
    intro k _
    by_cases hk : k < j
    · simpa only [f,if_pos hk] using actual_cluster_pair_force_eventual_exponential_error hN hT hstrict k j hk hjM
    · simpa only [f,if_neg hk] using SourceExponentialError.zero
  have hsum := source_exponential_error_sum Finset.univ f hf
  have he : (fun q : ℝ => ∑ k : Fin (N+1), f k q) = fun q : ℝ =>
      powerLeftForce q (actualPowerMinimizer N T q) j-(j.val : ℝ)*actualClusterLevelInversePower N T q j := by
    funext q
    rw [powerLeftForce_eq_point_sum,← source_preceding_point_constant_sum j (actualClusterLevelInversePower N T q j)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f,actualPairDistance]
    split_ifs <;> ring
  rw [he] at hsum
  exact hsum

theorem actual_later_cluster_force_eventual_exponential_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (j : Fin (N+1)) :
    SourceExponentialError (fun q : ℝ => actualLaterClusterPointForce N T q j-actualLaterClusterInversePowerSum N T q j) := by
  classical
  let f : Fin (N+1) → ℝ → ℝ := fun k q => if j < k ∧ k.val < criticalMultiplicity N T then
    powerPairWeight q (actualPairDistance N T q j k)-actualClusterLevelInversePower N T q k else 0
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin (N+1))), SourceExponentialError (f k) := by
    intro k _
    by_cases hk : j < k ∧ k.val < criticalMultiplicity N T
    · simpa only [f,if_pos hk] using actual_cluster_pair_force_eventual_exponential_error hN hT hstrict j k hk.1 hk.2
    · simpa only [f,if_neg hk] using SourceExponentialError.zero
  have hsum := source_exponential_error_sum Finset.univ f hf
  have he : (fun q : ℝ => ∑ k : Fin (N+1), f k q) = fun q : ℝ =>
      actualLaterClusterPointForce N T q j-actualLaterClusterInversePowerSum N T q j := by
    funext q
    unfold actualLaterClusterPointForce actualLaterClusterInversePowerSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f]
    split_ifs <;> ring
  rw [he] at hsum
  exact hsum

/-- The actual source stationary equation gives the literal finite triangular system with exponential error. -/
theorem actual_triangular_force_eventual_exponential_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (j : Fin (N+1)) (hj0 : 0 < j) (hjM : j.val < criticalMultiplicity N T) :
    SourceExponentialError (fun q : ℝ => (j.val : ℝ)*actualClusterLevelInversePower N T q j-
      actualLaterClusterInversePowerSum N T q j-analyticBranchExternalForce hN hT q) := by
  have hleft := actual_left_cluster_force_eventual_exponential_error hN hT hstrict j hjM
  have hlater := actual_later_cluster_force_eventual_exponential_error hN hT hstrict j
  have hexternal := actual_external_point_force_eventual_exponential_error hN hT hm hstrict j hjM
  obtain ⟨c,C,hc,hC,herror⟩ := (hleft.neg.add hlater).add hexternal
  refine ⟨c,C,hc,hC,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [herror,hq0,hq1] with q herror hq hq1
  have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hspan := positionalPower_minimizer_full_span hN hq hmin.1 hmin.2
  have hjN : j < Fin.last N := by change j.val < N; have hM := (criticalMultiplicity_bounds hN hT).2; omega
  have hjpos := actual_coordinate_positive hN hT hq hq1 j hj0
  have hjT : actualPowerMinimizer N T q j < T := by
    have h := positionalPower_minimizer_strictMono hN hT hq hq1 hmin.1 hmin.2 hjN
    rwa [hspan.2] at h
  have hbalance := positionalPower_minimizer_interior_balanced hN hT hq hq1 hmin.1 hmin.2 j hjpos hjT
  have hsplit := powerRightForce_cluster_split q (actualPowerMinimizer N T q) (criticalMultiplicity N T) j hjM
  change powerRightForce q (actualPowerMinimizer N T q) j = actualLaterClusterPointForce N T q j+
    sourceClusterExternalPointForce q (actualPowerMinimizer N T q) (criticalMultiplicity N T) j at hsplit
  have he : - (powerLeftForce q (actualPowerMinimizer N T q) j-(j.val : ℝ)*actualClusterLevelInversePower N T q j)+
      (actualLaterClusterPointForce N T q j-actualLaterClusterInversePowerSum N T q j)+
      (sourceClusterExternalPointForce q (actualPowerMinimizer N T q) (criticalMultiplicity N T) j-
        analyticBranchExternalForce hN hT q) =
      (j.val : ℝ)*actualClusterLevelInversePower N T q j-actualLaterClusterInversePowerSum N T q j-
        analyticBranchExternalForce hN hT q := by
    rw [hbalance,hsplit]
    ring
  simpa only [he] using herror

#print axioms actual_triangular_force_eventual_exponential_error

run_cmd do
  for name in [``actual_left_cluster_force_eventual_exponential_error,
      ``actual_later_cluster_force_eventual_exponential_error, ``actual_triangular_force_eventual_exponential_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_TRIANGULAR_FORCE_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
