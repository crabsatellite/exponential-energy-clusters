import ExponentialEnergyKernel.AboveOneReducedEnergy

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

theorem endpointInteriorConfiguration_free_coordinate {N : ℕ} {T : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ)
    (k : FreeEndpointIndex N T) :
    endpointInteriorConfiguration N T z y k.val =
      if actualPowerMinimizer N T 1 k.val = 0 then z k else T-z k := by
  have hnot : ¬ (0 < actualPowerMinimizer N T 1 k.val ∧
      actualPowerMinimizer N T 1 k.val < T) := by
    intro h
    rcases k.property.1 with he | he
    · rw [he] at h
      exact (lt_irrefl 0 h.1)
    · rw [he] at h
      exact (lt_irrefl T h.2)
  unfold endpointInteriorConfiguration
  rw [dif_neg hnot,dif_pos k.property]
  rfl

theorem endpointInteriorConfiguration_pinned_endpoints {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ) :
    endpointInteriorConfiguration N T z y 0 = 0 ∧
      endpointInteriorConfiguration N T z y (Fin.last N) = T := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hspan := minimizer_full_span hN hcrit.1 hcrit.2
  constructor
  · simp [endpointInteriorConfiguration,hspan.1]
  · simp [endpointInteriorConfiguration,hspan.2]

theorem nonnegative_displacement_le_norm {N : ℕ} {T : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (hz : ∀ k, 0 ≤ z k) (k : FreeEndpointIndex N T) :
    z k ≤ ‖z‖ := by
  have hb := norm_le_pi_norm z k
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hz k)] using hb

/-- The original maximum displacement is attained even without a nonempty
index-space assumption; a positive maximum supplies the nonempty witness. -/
theorem positive_displacement_norm_attained {N : ℕ} {T : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (hz : ∀ k, 0 ≤ z k) (hs : 0 < ‖z‖) :
    ∃ k : FreeEndpointIndex N T, z k = ‖z‖ := by
  classical
  by_contra hno
  have hlt : ∀ k : FreeEndpointIndex N T, ‖z k‖ < ‖z‖ := by
    intro k
    have hne : z k ≠ ‖z‖ := fun he => hno ⟨k,he⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (hz k)]
    exact lt_of_le_of_ne (nonnegative_displacement_le_norm z hz k) hne
  have hn : ‖z‖ < ‖z‖ := (pi_norm_lt_iff hs).mpr hlt
  exact (lt_irrefl _ hn)

/-- The pair realising the maximum displacement is an actual pinned endpoint
and an original point in the same cluster, with literal distance norm z. -/
theorem endpoint_cluster_maximum_pair {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ)
    (hz : ∀ k, 0 ≤ z k) (hs : 0 < ‖z‖) :
    ∃ p ∈ endpointClusterPairs N T,
      endpointInteriorConfiguration N T z y p.2-
        endpointInteriorConfiguration N T z y p.1 = ‖z‖ := by
  classical
  obtain ⟨k,hk⟩ := positive_displacement_norm_attained z hz hs
  have hpinned := endpointInteriorConfiguration_pinned_endpoints hN hT z y
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hspan := minimizer_full_span hN hcrit.1 hcrit.2
  by_cases hk0 : actualPowerMinimizer N T 1 k.val = 0
  · have hindex : (0 : Fin (N+1)) < k.val :=
      lt_of_le_of_ne (Fin.zero_le _) (Ne.symm k.property.2.1)
    have hp : ((0 : Fin (N+1)),k.val) ∈ endpointClusterPairs N T :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hindex⟩,
        Or.inl ⟨hspan.1,hk0⟩⟩
    refine ⟨(0,k.val),hp,?_⟩
    dsimp
    rw [endpointInteriorConfiguration_free_coordinate,if_pos hk0,hpinned.1,sub_zero,hk]
  · have hkT : actualPowerMinimizer N T 1 k.val = T := k.property.1.resolve_left hk0
    have hindex : k.val < Fin.last N :=
      lt_of_le_of_ne (Fin.le_last _) k.property.2.2
    have hp : (k.val,Fin.last N) ∈ endpointClusterPairs N T :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hindex⟩,
        Or.inr ⟨hkT,hspan.2⟩⟩
    refine ⟨(k.val,Fin.last N),hp,?_⟩
    dsimp
    rw [hpinned.2,endpointInteriorConfiguration_free_coordinate,if_neg hk0,hk]
    ring

#print axioms endpoint_cluster_maximum_pair

run_cmd do
  for name in [``endpointInteriorConfiguration_free_coordinate,
      ``endpointInteriorConfiguration_pinned_endpoints, ``nonnegative_displacement_le_norm,
      ``positive_displacement_norm_attained, ``endpoint_cluster_maximum_pair] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_CLUSTER_GEOMETRY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
