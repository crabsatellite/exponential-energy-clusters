import ExponentialEnergyKernel.AnalyticFaceExternalForceIdentity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Original right-force pair incidence, with literal q-power weight. -/
theorem powerRightForce_eq_point_sum {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    powerRightForce q x i = ∑ j : Fin (N+1), if i < j then powerPairWeight q (x j-x i) else 0 := by
  classical
  unfold powerRightForce
  rw [← Finset.sum_filter,← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p.2) (fun j => (i,j))
  · intro p hp
    obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
    have hlt := (Finset.mem_filter.mp hp).2
    rw [hi] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
  · intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩,rfl⟩
  · intro p hp
    exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
  · intro j _
    rfl
  · intro p hp
    rw [(Finset.mem_filter.mp hp).2]

/-- Original left-force pair incidence, retaining the original source point ordering. -/
theorem powerLeftForce_eq_point_sum {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    powerLeftForce q x i = ∑ j : Fin (N+1), if j < i then powerPairWeight q (x i-x j) else 0 := by
  classical
  unfold powerLeftForce
  rw [← Finset.sum_filter,← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p.1) (fun j => (j,i))
  · intro p hp
    obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
    have hlt := (Finset.mem_filter.mp hp).2
    rw [hi] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
  · intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩,rfl⟩
  · intro p hp
    exact Prod.ext rfl (Finset.mem_filter.mp hp).2.symm
  · intro j _
    rfl
  · intro p hp
    rw [(Finset.mem_filter.mp hp).2]

/-- Literal source decomposition into later cluster forces and all true external forces. -/
theorem powerRightForce_cluster_split {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (m : ℕ)
    (i : Fin (N+1)) (hi : i.val < m) :
    powerRightForce q x i =
      (∑ j : Fin (N+1), if i < j ∧ j.val < m then powerPairWeight q (x j-x i) else 0)+
        sourceClusterExternalPointForce q x m i := by
  classical
  rw [powerRightForce_eq_point_sum]
  unfold sourceClusterExternalPointForce
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < m
  · simp only [hj,and_true,if_neg (not_le.mpr hj),add_zero]
  · have hM : m ≤ j.val := le_of_not_gt hj
    have hij : i < j := by change i.val < j.val; omega
    simp only [hij,hj,hM,and_false,if_false,if_true,zero_add]

/-- Original source preceding-point count j-1, expressed as the zero-based j.val. -/
theorem source_preceding_point_constant_sum {N : ℕ} (j : Fin (N+1)) (a : ℝ) :
    (∑ k : Fin (N+1), if k < j then a else 0) = (j.val : ℝ)*a := by
  classical
  have hs : (Finset.univ.filter fun k : Fin (N+1) => k < j) = Finset.Iio j := by ext k; simp
  rw [← Finset.sum_filter,hs,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul]

#print axioms powerRightForce_cluster_split

run_cmd do
  for name in [``powerRightForce_eq_point_sum, ``powerLeftForce_eq_point_sum,
      ``powerRightForce_cluster_split, ``source_preceding_point_constant_sum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_FORCE_INCIDENCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
