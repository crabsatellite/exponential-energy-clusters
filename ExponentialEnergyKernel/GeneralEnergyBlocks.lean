import ExponentialEnergyKernel.GeneralForceEnergy

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The source's three original index blocks, also allowing an empty interior block. -/
theorem sum_original_three_blocks {N : ℕ} (f : Fin (N+1) → ℝ)
    (a b : Fin (N+1)) (hab : a.val ≤ b.val+1) :
    (∑ j, f j) = (∑ j ∈ Finset.Iio a, f j)+
      (∑ j ∈ Finset.Icc a b, f j)+(∑ j ∈ Finset.Ioi b, f j) := by
  have he : (∑ j, f j) = ∑ j : Fin (N+1),
      ((if j < a then f j else 0)+(if a ≤ j ∧ j ≤ b then f j else 0)+
        (if b < j then f j else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < a
    · have hja : ¬ a ≤ j := not_le_of_gt hj
      have hjb : j ≤ b := by change j.val ≤ b.val; have hval : j.val < a.val := hj; omega
      have hbj : ¬ b < j := not_lt_of_ge hjb
      simp [hj, hja, hbj]
    · have haj : a ≤ j := le_of_not_gt hj
      by_cases hbj : b < j
      · have hjb : ¬ j ≤ b := not_le_of_gt hbj
        simp [hj, hbj, hjb]
      · have hjb : j ≤ b := le_of_not_gt hbj
        simp [hj, haj, hjb, hbj]
  have hleft : Finset.univ.filter (fun j : Fin (N+1) => j < a) = Finset.Iio a := by ext j; simp
  have hmid : Finset.univ.filter (fun j : Fin (N+1) => a ≤ j ∧ j ≤ b) = Finset.Icc a b := by ext j; simp
  have hright : Finset.univ.filter (fun j : Fin (N+1) => b < j) = Finset.Ioi b := by ext j; simp
  rw [he, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, hleft, hmid, hright]

theorem reflected_suffix_leftForce_sum {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    (∑ j ∈ Finset.Ioi i.rev, leftForce x j) =
      ∑ j ∈ Finset.Iio i, leftForce x j.rev := by
  apply Finset.sum_nbij' Fin.rev Fin.rev
  · intro j hj
    have hji : i.rev < j := Finset.mem_Ioi.mp hj
    have hrev : j.rev < i := by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hji
    exact Finset.mem_Iio.mpr hrev
  · intro j hj
    exact Finset.mem_Ioi.mpr (Fin.rev_lt_rev.mpr (Finset.mem_Iio.mp hj))
  · intro j _
    exact Fin.rev_rev j
  · intro j _
    exact Fin.rev_rev j
  · intro j _
    rw [Fin.rev_rev]

/-- The two actual endpoint clusters together contribute m(m-1)+mB. -/
theorem minimizer_endpoint_leftForce_sum {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (i : Fin (N+1)) (hzero : ∀ k, k < i → x k = 0) :
    (∑ j ∈ Finset.Iio i, leftForce x j)+(∑ j ∈ Finset.Ioi i.rev, leftForce x j) =
      (i.val : ℝ)*((i.val : ℝ)-1+boundaryExternalForce x i) := by
  rw [reflected_suffix_leftForce_sum, ← Finset.sum_add_distrib]
  have he : (∑ j ∈ Finset.Iio i, (leftForce x j+leftForce x j.rev)) =
      ∑ _j ∈ Finset.Iio i, ((i.val : ℝ)-1+boundaryExternalForce x i) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact minimizer_endpoint_pair_force hN hx hmin i hzero j (Finset.mem_Iio.mp hj)
  rw [he]
  simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

/-- Every actual simple interior point contributes exactly its proved common force u. -/
theorem minimizer_interior_leftForce_sum {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    (∑ j ∈ Finset.Icc i i.rev, leftForce x j) = (interiorCount T x : ℝ)*leftForce x i := by
  have he : (∑ j ∈ Finset.Icc i i.rev, leftForce x j) =
      ∑ _j ∈ Finset.Icc i i.rev, leftForce x i := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hij, hjr⟩ := Finset.mem_Icc.mp hj
    have href := (firstInterior_reflected_bounds hN hx hmin hi).2
    have hjT := lt_of_le_of_lt (hx.2 hjr) href
    exact (minimizer_interior_common_force hx hmin j i hij hi.1 hjT).symm
  rw [he]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← interiorIndices_eq_interval hN hx hmin hi]
  rfl

/-- The actual original energy is the sum of the source's endpoint and interior contributions. -/
theorem minimizer_interior_energy_blocks {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    positionalEnergy x = (endpointMultiplicity x : ℝ)*
        ((endpointMultiplicity x : ℝ)-1+boundaryExternalForce x i)+
      (interiorCount T x : ℝ)*leftForce x i := by
  have hiorder : i.val ≤ i.rev.val := firstInterior_le_rev hN hx hmin hi
  have hcover : i.val ≤ i.rev.val+1 := by omega
  have hsum := sum_original_three_blocks (leftForce x) i i.rev hcover
  have hend := minimizer_endpoint_leftForce_sum hN hx hmin i hi.2.2
  have hint := minimizer_interior_leftForce_sum hN hx hmin hi
  rw [← firstInterior_index_eq_multiplicity hx hi] at hend
  rw [positionalEnergy_eq_sum_leftForce]
  linarith

#print axioms minimizer_endpoint_leftForce_sum
#print axioms minimizer_interior_energy_blocks

run_cmd do
  for name in [``sum_original_three_blocks, ``minimizer_endpoint_leftForce_sum,
      ``minimizer_interior_leftForce_sum, ``minimizer_interior_energy_blocks] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
