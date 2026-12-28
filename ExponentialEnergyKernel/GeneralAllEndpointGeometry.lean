import ExponentialEnergyKernel.GeneralFirstPositive
import ExponentialEnergyKernel.GeneralInteriorIndex

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

theorem firstPositive_noInterior_eq_T {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hno : ¬ ∃ k, 0 < x k ∧ x k < T)
    {i : Fin (N+1)} (hi : firstPositive x i) : x i = T := by
  have hn : ¬ x i < T := fun h => hno ⟨i, hi.1, h⟩
  exact le_antisymm (hx.1 i).2 (le_of_not_gt hn)

theorem noInterior_configuration_at_firstPositive {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hno : ¬ ∃ k, 0 < x k ∧ x k < T)
    {i : Fin (N+1)} (hi : firstPositive x i) :
    ∀ j : Fin (N+1), x j = if j < i then 0 else T := by
  intro j
  by_cases hj : j < i
  · rw [if_pos hj]
    exact hi.2 j hj
  · rw [if_neg hj]
    have hle := hx.2 (le_of_not_gt hj)
    rw [firstPositive_noInterior_eq_T hx hno hi] at hle
    exact le_antisymm (hx.1 j).2 hle

theorem noInterior_original_endpoint_configuration {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hno : ¬ ∃ k, 0 < x k ∧ x k < T)
    {i : Fin (N+1)} (hi : firstPositive x i) :
    ∀ j : Fin (N+1), x j = if j.val < endpointMultiplicity x then 0 else T := by
  intro j
  rw [firstPositive_index_eq_multiplicity hx hi]
  exact noInterior_configuration_at_firstPositive hx hno hi j

theorem noInterior_right_endpoint_count {N : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x) (hno : ¬ ∃ k, 0 < x k ∧ x k < T)
    {i : Fin (N+1)} (hi : firstPositive x i) :
    Nat.card {j : Fin (N+1) // x j = T} = N+1-i.val := by
  classical
  have he : ∀ j : Fin (N+1), x j = T ↔ i ≤ j := by
    intro j
    constructor
    · intro hj
      by_contra hnot
      have hz := hi.2 j (lt_of_not_ge hnot)
      linarith
    · intro hij
      have hp := noInterior_configuration_at_firstPositive hx hno hi j
      simpa [not_lt_of_ge hij] using hp
  have hs : Finset.univ.filter (fun j : Fin (N+1) => x j = T) = Finset.Ici i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact he j
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hs, Fin.card_Ici]

/-- The actual all-endpoint minimizer has equal clusters and necessarily even n. -/
theorem minimizer_noInterior_even_count {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) {i : Fin (N+1)} (hi : firstPositive x i) :
    2*endpointMultiplicity x = N+1 := by
  have heq := ordered_minimizer_endpoint_multiplicities hN hx hmin
  change endpointMultiplicity x = Nat.card {j : Fin (N+1) // x j = T} at heq
  rw [firstPositive_index_eq_multiplicity hx hi, noInterior_right_endpoint_count hT hx hno hi] at heq
  rw [firstPositive_index_eq_multiplicity hx hi]
  have hilt := i.isLt
  omega

theorem noInterior_count_zero {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) : interiorCount T x = 0 := by
  classical
  have he : interiorIndices T x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    exact hno ⟨j, hp⟩
  rw [interiorCount, he]
  rfl

/-- The two actual clusters are adjacent when the middle block is empty. -/
theorem minimizer_noInterior_adjacent_blocks {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) {i : Fin (N+1)} (hi : firstPositive x i) :
    i.val = i.rev.val+1 := by
  have hc := minimizer_noInterior_even_count hN hT hx hmin hno hi
  rw [firstPositive_index_eq_multiplicity hx hi] at hc
  rw [Fin.val_rev]
  have hilt := i.isLt
  omega

#print axioms minimizer_noInterior_even_count
#print axioms noInterior_original_endpoint_configuration

run_cmd do
  for name in [``noInterior_original_endpoint_configuration, ``minimizer_noInterior_even_count,
      ``noInterior_count_zero, ``minimizer_noInterior_adjacent_blocks] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
