import ExponentialEnergyKernel.GeneralEndpointBlock

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The actual first positive point, including the first T point in the p=0 branch. -/
def firstPositive {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : Prop :=
  0 < x i ∧ ∀ k, k < i → x k = 0

def positiveIndices {N : ℕ} (x : Fin (N+1) → ℝ) : Finset (Fin (N+1)) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

theorem exists_firstPositive {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hex : ∃ k, 0 < x k) : ∃ i : Fin (N+1), firstPositive x i := by
  classical
  obtain ⟨k, hk⟩ := hex
  let C := positiveIndices x
  have hkC : k ∈ C := by simp [C, positiveIndices, hk]
  have hC : C.Nonempty := ⟨k, hkC⟩
  let i := C.min' hC
  have hiC : i ∈ C := Finset.min'_mem C hC
  have hi : 0 < x i := (Finset.mem_filter.mp hiC).2
  refine ⟨i, hi, ?_⟩
  intro j hji
  by_contra hzero
  have hj0 : 0 < x j := lt_of_le_of_ne (hx.1 j).1 (Ne.symm hzero)
  have hjC : j ∈ C := by simp [C, positiveIndices, hj0]
  have hij : i ≤ j := Finset.min'_le C j hjC
  exact (not_le_of_gt hji) hij

theorem firstPositive_zero_iff {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstPositive x i) (j : Fin (N+1)) :
    x j = 0 ↔ j < i := by
  constructor
  · intro hj
    by_contra hnot
    have hle := hx.2 (le_of_not_gt hnot)
    rw [hj] at hle
    linarith [hi.1]
  · exact hi.2 j

theorem firstPositive_index_eq_multiplicity {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstPositive x i) :
    endpointMultiplicity x = i.val := by
  classical
  have he : zeroIndices x = Finset.Iio i := by
    ext j
    simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact firstPositive_zero_iff hx hi j
  rw [endpointMultiplicity_eq_card, he, Fin.card_Iio]

theorem minimizer_firstPositive_exists {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    ∃ i : Fin (N+1), firstPositive x i := by
  apply exists_firstPositive hx
  refine ⟨Fin.last N, ?_⟩
  rw [(minimizer_full_span hN hx hmin).2]
  exact hT

theorem minimizer_firstPositive_index_positive {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstPositive x i) : (0 : Fin (N+1)) < i := by
  have hleft := (minimizer_full_span hN hx hmin).1
  have hn : i ≠ 0 := by
    intro h
    have hp := hi.1
    rw [h, hleft] at hp
    linarith
  exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hn)

#print axioms firstPositive_index_eq_multiplicity
#print axioms minimizer_firstPositive_exists

run_cmd do
  for name in [``firstPositive_index_eq_multiplicity, ``minimizer_firstPositive_exists] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
