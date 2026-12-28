import ExponentialEnergyKernel.GeneralInactiveCuts

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

theorem boundaryExternalForce_positive {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    0 < boundaryExternalForce x i := by
  unfold boundaryExternalForce
  apply Finset.sum_pos'
  · intro j _
    split_ifs <;> positivity
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa using Real.exp_pos (-x i)

/-- All source inactive cut inequalities are equivalent to B>=m-1, including m=1. -/
theorem inactive_cut_conditions_iff {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i)
    (hm : 0 < endpointMultiplicity x) :
    (∀ k : Fin N, k.val+1 < i.val →
      positionalCutForce x k ≤ (endpointMultiplicity x : ℝ)*boundaryExternalForce x i) ↔
      (endpointMultiplicity x : ℝ)-1 ≤ boundaryExternalForce x i := by
  constructor
  · intro hcuts
    by_cases hlarge : 2 ≤ endpointMultiplicity x
    · have hi2 : 2 ≤ i.val := by rwa [firstInterior_index_eq_multiplicity hx hi] at hlarge
      let k : Fin N := ⟨i.val-2, by have hilt := i.isLt; omega⟩
      have hk : k.val+1 < i.val := by dsimp [k]; omega
      have hnat : k.val+1 = endpointMultiplicity x-1 := by
        rw [firstInterior_index_eq_multiplicity hx hi]
        dsimp [k]
        omega
      have hreal : (k.val : ℝ)+1 = (endpointMultiplicity x : ℝ)-1 := by
        have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
        change ((k.val+1 : ℕ) : ℝ) = ((endpointMultiplicity x-1 : ℕ) : ℝ) at hcast
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one] at hcast
        exact hcast
      have hineq := hcuts k hk
      have hmargin := inactiveCut_margin hx hi k hk
      rw [hreal] at hmargin
      nlinarith
    · have hmeq : endpointMultiplicity x = 1 := by omega
      have hB := boundaryExternalForce_positive x i
      simpa [hmeq] using le_of_lt hB
  · intro hB k hk
    have hn : k.val+1 ≤ endpointMultiplicity x-1 := by
      rw [firstInterior_index_eq_multiplicity hx hi]
      omega
    have hr : (k.val : ℝ)+1 ≤ (endpointMultiplicity x : ℝ)-1 := by
      have hcast : ((k.val+1 : ℕ) : ℝ) ≤ ((endpointMultiplicity x-1 : ℕ) : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one] at hcast
      exact hcast
    have hprod : 0 ≤ ((endpointMultiplicity x : ℝ)-((k.val : ℝ)+1))*
        (boundaryExternalForce x i-((k.val : ℝ)+1)) :=
      mul_nonneg (by linarith) (by linarith)
    rw [← inactiveCut_margin hx hi k hk] at hprod
    exact sub_nonneg.mp hprod

/-- The actual KKT minimizer supplies the necessary B bound without a new premise. -/
theorem firstInterior_external_force_lower {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    (endpointMultiplicity x : ℝ)-1 ≤ boundaryExternalForce x i := by
  have hmpos := firstInterior_multiplicity_positive hN hx hmin hi
  apply (inactive_cut_conditions_iff hx hi hmpos).mp
  obtain ⟨Λ, hk, hΛ⟩ := firstInterior_has_explicit_kkt_multiplier hN hx hmin hi
  have hm : (endpointMultiplicity x : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by exact_mod_cast hmpos
    exact ne_of_gt hp
  have hLam : Λ = (endpointMultiplicity x : ℝ)*boundaryExternalForce x i := by
    rw [hΛ, firstInterior_external_force hN hx hmin hi]
    field_simp [hm]
  intro k _
  have hineq := (hk k).1
  rw [force_adjacent_eq_positionalCutForce, hLam] at hineq
  exact hineq

#print axioms inactive_cut_conditions_iff
#print axioms firstInterior_external_force_lower

run_cmd do
  for name in [``inactive_cut_conditions_iff, ``firstInterior_external_force_lower] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
