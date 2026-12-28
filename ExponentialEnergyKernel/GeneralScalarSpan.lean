import ExponentialEnergyKernel.GeneralInteriorPositions
import ExponentialEnergyKernel.GeneralFirstParameter

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The positive actual p guards the paper's p-1 coefficient against truncation. -/
theorem interiorCount_cast_sub_one {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    ((interiorCount T x-1 : ℕ) : ℝ) = (interiorCount T x : ℝ)-1 := by
  rw [Nat.cast_sub (Nat.succ_le_of_lt (interiorCount_positive hi)), Nat.cast_one]

/-- Equation (2.4), derived from the actual minimizer rather than postulated parameters. -/
theorem minimizer_actual_scalar_equation {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    T = 2*Real.log ((endpointMultiplicity x : ℝ)/leftForce x i)+
      ((interiorCount T x : ℝ)-1)*Real.log (1+1/leftForce x i) := by
  have hspan := minimizer_interior_span hN hx hmin hi
  rw [firstInterior_log_position hN hx hmin hi, interiorCount_cast_sub_one hi] at hspan
  exact hspan

/-- The full displayed original-coordinate block pattern in the interior branch. -/
theorem minimizer_original_scalar_configuration {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    ∀ j : Fin (N+1), x j =
      if j.val < endpointMultiplicity x then 0
      else if j.val < N+1-endpointMultiplicity x then
        Real.log ((endpointMultiplicity x : ℝ)/leftForce x i)+
          ((j.val-endpointMultiplicity x : ℕ) : ℝ)*Real.log (1+1/leftForce x i)
      else T := by
  intro j
  have hm := firstInterior_index_eq_multiplicity hx hi
  rw [hm]
  by_cases hj0 : j.val < i.val
  · rw [if_pos hj0]
    exact hi.2.2 j hj0
  · rw [if_neg hj0]
    by_cases hjp : j.val < N+1-i.val
    · rw [if_pos hjp]
      have hij : i ≤ j := le_of_not_gt hj0
      have hjr : j ≤ i.rev := by
        change j.val ≤ i.rev.val
        rw [Fin.val_rev]
        have hilt := i.isLt
        omega
      have hp := minimizer_interior_position_from_first hN hx hmin hi j hij hjr
      rw [firstInterior_log_position hN hx hmin hi, hm] at hp
      exact hp
    · rw [if_neg hjp]
      have hjr : i.rev < j := by
        change i.rev.val < j.val
        rw [Fin.val_rev]
        have hilt := i.isLt
        omega
      exact after_firstInterior_reflected_eq_endpoint hN hx hmin hi j hjr

/-- The source's actual scalar data, with both true point counts and original positions. -/
theorem minimizer_actual_scalar_data {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hex : ∃ k, 0 < x k ∧ x k < T) :
    ∃ i : Fin (N+1), firstInterior T x i ∧
      0 < endpointMultiplicity x ∧ 0 < interiorCount T x ∧
      2*endpointMultiplicity x+interiorCount T x = N+1 ∧
      0 < leftForce x i ∧ leftForce x i < (endpointMultiplicity x : ℝ) ∧
      T = 2*Real.log ((endpointMultiplicity x : ℝ)/leftForce x i)+
        ((interiorCount T x : ℝ)-1)*Real.log (1+1/leftForce x i) ∧
      (∀ j : Fin (N+1), x j =
        if j.val < endpointMultiplicity x then 0
        else if j.val < N+1-endpointMultiplicity x then
          Real.log ((endpointMultiplicity x : ℝ)/leftForce x i)+
            ((j.val-endpointMultiplicity x : ℕ) : ℝ)*Real.log (1+1/leftForce x i)
        else T) := by
  obtain ⟨i, hi⟩ := exists_firstInterior hx hex
  exact ⟨i, hi, firstInterior_multiplicity_positive hN hx hmin hi, interiorCount_positive hi,
    actual_interior_point_count hN hx hmin hi, firstInterior_force_positive hN hx hmin hi,
    firstInterior_force_lt_multiplicity hN hx hmin hi, minimizer_actual_scalar_equation hN hx hmin hi,
    minimizer_original_scalar_configuration hN hx hmin hi⟩

#print axioms minimizer_actual_scalar_equation
#print axioms minimizer_actual_scalar_data

run_cmd do
  for name in [``minimizer_actual_scalar_equation, ``minimizer_original_scalar_configuration,
      ``minimizer_actual_scalar_data] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
