import ExponentialEnergyKernel.GeneralInactiveRange

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source's B>=m-1 is transported to the inclusive parameter bound u>=m-1. -/
theorem firstInterior_force_lower {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    (endpointMultiplicity x : ℝ)-1 ≤ leftForce x i := by
  let m : ℝ := endpointMultiplicity x
  let u := leftForce x i
  have hm : 0 < m := by
    change (0 : ℝ) < (endpointMultiplicity x : ℝ)
    exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
  have hu : 0 < u := firstInterior_force_positive hN hx hmin hi
  have hmne := ne_of_gt hm
  have hB := firstInterior_external_force_lower hN hx hmin hi
  have hscaled := mul_le_mul_of_nonneg_left hB (le_of_lt hm)
  rw [firstInterior_external_force hN hx hmin hi] at hscaled
  change m*(m-1) ≤ m*(u*(u+1)/m) at hscaled
  have hcancel : m*(u*(u+1)/m) = u*(u+1) := by field_simp [hmne]
  rw [hcancel] at hscaled
  change m-1 ≤ u
  by_contra hnot
  have hlt : u < m-1 := lt_of_not_ge hnot
  have hstrict : 0 < (m-1-u)*(m+u) := mul_pos (sub_pos.mpr hlt) (add_pos hm hu)
  nlinarith

theorem firstInterior_parameter_in_paper_range {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    leftForce x i ∈ Set.Ico ((endpointMultiplicity x : ℝ)-1) (endpointMultiplicity x : ℝ) ∧
      0 < leftForce x i := by
  exact ⟨⟨firstInterior_force_lower hN hx hmin hi,
    firstInterior_force_lt_multiplicity hN hx hmin hi⟩, firstInterior_force_positive hN hx hmin hi⟩

/-- Actual m,p,u supply every displayed interior-branch parameter and original position. -/
theorem minimizer_interior_branch_parameters {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hex : ∃ k, 0 < x k ∧ x k < T) :
    ∃ (m p : ℕ) (u : ℝ), m = endpointMultiplicity x ∧ p = interiorCount T x ∧
      0 < m ∧ 0 < p ∧ 2*m+p = N+1 ∧ 0 < u ∧ (m : ℝ)-1 ≤ u ∧ u < (m : ℝ) ∧
      T = 2*Real.log ((m : ℝ)/u)+((p : ℝ)-1)*Real.log (1+1/u) ∧
      (∀ j : Fin (N+1), x j =
        if j.val < m then 0
        else if j.val < N+1-m then Real.log ((m : ℝ)/u)+
          ((j.val-m : ℕ) : ℝ)*Real.log (1+1/u)
        else T) := by
  obtain ⟨i, hi⟩ := exists_firstInterior hx hex
  exact ⟨endpointMultiplicity x, interiorCount T x, leftForce x i, rfl, rfl,
    firstInterior_multiplicity_positive hN hx hmin hi, interiorCount_positive hi,
    actual_interior_point_count hN hx hmin hi, firstInterior_force_positive hN hx hmin hi,
    firstInterior_force_lower hN hx hmin hi, firstInterior_force_lt_multiplicity hN hx hmin hi,
    minimizer_actual_scalar_equation hN hx hmin hi, minimizer_original_scalar_configuration hN hx hmin hi⟩

#print axioms firstInterior_force_lower
#print axioms minimizer_interior_branch_parameters

run_cmd do
  for name in [``firstInterior_force_lower, ``firstInterior_parameter_in_paper_range,
      ``minimizer_interior_branch_parameters] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
