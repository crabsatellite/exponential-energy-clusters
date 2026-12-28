import ExponentialEnergyKernel.GeneralParameterRange
import ExponentialEnergyKernel.GeneralScalarLength

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source's finite threshold formula, used only with m>=1 in its admissible range. -/
def finiteLengthThreshold (n m : ℕ) : ℝ :=
  ((n : ℝ)-2*(m : ℝ)-1)*Real.log (1+1/(m : ℝ))

/-- Equation (2.1) keeps tau_0=+infinity distinct from the finite formula. -/
def lengthThreshold (n m : ℕ) : WithTop ℝ :=
  if m = 0 then ⊤ else (finiteLengthThreshold n m : WithTop ℝ)

theorem lengthThreshold_zero (n : ℕ) : lengthThreshold n 0 = ⊤ := by simp [lengthThreshold]

theorem actual_threshold_index_admissible {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    0 < endpointMultiplicity x ∧ endpointMultiplicity x ≤ N/2 := by
  have hcount := actual_interior_point_count hN hx hmin hi
  have hp := interiorCount_positive hi
  exact ⟨firstInterior_multiplicity_positive hN hx hmin hi, by omega⟩

theorem actual_threshold_at_m {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    finiteLengthThreshold (N+1) (endpointMultiplicity x) =
      ((interiorCount T x : ℝ)-1)*Real.log (1+1/(endpointMultiplicity x : ℝ)) := by
  have hcount : 2*(endpointMultiplicity x : ℝ)+(interiorCount T x : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast actual_interior_point_count hN hx hmin hi
  unfold finiteLengthThreshold
  have hcoef : ((N+1 : ℕ) : ℝ)-2*(endpointMultiplicity x : ℝ)-1 = (interiorCount T x : ℝ)-1 := by
    linarith
  rw [hcoef]

theorem actual_threshold_at_prev {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hm : 2 ≤ endpointMultiplicity x) :
    finiteLengthThreshold (N+1) (endpointMultiplicity x-1) =
      ((interiorCount T x : ℝ)+1)*Real.log (1+1/((endpointMultiplicity x : ℝ)-1)) := by
  have hcount : 2*(endpointMultiplicity x : ℝ)+(interiorCount T x : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast actual_interior_point_count hN hx hmin hi
  have hmone : 1 ≤ endpointMultiplicity x := by omega
  rw [finiteLengthThreshold, Nat.cast_sub hmone, Nat.cast_one]
  have hcoef : ((N+1 : ℕ) : ℝ)-2*((endpointMultiplicity x : ℝ)-1)-1 = (interiorCount T x : ℝ)+1 := by
    linarith
  rw [hcoef]

theorem minimizer_length_strict_lower_threshold {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    finiteLengthThreshold (N+1) (endpointMultiplicity x) < T := by
  have hm := firstInterior_multiplicity_positive hN hx hmin hi
  have hp := Nat.succ_le_of_lt (interiorCount_positive hi)
  have hu := firstInterior_force_positive hN hx hmin hi
  have hmreal : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by exact_mod_cast hm
  have hlt := firstInterior_force_lt_multiplicity hN hx hmin hi
  have hs := scalarLength_strictAnti (endpointMultiplicity x) (interiorCount T x) hm hp hu hmreal hlt
  have heq : scalarLength (endpointMultiplicity x) (interiorCount T x) (leftForce x i) = T :=
    (minimizer_actual_scalar_equation hN hx hmin hi).symm
  rw [scalarLength_at_m _ _ hm, heq] at hs
  rw [actual_threshold_at_m hN hx hmin hi]
  exact hs

theorem minimizer_length_upper_threshold {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hm : 2 ≤ endpointMultiplicity x) :
    T ≤ finiteLengthThreshold (N+1) (endpointMultiplicity x-1) := by
  have hmpos := firstInterior_multiplicity_positive hN hx hmin hi
  have hp := Nat.succ_le_of_lt (interiorCount_positive hi)
  have hu := firstInterior_force_positive hN hx hmin hi
  have hmreal : (2 : ℝ) ≤ (endpointMultiplicity x : ℝ) := by exact_mod_cast hm
  have hmprev : 0 < (endpointMultiplicity x : ℝ)-1 := by linarith
  have hlo := firstInterior_force_lower hN hx hmin hi
  have hs := (scalarLength_strictAnti (endpointMultiplicity x) (interiorCount T x) hmpos hp).antitoneOn
    hmprev hu hlo
  have heq : scalarLength (endpointMultiplicity x) (interiorCount T x) (leftForce x i) = T :=
    (minimizer_actual_scalar_equation hN hx hmin hi).symm
  rw [heq, scalarLength_at_m_sub_one _ _ hm] at hs
  rw [actual_threshold_at_prev hN hx hmin hi hm]
  exact hs

/-- The exact strict/inclusive threshold convention, with the m=1 infinite endpoint. -/
theorem minimizer_length_selection {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    lengthThreshold (N+1) (endpointMultiplicity x) < (T : WithTop ℝ) ∧
      (T : WithTop ℝ) ≤ lengthThreshold (N+1) (endpointMultiplicity x-1) := by
  have hmpos := firstInterior_multiplicity_positive hN hx hmin hi
  constructor
  · have hmne := ne_of_gt hmpos
    simp only [lengthThreshold, if_neg hmne, WithTop.coe_lt_coe]
    exact minimizer_length_strict_lower_threshold hN hx hmin hi
  · by_cases hmone : endpointMultiplicity x = 1
    · simp [lengthThreshold, hmone]
    · have hm : 2 ≤ endpointMultiplicity x := by omega
      have hmne : endpointMultiplicity x-1 ≠ 0 := by omega
      simp only [lengthThreshold, if_neg hmne, WithTop.coe_le_coe]
      exact minimizer_length_upper_threshold hN hx hmin hi hm

theorem minimizer_paper_threshold_data {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    0 < endpointMultiplicity x ∧ endpointMultiplicity x ≤ N/2 ∧
      lengthThreshold (N+1) (endpointMultiplicity x) < (T : WithTop ℝ) ∧
      (T : WithTop ℝ) ≤ lengthThreshold (N+1) (endpointMultiplicity x-1) := by
  have ha := actual_threshold_index_admissible hN hx hmin hi
  have hs := minimizer_length_selection hN hx hmin hi
  exact ⟨ha.1, ha.2, hs.1, hs.2⟩

#print axioms minimizer_length_selection

run_cmd do
  for name in [``minimizer_length_strict_lower_threshold, ``minimizer_length_upper_threshold,
      ``minimizer_length_selection, ``minimizer_paper_threshold_data] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
