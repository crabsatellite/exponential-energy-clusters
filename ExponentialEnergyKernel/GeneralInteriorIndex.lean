import ExponentialEnergyKernel.GeneralEndpointBlock

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The actual number of interior points, not an assumed parameter. -/
def interiorCount {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) : ℕ :=
  (interiorIndices T x).card

theorem firstInterior_reflected_bounds {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    0 < x i.rev ∧ x i.rev < T := by
  have href := ordered_minimizer_coordinate_symmetry hN hx hmin i
  constructor <;> linarith [hi.1, hi.2.1]

theorem after_firstInterior_reflected_eq_endpoint {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (j : Fin (N+1)) (hj : i.rev < j) : x j = T := by
  have hrev : j.rev < i := by
    have h := Fin.rev_lt_rev.mpr hj
    simpa only [Fin.rev_rev] using h
  have hz := hi.2.2 j.rev hrev
  have hs := ordered_minimizer_coordinate_symmetry hN hx hmin j
  linarith

theorem firstInterior_le_rev {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) : i ≤ i.rev := by
  by_contra hnot
  have hr : i.rev < i := lt_of_not_ge hnot
  have hz := hi.2.2 i.rev hr
  have hp := (firstInterior_reflected_bounds hN hx hmin hi).1
  linarith

/-- The actual interior block extends exactly from i to its reflected index. -/
theorem interiorIndices_eq_interval {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    interiorIndices T x = Finset.Icc i i.rev := by
  classical
  ext j
  simp only [interiorIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · intro hj
    constructor
    · by_contra hnot
      have hz := hi.2.2 j (lt_of_not_ge hnot)
      linarith [hj.1]
    · by_contra hnot
      have hz := after_firstInterior_reflected_eq_endpoint hN hx hmin hi j (lt_of_not_ge hnot)
      linarith [hj.2]
  · rintro ⟨hij, hjr⟩
    have href := firstInterior_reflected_bounds hN hx hmin hi
    exact ⟨lt_of_lt_of_le hi.1 (hx.2 hij), lt_of_le_of_lt (hx.2 hjr) href.2⟩

theorem interiorCount_eq_index_length {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    interiorCount T x = i.rev.val+1-i.val := by
  rw [interiorCount, interiorIndices_eq_interval hN hx hmin hi, Fin.card_Icc]

/-- The paper's p=n-2m is obtained by counting the actual point block. -/
theorem interiorCount_eq_total_minus_endpoints {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    interiorCount T x = N+1-2*endpointMultiplicity x := by
  have horder : i.val ≤ i.rev.val := firstInterior_le_rev hN hx hmin hi
  have hilt := i.isLt
  rw [Fin.val_rev] at horder
  rw [interiorCount_eq_index_length hN hx hmin hi,
    firstInterior_index_eq_multiplicity hx hi, Fin.val_rev]
  omega

theorem interiorCount_positive {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    {i : Fin (N+1)} (hi : firstInterior T x i) : 0 < interiorCount T x := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨i, ?_⟩
  simp [interiorIndices, hi.1, hi.2.1]

theorem interior_index_span_eq_count_sub_one {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    i.rev.val-i.val = interiorCount T x-1 := by
  have horder : i.val ≤ i.rev.val := firstInterior_le_rev hN hx hmin hi
  rw [interiorCount_eq_index_length hN hx hmin hi]
  omega

theorem actual_interior_point_count {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    2*endpointMultiplicity x+interiorCount T x = N+1 := by
  have horder : i.val ≤ i.rev.val := firstInterior_le_rev hN hx hmin hi
  have hilt := i.isLt
  rw [Fin.val_rev] at horder
  rw [interiorCount_eq_total_minus_endpoints hN hx hmin hi,
    firstInterior_index_eq_multiplicity hx hi]
  omega

#print axioms interiorIndices_eq_interval
#print axioms actual_interior_point_count

run_cmd do
  for name in [``interiorIndices_eq_interval, ``interiorCount_eq_total_minus_endpoints,
      ``interior_index_span_eq_count_sub_one, ``actual_interior_point_count] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
