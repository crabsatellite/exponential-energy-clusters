import ExponentialEnergyKernel.GeneralEndpointBlock

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

theorem firstInterior_index_positive {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) : (0 : Fin (N+1)) < i := by
  have hleft := (minimizer_full_span hN hx hmin).1
  have hn : i ≠ 0 := by
    intro h
    have hp := hi.1
    rw [h, hleft] at hp
    linarith
  exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hn)

theorem firstInterior_multiplicity_positive {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) : 0 < endpointMultiplicity x := by
  rw [firstInterior_index_eq_multiplicity hx hi]
  exact firstInterior_index_positive hN hx hmin hi

theorem firstInterior_force_positive {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) : 0 < leftForce x i :=
  leftForce_positive x (firstInterior_index_positive hN hx hmin hi)

/-- Actual endpoint multiplicity is strict: the first interior point is not zero. -/
theorem firstInterior_force_lt_multiplicity {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    leftForce x i < (endpointMultiplicity x : ℝ) := by
  have hm : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by
    exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
  have he : Real.exp (-x i) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith [hi.1]
  rw [firstInterior_leftForce hx hi]
  simpa only [mul_one] using mul_lt_mul_of_pos_left he hm

/-- The source's a=log(m/u), with m and u supplied by the actual configuration. -/
theorem firstInterior_log_position {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    x i = Real.log ((endpointMultiplicity x : ℝ)/leftForce x i) := by
  let m : ℝ := endpointMultiplicity x
  let u := leftForce x i
  have hu : u ≠ 0 := ne_of_gt (firstInterior_force_positive hN hx hmin hi)
  have hforce : u = m*Real.exp (-x i) := firstInterior_leftForce hx hi
  have heprod : Real.exp (-x i)*Real.exp (x i) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp : Real.exp (x i)*u = m := by
    calc
      Real.exp (x i)*u = Real.exp (x i)*(m*Real.exp (-x i)) := by rw [hforce]
      _ = m*(Real.exp (-x i)*Real.exp (x i)) := by ring
      _ = m := by rw [heprod, mul_one]
  have hratio : m/u = Real.exp (x i) := (div_eq_iff hu).mpr hexp.symm
  change x i = Real.log (m/u)
  rw [hratio, Real.log_exp]

#print axioms firstInterior_log_position
#print axioms firstInterior_force_lt_multiplicity

run_cmd do
  for name in [``firstInterior_force_positive, ``firstInterior_force_lt_multiplicity,
      ``firstInterior_log_position] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
