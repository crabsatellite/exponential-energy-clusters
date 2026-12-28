import ExponentialEnergyKernel.CenteredParameters

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

theorem centered_phase_ratio (m : ℕ) {u : ℝ} (hu : 0 < u) :
    1+integerPhase m u*inverseCenter u = (m : ℝ)/centerParameter u := by
  have hCp : 0 < centerParameter u := by unfold centerParameter; linarith
  have hCne := ne_of_gt hCp
  unfold integerPhase inverseCenter
  field_simp [hCne] <;> ring

theorem centered_square_ratio {u : ℝ} (hu : 0 < u) :
    1-inverseCenter u^2/4 = u*(u+1)/centerParameter u^2 := by
  have hCp : 0 < centerParameter u := by unfold centerParameter; linarith
  have hCne := ne_of_gt hCp
  unfold inverseCenter centerParameter at *
  field_simp [hCne] <;> ring

theorem centered_log_guards (m : ℕ) (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    0 < 1+integerPhase m u*inverseCenter u ∧ 0 < 1-inverseCenter u^2/4 := by
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hCp : 0 < centerParameter u := by unfold centerParameter; linarith
  rw [centered_phase_ratio m hu, centered_square_ratio hu]
  exact ⟨div_pos hmreal hCp, div_pos (mul_pos hu (by linarith)) (sq_pos_of_pos hCp)⟩

/-- Exact logarithmic transport in source eq:lengthrearranged, with every pole guarded. -/
theorem centered_log_identity (m : ℕ) (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    2*Real.log ((m : ℝ)/u)-Real.log (1+1/u) =
      2*Real.log (1+integerPhase m u*inverseCenter u)-Real.log (1-inverseCenter u^2/4) := by
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hune := ne_of_gt hu
  have hu1 : u+1 ≠ 0 := by linarith
  have hCp : 0 < centerParameter u := by unfold centerParameter; linarith
  have hCne := ne_of_gt hCp
  have hratio : 1+1/u = (u+1)/u := by field_simp [hune] <;> ring
  rw [centered_phase_ratio m hu, centered_square_ratio hu, hratio,
    Real.log_div hmne hune, Real.log_div hu1 hune, Real.log_div hmne hCne,
    Real.log_div (mul_ne_zero hune hu1) (pow_ne_zero 2 hCne), Real.log_mul hune hu1,
    Real.log_pow]
  norm_num
  ring

/-- The literal displayed centered length identity for the actual original minimizer. -/
theorem minimizer_centered_length_identity {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    T = ((N+1 : ℕ) : ℝ)*Real.log ((1+inverseCenter (leftForce x i)/2)/(1-inverseCenter (leftForce x i)/2))-
      2*centerParameter (leftForce x i)*Real.log ((1+inverseCenter (leftForce x i)/2)/(1-inverseCenter (leftForce x i)/2))+
      2*Real.log (1+integerPhase (endpointMultiplicity x) (leftForce x i)*inverseCenter (leftForce x i))-
      Real.log (1-inverseCenter (leftForce x i)^2/4)-
      2*integerPhase (endpointMultiplicity x) (leftForce x i)*
        Real.log ((1+inverseCenter (leftForce x i)/2)/(1-inverseCenter (leftForce x i)/2)) := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hm := firstInterior_multiplicity_positive hN hx hmin hi
  rw [← centered_spacing_transport hu]
  have hspan := minimizer_actual_scalar_equation hN hx hmin hi
  have hlog := centered_log_identity (endpointMultiplicity x) hm hu
  have hcount : 2*(endpointMultiplicity x : ℝ)+(interiorCount T x : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast actual_interior_point_count hN hx hmin hi
  have hlinear : ((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i)-
      2*centerParameter (leftForce x i)*Real.log (1+1/leftForce x i)-
      2*integerPhase (endpointMultiplicity x) (leftForce x i)*Real.log (1+1/leftForce x i) =
      (interiorCount T x : ℝ)*Real.log (1+1/leftForce x i) := by
    rw [← hcount]
    unfold integerPhase
    ring
  nlinarith

#print axioms minimizer_centered_length_identity

run_cmd do
  for name in [``centered_log_guards, ``centered_log_identity, ``minimizer_centered_length_identity] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CENTERED_LENGTH_IDENTITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
