import ExponentialEnergyKernel.ExactConfigurationPaper

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The exact source variables C=u+1/2, theta=m-C and z=1/C. -/
def centerParameter (u : ℝ) : ℝ := u+1/2
def integerPhase (m : ℕ) (u : ℝ) : ℝ := (m : ℝ)-centerParameter u
def inverseCenter (u : ℝ) : ℝ := 1/centerParameter u

theorem centered_parameter_guards {u : ℝ} (hu : 0 < u) :
    1/2 < centerParameter u ∧ 0 < inverseCenter u ∧ inverseCenter u < 2 := by
  have hC : 1/2 < centerParameter u := by unfold centerParameter; linarith
  have hCp : 0 < centerParameter u := by linarith
  have hz : 0 < inverseCenter u := one_div_pos.mpr hCp
  have hzlt : inverseCenter u < 2 := by
    apply (div_lt_iff₀ hCp).mpr
    linarith
  exact ⟨hC, hz, hzlt⟩

theorem minimizer_integer_phase_bounds {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    integerPhase (endpointMultiplicity x) (leftForce x i) ∈ Set.Icc (-1/2) (1/2) := by
  have hlo := firstInterior_force_lower hN hx hmin hi
  have hup := firstInterior_force_lt_multiplicity hN hx hmin hi
  unfold integerPhase centerParameter
  constructor <;> linarith

/-- Literal polynomial transport of source eq:minenergy to eq:energyC. -/
theorem centered_energy_algebra (n m p : ℕ) (u : ℝ) (hcount : 2*m+p = n) :
    u^2+((p : ℝ)+1)*u+(m : ℝ)*((m : ℝ)-1) =
      (n : ℝ)*centerParameter u-(n : ℝ)/2+integerPhase m u^2-1/4 := by
  have hc : 2*(m : ℝ)+(p : ℝ) = (n : ℝ) := by exact_mod_cast hcount
  rw [← hc]
  dsimp [centerParameter, integerPhase]
  ring

theorem minimizer_centered_energy_identity {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    positionalEnergy x = ((N+1 : ℕ) : ℝ)*centerParameter (leftForce x i)-((N+1 : ℕ) : ℝ)/2+
      integerPhase (endpointMultiplicity x) (leftForce x i)^2-1/4 := by
  rw [minimizer_interior_exact_energy hN hx hmin hi]
  exact centered_energy_algebra (N+1) (endpointMultiplicity x) (interiorCount T x) (leftForce x i)
    (actual_interior_point_count hN hx hmin hi)

/-- The original h=log(1+1/u) equals the displayed centered-coordinate h. -/
theorem centered_spacing_transport {u : ℝ} (hu : 0 < u) :
    Real.log (1+1/u) = Real.log ((1+inverseCenter u/2)/(1-inverseCenter u/2)) := by
  have hCp : 0 < centerParameter u := by unfold centerParameter; linarith
  have hCne := ne_of_gt hCp
  have hune := ne_of_gt hu
  have hguards := centered_parameter_guards hu
  have hden : 1-inverseCenter u/2 ≠ 0 := by linarith [hguards.2.2]
  congr 1
  unfold inverseCenter centerParameter at *
  field_simp [hune, hCne, hden] <;> ring

#print axioms minimizer_centered_energy_identity
#print axioms centered_spacing_transport

run_cmd do
  for name in [``centered_parameter_guards, ``minimizer_integer_phase_bounds,
      ``minimizer_centered_energy_identity, ``centered_spacing_transport] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CENTERED_IDENTITIES_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
