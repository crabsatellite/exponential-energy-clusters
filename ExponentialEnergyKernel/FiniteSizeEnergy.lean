import ExponentialEnergyKernel.ActualScalarInversion

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def finiteSizeEnergyPolynomial (T n theta : ℝ) : ℝ :=
  n^2/(T+2)-n/2+T/12+(T+2)*theta*(4*theta^2-1)/(6*n)

/-- The source's exact cancellation of the phase in the constant energy correction. -/
theorem centerApproximation_energy_identity {T n theta : ℝ} (hT : 0 < T) (hn : 0 < n) :
    n*centerApproximation (T+2) n theta-n/2+theta^2-1/4 =
      finiteSizeEnergyPolynomial T n theta := by
  unfold centerApproximation centerFirstCoefficient centerPhaseCoefficient finiteSizeEnergyPolynomial
  field_simp [ne_of_gt hn, ne_of_gt (show 0 < T+2 by linarith)] <;> ring

/-- The literal displayed finite-size energy, with an explicit uniform inverse-square remainder. -/
theorem minimizer_finite_size_energy_of_center_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i)
    (hcenter : |centerParameter (leftForce x i)-centerApproximation (T+2) ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i))| ≤
      centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^3) :
    |positionalEnergy x-finiteSizeEnergyPolynomial T ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i))| ≤
      centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^2 := by
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have he := minimizer_centered_energy_identity hN hx hmin hi
  have ha := centerApproximation_energy_identity
    (theta := integerPhase (endpointMultiplicity x) (leftForce x i)) hT hn
  have herr : positionalEnergy x-finiteSizeEnergyPolynomial T ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i)) =
      ((N+1 : ℕ) : ℝ)*(centerParameter (leftForce x i)-centerApproximation (T+2) ((N+1 : ℕ) : ℝ)
        (integerPhase (endpointMultiplicity x) (leftForce x i))) := by
    rw [he, ← ha]
    ring
  rw [herr, abs_mul, abs_of_pos hn]
  have hm := mul_le_mul_of_nonneg_left hcenter (le_of_lt hn)
  have hid : ((N+1 : ℕ) : ℝ)*(centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^3) =
      centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^2 := by field_simp [ne_of_gt hn]
  rw [hid] at hm
  exact hm

/-- Fixed-T paper energy endpoint: all original large counts, all actual minima, actual phase. -/
theorem fixed_length_eventual_finite_size_energy {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      (∃ i, firstInterior T x i) ∧
      ∀ i : Fin (N+1), firstInterior T x i →
        |positionalEnergy x-finiteSizeEnergyPolynomial T ((N+1 : ℕ) : ℝ)
          (integerPhase (endpointMultiplicity x) (leftForce x i))| ≤
          centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^2 := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_center_expansion hT
  refine ⟨K, ?_⟩
  intro N hKN hN x hx hmin
  obtain ⟨hex, hcenter⟩ := hK N hKN hN x hx hmin
  refine ⟨hex, ?_⟩
  intro i hi
  exact minimizer_finite_size_energy_of_center_bound hN hT hx hmin hi (hcenter i hi)

#print axioms fixed_length_eventual_finite_size_energy

run_cmd do
  for name in [``centerApproximation_energy_identity, ``minimizer_finite_size_energy_of_center_bound,
      ``fixed_length_eventual_finite_size_energy] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "FINITE_SIZE_ENERGY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
