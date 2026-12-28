import ExponentialEnergyKernel.CenteredLengthRemainder
import ExponentialEnergyKernel.LargeNCenterBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The auxiliary expression is the manuscript's exact length of the original minimizer. -/
theorem minimizer_centeredLength_eq {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    centeredLength ((N+1 : ℕ) : ℝ) (integerPhase (endpointMultiplicity x) (leftForce x i))
      (inverseCenter (leftForce x i)) = T := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hCp : 0 < centerParameter (leftForce x i) := by unfold centerParameter; linarith
  have hc : 2/inverseCenter (leftForce x i) = 2*centerParameter (leftForce x i) := by
    unfold inverseCenter
    field_simp [ne_of_gt hCp]
  unfold centeredLength centeredH
  rw [hc]
  exact (minimizer_centered_length_identity hN hx hmin hi).symm

/-- The actual first-interior force guard ensures the original small-z range. -/
theorem minimizer_inverseCenter_small {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i) :
    0 < inverseCenter (leftForce x i) ∧ inverseCenter (leftForce x i) ≤ 1/2 := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hg := centered_parameter_guards hu
  have hCp : 0 < centerParameter (leftForce x i) := by unfold centerParameter; linarith
  refine ⟨hg.2.1, ?_⟩
  apply (div_le_iff₀ hCp).mpr
  unfold centerParameter
  linarith

/-- Source eq:lengthexpansion with the actual integer phase and original n, uniform at fixed T. -/
theorem minimizer_length_expansion_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i) :
    |T+2-centeredLengthPolynomial ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i)) (inverseCenter (leftForce x i))| ≤
      (2*(T+5)+8)*inverseCenter (leftForce x i)^4 := by
  have hz := minimizer_inverseCenter_small hN hx hmin hi hubig
  have hphase := minimizer_integer_phase_bounds hN hx hmin hi
  have ht : |integerPhase (endpointMultiplicity x) (leftForce x i)| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [hphase.1], hphase.2⟩
  have hn : (0 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by positivity
  have hb := minimizer_n_over_center_bound hN hT hx hmin hi (by linarith)
  have hb' : ((N+1 : ℕ) : ℝ)*inverseCenter (leftForce x i) ≤ 2*(T+5) := by
    simpa only [inverseCenter, mul_one_div] using hb
  have h := uniform_centered_length_remainder hn hz.1 hz.2 ht hb'
  rw [minimizer_centeredLength_eq hN hx hmin hi] at h
  exact h

/-- Fixed T, then one natural threshold, then every actual minimizer and its actual phase. -/
theorem fixed_length_eventual_length_expansion {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      (∃ i, firstInterior T x i) ∧
      ∀ i : Fin (N+1), firstInterior T x i →
        |T+2-centeredLengthPolynomial ((N+1 : ℕ) : ℝ)
          (integerPhase (endpointMultiplicity x) (leftForce x i)) (inverseCenter (leftForce x i))| ≤
          (2*(T+5)+8)*inverseCenter (leftForce x i)^4 := by
  obtain ⟨K₁, hK₁⟩ := fixed_length_eventual_interior hT
  obtain ⟨K₂, hK₂⟩ := fixed_length_eventual_force_greater hT (3/2)
  refine ⟨max K₁ K₂, ?_⟩
  intro N hKN hN x hx hmin
  have hN₁ : K₁ ≤ N := le_trans (le_max_left _ _) hKN
  have hN₂ : K₂ ≤ N := le_trans (le_max_right _ _) hKN
  refine ⟨exists_firstInterior hx (hK₁ N hN₁ x hx hmin), ?_⟩
  intro i hi
  exact minimizer_length_expansion_bound hN hT hx hmin hi
    (le_of_lt (hK₂ N hN₂ x hx hmin i hi))

#print axioms fixed_length_eventual_length_expansion

run_cmd do
  for name in [``minimizer_centeredLength_eq, ``minimizer_inverseCenter_small,
      ``minimizer_length_expansion_bound, ``fixed_length_eventual_length_expansion] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_LENGTH_EXPANSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
