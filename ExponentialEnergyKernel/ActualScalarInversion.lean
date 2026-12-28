import ExponentialEnergyKernel.CenteredScalarInversion
import ExponentialEnergyKernel.CenteredCoarseInversion

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centerFirstInversionBudget (A : ℝ) : ℝ := (4*(A+3)+10)*(2*(A+3))/A

def centerSizeBudget (A : ℝ) : ℝ :=
  4*A+(2*A+8)+2*centerCorrectionBudget A+2*A*centerFirstInversionBudget A+1

theorem center_size_conditions {A n : ℝ} (hA : 0 < A) (hsize : centerSizeBudget A ≤ n) :
    1 ≤ n ∧ 4*A ≤ n ∧
      centerCorrectionBudget A*(1/n)^2 ≤ 1/2 ∧
      centerFirstInversionBudget A/n ≤ n/(2*A) ∧
      2*(2*A+8) ≤ n*(n/(2*A)) := by
  have hK : 0 ≤ centerCorrectionBudget A := by unfold centerCorrectionBudget; positivity
  have hR : 0 ≤ centerFirstInversionBudget A := by unfold centerFirstInversionBudget; positivity
  unfold centerSizeBudget at hsize
  have hn : 1 ≤ n := by nlinarith
  have hnp : 0 < n := by linarith
  have h4 : 4*A ≤ n := by nlinarith
  have hnext : 2*A+8 ≤ n := by nlinarith
  have hKsize : 2*centerCorrectionBudget A ≤ n := by nlinarith
  have hRsize : 2*A*centerFirstInversionBudget A ≤ n := by nlinarith
  have hsq : n ≤ n^2 := by nlinarith
  have hsmall : centerCorrectionBudget A*(1/n)^2 ≤ 1/2 := by
    have he : centerCorrectionBudget A*(1/n)^2 = centerCorrectionBudget A/n^2 := by
      field_simp [ne_of_gt hnp]
    rw [he]
    apply (div_le_iff₀ (sq_pos_of_pos hnp)).mpr
    linarith
  have hcoarse : centerFirstInversionBudget A/n ≤ n/(2*A) := by
    apply (div_le_div_iff₀ hnp (show 0 < 2*A by positivity)).mpr
    nlinarith
  have hlarge : 2*(2*A+8) ≤ n*(n/(2*A)) := by
    have hmul := mul_le_mul h4 hnext (show 0 ≤ 2*A+8 by positivity) (le_of_lt hnp)
    have he : n*(n/(2*A)) = n^2/(2*A) := by ring
    rw [he]
    apply (le_div_iff₀ (show 0 < 2*A by positivity)).mpr
    nlinarith
  exact ⟨hn, h4, hsmall, hcoarse, hlarge⟩

/-- The full displayed C expansion for the actual minimizer and its actual frozen phase. -/
theorem minimizer_center_expansion_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i)
    (hsize : centerSizeBudget (T+2) ≤ ((N+1 : ℕ) : ℝ)) :
    |centerParameter (leftForce x i)-centerApproximation (T+2) ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i))| ≤
      centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^3 := by
  have hA : 0 < T+2 := by linarith
  obtain ⟨hn, hnbig, hsmall, hcoarse, hlarge⟩ := center_size_conditions hA hsize
  have hnp : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hp := minimizer_integer_phase_bounds hN hx hmin hi
  have ht : |integerPhase (endpointMultiplicity x) (leftForce x i)| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  have hC : 2 ≤ centerParameter (leftForce x i) := by unfold centerParameter; linarith
  have hfirst := minimizer_center_first_inversion hN hT hx hmin hi hubig
  have hid : (4*(T+5)+10)*(2*(T+5))/((T+2)*((N+1 : ℕ) : ℝ)) =
      centerFirstInversionBudget (T+2)/((N+1 : ℕ) : ℝ) := by
    unfold centerFirstInversionBudget
    field_simp [ne_of_gt hA, ne_of_gt hnp] <;> ring
  rw [hid] at hfirst
  have heq : phaseFixedLength ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i)) (centerParameter (leftForce x i))+2 = T+2 := by
    have h := minimizer_centeredLength_eq hN hx hmin hi
    change centeredLength ((N+1 : ℕ) : ℝ)
      (integerPhase (endpointMultiplicity x) (leftForce x i)) (1/centerParameter (leftForce x i)) = T at h
    rw [phaseFixedLength_transport (by linarith) ht] at h
    linarith
  exact phase_fixed_scalar_inversion hA hn ht hC hfirst hcoarse hsmall hnbig hlarge heq

/-- Fixed T, then a natural threshold, then all actual configurations and their actual phases. -/
theorem fixed_length_eventual_center_expansion {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      (∃ i, firstInterior T x i) ∧
      ∀ i : Fin (N+1), firstInterior T x i →
        |centerParameter (leftForce x i)-centerApproximation (T+2) ((N+1 : ℕ) : ℝ)
          (integerPhase (endpointMultiplicity x) (leftForce x i))| ≤
          centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^3 := by
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (centerSizeBudget (T+2))
  obtain ⟨K₂, hK₂⟩ := fixed_length_eventual_force_greater hT (3/2)
  obtain ⟨K₃, hK₃⟩ := fixed_length_eventual_interior hT
  refine ⟨max K₁ (max K₂ K₃), ?_⟩
  intro N hKN hN x hx hmin
  have hN₁ : K₁ ≤ N := (le_max_left _ _).trans hKN
  have hN₂ : K₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hKN)
  have hN₃ : K₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hKN)
  refine ⟨exists_firstInterior hx (hK₃ N hN₃ x hx hmin), ?_⟩
  intro i hi
  have hNreal : (K₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₁
  have hsize : centerSizeBudget (T+2) ≤ ((N+1 : ℕ) : ℝ) := by push_cast; linarith
  exact minimizer_center_expansion_bound hN hT hx hmin hi
    (le_of_lt (hK₂ N hN₂ x hx hmin i hi)) hsize

#print axioms fixed_length_eventual_center_expansion

run_cmd do
  for name in [``center_size_conditions, ``minimizer_center_expansion_bound,
      ``fixed_length_eventual_center_expansion] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CENTER_EXPANSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
