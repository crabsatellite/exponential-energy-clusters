import ExponentialEnergyKernel.LargeNInterior
import ExponentialEnergyKernel.GeneralParameterRange

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source bounded-u contradiction gives a quantitative bound on the actual n. -/
theorem interior_size_bound_of_force_le {N : ℕ} (hN : 0 < N) {T R : ℝ}
    (hT : 0 < T) (hR : 0 < R) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hule : leftForce x i ≤ R) :
    ((N+1 : ℕ) : ℝ) ≤ 2*R+3+T/Real.log (1+1/R) := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hlo := firstInterior_force_lower hN hx hmin hi
  have hmle : (endpointMultiplicity x : ℝ) ≤ R+1 := by linarith
  have hp1 : (1 : ℝ) ≤ (interiorCount T x : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (interiorCount_positive hi))
  have hcoef : 0 ≤ (interiorCount T x : ℝ)-1 := by linarith
  have harg : 1 < 1+1/R := by have h := one_div_pos.mpr hR; linarith
  have hL : 0 < Real.log (1+1/R) := Real.log_pos harg
  have hrec := one_div_le_one_div_of_le hu hule
  have hargle : 1+1/R ≤ 1+1/leftForce x i := by linarith
  have hargpos : 0 < 1+1/R := by linarith
  have hlogle := Real.log_le_log hargpos hargle
  have hterm := mul_le_mul_of_nonneg_left hlogle hcoef
  have hfirst : 0 < Real.log ((endpointMultiplicity x : ℝ)/leftForce x i) := by
    rw [← firstInterior_log_position hN hx hmin hi]
    exact hi.1
  have hspan := minimizer_actual_scalar_equation hN hx hmin hi
  have hbound : ((interiorCount T x : ℝ)-1)*Real.log (1+1/R) ≤ T := by nlinarith
  have hpbound : (interiorCount T x : ℝ)-1 ≤ T/Real.log (1+1/R) := (le_div_iff₀ hL).mpr hbound
  have hcount : 2*(endpointMultiplicity x : ℝ)+(interiorCount T x : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast actual_interior_point_count hN hx hmin hi
  linarith

/-- Literal fixed-T u growth, uniformly on the actual original minimizer and first interior point. -/
theorem fixed_length_eventual_force_greater {T : ℝ} (hT : 0 < T) (R : ℝ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      ∀ i : Fin (N+1), firstInterior T x i → R < leftForce x i := by
  by_cases hR : 0 < R
  · have harg : 1 < 1+1/R := by have h := one_div_pos.mpr hR; linarith
    have hL : 0 < Real.log (1+1/R) := Real.log_pos harg
    obtain ⟨K, hK⟩ := exists_nat_gt (2*R+3+T/Real.log (1+1/R))
    have hKpos : 0 < K := by
      have hdiv : 0 < T/Real.log (1+1/R) := div_pos hT hL
      by_contra hn
      have hz : K = 0 := by omega
      rw [hz] at hK
      simp only [Nat.cast_zero] at hK
      linarith
    refine ⟨K, ?_⟩
    intro N hKN x hx hmin i hi
    have hN : 0 < N := lt_of_lt_of_le hKpos hKN
    have hNreal : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
    by_contra hnot
    have hu : leftForce x i ≤ R := le_of_not_gt hnot
    have hsize := interior_size_bound_of_force_le hN hT hR hx hmin hi hu
    push_cast at hsize
    linarith
  · refine ⟨1, ?_⟩
    intro N hN x hx hmin i hi
    have hNp : 0 < N := lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) hN
    exact lt_of_le_of_lt (le_of_not_gt hR) (firstInterior_force_positive hNp hx hmin hi)

#print axioms fixed_length_eventual_force_greater

run_cmd do
  for name in [``interior_size_bound_of_force_le, ``fixed_length_eventual_force_greater] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "LARGE_N_FORCE_GROWTH_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
