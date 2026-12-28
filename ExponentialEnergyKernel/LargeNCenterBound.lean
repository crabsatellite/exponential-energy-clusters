import ExponentialEnergyKernel.LargeNForceGrowth
import ExponentialEnergyKernel.CenteredSpan

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The literal rearrangement and upper bound n*h<=T+(2m+1)/u used by the source. -/
theorem minimizer_nh_upper {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    ((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i) ≤
      T+(2*(endpointMultiplicity x : ℝ)+1)/leftForce x i := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hspan := minimizer_actual_scalar_equation hN hx hmin hi
  have hc : 2*(endpointMultiplicity x : ℝ)+(interiorCount T x : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast actual_interior_point_count hN hx hmin hi
  have hfirst : 0 < Real.log ((endpointMultiplicity x : ℝ)/leftForce x i) := by
    rw [← firstInterior_log_position hN hx hmin hi]
    exact hi.1
  have hsource := (source_logarithmic_bounds hu).1
  have hh : Real.log (1+1/leftForce x i) ≤ 1/leftForce x i := by
    apply (le_div_iff₀ hu).mpr
    nlinarith
  have hmnonneg : (0 : ℝ) ≤ (endpointMultiplicity x : ℝ) := by positivity
  have hcoef : 0 ≤ 2*(endpointMultiplicity x : ℝ)+1 := by linarith
  have hterm := mul_le_mul_of_nonneg_left hh hcoef
  have he : ((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i) =
      T+(2*(endpointMultiplicity x : ℝ)+1)*Real.log (1+1/leftForce x i)-
        2*Real.log ((endpointMultiplicity x : ℝ)/leftForce x i) := by
    rw [← hc]
    nlinarith [hspan]
  have hterm' : (2*(endpointMultiplicity x : ℝ)+1)*Real.log (1+1/leftForce x i) ≤
      (2*(endpointMultiplicity x : ℝ)+1)/leftForce x i := by
    simpa only [mul_one_div] using hterm
  linarith

/-- The actual centered normalization has a fixed-T tail bound, not a substitute parameter. -/
theorem minimizer_n_over_center_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (huone : 1 ≤ leftForce x i) :
    ((N+1 : ℕ) : ℝ)/centerParameter (leftForce x i) ≤ 2*(T+5) := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hup : 0 < leftForce x i+1 := by linarith
  have hlo := firstInterior_force_lower hN hx hmin hi
  have hmle : (endpointMultiplicity x : ℝ) ≤ leftForce x i+1 := by linarith
  have hquot : (2*(endpointMultiplicity x : ℝ)+1)/leftForce x i ≤ 5 := by
    apply (div_le_iff₀ hu).mpr
    linarith
  have hnh := minimizer_nh_upper hN hx hmin hi
  have hnh' : ((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i) ≤ T+5 := by linarith
  have hsource := (source_logarithmic_bounds hu).2
  have hscaled := mul_lt_mul_of_pos_left hsource hn
  have hdiv : ((N+1 : ℕ) : ℝ)/(leftForce x i+1) <
      ((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i) := by
    apply (div_lt_iff₀ hup).mpr
    nlinarith [hscaled]
  have hbound : ((N+1 : ℕ) : ℝ)/(leftForce x i+1) ≤ T+5 :=
    le_trans (le_of_lt hdiv) hnh'
  have hCp : 0 < centerParameter (leftForce x i) := by unfold centerParameter; linarith
  have hratio : ((N+1 : ℕ) : ℝ)/centerParameter (leftForce x i) ≤
      (2*((N+1 : ℕ) : ℝ))/(leftForce x i+1) := by
    apply (div_le_div_iff₀ hCp hup).mpr
    unfold centerParameter
    nlinarith
  have htwo := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ 2 by norm_num)
  have htwo' : (2*((N+1 : ℕ) : ℝ))/(leftForce x i+1) ≤ 2*(T+5) := by
    simpa only [mul_div_assoc] using htwo
  exact hratio.trans htwo'

theorem fixed_length_eventual_n_over_center {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      ∀ i : Fin (N+1), firstInterior T x i →
        ((N+1 : ℕ) : ℝ)/centerParameter (leftForce x i) ≤ 2*(T+5) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_force_greater hT 1
  refine ⟨K, ?_⟩
  intro N hKN hN x hx hmin i hi
  exact minimizer_n_over_center_bound hN hT hx hmin hi (le_of_lt (hK N hKN x hx hmin i hi))

#print axioms fixed_length_eventual_n_over_center

run_cmd do
  for name in [``minimizer_nh_upper, ``minimizer_n_over_center_bound,
      ``fixed_length_eventual_n_over_center] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "N_OVER_C_BOUND_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
