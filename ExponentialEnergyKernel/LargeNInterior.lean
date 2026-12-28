import ExponentialEnergyKernel.GeneralAllEndpointCriterion
import ExponentialEnergyKernel.IntegralLogBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source's all-endpoint length bound gives an actual fixed-T size obstruction. -/
theorem noInterior_size_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) : T*(((N+1 : ℕ) : ℝ)-2) < 2 := by
  obtain ⟨i, hi⟩ := minimizer_firstPositive_exists hN hT hx hmin
  have hmpos : 0 < endpointMultiplicity x := by
    rw [firstPositive_index_eq_multiplicity hx hi]
    exact minimizer_firstPositive_index_positive hN hx hmin hi
  have hcount : 2*(endpointMultiplicity x : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast minimizer_noInterior_even_count hN hT hx hmin hno hi
  by_cases hmone : endpointMultiplicity x = 1
  · rw [hmone] at hcount
    norm_num at hcount
    push_cast
    rw [← hcount]
    norm_num
  · have hm : 2 ≤ endpointMultiplicity x := by omega
    have hmreal : (2 : ℝ) ≤ (endpointMultiplicity x : ℝ) := by exact_mod_cast hm
    have hd : 0 < (endpointMultiplicity x : ℝ)-1 := by linarith
    have hdn := ne_of_gt hd
    have hratio : (endpointMultiplicity x : ℝ)/((endpointMultiplicity x : ℝ)-1) =
        1+1/((endpointMultiplicity x : ℝ)-1) := by field_simp [hdn] <;> ring
    have hlen := minimizer_noInterior_length_bound hN hT hx hmin hno hi hm
    rw [hratio] at hlen
    have hlog := (source_logarithmic_bounds hd).1
    have hmul := mul_le_mul_of_nonneg_right hlen (le_of_lt hd)
    have hshort : T*((endpointMultiplicity x : ℝ)-1) < 1 := by nlinarith
    rw [← hcount]
    nlinarith

theorem large_size_has_interior {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hsize : 2 ≤ T*(((N+1 : ℕ) : ℝ)-2)) : ∃ k, 0 < x k ∧ x k < T := by
  by_contra hno
  have hsmall := noInterior_size_bound hN hT hx hmin hno
  exact (not_le_of_gt hsmall) hsize

/-- The exact fixed-T sufficiently-large-n interior existence used by Theorem 3.1. -/
theorem fixed_length_eventual_interior {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      ∃ k, 0 < x k ∧ x k < T := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2+2/T)
  have hKpos : 0 < K := by
    have hrecip : 0 < 2/T := div_pos (by norm_num) hT
    by_contra hn
    have hz : K = 0 := by omega
    rw [hz] at hK
    norm_num at hK
    linarith
  refine ⟨K, ?_⟩
  intro N hKN x hx hmin
  have hN : 0 < N := lt_of_lt_of_le hKpos hKN
  have hNreal : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hbig : 2/T < ((N+1 : ℕ) : ℝ)-2 := by push_cast; linarith
  have hprod := mul_lt_mul_of_pos_left hbig hT
  have hcancel : T*(2/T) = 2 := by field_simp [ne_of_gt hT]
  rw [hcancel] at hprod
  exact large_size_has_interior hN hT hx hmin (le_of_lt hprod)

#print axioms fixed_length_eventual_interior

run_cmd do
  for name in [``noInterior_size_bound, ``large_size_has_interior, ``fixed_length_eventual_interior] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "LARGE_N_INTERIOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
