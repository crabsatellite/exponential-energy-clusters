import ExponentialEnergyKernel.CountCDFEstimate

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

theorem empiricalCDFBudget_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ empiricalCDFBudget T := by
  unfold empiricalCDFBudget empiricalSpacingBudget centerFirstInversionBudget
  positivity

theorem empiricalSpacing_small_of_size {T n : ℝ} (hT : 0 < T) (hn : 1 ≤ n)
    (hsize : 2*empiricalSpacingBudget T/(T+2) ≤ n) :
    empiricalSpacingBudget T/n^2 ≤ (T+2)/2 := by
  have hA : 0 < T+2 := by linarith
  have hnp : 0 < n := by linarith
  have hsq : n ≤ n^2 := by nlinarith
  have hbound := (div_le_iff₀ hA).mp hsize
  have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hA)
  apply (div_le_iff₀ (sq_pos_of_pos hnp)).mpr
  nlinarith

/-- Source CDF bound on all real arguments, retaining both atoms and all endpoints. -/
theorem minimizer_countCDF_uniform_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i)
    (hsmall : empiricalSpacingBudget T/((N+1 : ℕ) : ℝ)^2 ≤ (T+2)/2) (t : ℝ) :
    |countCDF x t-equilibriumCDF T t| ≤ empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hbound : 0 ≤ empiricalCDFBudget T/((N+1 : ℕ) : ℝ) :=
    div_nonneg (empiricalCDFBudget_nonneg hT) (le_of_lt hn)
  unfold equilibriumCDF
  by_cases ht0 : t < 0
  · rw [if_pos ht0]
    unfold countCDF
    rw [actualCDFCount_below hx ht0]
    simpa only [Nat.cast_zero, zero_div, sub_zero, abs_zero] using hbound
  · rw [if_neg ht0]
    by_cases htT : t < T
    · rw [if_pos htT]
      exact minimizer_countCDF_interior_bound hN hT hx hmin hi hubig hsmall (le_of_not_gt ht0) htT
    · rw [if_neg htT]
      unfold countCDF
      rw [actualCDFCount_above hx (le_of_not_gt htT), div_self (ne_of_gt hn), sub_self, abs_zero]
      exact hbound

/-- Fixed T, one threshold, then every actual minimum and every real CDF argument. -/
theorem fixed_length_eventual_countCDF_uniform {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      ∀ t : ℝ, |countCDF x t-equilibriumCDF T t| ≤ empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2*empiricalSpacingBudget T/(T+2))
  obtain ⟨K₂, hK₂⟩ := fixed_length_eventual_force_greater hT (3/2)
  obtain ⟨K₃, hK₃⟩ := fixed_length_eventual_interior hT
  refine ⟨max K₁ (max K₂ K₃), ?_⟩
  intro N hKN hN x hx hmin t
  have hN₁ : K₁ ≤ N := (le_max_left _ _).trans hKN
  have hN₂ : K₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hKN)
  have hN₃ : K₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hKN)
  obtain ⟨i, hi⟩ := exists_firstInterior hx (hK₃ N hN₃ x hx hmin)
  have hn1 : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hNreal : (K₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₁
  have hsize : 2*empiricalSpacingBudget T/(T+2) ≤ ((N+1 : ℕ) : ℝ) := by push_cast; linarith
  have hsmall := empiricalSpacing_small_of_size hT hn1 hsize
  exact minimizer_countCDF_uniform_bound hN hT hx hmin hi
    (le_of_lt (hK₂ N hN₂ x hx hmin i hi)) hsmall t

#print axioms fixed_length_eventual_countCDF_uniform

run_cmd do
  for name in [``empiricalCDFBudget_nonneg, ``empiricalSpacing_small_of_size,
      ``minimizer_countCDF_uniform_bound, ``fixed_length_eventual_countCDF_uniform] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "COUNT_CDF_UNIFORM_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
