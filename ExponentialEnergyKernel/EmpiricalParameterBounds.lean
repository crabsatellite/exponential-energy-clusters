import ExponentialEnergyKernel.ActualScalarInversion

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Quantitative reciprocal transport of the source's first center estimate. -/
theorem centered_spacing_error_from_center {A n C D R : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hC : 2 ≤ C) (hD : 0 < D) (hR : 0 ≤ R) (hbudget : n/C ≤ D)
    (hclose : |C-n/A| ≤ R/n) :
    |centeredH (1/C)-A/n| ≤ (2*D^3+A*R*D)/n^3 := by
  have hCp : 0 < C := by linarith
  have hz : 0 < 1/C := one_div_pos.mpr hCp
  have hzh : 1/C ≤ 1/2 := (div_le_iff₀ hCp).mpr (by linarith)
  have hH := centered_h_linear_error (le_of_lt hz) hzh
  have hzinv : 1/C ≤ D/n := by
    apply (div_le_div_iff₀ hCp hn).mpr
    simpa only [one_mul, mul_one, mul_comm] using (div_le_iff₀ hCp).mp hbudget
  have hp3 : (1/C)^3 ≤ D^3/n^3 := by
    have hm := pow_le_pow_left₀ (le_of_lt hz) hzinv 3
    simpa only [div_pow] using hm
  have hid : 1/C-A/n = -(A/(n*C))*(C-n/A) := by
    field_simp [ne_of_gt hA, ne_of_gt hn, ne_of_gt hCp] <;> ring
  have hrecip : |1/C-A/n| ≤ A*R*D/n^3 := by
    rw [hid, abs_mul, abs_neg, abs_of_pos (div_pos hA (mul_pos hn hCp))]
    have hm := mul_le_mul_of_nonneg_left hclose (le_of_lt (div_pos hA (mul_pos hn hCp)))
    have hscale := mul_le_mul_of_nonneg_left hzinv (show 0 ≤ A*R/n^2 by positivity)
    have he1 : (A/(n*C))*(R/n) = (A*R/n^2)*(1/C) := by
      field_simp [ne_of_gt hn, ne_of_gt hCp] <;> ring
    have he2 : (A*R/n^2)*(D/n) = A*R*D/n^3 := by field_simp [ne_of_gt hn] <;> ring
    rw [he1] at hm
    rw [he2] at hscale
    exact hm.trans hscale
  have he : centeredH (1/C)-A/n = (centeredH (1/C)-1/C)+(1/C-A/n) := by ring
  rw [he]
  have htri := abs_add_le (centeredH (1/C)-1/C) (1/C-A/n)
  have hscale := mul_le_mul_of_nonneg_left hp3 (show (0 : ℝ) ≤ 2 by norm_num)
  have hsum : 2*(D^3/n^3)+A*R*D/n^3 = (2*D^3+A*R*D)/n^3 := by ring
  rw [← hsum]
  linarith

/-- The actual first interior offset has the manuscript's O_T(1/n) bound. -/
theorem minimizer_first_interior_offset_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i) :
    0 < x i ∧ x i ≤ 4*(T+5)/((N+1 : ℕ) : ℝ) := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hm := firstInterior_force_lower hN hx hmin hi
  have hratio : (endpointMultiplicity x : ℝ)/leftForce x i ≤ 1+1/leftForce x i := by
    apply (div_le_iff₀ hu).mpr
    have he : (1+1/leftForce x i)*leftForce x i = leftForce x i+1 := by field_simp [ne_of_gt hu]
    rw [he]
    linarith
  have hmreal : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by
    exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
  have hlog := Real.log_le_log (div_pos hmreal hu) hratio
  rw [← firstInterior_log_position hN hx hmin hi] at hlog
  have hlogupper : Real.log (1+1/leftForce x i) ≤ 1/leftForce x i := by
    apply (le_div_iff₀ hu).mpr
    nlinarith [(source_logarithmic_bounds hu).1]
  have hCp : 0 < centerParameter (leftForce x i) := by unfold centerParameter; linarith
  have htwo : 1/leftForce x i ≤ 2/centerParameter (leftForce x i) := by
    apply (div_le_div_iff₀ hu hCp).mpr
    unfold centerParameter
    linarith
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hb := minimizer_n_over_center_bound hN hT hx hmin hi (by linarith)
  have htail : 2/centerParameter (leftForce x i) ≤ 4*(T+5)/((N+1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ hCp hn).mpr
    have hbud := (div_le_iff₀ hCp).mp hb
    linarith
  exact ⟨hi.1, hlog.trans (hlogupper.trans (htwo.trans htail))⟩

/-- Actual endpoint masses, first offset and actual grid spacing estimates used in the CDF proof. -/
theorem minimizer_empirical_parameter_bounds {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i) :
    |(endpointMultiplicity x : ℝ)/((N+1 : ℕ) : ℝ)-1/(T+2)| ≤
      (centerFirstInversionBudget (T+2)+1)/((N+1 : ℕ) : ℝ) ∧
    (0 < x i ∧ x i ≤ 4*(T+5)/((N+1 : ℕ) : ℝ)) ∧
    |Real.log (1+1/leftForce x i)-(T+2)/((N+1 : ℕ) : ℝ)| ≤
      (2*(2*(T+5))^3+(T+2)*centerFirstInversionBudget (T+2)*(2*(T+5)))/((N+1 : ℕ) : ℝ)^3 := by
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hA : 0 < T+2 := by linarith
  have hR : 0 ≤ centerFirstInversionBudget (T+2) := by unfold centerFirstInversionBudget; positivity
  have hcenter := minimizer_center_first_inversion hN hT hx hmin hi hubig
  have hid : (4*(T+5)+10)*(2*(T+5))/((T+2)*((N+1 : ℕ) : ℝ)) =
      centerFirstInversionBudget (T+2)/((N+1 : ℕ) : ℝ) := by
    unfold centerFirstInversionBudget
    field_simp [ne_of_gt hA, ne_of_gt hn] <;> ring
  rw [hid] at hcenter
  have hp := minimizer_integer_phase_bounds hN hx hmin hi
  have ht : |integerPhase (endpointMultiplicity x) (leftForce x i)| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  have hmass : |(endpointMultiplicity x : ℝ)/((N+1 : ℕ) : ℝ)-1/(T+2)| ≤
      (centerFirstInversionBudget (T+2)+1)/((N+1 : ℕ) : ℝ) := by
    have he : (endpointMultiplicity x : ℝ)/((N+1 : ℕ) : ℝ)-1/(T+2) =
        ((centerParameter (leftForce x i)-((N+1 : ℕ) : ℝ)/(T+2))+
          integerPhase (endpointMultiplicity x) (leftForce x i))/((N+1 : ℕ) : ℝ) := by
      unfold integerPhase
      field_simp [ne_of_gt hn, ne_of_gt hA] <;> ring
    rw [he, abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right ?_ (le_of_lt hn)
    have hRdiv : centerFirstInversionBudget (T+2)/((N+1 : ℕ) : ℝ) ≤ centerFirstInversionBudget (T+2) := by
      apply (div_le_iff₀ hn).mpr
      nlinarith [mul_le_mul_of_nonneg_left hn1 hR]
    have htri := abs_add_le (centerParameter (leftForce x i)-((N+1 : ℕ) : ℝ)/(T+2))
      (integerPhase (endpointMultiplicity x) (leftForce x i))
    linarith
  have hb := minimizer_n_over_center_bound hN hT hx hmin hi (by linarith)
  have hspacing := centered_spacing_error_from_center (C := centerParameter (leftForce x i)) hA hn
    (by unfold centerParameter; linarith) (show 0 < 2*(T+5) by linarith) hR hb hcenter
  have htransport := centered_spacing_transport (firstInterior_force_positive hN hx hmin hi)
  change Real.log (1+1/leftForce x i) = centeredH (1/centerParameter (leftForce x i)) at htransport
  rw [← htransport] at hspacing
  exact ⟨hmass, minimizer_first_interior_offset_bound hN hT hx hmin hi hubig, hspacing⟩

#print axioms minimizer_empirical_parameter_bounds

run_cmd do
  for name in [``centered_spacing_error_from_center, ``minimizer_first_interior_offset_bound,
      ``minimizer_empirical_parameter_bounds] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "EMPIRICAL_PARAMETER_BOUNDS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
