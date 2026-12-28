import ExponentialEnergyKernel.CountCDFGeometry
import ExponentialEnergyKernel.EmpiricalParameterBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def empiricalSpacingBudget (T : ℝ) : ℝ :=
  2*(2*(T+5))^3+(T+2)*centerFirstInversionBudget (T+2)*(2*(T+5))

def empiricalCDFBudget (T : ℝ) : ℝ :=
  centerFirstInversionBudget (T+2)+3+2*T*empiricalSpacingBudget T/(T+2)^2

/-- Reciprocal spacing error from the source's actual h estimate, with a derived lower bound. -/
theorem normalized_spacing_reciprocal_error {n A h M : ℝ} (hn : 1 ≤ n) (hA : 0 < A)
    (hh : 0 < h) (hM : 0 ≤ M) (herror : |h-A/n| ≤ M/n^3)
    (hsmall : M/n^2 ≤ A/2) :
    |1/(n*h)-1/A| ≤ 2*M/(A^2*n^2) := by
  have hnp : 0 < n := by linarith
  have hnh : 0 < n*h := mul_pos hnp hh
  have hscale := mul_le_mul_of_nonneg_left herror (le_of_lt hnp)
  have habs : |n*h-A| ≤ M/n^2 := by
    have he : n*h-A = n*(h-A/n) := by field_simp [ne_of_gt hnp] <;> ring
    rw [he, abs_mul, abs_of_pos hnp]
    have hid : n*(M/n^3) = M/n^2 := by field_simp [ne_of_gt hnp]
    rw [hid] at hscale
    exact hscale
  have hlo : A/2 ≤ n*h := by have ha := (abs_le.mp habs).1; linarith
  have hid : 1/(n*h)-1/A = -(n*h-A)/(A*(n*h)) := by
    field_simp [ne_of_gt hA, ne_of_gt hnh] <;> ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hA hnh)]
  have hb := div_le_div_of_nonneg_right habs (le_of_lt (mul_pos hA hnh))
  have hratio : (M/n^2)/(A*(n*h)) ≤ 2*M/(A^2*n^2) := by
    apply (div_le_div_iff₀ (mul_pos hA hnh) (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hnp))).mpr
    have hprod := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*M*A by positivity)
    have hcancel : (M/n^2)*(A^2*n^2) = M*A^2 := by field_simp [ne_of_gt hnp] <;> ring
    rw [hcancel]
    nlinarith
  exact hb.trans hratio

/-- The paper's CDF error on its original half-open interior range, including t=0. -/
theorem minimizer_countCDF_interior_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i)
    (hsmall : empiricalSpacingBudget T/((N+1 : ℕ) : ℝ)^2 ≤ (T+2)/2)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    |countCDF x t-(t+1)/(T+2)| ≤ empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hA : 0 < T+2 := by linarith
  have hR : 0 ≤ centerFirstInversionBudget (T+2) := by unfold centerFirstInversionBudget; positivity
  have hM : 0 ≤ empiricalSpacingBudget T := by unfold empiricalSpacingBudget; positivity
  have hparts := minimizer_empirical_parameter_bounds hN hT hx hmin hi hubig
  have hh : 0 < Real.log (1+1/leftForce x i) := by
    apply Real.log_pos
    have h := one_div_pos.mpr (firstInterior_force_positive hN hx hmin hi)
    linarith
  have hspacing : |Real.log (1+1/leftForce x i)-(T+2)/((N+1 : ℕ) : ℝ)| ≤
      empiricalSpacingBudget T/((N+1 : ℕ) : ℝ)^3 := hparts.2.2
  have hrecip := normalized_spacing_reciprocal_error hn1 hA hh hM hspacing hsmall
  have hcount := minimizer_interior_count_linear_error hN hx hmin hi ht0 (le_of_lt htT)
  have hcountnorm : |(actualInteriorCDFCount T x t : ℝ)/((N+1 : ℕ) : ℝ)-
      t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))| ≤ 2/((N+1 : ℕ) : ℝ) := by
    have he : (actualInteriorCDFCount T x t : ℝ)/((N+1 : ℕ) : ℝ)-
        t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i)) =
        ((actualInteriorCDFCount T x t : ℝ)-t/Real.log (1+1/leftForce x i))/((N+1 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hn, ne_of_gt hh] <;> ring
    rw [he, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right hcount (le_of_lt hn)
  have hthird : |t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))-t/(T+2)| ≤
      (2*T*empiricalSpacingBudget T/(T+2)^2)/((N+1 : ℕ) : ℝ) := by
    have he : t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))-t/(T+2) =
        t*(1/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))-1/(T+2)) := by ring
    rw [he, abs_mul, abs_of_nonneg ht0]
    have hm := mul_le_mul_of_nonneg_left hrecip ht0
    have hmT := mul_le_mul_of_nonneg_right (le_of_lt htT)
      (show 0 ≤ 2*empiricalSpacingBudget T/((T+2)^2*((N+1 : ℕ) : ℝ)^2) by positivity)
    have hfactor : t*(2*empiricalSpacingBudget T/((T+2)^2*((N+1 : ℕ) : ℝ)^2)) ≤
        (2*T*empiricalSpacingBudget T/(T+2)^2)/((N+1 : ℕ) : ℝ) := by
      have hnsq : ((N+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ)^2 := by nlinarith
      have hden := div_le_div_of_nonneg_left (show 0 ≤ 2*T*empiricalSpacingBudget T by positivity)
        (mul_pos (sq_pos_of_pos hA) hn)
        (mul_le_mul_of_nonneg_left hnsq (sq_nonneg (T+2)))
      have hid : T*(2*empiricalSpacingBudget T/((T+2)^2*((N+1 : ℕ) : ℝ)^2)) =
          (2*T*empiricalSpacingBudget T)/((T+2)^2*((N+1 : ℕ) : ℝ)^2) := by ring
      have hid2 : (2*T*empiricalSpacingBudget T)/((T+2)^2*((N+1 : ℕ) : ℝ)) =
          (2*T*empiricalSpacingBudget T/(T+2)^2)/((N+1 : ℕ) : ℝ) := by rw [div_mul_eq_div_div]
      rw [hid] at hmT
      rw [hid2] at hden
      exact hmT.trans hden
    exact hm.trans hfactor
  have he : countCDF x t-(t+1)/(T+2) =
      ((endpointMultiplicity x : ℝ)/((N+1 : ℕ) : ℝ)-1/(T+2))+
      ((actualInteriorCDFCount T x t : ℝ)/((N+1 : ℕ) : ℝ)-
        t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i)))+
      (t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))-t/(T+2)) := by
    unfold countCDF
    rw [actualCDFCount_partition hx ht0 htT, Nat.cast_add]
    ring
  rw [he]
  have htri := abs_add_le
    (((endpointMultiplicity x : ℝ)/((N+1 : ℕ) : ℝ)-1/(T+2))+
      ((actualInteriorCDFCount T x t : ℝ)/((N+1 : ℕ) : ℝ)-t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))))
    (t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i))-t/(T+2))
  have htri2 := abs_add_le ((endpointMultiplicity x : ℝ)/((N+1 : ℕ) : ℝ)-1/(T+2))
    ((actualInteriorCDFCount T x t : ℝ)/((N+1 : ℕ) : ℝ)-t/(((N+1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i)))
  have hid : empiricalCDFBudget T/((N+1 : ℕ) : ℝ) =
      (centerFirstInversionBudget (T+2)+1)/((N+1 : ℕ) : ℝ)+2/((N+1 : ℕ) : ℝ)+
      (2*T*empiricalSpacingBudget T/(T+2)^2)/((N+1 : ℕ) : ℝ) := by
    unfold empiricalCDFBudget
    ring
  rw [hid]
  linarith [hparts.1]

#print axioms minimizer_countCDF_interior_bound

run_cmd do
  for name in [``normalized_spacing_reciprocal_error, ``minimizer_countCDF_interior_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "COUNT_CDF_ESTIMATE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
