import ExponentialEnergyKernel.CenteredMeanValue
import ExponentialEnergyKernel.CenteredExactResidual

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centerInversionBudget (A : ℝ) : ℝ := 8*centerResidualBudget A/A^2

/-- The source's lower derivative magnitude on C comparable to n/A. -/
theorem phaseFixedLengthDerivative_comparable_bound {A n theta C : ℝ}
    (hA : 0 < A) (hn : 0 < n) (ht : |theta| ≤ 1/2) (hC : 2 ≤ C)
    (hlo : n/(2*A) ≤ C) (hup : C ≤ 2*n/A)
    (hlarge : 2*(2*A+8) ≤ n*(n/(2*A))) :
    phaseFixedLengthDerivative n theta C ≤ -A^2/(8*n) := by
  have hCp : 0 < C := by linarith
  have hbudget : n/C ≤ 2*A := by
    apply (div_le_iff₀ hCp).mpr
    simpa only [mul_comm] using (div_le_iff₀ (show 0 < 2*A by positivity)).mp hlo
  have hnC : 2*(2*A+8) ≤ n*C :=
    hlarge.trans (mul_le_mul_of_nonneg_left hlo (le_of_lt hn))
  have hd := phaseFixedLengthDerivative_negative hn hC ht hbudget hnC
  have hAC : A*C ≤ 2*n := by
    have h := (le_div_iff₀ hA).mp hup
    nlinarith
  have hsq := mul_self_le_mul_self (show 0 ≤ A*C by positivity) hAC
  have hratio : A^2/(8*n) ≤ n/(2*C^2) := by
    apply (div_le_div_iff₀ (show 0 < 8*n by positivity) (show 0 < 2*C^2 by positivity)).mpr
    nlinarith
  calc
    phaseFixedLengthDerivative n theta C ≤ -n/(2*C^2) := hd
    _ ≤ -A^2/(8*n) := by rw [neg_div, neg_div]; exact neg_le_neg hratio

/-- Complete source scalar inversion: exact residual, fixed phase, exact derivative, mean value. -/
theorem phase_fixed_scalar_inversion {A n theta C R : ℝ} (hA : 0 < A) (hn : 1 ≤ n)
    (ht : |theta| ≤ 1/2) (hC : 2 ≤ C)
    (hclose : |C-n/A| ≤ R/n) (hcoarse : R/n ≤ n/(2*A))
    (hsmall : centerCorrectionBudget A*(1/n)^2 ≤ 1/2) (hnbig : 4*A ≤ n)
    (hlarge : 2*(2*A+8) ≤ n*(n/(2*A)))
    (heq : phaseFixedLength n theta C+2 = A) :
    |C-centerApproximation A n theta| ≤ centerInversionBudget A/n^3 := by
  have hnp : 0 < n := by linarith
  have hAn := ne_of_gt hA
  have hnne := ne_of_gt hnp
  have hhalf : n/(2*A) = (n/A)/2 := by ring
  have hClo : n/(2*A) ≤ C := by
    have habs := (abs_le.mp hclose).1
    rw [hhalf] at hcoarse ⊢
    linarith
  have hCup : C ≤ 2*n/A := by
    have habs := (abs_le.mp hclose).2
    rw [hhalf] at hcoarse
    have hnA : 0 < n/A := div_pos hnp hA
    have he : 2*n/A = 2*(n/A) := by ring
    rw [he]
    linarith
  have hnpA : 0 < n/A := div_pos hnp hA
  have hcorr := centerRelativeCorrection_bound hA ht (le_of_lt (one_div_pos.mpr hnp))
    ((div_le_iff₀ hnp).mpr (by linarith))
  have hcabs := abs_le.mp (hcorr.trans hsmall)
  have hfactor := centerApproximation_factor (theta := theta) hAn hnne
  have hbarlo : n/(2*A) ≤ centerApproximation A n theta := by
    rw [hfactor, hhalf]
    have hm := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1+centerRelativeCorrection A (1/n) theta by linarith)
      (le_of_lt hnpA)
    nlinarith
  have hbarup : centerApproximation A n theta ≤ 2*n/A := by
    rw [hfactor]
    have hm := mul_le_mul_of_nonneg_left (show 1+centerRelativeCorrection A (1/n) theta ≤ 2 by linarith)
      (le_of_lt hnpA)
    have he : n/A*2 = 2*n/A := by ring
    rw [he] at hm
    exact hm
  have hbar := (centerApproximation_guards hA hn ht hsmall hnbig).1
  have hlower : 2 ≤ n/(2*A) := (le_div_iff₀ (show 0 < 2*A by positivity)).mpr (by linarith)
  have hc : 0 < A^2/(8*n) := div_pos (sq_pos_of_pos hA) (by positivity)
  have hres := centerApproximation_exact_length_residual hA hn ht hsmall hnbig
  have hdiff : phaseFixedLength n theta (centerApproximation A n theta)-phaseFixedLength n theta C =
      phaseFixedLength n theta (centerApproximation A n theta)+2-A := by linarith
  have hraw : |C-centerApproximation A n theta| ≤
      |phaseFixedLength n theta (centerApproximation A n theta)+2-A|/(A^2/(8*n)) := by
    rcases lt_trichotomy C (centerApproximation A n theta) with hlt | hequal | hgt
    · have hd : ∀ c ∈ Set.Icc C (centerApproximation A n theta),
          phaseFixedLengthDerivative n theta c ≤ -(A^2/(8*n)) := by
        intro c hcc
        simpa only [neg_div] using phaseFixedLengthDerivative_comparable_bound hA hnp ht
          (hlower.trans (hClo.trans hcc.1)) (hClo.trans hcc.1) (hcc.2.trans hbarup) hlarge
      have hm := phaseFixedLength_mean_value_bound (n := n) hlt (by linarith) ht hc hd
      rw [hdiff] at hm
      simpa only [abs_sub_comm] using hm
    · rw [hequal, sub_self, abs_zero]
      exact div_nonneg (abs_nonneg _) (le_of_lt hc)
    · have hd : ∀ c ∈ Set.Icc (centerApproximation A n theta) C,
          phaseFixedLengthDerivative n theta c ≤ -(A^2/(8*n)) := by
        intro c hcc
        simpa only [neg_div] using phaseFixedLengthDerivative_comparable_bound hA hnp ht
          (hlower.trans (hbarlo.trans hcc.1)) (hbarlo.trans hcc.1) (hcc.2.trans hCup) hlarge
      have hm := phaseFixedLength_mean_value_bound (n := n) hgt (by linarith) ht hc hd
      rw [abs_sub_comm (phaseFixedLength n theta C) (phaseFixedLength n theta (centerApproximation A n theta)), hdiff] at hm
      exact hm
  have hm := div_le_div_of_nonneg_right hres (le_of_lt hc)
  have hid : (centerResidualBudget A*(1/n)^4)/(A^2/(8*n)) = centerInversionBudget A/n^3 := by
    unfold centerInversionBudget
    field_simp [hAn, hnne] <;> ring
  rw [hid] at hm
  exact hraw.trans hm

#print axioms phase_fixed_scalar_inversion

run_cmd do
  for name in [``phaseFixedLengthDerivative_comparable_bound, ``phase_fixed_scalar_inversion] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_SCALAR_INVERSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
