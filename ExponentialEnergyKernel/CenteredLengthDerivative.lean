import ExponentialEnergyKernel.CenteredLengthRemainder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centeredLogH (C : ℝ) : ℝ := Real.log (C+1/2)-Real.log (C-1/2)

/-- The exact centered length, with the source's theta held fixed when C varies. -/
def phaseFixedLength (n theta C : ℝ) : ℝ :=
  (n-2*C-2*theta)*centeredLogH C+2*Real.log (C+theta)-Real.log (C-1/2)-Real.log (C+1/2)

theorem centeredLogH_transport {C : ℝ} (hC : 1/2 < C) :
    centeredH (1/C) = centeredLogH C := by
  have hCp : 0 < C := by linarith
  have hCm : C-1/2 ≠ 0 := by linarith
  have hCplus : C+1/2 ≠ 0 := by linarith
  have hr : (1+(1/C)/2)/(1-(1/C)/2) = (C+1/2)/(C-1/2) := by
    field_simp [ne_of_gt hCp, hCm]
    <;> ring
  unfold centeredH centeredLogH
  rw [hr, Real.log_div hCplus hCm]

/-- An exact guarded log rearrangement, consumed before differentiating the source length. -/
theorem phaseFixedLength_transport {n theta C : ℝ} (hC : 1/2 < C)
    (hphase : |theta| ≤ 1/2) :
    centeredLength n theta (1/C) = phaseFixedLength n theta C := by
  have ht := abs_le.mp hphase
  have hCp : 0 < C := by linarith
  have hCn := ne_of_gt hCp
  have hCm : C-1/2 ≠ 0 := by linarith
  have hCplus : C+1/2 ≠ 0 := by linarith
  have hCt : C+theta ≠ 0 := by linarith [ht.1]
  have htwo : 2/(1/C) = 2*C := by field_simp [hCn]
  have hp : 1+theta*(1/C) = (C+theta)/C := by field_simp [hCn]
  have hq : 1-(1/C)^2/4 = (C-1/2)*(C+1/2)/C^2 := by field_simp [hCn] <;> ring
  unfold centeredLength phaseFixedLength
  rw [centeredLogH_transport hC, htwo, hp, hq,
    Real.log_div hCt hCn,
    Real.log_div (mul_ne_zero hCm hCplus) (pow_ne_zero 2 hCn),
    Real.log_mul hCm hCplus, Real.log_pow]
  unfold centeredLogH
  norm_num
  ring

def phaseFixedLengthDerivative (n theta C : ℝ) : ℝ :=
  -n/(C^2-1/4)-2*centeredLogH C+2*theta/(C^2-1/4)+2/(C+theta)

/-- Exact derivative of the exact right side; theta is a constant, not a moving phase. -/
theorem hasDerivAt_phaseFixedLength {n theta C : ℝ} (hC : 1/2 < C)
    (hphase : |theta| ≤ 1/2) :
    HasDerivAt (phaseFixedLength n theta) (phaseFixedLengthDerivative n theta C) C := by
  have ht := abs_le.mp hphase
  have hCm : C-1/2 ≠ 0 := by linarith
  have hCp : C+1/2 ≠ 0 := by linarith
  have hCt : C+theta ≠ 0 := by linarith [ht.1]
  have hD : C^2-1/4 ≠ 0 := by
    have he : C^2-1/4 = (C-1/2)*(C+1/2) := by ring
    rw [he]
    exact mul_ne_zero hCm hCp
  have hfactor : C^2-1/4 = (C-1/2)*(C+1/2) := by ring
  have hdiff : 1/(C+1/2)-1/(C-1/2) = -1/(C^2-1/4) := by
    rw [hfactor]
    have hm2 : -1+C*2 ≠ 0 := by linarith
    field_simp [hCm, hCp]
    <;> ring_nf
    <;> (try field_simp [hm2])
    <;> ring
  have hsum : 1/(C-1/2)+1/(C+1/2) = 2*C/(C^2-1/4) := by
    rw [hfactor]
    have hm2 : -1+C*2 ≠ 0 := by linarith
    field_simp [hCm, hCp]
    <;> ring_nf
    <;> (try field_simp [hm2])
    <;> ring
  have hid := hasDerivAt_id C
  have hdplus : HasDerivAt (fun c : ℝ => c+1/2) 1 C := by
    simpa only [id_eq, add_comm] using hid.const_add (1/2)
  have hp := hdplus.log hCp
  have hm := (hid.sub_const (1/2)).log hCm
  have hdtheta : HasDerivAt (fun c : ℝ => c+theta) 1 C := by
    simpa only [id_eq, add_comm] using hid.const_add theta
  have hth := hdtheta.log hCt
  have hH : HasDerivAt centeredLogH (1/(C+1/2)-1/(C-1/2)) C := hp.sub hm
  have hcoef : HasDerivAt (fun c : ℝ => n-2*c-2*theta) (-2) C := by
    convert ((hasDerivAt_const C n).sub (hid.const_mul 2)).sub_const (2*theta) using 1 <;> ring
  have hd := (((hcoef.mul hH).add (hth.const_mul 2)).sub hm).sub hp
  convert hd using 1
  unfold phaseFixedLengthDerivative
  simp only [id_eq]
  rw [hdiff]
  have hraw : -2*centeredLogH C+(n-2*C-2*theta)*(-1/(C^2-1/4))+2*(1/(C+theta))-
      1/(C-1/2)-1/(C+1/2) =
      -2*centeredLogH C+(n-2*C-2*theta)*(-1/(C^2-1/4))+2*(1/(C+theta))-
      (1/(C-1/2)+1/(C+1/2)) := by ring
  rw [hraw, hsum]
  ring

/-- Exact cancellation identity used in the source derivative estimate. -/
theorem phaseFixedLengthDerivative_error_identity {n theta C : ℝ}
    (hC : 1/2 < C) (hphase : |theta| ≤ 1/2) :
    phaseFixedLengthDerivative n theta C+n*(1/C)^2 =
      -n*(1/C)^4/(4*(1-(1/C)^2/4))-
      2*(centeredH (1/C)-1/C)+
      2*theta*(1/C)^2*(theta*(1/C)+(1/C)^2/4)/
        ((1-(1/C)^2/4)*(1+theta*(1/C))) := by
  have ht := abs_le.mp hphase
  have hCp : 0 < C := by linarith
  have hCn := ne_of_gt hCp
  have hCt : C+theta ≠ 0 := by linarith [ht.1]
  have hD : C^2-1/4 ≠ 0 := by
    have he : C^2-1/4 = (C-1/2)*(C+1/2) := by ring
    rw [he]
    exact mul_ne_zero (by linarith) (by linarith)
  have hd : 1-(1/C)^2/4 ≠ 0 := by
    have he : 1-(1/C)^2/4 = (C^2-1/4)/C^2 := by field_simp [hCn] <;> ring
    rw [he]
    exact div_ne_zero hD (pow_ne_zero 2 hCn)
  have hp : 1+theta*(1/C) ≠ 0 := by
    have he : 1+theta*(1/C) = (C+theta)/C := by field_simp [hCn]
    rw [he]
    exact div_ne_zero hCt hCn
  have hfour : -1+C^2*4 ≠ 0 := by
    have he : -1+C^2*4 = 4*(C^2-1/4) := by ring
    rw [he]
    exact mul_ne_zero (by norm_num) hD
  unfold phaseFixedLengthDerivative
  rw [centeredLogH_transport hC]
  field_simp [hCn, hCt, hD, hd, hp, hfour]
  <;> ring_nf
  <;> (try field_simp [hfour])
  <;> ring

#print axioms hasDerivAt_phaseFixedLength
#print axioms phaseFixedLengthDerivative_error_identity

run_cmd do
  for name in [``centeredLogH_transport, ``phaseFixedLength_transport,
      ``hasDerivAt_phaseFixedLength, ``phaseFixedLengthDerivative_error_identity] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_EXACT_DERIVATIVE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
