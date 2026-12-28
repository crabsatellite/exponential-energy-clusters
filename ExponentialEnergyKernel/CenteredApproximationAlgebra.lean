import ExponentialEnergyKernel.CenteredLengthRemainder

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centerFirstCoefficient (A theta : ℝ) : ℝ := (A+1)/12-theta^2
def centerPhaseCoefficient (theta : ℝ) : ℝ := theta*(4*theta^2-1)/6

/-- Exactly the manuscript's displayed approximation, with its actual theta frozen. -/
def centerApproximation (A n theta : ℝ) : ℝ :=
  n/A+centerFirstCoefficient A theta/n+A*centerPhaseCoefficient theta/n^2

def centerRelativeCorrection (A t theta : ℝ) : ℝ :=
  A*centerFirstCoefficient A theta*t^2+A^2*centerPhaseCoefficient theta*t^3

theorem centerApproximation_factor {A n theta : ℝ} (hA : A ≠ 0) (hn : n ≠ 0) :
    centerApproximation A n theta =
      (n/A)*(1+centerRelativeCorrection A (1/n) theta) := by
  unfold centerApproximation centerRelativeCorrection
  field_simp [hA, hn] <;> ring

theorem centerApproximation_inverse {A n theta : ℝ} (hA : A ≠ 0) (hn : n ≠ 0)
    (he : 1+centerRelativeCorrection A (1/n) theta ≠ 0) :
    1/centerApproximation A n theta =
      (A*(1/n))/(1+centerRelativeCorrection A (1/n) theta) := by
  rw [centerApproximation_factor hA hn]
  field_simp [hA, hn, he]

/-- Exact fourth-order residual cancellation after the source's fixed-phase substitution. -/
theorem centerApproximation_polynomial_residual_identity {A n theta : ℝ} (hA : A ≠ 0)
    (hn : n ≠ 0) (he : 1+centerRelativeCorrection A (1/n) theta ≠ 0) :
    (A-centeredLengthPolynomial n theta (1/centerApproximation A n theta))*
        (1+centerRelativeCorrection A (1/n) theta)^3 =
      2*A*centerRelativeCorrection A (1/n) theta^2+
      A*centerRelativeCorrection A (1/n) theta^3-
      (1/12-theta^2)*A^2*centerRelativeCorrection A (1/n) theta*(1/n)^2 := by
  rw [centerApproximation_inverse hA hn he]
  unfold centeredLengthPolynomial
  field_simp [hn, he]
  unfold centerRelativeCorrection centerFirstCoefficient centerPhaseCoefficient
  field_simp [hn] <;> ring

#print axioms centerApproximation_polynomial_residual_identity

run_cmd do
  for name in [``centerApproximation_factor, ``centerApproximation_inverse,
      ``centerApproximation_polynomial_residual_identity] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_APPROXIMATION_ALGEBRA_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
