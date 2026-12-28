import ExponentialEnergyKernel.SourceAnalyticPrefactor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Derivative of exactly the source residual (v(v+1)-l(l+1))/(l+1), at v(0)=l(0)=r. -/
theorem source_reduced_residual_derivative {l v : ℝ → ℝ} {r d : ℝ} (hr : 0 < r)
    (hl0 : l 0 = r) (hv0 : v 0 = r) (hl : HasDerivAt l (-r) 0) (hv : HasDerivAt v d 0) :
    HasDerivAt (fun a : ℝ => (v a*(v a+1)-l a*(l a+1))/(l a+1))
      ((2*r+1)*(d+r)/(r+1)) 0 := by
  have hden : l 0+1 ≠ 0 := by rw [hl0]; linarith
  have hn := (hv.mul (hv.add_const 1)).sub (hl.mul (hl.add_const 1))
  have h := hn.fun_div (hl.add_const 1) hden
  convert h using 1
  simp only [Pi.mul_apply,Pi.sub_apply,hl0,hv0]
  field_simp [show r+1 ≠ 0 by linarith]
  <;> ring

#print axioms source_reduced_residual_derivative

run_cmd do
  for name in [``source_reduced_residual_derivative] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_REDUCED_RESIDUAL_DIFFERENTIAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
