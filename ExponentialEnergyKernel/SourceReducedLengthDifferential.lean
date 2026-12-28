import ExponentialEnergyKernel.SourceAnalyticPrefactor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- Differentiate exactly the manuscript's reduced-length expression at l(0)=v(0)=r. -/
theorem source_reduced_length_derivative {l v : ℝ → ℝ} {r d : ℝ} (hr : 0 < r)
    (hl0 : l 0 = r) (hv0 : v 0 = r) (hl : HasDerivAt l (-r) 0) (hv : HasDerivAt v d 0) (p : ℕ) :
    HasDerivAt (fun a : ℝ => 2*Real.log ((l a+1)/v a)+((p : ℝ)-1)*Real.log (1+1/v a))
      (-2*r/(r+1)-2*d/r-((p : ℝ)-1)*d/(r*(r+1))) 0 := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hrone : r+1 ≠ 0 := by linarith
  have hvne : v 0 ≠ 0 := by rw [hv0]; exact hrne
  have hfirst : HasDerivAt (fun a : ℝ => Real.log ((l a+1)/v a))
      (((-r)*r-(r+1)*d)/r^2/((r+1)/r)) 0 := by
    have hquot := (hl.add_const 1).fun_div hv hvne
    have hpos : (l 0+1)/v 0 ≠ 0 := by rw [hl0,hv0]; exact ne_of_gt (div_pos (by linarith) hr)
    simpa only [hl0,hv0] using hquot.log hpos
  have hinv : HasDerivAt (fun a : ℝ => 1/v a) (-d/r^2) 0 := by
    simpa only [hv0,zero_mul,one_mul,zero_sub] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hv hvne
  have hsecond : HasDerivAt (fun a : ℝ => Real.log (1+1/v a)) ((-d/r^2)/(1+1/r)) 0 := by
    have hpos : 1+1/v 0 ≠ 0 := by rw [hv0]; have hpos := one_div_pos.mpr hr; linarith
    simpa only [hv0] using (hinv.const_add 1).log hpos
  convert (hfirst.const_mul 2).add (hsecond.const_mul ((p : ℝ)-1)) using 1
  field_simp [hrne,hrone]
  <;> ring

/-- The original reduced-length identity forces v'(0)=2r/(2r+p+1), retaining p=1. -/
theorem source_reduced_length_force_derivative {l v : ℝ → ℝ} {r d T : ℝ} (hr : 0 < r)
    (hl0 : l 0 = r) (hv0 : v 0 = r) (hl : HasDerivAt l (-r) 0) (hv : HasDerivAt v d 0) (p : ℕ)
    (hidentity : ∀ᶠ a : ℝ in nhds 0,
      2*Real.log ((l a+1)/v a)+((p : ℝ)-1)*Real.log (1+1/v a) = T-2*a) :
    d = 2*r/(2*r+(p : ℝ)+1) := by
  have hEq : (fun a : ℝ => 2*Real.log ((l a+1)/v a)+((p : ℝ)-1)*Real.log (1+1/v a)) =ᶠ[nhds 0]
      (fun a : ℝ => T-2*a) := hidentity
  have hcomputed := (source_reduced_length_derivative hr hl0 hv0 hl hv p).congr_of_eventuallyEq (Filter.EventuallyEq.symm hEq)
  have htrue : HasDerivAt (fun a : ℝ => T-2*a) (-2) 0 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub T
  have he := hcomputed.unique htrue
  have hrne : r ≠ 0 := ne_of_gt hr
  have hrone : r+1 ≠ 0 := by linarith
  have hrepr : -2*r/(r+1)-2*d/r-((p : ℝ)-1)*d/(r*(r+1)) =
      (-2*r^2-d*(2*r+(p : ℝ)+1))/(r*(r+1)) := by
    field_simp [hrne,hrone]
    <;> ring
  rw [hrepr] at he
  have hmul := (div_eq_iff (mul_ne_zero hrne hrone)).mp he
  have hsolve : d*(2*r+(p : ℝ)+1) = 2*r := by nlinarith only [hmul]
  have hden : 0 < 2*r+(p : ℝ)+1 := by have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p; linarith
  exact (eq_div_iff (ne_of_gt hden)).mpr hsolve

#print axioms source_reduced_length_force_derivative

run_cmd do
  for name in [``source_reduced_length_derivative, ``source_reduced_length_force_derivative] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_REDUCED_LENGTH_DIFFERENTIAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
