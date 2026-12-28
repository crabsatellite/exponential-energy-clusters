import ExponentialEnergyKernel.GeneralGap
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- Source analytic Taylor remainder after the actual linear derivative, with its exact coefficient transport. -/
theorem source_analytic_linear_remainder_isBigO {f : ℝ → ℝ} {D : ℝ}
    (hf : AnalyticAt ℝ f 0) (hD : HasDerivAt f D 0) :
    Asymptotics.IsBigO (nhds 0) (fun a : ℝ => f a-f 0-D*a) (fun a : ℝ => a^2) := by
  obtain ⟨p,hp⟩ := hf
  have hcoefficient : p 1 (1 : Fin 1 → ℝ) = D := by
    change p 1 (fun _ : Fin 1 => (1 : ℝ)) = D
    exact hp.hasDerivAt.unique hD
  have hpartial : ∀ a : ℝ, p.partialSum 2 a = f 0+D*a := by
    intro a
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_one,hp.coeff_zero]
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [pow_one,smul_eq_mul,FormalMultilinearSeries.coeff]
    rw [hcoefficient]
    ring
  have herror := hp.isBigO_sub_partialSum_pow 2
  have he : (fun a : ℝ => f (0+a)-p.partialSum 2 a) = fun a : ℝ => f a-f 0-D*a := by
    funext a
    rw [zero_add,hpartial a]
    ring
  rw [he] at herror
  simpa only [Real.norm_eq_abs,sq_abs] using herror

theorem source_analytic_linear_remainder_bound {f : ℝ → ℝ} {D : ℝ}
    (hf : AnalyticAt ℝ f 0) (hD : HasDerivAt f D 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in nhds 0, |f a-f 0-D*a| ≤ C*a^2 := by
  obtain ⟨C,hC,hbound⟩ := (source_analytic_linear_remainder_isBigO hf hD).exists_pos
  refine ⟨C,hC,?_⟩
  simpa only [Asymptotics.IsBigOWith,Real.norm_eq_abs,abs_sq] using hbound

#print axioms source_analytic_linear_remainder_bound

run_cmd do
  for name in [``source_analytic_linear_remainder_isBigO, ``source_analytic_linear_remainder_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_ANALYTIC_LINEAR_REMAINDER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
