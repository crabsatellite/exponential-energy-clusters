import ExponentialEnergyKernel.PowerKernelCurvature
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal source logarithmic derivative transport preserves q from below and epsilon=1-q. -/
theorem source_log_branch_quotient_tendsto {B : ℝ → ℝ} {D : ℝ} (hB : HasDerivAt B D 1) (hpos : 0 < B 1) :
    Tendsto (fun q : ℝ => (Real.log (B q)-Real.log (B 1))/(q-1)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (D/B 1)) := by
  have hlog := hB.log (ne_of_gt hpos)
  have h := hlog.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  simpa only [slope_def_module, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- Source varying base ratio cancels the entire original m/[j(j-1)] factor exactly. -/
theorem source_power_scale_ratio_identity {C b b₁ q : ℝ} (hC : 0 < C) (hb : 0 < b) (hb₁ : 0 < b₁)
    (hq : q < 1) :
    (C*b)^(-1/(1-q))/(C*b₁)^(-1/(1-q)) = Real.exp ((Real.log b-Real.log b₁)/(q-1)) := by
  rw [Real.rpow_def_of_pos (mul_pos hC hb), Real.rpow_def_of_pos (mul_pos hC hb₁), ← Real.exp_sub,
    Real.log_mul (ne_of_gt hC) (ne_of_gt hb), Real.log_mul (ne_of_gt hC) (ne_of_gt hb₁)]
  congr 1
  have he : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hqn : q-1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq)
  field_simp [he, hqn]
  <;> ring

/-- The same source leading prefactor exp(B'(1)/B(1)) applies to every fixed positive level coefficient. -/
theorem source_analytic_branch_scale_ratio_tendsto {B : ℝ → ℝ} {D C : ℝ}
    (hB : HasDerivAt B D 1) (hpos : 0 < B 1) (hC : 0 < C) :
    Tendsto (fun q : ℝ => (C*B q)^(-1/(1-q))/(C*B 1)^(-1/(1-q)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp (D/B 1))) := by
  have hlog := source_log_branch_quotient_tendsto hB hpos
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  apply hexp.congr'
  have hpositive : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < B q :=
    (hB.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hpositive,hlt] with q hp hq
  exact (source_power_scale_ratio_identity hC hp hpos hq).symm

#print axioms source_analytic_branch_scale_ratio_tendsto

run_cmd do
  for name in [``source_log_branch_quotient_tendsto, ``source_power_scale_ratio_identity,
      ``source_analytic_branch_scale_ratio_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_ANALYTIC_PREFACTOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
