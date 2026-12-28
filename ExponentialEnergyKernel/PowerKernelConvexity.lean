import ExponentialEnergyKernel.PowerKernelCurvature
import Mathlib.Analysis.Convex.Deriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set

theorem continuous_powerKernel {q : ℝ} (hq : 0 ≤ q) : Continuous (powerKernel q) :=
  Real.continuous_exp.comp (Real.continuous_rpow_const hq).neg

/-- Actual twice derivative equals the displayed source curvature on the open positive ray. -/
theorem powerKernel_second_derivative {q d : ℝ} (hd : 0 < d) :
    (deriv^[2] (powerKernel q)) d = q*Real.exp (-(d^q))*d^(q-2)*(q*d^q+1-q) := by
  have he : deriv (powerKernel q) =ᶠ[nhds d] powerKernelDerivative q := by
    have hpos : ∀ᶠ x : ℝ in nhds d, 0 < x := IsOpen.mem_nhds isOpen_Ioi hd
    filter_upwards [hpos] with x hx
    exact (hasDerivAt_powerKernel hx).deriv
  have hd2 := (hasDerivAt_powerKernelDerivative (q := q) hd).deriv
  change deriv (deriv (powerKernel q)) d = _
  rw [Filter.EventuallyEq.deriv_eq he, hd2]

/-- Strict convexity includes collisions d=0, as required by the source q<=1 argument. -/
theorem powerKernel_strictConvexOn {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    StrictConvexOn ℝ (Set.Ici 0) (powerKernel q) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici (0 : ℝ)) (continuous_powerKernel (le_of_lt hq)).continuousOn
  intro d hd
  rw [interior_Ici] at hd
  rw [powerKernel_second_derivative hd]
  exact powerKernel_curvature_positive hq hq1 hd

theorem powerKernel_strictAntiOn {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (powerKernel q) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold powerKernel
  apply Real.exp_lt_exp.mpr
  have hpow := Real.rpow_lt_rpow ha hab hq
  linarith

#print axioms powerKernel_strictConvexOn

run_cmd do
  for name in [``continuous_powerKernel, ``powerKernel_second_derivative,
      ``powerKernel_strictConvexOn, ``powerKernel_strictAntiOn] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_KERNEL_CONVEXITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
