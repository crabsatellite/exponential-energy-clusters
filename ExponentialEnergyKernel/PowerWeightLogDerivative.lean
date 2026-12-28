import ExponentialEnergyKernel.PowerPointStationarity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- Exact original positive-distance force logarithm before differentiating the source summand. -/
theorem powerPairWeight_log_identity {q d : ℝ} (hd : 0 < d) :
    Real.log (powerPairWeight q d) = (q-1)*Real.log d-d^q := by
  unfold powerPairWeight
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hd _)) (ne_of_gt (Real.exp_pos _)),Real.log_rpow hd,Real.log_exp]
  ring

/-- Literal source logarithmic derivative (q-1)/d - q*d^(q-1). -/
theorem hasDerivAt_powerPairWeight_log {q d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun s : ℝ => Real.log (powerPairWeight q s)) ((q-1)/d-q*d^(q-1)) d := by
  have hlog := (Real.hasDerivAt_log (ne_of_gt hd)).const_mul (q-1)
  have hpow := Real.hasDerivAt_rpow_const (x := d) (p := q) (Or.inl (ne_of_gt hd))
  have hformula : HasDerivAt (fun s : ℝ => (q-1)*Real.log s-s^q) ((q-1)/d-q*d^(q-1)) d := by
    convert hlog.sub hpow using 1 <;> ring
  have hEq : (fun s : ℝ => Real.log (powerPairWeight q s)) =ᶠ[nhds d] (fun s : ℝ => (q-1)*Real.log s-s^q) := by
    filter_upwards [eventually_gt_nhds hd] with s hs
    exact powerPairWeight_log_identity hs
  exact hformula.congr_of_eventuallyEq hEq

/-- Original force derivative consumes its literal logarithm and exact positive exp/log return. -/
theorem hasDerivAt_powerPairWeight {q d : ℝ} (hd : 0 < d) :
    HasDerivAt (powerPairWeight q) (powerPairWeight q d*((q-1)/d-q*d^(q-1))) d := by
  have h := (hasDerivAt_powerPairWeight_log (q := q) hd).exp
  rw [Real.exp_log (powerPairWeight_positive hd)] at h
  have hEq : powerPairWeight q =ᶠ[nhds d] (fun s : ℝ => Real.exp (Real.log (powerPairWeight q s))) := by
    filter_upwards [eventually_gt_nhds hd] with s hs
    exact (Real.exp_log (powerPairWeight_positive hs)).symm
  exact h.congr_of_eventuallyEq hEq

#print axioms hasDerivAt_powerPairWeight

run_cmd do
  for name in [``powerPairWeight_log_identity, ``hasDerivAt_powerPairWeight_log, ``hasDerivAt_powerPairWeight] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORIGINAL_POWER_WEIGHT_LOG_DERIVATIVE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
