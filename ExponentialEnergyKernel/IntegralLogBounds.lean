import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

theorem continuousOn_unit_reciprocal {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 1/(1+t)) (Icc 0 a) := by
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro t ht
  have hp : 0 < 1+t := by linarith [ht.1]
  exact ne_of_gt hp

/-- The actual source integral on 0<=t<=a equals log(1+a). -/
theorem integral_unit_reciprocal {a : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..a, 1/(1+t)) = Real.log (1+a) := by
  have hc := continuousOn_unit_reciprocal ha
  have hd : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ => Real.log (1+s)) (1/(1+t)) t := by
    intro t ht
    rw [uIcc_of_le (le_of_lt ha)] at ht
    have hp : 0 < 1+t := by linarith [ht.1]
    exact ((hasDerivAt_id t).const_add 1).log (ne_of_gt hp)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (le_of_lt ha))
  simpa using h

/-- Strict source bounds come from integrating the endpoint reciprocal bounds. -/
theorem log_one_add_integral_bounds {a : ℝ} (ha : 0 < a) :
    a/(1+a) < Real.log (1+a) ∧ Real.log (1+a) < a := by
  have hc := continuousOn_unit_reciprocal ha
  have hupper := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ha hc (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 a))
    (by
      intro t ht
      have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) ≤ 1+t by linarith [ht.1])
      simpa using h)
    (by
      refine ⟨a, ⟨le_of_lt ha, le_rfl⟩, ?_⟩
      have h := one_div_lt_one_div_of_lt (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 1+a by linarith)
      simpa using h)
  have hlower := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ha (continuousOn_const : ContinuousOn (fun _ : ℝ => 1/(1+a)) (Icc 0 a)) hc
    (by
      intro t ht
      apply one_div_le_one_div_of_le
      · linarith [ht.1]
      · linarith [ht.2])
    (by
      refine ⟨0, ⟨le_rfl, le_of_lt ha⟩, ?_⟩
      have h := one_div_lt_one_div_of_lt (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 1+a by linarith)
      simpa using h)
  rw [integral_unit_reciprocal ha] at hupper hlower
  constructor
  · simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hlower
  · simpa [intervalIntegral.integral_const, smul_eq_mul] using hupper

/-- Manuscript eq:logbounds, with its exact real r>0 quantifier and normalization. -/
theorem source_logarithmic_bounds {r : ℝ} (hr : 0 < r) :
    r*Real.log (1+1/r) < 1 ∧ 1 < (r+1)*Real.log (1+1/r) := by
  have ha : 0 < 1/r := one_div_pos.mpr hr
  obtain ⟨hlo, hup⟩ := log_one_add_integral_bounds ha
  have hrne := ne_of_gt hr
  have hright : r*(1/r) = 1 := by field_simp
  have hleft : (r+1)*((1/r)/(1+1/r)) = 1 := by
    have hden : 1+1/r ≠ 0 := ne_of_gt (add_pos (by norm_num) ha)
    field_simp [hrne, hden] <;> ring
  constructor
  · have h := mul_lt_mul_of_pos_left hup hr
    simpa only [hright] using h
  · have hp : 0 < r+1 := by linarith
    have h := mul_lt_mul_of_pos_left hlo hp
    simpa only [hleft] using h

#print axioms source_logarithmic_bounds

run_cmd do
  for name in [``integral_unit_reciprocal, ``log_one_add_integral_bounds, ``source_logarithmic_bounds] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
