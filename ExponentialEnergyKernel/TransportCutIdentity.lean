import ExponentialEnergyKernel.WassersteinCarrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- Membership in the literal real-line left cut at t. -/
def leftCutIndicator (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

theorem leftCutIndicator_intervalIntegrable (a T : ℝ) :
    IntervalIntegrable (leftCutIndicator a) volume 0 T := by
  have hm : Monotone (leftCutIndicator a) := by
    intro s t hst
    unfold leftCutIndicator
    by_cases has : a ≤ s
    · rw [if_pos has, if_pos (has.trans hst)]
    · rw [if_neg has]
      split_ifs <;> norm_num
  exact hm.intervalIntegrable

/-- Integral of an actual threshold indicator over the source compact span. -/
theorem leftCutIndicator_integral {a T : ℝ} (ha : a ∈ Set.Icc 0 T) :
    (∫ t in (0 : ℝ)..T, leftCutIndicator a t) = T-a := by
  have hother : (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) =
      Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Iic]
  have hsplit : (∫ t in (0 : ℝ)..T, leftCutIndicator a t) =
      ∫ t in (0 : ℝ)..T, (1-(if t ≤ a then (1 : ℝ) else 0)) := by
    apply intervalIntegral.integral_congr_ae
    have hnot : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
      rw [ae_iff]
      simpa only [not_not] using (measure_singleton a : volume {a} = 0)
    filter_upwards [hnot] with t hta ht
    unfold leftCutIndicator
    by_cases hat : a ≤ t
    · have hta' : ¬ t ≤ a := not_le.mpr (lt_of_le_of_ne hat (Ne.symm hta))
      rw [if_pos hat, if_neg hta']
      norm_num
    · have hta' : t ≤ a := le_of_lt (lt_of_not_ge hat)
      rw [if_neg hat, if_pos hta']
      norm_num
  have ho : IntervalIntegrable (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) volume 0 T := by
    have hm : Antitone (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) := by
      intro s t hst
      change (if t ≤ a then (1 : ℝ) else 0) ≤ (if s ≤ a then (1 : ℝ) else 0)
      by_cases ht : t ≤ a
      · rw [if_pos ht, if_pos (hst.trans ht)]
      · rw [if_neg ht]
        split_ifs <;> norm_num
    exact hm.intervalIntegrable
  rw [hsplit, intervalIntegral.integral_sub intervalIntegrable_const ho, hother]
  have hind : (∫ t in (0 : ℝ)..T, Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) t) =
      ∫ t in (0 : ℝ)..a, (1 : ℝ) := by
    exact intervalIntegral.integral_indicator (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) ha
  rw [hind]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Literal real-line distance is the integral of cut-membership mismatch. -/
theorem transport_distance_cut_identity {a b T : ℝ} (ha : a ∈ Set.Icc 0 T)
    (hb : b ∈ Set.Icc 0 T) :
    (∫ t in (0 : ℝ)..T, |leftCutIndicator a t-leftCutIndicator b t|) = |a-b| := by
  by_cases hab : a ≤ b
  · have he : (fun t : ℝ => |leftCutIndicator a t-leftCutIndicator b t|) =
        fun t : ℝ => leftCutIndicator a t-leftCutIndicator b t := by
      funext t
      have hle : leftCutIndicator b t ≤ leftCutIndicator a t := by
        unfold leftCutIndicator
        by_cases hbt : b ≤ t
        · rw [if_pos hbt, if_pos (hab.trans hbt)]
        · rw [if_neg hbt]; split_ifs <;> norm_num
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    rw [he, intervalIntegral.integral_sub (leftCutIndicator_intervalIntegrable a T)
      (leftCutIndicator_intervalIntegrable b T), leftCutIndicator_integral ha, leftCutIndicator_integral hb,
      abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    have he : (fun t : ℝ => |leftCutIndicator a t-leftCutIndicator b t|) =
        fun t : ℝ => leftCutIndicator b t-leftCutIndicator a t := by
      funext t
      have hle : leftCutIndicator a t ≤ leftCutIndicator b t := by
        unfold leftCutIndicator
        by_cases hat : a ≤ t
        · rw [if_pos hat, if_pos (hba.trans hat)]
        · rw [if_neg hat]; split_ifs <;> norm_num
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    rw [he, intervalIntegral.integral_sub (leftCutIndicator_intervalIntegrable b T)
      (leftCutIndicator_intervalIntegrable a T), leftCutIndicator_integral hb, leftCutIndicator_integral ha,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

#print axioms transport_distance_cut_identity

run_cmd do
  for name in [``leftCutIndicator_intervalIntegrable, ``leftCutIndicator_integral,
      ``transport_distance_cut_identity] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_TRANSPORT_CUT_IDENTITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
