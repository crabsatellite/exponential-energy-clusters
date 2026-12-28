import ExponentialEnergyKernel.PowerKernelCurvature
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Source difference of consecutive logarithmic rates; the actual Lambda cancels exactly. -/
theorem source_consecutive_rate_difference {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) :
    Real.log (Λ/((r+1)*r))-Real.log (Λ/((r+2)*(r+1))) = Real.log ((r+2)/r) := by
  have h1 : 0 < Λ/((r+1)*r) := div_pos hΛ (by positivity)
  have h2 : 0 < Λ/((r+2)*(r+1)) := div_pos hΛ (by positivity)
  rw [← Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
  have he : (Λ/((r+1)*r))/(Λ/((r+2)*(r+1))) = (r+2)/r := by
    field_simp [ne_of_gt hΛ, ne_of_gt hr, show r+1 ≠ 0 by linarith, show r+2 ≠ 0 by linarith]
    <;> ring
  rw [he]

theorem source_consecutive_rate_difference_positive {r : ℝ} (hr : 0 < r) :
    0 < Real.log ((r+2)/r) := by
  apply Real.log_pos
  apply (lt_div_iff₀ hr).mpr
  linarith

/-- Literal source implication: a positive normalized logarithmic rate forces the original ratio to zero. -/
theorem source_positive_rate_ratio_tendsto_zero {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < f q)
    (hRate : Tendsto (fun q : ℝ => -(1-q)*Real.log (f q)) (nhdsWithin 1 (Set.Iio 1)) (nhds C)) :
    Tendsto f (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have he0 : Tendsto (fun q : ℝ => 1-q) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [sub_self] using hq.const_sub 1
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hePos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < 1-q := hlt.mono fun _ h => sub_pos.mpr h
  have heWithin : Tendsto (fun q : ℝ => 1-q) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he0, hePos⟩
  have hinv : Tendsto (fun q : ℝ => (1-q)⁻¹) (nhdsWithin 1 (Set.Iio 1)) atTop :=
    tendsto_inv_nhdsGT_zero.comp heWithin
  have hneg : Tendsto (fun q : ℝ => (1-q)*Real.log (f q)) (nhdsWithin 1 (Set.Iio 1)) (nhds (-C)) := by
    simpa only [neg_mul, neg_neg] using hRate.neg
  have hprod := hneg.neg_mul_atTop (neg_neg_of_pos hC) hinv
  have hlog : Tendsto (fun q : ℝ => Real.log (f q)) (nhdsWithin 1 (Set.Iio 1)) atBot := by
    apply hprod.congr'
    filter_upwards [hePos] with q he
    field_simp [ne_of_gt he]
  have hexp := Real.tendsto_exp_atBot.comp hlog
  apply hexp.congr'
  filter_upwards [hpos] with q hp
  exact Real.exp_log hp

#print axioms source_positive_rate_ratio_tendsto_zero

run_cmd do
  for name in [``source_consecutive_rate_difference, ``source_consecutive_rate_difference_positive,
      ``source_positive_rate_ratio_tendsto_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_RATE_RATIO_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
