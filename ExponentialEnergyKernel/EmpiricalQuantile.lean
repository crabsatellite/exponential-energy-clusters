import ExponentialEnergyKernel.EmpiricalMeasures
import Mathlib.MeasureTheory.Function.Floor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Original empirical quantile selects an actual original index; repeated points stay present. -/
def empiricalQuantileIndex (N : ℕ) (s : ℝ) : Fin (N+1) :=
  ⟨min (Nat.floor (((N+1 : ℕ) : ℝ)*s)) N, lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self N)⟩

def empiricalQuantile {N : ℕ} (x : Fin (N+1) → ℝ) (s : ℝ) : ℝ := x (empiricalQuantileIndex N s)

def unitUniformMeasure : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance unitUniformMeasure_probability : IsProbabilityMeasure unitUniformMeasure := by
  constructor
  unfold unitUniformMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

/-- Original ordering identifies CDF membership by the actual number of points below the cut. -/
theorem ordered_point_le_iff_index_lt_CDFCount {N : ℕ} {x : Fin (N+1) → ℝ}
    (hx : Monotone x) (j : Fin (N+1)) (t : ℝ) :
    x j ≤ t ↔ j.val < actualCDFCount x t := by
  classical
  constructor
  · intro hj
    have hs : Finset.Iic j ⊆ Finset.univ.filter (fun k => x k ≤ t) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx (Finset.mem_Iic.mp hk)).trans hj⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    change j.val+1 ≤ actualCDFCount x t at hc
    omega
  · intro hc
    by_contra hj
    have hs : Finset.univ.filter (fun k => x k ≤ t) ⊆ Finset.Iio j := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra hknot
      have hle := hx (le_of_not_gt hknot)
      have hkt := (Finset.mem_filter.mp hk).2
      exact hj (hle.trans hkt)
    have hcard := Finset.card_le_card hs
    rw [Fin.card_Iio] at hcard
    change actualCDFCount x t ≤ j.val at hcard
    omega

theorem actualCDFCount_le_total {N : ℕ} (x : Fin (N+1) → ℝ) (t : ℝ) :
    actualCDFCount x t ≤ N+1 := by
  have h := Finset.card_le_card (Finset.filter_subset (fun j => x j ≤ t) Finset.univ)
  simpa only [actualCDFCount, Finset.card_univ, Fintype.card_fin] using h

theorem empiricalQuantileIndex_on_unit {N : ℕ} {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    (empiricalQuantileIndex N s).val = Nat.floor (((N+1 : ℕ) : ℝ)*s) := by
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hnonneg : 0 ≤ ((N+1 : ℕ) : ℝ)*s := mul_nonneg (le_of_lt hn) hs.1
  have hlt : ((N+1 : ℕ) : ℝ)*s < ((N+1 : ℕ) : ℝ) := by nlinarith [hs.2]
  have hf : Nat.floor (((N+1 : ℕ) : ℝ)*s) < N+1 := (Nat.floor_lt hnonneg).mpr hlt
  exact min_eq_left (by omega)

/-- A quantile cut is precisely an initial unit-interval segment of actual CDF length. -/
theorem empiricalQuantile_cut_on_unit {N : ℕ} {x : Fin (N+1) → ℝ}
    (hx : Monotone x) {s : ℝ} (hs : s ∈ Set.Ico 0 1) (t : ℝ) :
    empiricalQuantile x s ≤ t ↔ s < countCDF x t := by
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hnonneg : 0 ≤ ((N+1 : ℕ) : ℝ)*s := mul_nonneg (le_of_lt hn) hs.1
  unfold empiricalQuantile
  rw [ordered_point_le_iff_index_lt_CDFCount hx, empiricalQuantileIndex_on_unit hs, Nat.floor_lt hnonneg]
  unfold countCDF
  rw [lt_div_iff₀ hn]
  constructor <;> intro h <;> nlinarith

theorem empiricalQuantile_monotone {N : ℕ} {x : Fin (N+1) → ℝ} (hx : Monotone x) :
    Monotone (empiricalQuantile x) := by
  intro s t hst
  apply hx
  change min (Nat.floor (((N+1 : ℕ) : ℝ)*s)) N ≤ min (Nat.floor (((N+1 : ℕ) : ℝ)*t)) N
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity))) le_rfl

/-- The actual empirical quantile pushes the actual unit uniform measure to the paper measure. -/
theorem empiricalQuantile_map_eq {N : ℕ} {x : Fin (N+1) → ℝ} (hx : Monotone x) :
    unitUniformMeasure.map (empiricalQuantile x) = empiricalMeasure x := by
  have hm := (empiricalQuantile_monotone hx).measurable
  haveI : IsProbabilityMeasure (unitUniformMeasure.map (empiricalQuantile x)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.eq_of_cdf
  ext t
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  unfold unitUniformMeasure
  rw [Measure.restrict_apply (hm measurableSet_Iic)]
  have hcount : 0 ≤ countCDF x t := by unfold countCDF; positivity
  have hcount1 : countCDF x t ≤ 1 := by
    have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hn).mpr
    have hc : (actualCDFCount x t : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast actualCDFCount_le_total x t
    simpa only [one_mul] using hc
  have he : empiricalQuantile x ⁻¹' Set.Iic t ∩ Set.Ico 0 1 = Set.Ico 0 (countCDF x t) := by
    ext s
    constructor
    · intro hs
      exact ⟨hs.2.1, (empiricalQuantile_cut_on_unit hx hs.2 t).mp hs.1⟩
    · intro hs
      have hsu : s ∈ Set.Ico 0 1 := ⟨hs.1, hs.2.trans_le hcount1⟩
      exact ⟨(empiricalQuantile_cut_on_unit hx hsu t).mpr hs.2, hsu⟩
  rw [he, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hcount, empiricalMeasure_cdf]

#print axioms empiricalQuantile_map_eq

run_cmd do
  for name in [``unitUniformMeasure_probability, ``ordered_point_le_iff_index_lt_CDFCount,
      ``actualCDFCount_le_total, ``empiricalQuantileIndex_on_unit, ``empiricalQuantile_cut_on_unit,
      ``empiricalQuantile_monotone, ``empiricalQuantile_map_eq] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EMPIRICAL_QUANTILE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
