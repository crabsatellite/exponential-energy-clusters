import ExponentialEnergyKernel.GeneralInteriorPositions
import Mathlib.Algebra.Order.Floor.Semiring

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

def uniformGridCount (p : ℕ) (a h t : ℝ) : ℕ :=
  ((Finset.range p).filter fun k : ℕ => a+(k : ℝ)*h ≤ t).card

/-- The source grid count is an exact truncated floor for t>=a. -/
theorem uniformGridCount_eq_floor {p : ℕ} {a h t : ℝ} (hh : 0 < h) (hat : a ≤ t) :
    uniformGridCount p a h t = min p (Nat.floor ((t-a)/h)+1) := by
  have hr : 0 ≤ (t-a)/h := div_nonneg (sub_nonneg.mpr hat) (le_of_lt hh)
  have hs : (Finset.range p).filter (fun k : ℕ => a+(k : ℝ)*h ≤ t) =
      Finset.range (min p (Nat.floor ((t-a)/h)+1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    have hlinear : a+(k : ℝ)*h ≤ t ↔ (k : ℝ) ≤ (t-a)/h := by
      rw [le_div_iff₀ hh]
      constructor <;> intro he <;> linarith
    rw [hlinear, ← Nat.le_floor_iff hr]
    omega
  unfold uniformGridCount
  rw [hs, Finset.card_range]

theorem uniformGridCount_eq_zero {p : ℕ} {a h t : ℝ} (hh : 0 < h) (hat : t < a) :
    uniformGridCount p a h t = 0 := by
  have hs : (Finset.range p).filter (fun k : ℕ => a+(k : ℝ)*h ≤ t) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k _ hk
    have hnonneg : 0 ≤ (k : ℝ)*h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh)
    linarith
  unfold uniformGridCount
  rw [hs, Finset.card_empty]

/-- The manuscript's at-most-one grid-count error, including both truncation ends. -/
theorem uniformGridCount_truncated_error {p : ℕ} {a h t : ℝ} (hh : 0 < h) :
    |(uniformGridCount p a h t : ℝ)-min (p : ℝ) (max 0 ((t-a)/h))| ≤ 1 := by
  by_cases hat : a ≤ t
  · have hr : 0 ≤ (t-a)/h := div_nonneg (sub_nonneg.mpr hat) (le_of_lt hh)
    rw [uniformGridCount_eq_floor hh hat, max_eq_right hr, Nat.cast_min, Nat.cast_add, Nat.cast_one]
    have hlo := Nat.floor_le hr
    have hup := Nat.lt_floor_add_one ((t-a)/h)
    by_cases hpr : (p : ℝ) ≤ (t-a)/h
    · have hpf : (p : ℝ) ≤ (Nat.floor ((t-a)/h) : ℝ)+1 := by linarith
      rw [min_eq_left hpf, min_eq_left hpr, sub_self, abs_zero]
      norm_num
    · have hrp : (t-a)/h ≤ (p : ℝ) := le_of_lt (lt_of_not_ge hpr)
      rw [min_eq_right hrp]
      by_cases hpf : (p : ℝ) ≤ (Nat.floor ((t-a)/h) : ℝ)+1
      · rw [min_eq_left hpf, abs_of_nonneg (sub_nonneg.mpr hrp)]
        linarith
      · have hfp : (Nat.floor ((t-a)/h) : ℝ)+1 ≤ (p : ℝ) := le_of_lt (lt_of_not_ge hpf)
        rw [min_eq_right hfp, abs_of_nonneg (by linarith)]
        linarith
  · have hta : t < a := lt_of_not_ge hat
    have hr : (t-a)/h ≤ 0 := le_of_lt (div_neg_of_neg_of_pos (sub_neg.mpr hta) hh)
    rw [uniformGridCount_eq_zero hh hta, Nat.cast_zero, max_eq_left hr,
      min_eq_right (Nat.cast_nonneg p), sub_self, abs_zero]
    norm_num

#print axioms uniformGridCount_truncated_error

run_cmd do
  for name in [``uniformGridCount_eq_floor, ``uniformGridCount_eq_zero,
      ``uniformGridCount_truncated_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "GRID_CDF_COUNT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
