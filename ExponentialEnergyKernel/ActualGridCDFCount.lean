import ExponentialEnergyKernel.GridCDFCount
import ExponentialEnergyKernel.IntegralLogBounds
import ExponentialEnergyKernel.GeneralFirstParameter

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

def actualInteriorCDFCount {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) (t : ℝ) : ℕ :=
  ((interiorIndices T x).filter fun j => x j ≤ t).card

/-- Exact bijective transport of the actual original interior CDF count to the source grid. -/
theorem minimizer_actualInteriorCDFCount_eq_grid {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (t : ℝ) :
    actualInteriorCDFCount T x t =
      uniformGridCount (interiorCount T x) (x i) (Real.log (1+1/leftForce x i)) t := by
  classical
  have hinterval := interiorIndices_eq_interval hN hx hmin hi
  have hp := interiorCount_eq_index_length hN hx hmin hi
  have horder : i.val ≤ i.rev.val := firstInterior_le_rev hN hx hmin hi
  unfold actualInteriorCDFCount uniformGridCount
  apply Finset.card_bij (fun j _ => j.val-i.val)
  · intro j hj
    obtain ⟨hjI, hjt⟩ := Finset.mem_filter.mp hj
    rw [hinterval] at hjI
    obtain ⟨hij, hjr⟩ := Finset.mem_Icc.mp hjI
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      rw [hp]
      have hijv : i.val ≤ j.val := hij
      have hjrv : j.val ≤ i.rev.val := hjr
      omega
    · rw [← minimizer_interior_position_from_first hN hx hmin hi j hij hjr]
      exact hjt
  · intro j hj k hk he
    have hjI := (Finset.mem_filter.mp hj).1
    have hkI := (Finset.mem_filter.mp hk).1
    rw [hinterval] at hjI hkI
    have hij : i.val ≤ j.val := (Finset.mem_Icc.mp hjI).1
    have hik : i.val ≤ k.val := (Finset.mem_Icc.mp hkI).1
    apply Fin.ext
    omega
  · intro k hk
    obtain ⟨hkp, hkt⟩ := Finset.mem_filter.mp hk
    have hklt : k < interiorCount T x := Finset.mem_range.mp hkp
    rw [hp] at hklt
    have hkrev : i.val+k ≤ i.rev.val := by omega
    let j : Fin (N+1) := ⟨i.val+k, lt_of_le_of_lt hkrev i.rev.isLt⟩
    have hij : i ≤ j := by change i.val ≤ i.val+k; omega
    have hjr : j ≤ i.rev := hkrev
    have he : j.val-i.val = k := by dsimp [j]; omega
    have hjI : j ∈ interiorIndices T x := by
      rw [hinterval]
      exact Finset.mem_Icc.mpr ⟨hij, hjr⟩
    have hpos := minimizer_interior_position_from_first hN hx hmin hi j hij hjr
    rw [he] at hpos
    have hjt : x j ≤ t := by rw [hpos]; exact hkt
    exact ⟨j, Finset.mem_filter.mpr ⟨hjI, hjt⟩, he⟩

/-- The source at-most-one count bound on the actual original minimizer. -/
theorem minimizer_actualInteriorCDFCount_error {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (t : ℝ) :
    |(actualInteriorCDFCount T x t : ℝ)-min (interiorCount T x : ℝ)
      (max 0 ((t-x i)/Real.log (1+1/leftForce x i)))| ≤ 1 := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have harg : 1 < 1+1/leftForce x i := by have h := one_div_pos.mpr hu; linarith
  have hh : 0 < Real.log (1+1/leftForce x i) := Real.log_pos harg
  rw [minimizer_actualInteriorCDFCount_eq_grid hN hx hmin hi t]
  exact uniformGridCount_truncated_error hh

#print axioms minimizer_actualInteriorCDFCount_error

run_cmd do
  for name in [``minimizer_actualInteriorCDFCount_eq_grid, ``minimizer_actualInteriorCDFCount_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_GRID_CDF_COUNT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
