import ExponentialEnergyKernel.GeneralCoordinates

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Translate the left endpoint to zero and extend the last point to `T`. -/
def spanReduced {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  if i = Fin.last N then T else x i-x 0

theorem spanReduced_last {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) :
    spanReduced T x (Fin.last N) = T := by
  simp [spanReduced]

theorem spanReduced_zero {N : ℕ} (hN : 0 < N) (T : ℝ) (x : Fin (N+1) → ℝ) :
    spanReduced T x 0 = 0 := by
  have hn : (0 : Fin (N+1)) ≠ Fin.last N := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  simp [spanReduced, hn]

theorem spanReduced_bounds {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (i : Fin (N+1)) :
    0 ≤ spanReduced T x i ∧ spanReduced T x i ≤ T := by
  unfold spanReduced
  split_ifs with hi
  · exact ⟨le_trans (hx.1 0).1 (hx.1 0).2, le_rfl⟩
  · have hle := hx.2 (Fin.zero_le i)
    have hbound := (hx.1 i).2
    have hzero := (hx.1 0).1
    constructor <;> linarith

theorem spanReduced_feasible {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) : feasible T (spanReduced T x) := by
  refine ⟨spanReduced_bounds hx, ?_⟩
  intro i j hij
  by_cases hj : j = Fin.last N
  · subst j
    rw [spanReduced_last]
    exact (spanReduced_bounds hx i).2
  · have hi : i ≠ Fin.last N := by
      intro hi
      subst i
      exact hj (le_antisymm (Fin.le_last j) hij)
    simp only [spanReduced, if_neg hi, if_neg hj]
    exact sub_le_sub_right (hx.2 hij) _

/-- Every original pair distance increases weakly under full-span reduction. -/
theorem spanReduced_pair_bound {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    Real.exp (-(spanReduced T x p.2-spanReduced T x p.1)) ≤
      Real.exp (-(x p.2-x p.1)) := by
  have hij : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hi : p.1 ≠ Fin.last N := by
    intro hi
    rw [hi] at hij
    exact (not_lt_of_ge (Fin.le_last p.2)) hij
  apply Real.exp_le_exp.mpr
  by_cases hj : p.2 = Fin.last N
  · rw [hj, spanReduced_last]
    simp only [spanReduced, if_neg hi]
    have hlast := (hx.1 (Fin.last N)).2
    have hzero := (hx.1 0).1
    linarith
  · simp only [spanReduced, if_neg hi, if_neg hj]
    ring_nf
    exact le_rfl

/-- Full-span reduction decreases the actual positional pair energy. -/
theorem positional_span_reduction {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) : positionalEnergy (spanReduced T x) ≤ positionalEnergy x := by
  unfold positionalEnergy
  apply Finset.sum_le_sum
  intro p hp
  exact spanReduced_pair_bound hx hp

/-- General-n KKT sufficiency, consumed on all original ordered configurations. -/
theorem kkt_positional_global_minimum {N : ℕ} (hN : 0 < N)
    {T Λ : ℝ} {g : Fin N → ℝ} (hg : simplex T g) (hk : kkt g Λ) :
    ∀ x : Fin (N+1) → ℝ, feasible T x →
      positionalEnergy (positions g) ≤ positionalEnergy x := by
  intro x hx
  have hs := kkt_positional_minimum_full_span hg hk (spanReduced_feasible hx)
    (spanReduced_zero hN T x) (spanReduced_last T x)
  exact le_trans hs (positional_span_reduction hx)

#print axioms positional_span_reduction
#print axioms kkt_positional_global_minimum

run_cmd do
  for name in [``positional_span_reduction, ``kkt_positional_global_minimum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
