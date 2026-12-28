import ExponentialEnergyKernel.GeneralGap

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Reconstruct the actual ordered positions by cumulative gaps, starting at zero. -/
def positions {N : ℕ} (g : Fin N → ℝ) (i : Fin (N+1)) : ℝ :=
  ∑ r, if r.val < i.val then g r else 0

theorem positions_zero {N : ℕ} (g : Fin N → ℝ) : positions g 0 = 0 := by
  simp [positions]

theorem positions_last {N : ℕ} (g : Fin N → ℝ) :
    positions g (Fin.last N) = ∑ r, g r := by
  simp [positions, Fin.is_lt]

/-- The coordinate change preserves each individual pair distance. -/
theorem distance_positions {N : ℕ} (g : Fin N → ℝ)
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    distance p g = positions g p.2 - positions g p.1 := by
  have hij : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
  rw [distance, positions, positions, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hi : r.val < p.1.val
  · have hj : r.val < p.2.val := lt_trans hi hij
    have hc : ¬ crosses p r := by
      intro hc
      exact (not_le_of_gt hi) hc.1
    simp [hi, hj, hc]
  · have hile : p.1.val ≤ r.val := le_of_not_gt hi
    by_cases hj : r.val < p.2.val
    · have hc : crosses p r := ⟨hile, hj⟩
      simp [hi, hj, hc]
    · have hc : ¬ crosses p r := by
        intro hc
        exact hj hc.2
      simp [hi, hj, hc]

/-- Every pair in the original positional energy is transported exactly. -/
theorem energy_positions {N : ℕ} (g : Fin N → ℝ) :
    positionalEnergy (positions g) = energy g := by
  unfold positionalEnergy energy
  apply Finset.sum_congr rfl
  intro p hp
  rw [distance_positions g hp]

theorem positions_monotone {N : ℕ} {g : Fin N → ℝ} (hg : ∀ r, 0 ≤ g r) :
    Monotone (positions g) := by
  intro i j hij
  unfold positions
  apply Finset.sum_le_sum
  intro r _
  by_cases hi : r.val < i.val
  · have hj : r.val < j.val := lt_of_lt_of_le hi hij
    simp [hi, hj]
  · by_cases hj : r.val < j.val
    · simp [hi, hj, hg r]
    · simp [hi, hj]

/-- The change of coordinates stays inside the actual compact interval. -/
theorem positions_feasible {N : ℕ} {T : ℝ} {g : Fin N → ℝ} (hg : simplex T g) :
    feasible T (positions g) := by
  have hm := positions_monotone hg.1
  refine ⟨?_, hm⟩
  intro i
  constructor
  · have h := hm (Fin.zero_le i)
    simpa [positions_zero] using h
  · have h := hm (Fin.le_last i)
    simpa [positions_last, hg.2] using h

/-- The adjacent pair crosses exactly its own gap. -/
theorem distance_adjacent {N : ℕ} (g : Fin N → ℝ) (r : Fin N) :
    distance (r.castSucc, r.succ) g = g r := by
  unfold distance
  have heq : (fun s : Fin N => if crosses (r.castSucc, r.succ) s then g s else 0) =
      (fun s : Fin N => if s = r then g s else 0) := by
    funext s
    have hc : crosses (r.castSucc, r.succ) s ↔ s = r := by
      simp only [crosses, Fin.val_castSucc, Fin.val_succ]
      constructor
      · intro h
        apply Fin.ext
        omega
      · intro h
        subst s
        omega
    simp [hc]
  rw [heq]
  simp

theorem positions_adjacent {N : ℕ} (g : Fin N → ℝ) (r : Fin N) :
    positions g r.succ - positions g r.castSucc = g r := by
  have hp : (r.castSucc, r.succ) ∈ pairs N := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change r.val < r.val + 1
    omega
  rw [← distance_positions g hp, distance_adjacent]

/-- Thus no distinct gap vector denotes the same ordered configuration. -/
theorem positions_injective {N : ℕ} : Function.Injective (@positions N) := by
  intro g h heq
  funext r
  have ha := positions_adjacent g r
  have hb := positions_adjacent h r
  rw [heq] at ha
  linarith

#print axioms energy_positions
#print axioms positions_feasible
#print axioms positions_injective

run_cmd do
  for name in [``energy_positions, ``positions_feasible, ``positions_adjacent, ``positions_injective] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
