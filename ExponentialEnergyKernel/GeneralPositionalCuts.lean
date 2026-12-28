import ExponentialEnergyKernel.GeneralEndpointBlock

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Equation (2.8) on the literal original positions. -/
def positionalCutForce {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) : ℝ :=
  ∑ p ∈ pairs N, if crosses p r then Real.exp (x p.1-x p.2) else 0

def cutLeftSum {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) : ℝ :=
  ∑ i, if i.val ≤ r.val then Real.exp (x i) else 0

def cutRightSum {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) : ℝ :=
  ∑ j, if r.val < j.val then Real.exp (-x j) else 0

/-- The already checked coordinate transport applies individually to every strict pair. -/
theorem distance_adjacent_positions {N : ℕ} (x : Fin (N+1) → ℝ)
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    distance p (adjacent x) = x p.2-x p.1 := by
  rw [distance_positions (adjacent x) hp, positions_adjacent_map, positions_adjacent_map]
  ring

theorem force_adjacent_eq_positionalCutForce {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) :
    force (adjacent x) r = positionalCutForce x r := by
  unfold force positionalCutForce
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs
  · rw [distance_adjacent_positions x hp]
    congr 1
    ring
  · rfl

/-- Factoring the actual crossing pairs retains every original multiplicity. -/
theorem positionalCutForce_factor {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) :
    positionalCutForce x r = cutLeftSum x r*cutRightSum x r := by
  have he : positionalCutForce x r =
      ∑ p : Fin (N+1) × Fin (N+1),
        (if p.1.val ≤ r.val then Real.exp (x p.1) else 0)*
        (if r.val < p.2.val then Real.exp (-x p.2) else 0) := by
    unfold positionalCutForce pairs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hleft : p.1.val ≤ r.val
    · by_cases hright : r.val < p.2.val
      · have hlt : p.1 < p.2 := by change p.1.val < p.2.val; omega
        have hc : crosses p r := ⟨hleft, hright⟩
        simp only [if_pos hlt, if_pos hc, if_pos hleft, if_pos hright]
        rw [← Real.exp_add]
        congr 1 <;> ring
      · have hc : ¬ crosses p r := fun h => hright h.2
        simp [hleft, hright, hc]
    · have hc : ¬ crosses p r := fun h => hleft h.1
      simp [hleft, hc]
  rw [he, ← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

#print axioms force_adjacent_eq_positionalCutForce
#print axioms positionalCutForce_factor

run_cmd do
  for name in [``force_adjacent_eq_positionalCutForce, ``positionalCutForce_factor] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
