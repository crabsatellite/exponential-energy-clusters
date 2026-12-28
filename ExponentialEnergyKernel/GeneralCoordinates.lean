import ExponentialEnergyKernel.GeneralTransport

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The paper's original adjacent-gap map on a positional configuration. -/
def adjacent {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) : ℝ :=
  x r.succ - x r.castSucc

/-- Exact telescoping recovers all original coordinates up to translation. -/
theorem positions_adjacent_map {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    positions (adjacent x) i = x i-x 0 := by
  refine Fin.induction ?_ ?_ i
  · simp [positions_zero]
  · intro r ih
    have ht := positions_adjacent (adjacent x) r
    change positions (adjacent x) r.succ - positions (adjacent x) r.castSucc =
      x r.succ - x r.castSucc at ht
    linarith

theorem adjacent_span {N : ℕ} (x : Fin (N+1) → ℝ) :
    (∑ r, adjacent x r) = x (Fin.last N)-x 0 := by
  rw [← positions_last, positions_adjacent_map]

/-- The reverse coordinate change also preserves the literal pair energy. -/
theorem energy_adjacent {N : ℕ} (x : Fin (N+1) → ℝ) :
    energy (adjacent x) = positionalEnergy x := by
  rw [← energy_positions]
  unfold positionalEnergy
  apply Finset.sum_congr rfl
  intro p _
  rw [positions_adjacent_map, positions_adjacent_map]
  congr 1
  ring

theorem adjacent_nonnegative {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) : ∀ r, 0 ≤ adjacent x r := by
  intro r
  apply sub_nonneg.mpr
  apply hx.2
  change r.val ≤ r.val+1
  omega

/-- Full-span original configurations are exactly feasible gap vectors. -/
theorem adjacent_simplex {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hleft : x 0 = 0) (hright : x (Fin.last N) = T) :
    simplex T (adjacent x) := by
  refine ⟨adjacent_nonnegative hx, ?_⟩
  rw [adjacent_span, hleft, hright]
  ring

/-- KKT sufficiency now acts on the original full-span positional carrier. -/
theorem kkt_positional_minimum_full_span {N : ℕ} {T Λ : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g) (hk : kkt g Λ) {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hleft : x 0 = 0) (hright : x (Fin.last N) = T) :
    positionalEnergy (positions g) ≤ positionalEnergy x := by
  rw [energy_positions, ← energy_adjacent]
  exact kkt_global_minimum hg hk (adjacent x) (adjacent_simplex hx hleft hright)

#print axioms energy_adjacent
#print axioms kkt_positional_minimum_full_span

run_cmd do
  for name in [``positions_adjacent_map, ``energy_adjacent, ``adjacent_simplex,
      ``kkt_positional_minimum_full_span] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
