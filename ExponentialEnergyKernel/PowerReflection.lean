import ExponentialEnergyKernel.PowerPositionalMinimum
import ExponentialEnergyKernel.GeneralReflection

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Reflection preserves the exact source q-power pair energy with all original multiplicities. -/
theorem positionalPowerEnergy_mirror {N : ℕ} (q T : ℝ) (x : Fin (N+1) → ℝ) :
    positionalPowerEnergy q (mirror T x) = positionalPowerEnergy q x := by
  unfold positionalPowerEnergy
  apply Finset.sum_nbij' mirrorPair mirrorPair
    (fun _ hp => mirrorPair_mem hp) (fun _ hp => mirrorPair_mem hp)
    (fun p _ => mirrorPair_involutive p) (fun p _ => mirrorPair_involutive p)
  intro p _
  unfold mirror mirrorPair
  congr 1
  ring

/-- The actual q<=1 unique minimizer is fixed by reflection, through the source uniqueness argument. -/
theorem positionalPower_minimizer_reflection {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) :
    mirror T x = x := by
  have hminmirror : ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy q (mirror T x) ≤ positionalPowerEnergy q y := by
    intro y hy
    rw [positionalPowerEnergy_mirror]
    exact hmin y hy
  exact positionalPower_minimizer_unique hN hq hq1 (mirror_feasible hx) hx hminmirror hmin

theorem positionalPower_minimizer_coordinate_symmetry {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y)
    (i : Fin (N+1)) : x i+x i.rev = T := by
  have he := congrFun (positionalPower_minimizer_reflection hN hq hq1 hx hmin) i
  unfold mirror at he
  linarith

#print axioms positionalPower_minimizer_coordinate_symmetry

run_cmd do
  for name in [``positionalPowerEnergy_mirror, ``positionalPower_minimizer_reflection,
      ``positionalPower_minimizer_coordinate_symmetry] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_REFLECTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
