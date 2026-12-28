import ExponentialEnergyKernel.GeneralConvexity
import Mathlib.Data.Fin.Rev

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The paper's reflection about the middle of the same interval. -/
def mirror {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  T-x i.rev

theorem mirror_feasible {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) : feasible T (mirror T x) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h := hx.1 i.rev
    unfold mirror
    constructor <;> linarith
  · intro i j hij
    have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have h := hx.2 hrev
    unfold mirror
    linarith

/-- Reflection maps a strict original pair to the reversed strict pair. -/
def mirrorPair {N : ℕ} (p : Fin (N+1) × Fin (N+1)) :
    Fin (N+1) × Fin (N+1) := (p.2.rev, p.1.rev)

theorem mirrorPair_mem {N : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    mirrorPair p ∈ pairs N := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2

theorem mirrorPair_involutive {N : ℕ} (p : Fin (N+1) × Fin (N+1)) :
    mirrorPair (mirrorPair p) = p := by
  simp [mirrorPair]

/-- No pair, diagonal exclusion or multiplicity is lost in reflection. -/
theorem positionalEnergy_mirror {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) :
    positionalEnergy (mirror T x) = positionalEnergy x := by
  unfold positionalEnergy
  apply Finset.sum_nbij' mirrorPair mirrorPair
    (fun _ hp => mirrorPair_mem hp) (fun _ hp => mirrorPair_mem hp)
    (fun p _ => mirrorPair_involutive p) (fun p _ => mirrorPair_involutive p)
  intro p _
  unfold mirror mirrorPair
  congr 1
  ring

/-- The unique actual minimizer is fixed by the exact interval reflection. -/
theorem ordered_minimizer_reflection {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    mirror T x = x := by
  have hmirror := mirror_feasible hx
  have hminmirror : ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalEnergy (mirror T x) ≤ positionalEnergy y := by
    intro y hy
    have hs := hmin (mirror T y) (mirror_feasible hy)
    rw [positionalEnergy_mirror] at hs
    rw [positionalEnergy_mirror]
    exact hs
  exact positional_minimizer_unique hN hmirror hx hminmirror hmin

theorem ordered_minimizer_coordinate_symmetry {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (i : Fin (N+1)) : x i+x i.rev = T := by
  have he := congrFun (ordered_minimizer_reflection hN hx hmin) i
  unfold mirror at he
  linarith

/-- The two true endpoint clusters have the same finite multiplicity. -/
theorem ordered_minimizer_endpoint_multiplicities {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    Nat.card {i : Fin (N+1) // x i = 0} = Nat.card {i : Fin (N+1) // x i = T} := by
  have hc := ordered_minimizer_coordinate_symmetry hN hx hmin
  let e : {i : Fin (N+1) // x i = 0} ≃ {i : Fin (N+1) // x i = T} := {
    toFun := fun i => ⟨i.val.rev, by have h := hc i.val; linarith [i.property]⟩
    invFun := fun i => ⟨i.val.rev, by have h := hc i.val; linarith [i.property]⟩
    left_inv := fun i => by apply Subtype.ext; simp
    right_inv := fun i => by apply Subtype.ext; simp }
  exact Nat.card_congr e

#print axioms positionalEnergy_mirror
#print axioms ordered_minimizer_endpoint_multiplicities

run_cmd do
  for name in [``positionalEnergy_mirror, ``ordered_minimizer_reflection,
      ``ordered_minimizer_endpoint_multiplicities] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
