import ExponentialEnergyKernel.GeneralSpanReduction
import ExponentialEnergyKernel.GeneralRigidity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Equality in full-span reduction forces both actual outer endpoints. -/
theorem positional_span_reduction_eq_iff {N : ℕ} (hN : 0 < N)
    {T : ℝ} {x : Fin (N+1) → ℝ} (hx : feasible T x) :
    positionalEnergy (spanReduced T x) = positionalEnergy x ↔
      x 0 = 0 ∧ x (Fin.last N) = T := by
  constructor
  · intro heq
    let savings := fun p : Fin (N+1) × Fin (N+1) =>
      Real.exp (-(x p.2-x p.1)) -
        Real.exp (-(spanReduced T x p.2-spanReduced T x p.1))
    have hsum : (∑ p ∈ pairs N, savings p) = 0 := by
      dsimp [savings]
      rw [Finset.sum_sub_distrib]
      change positionalEnergy x-positionalEnergy (spanReduced T x) = 0
      rw [heq]
      ring
    have hevery := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (hp : p ∈ pairs N) => sub_nonneg.mpr (spanReduced_pair_bound hx hp))).mp hsum
    have hp : ((0 : Fin (N+1)), Fin.last N) ∈ pairs N := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 0 < N
      exact hN
    have hs := hevery _ hp
    change Real.exp (-(x (Fin.last N)-x 0)) -
      Real.exp (-(spanReduced T x (Fin.last N)-spanReduced T x 0)) = 0 at hs
    rw [spanReduced_last, spanReduced_zero hN] at hs
    have hexp : Real.exp (-(x (Fin.last N)-x 0)) = Real.exp (-(T-0)) := by
      linarith
    have hspan := Real.exp_injective hexp
    have hzero := (hx.1 0).1
    have hlast := (hx.1 (Fin.last N)).2
    constructor <;> linarith
  · rintro ⟨hleft, hright⟩
    have he : spanReduced T x = x := by
      funext i
      unfold spanReduced
      split_ifs with hi
      · subst i
        exact hright.symm
      · rw [hleft, sub_zero]
    rw [he]

/-- The general KKT certificate yields the unique original positional minimum. -/
theorem kkt_positional_unique_minimum {N : ℕ} (hN : 0 < N)
    {T Λ : ℝ} {g : Fin N → ℝ} (hg : simplex T g) (hk : kkt g Λ) :
    ∀ x : Fin (N+1) → ℝ, feasible T x →
      (positionalEnergy x = positionalEnergy (positions g) ↔ x = positions g) := by
  intro x hx
  constructor
  · intro heq
    have hlo := kkt_positional_minimum_full_span hg hk (spanReduced_feasible hx)
      (spanReduced_zero hN T x) (spanReduced_last T x)
    have hhi := positional_span_reduction hx
    have hspanenergy : positionalEnergy (spanReduced T x) = positionalEnergy x := by
      linarith
    obtain ⟨hleft, hright⟩ := (positional_span_reduction_eq_iff hN hx).mp hspanenergy
    have hxg := adjacent_simplex hx hleft hright
    have hgapenergy : energy (adjacent x) = energy g := by
      rw [energy_adjacent, ← energy_positions, heq]
    have hgap := (kkt_unique_minimum hg hk (adjacent x) hxg).mp hgapenergy
    funext i
    have hpositions := positions_adjacent_map x i
    rw [hgap, hleft, sub_zero] at hpositions
    exact hpositions.symm
  · intro heq
    subst x
    rfl

/-- A paper-facing producer packages feasibility, global minimality and uniqueness. -/
theorem kkt_ordered_configuration_certificate {N : ℕ} (hN : 0 < N)
    {T Λ : ℝ} {g : Fin N → ℝ} (hg : simplex T g) (hk : kkt g Λ) :
    feasible T (positions g) ∧
      (∀ x : Fin (N+1) → ℝ, feasible T x →
        positionalEnergy (positions g) ≤ positionalEnergy x) ∧
      (∀ x : Fin (N+1) → ℝ, feasible T x →
        (positionalEnergy x = positionalEnergy (positions g) ↔ x = positions g)) := by
  exact ⟨positions_feasible hg, kkt_positional_global_minimum hN hg hk,
    kkt_positional_unique_minimum hN hg hk⟩

#print axioms positional_span_reduction_eq_iff
#print axioms kkt_ordered_configuration_certificate

run_cmd do
  for name in [``positional_span_reduction_eq_iff, ``kkt_positional_unique_minimum,
      ``kkt_ordered_configuration_certificate] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
