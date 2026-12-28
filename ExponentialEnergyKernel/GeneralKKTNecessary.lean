import ExponentialEnergyKernel.GeneralTransfer
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Finset

/-- The source's one-sided transfer forces every cut below a positive donor cut. -/
theorem force_le_positive_cut_of_minimizer {N : ℕ} {T : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g)
    (hmin : ∀ h : Fin N → ℝ, simplex T h → energy g ≤ energy h)
    (s : Fin N) (hs : 0 < g s) (r : Fin N) : force g r ≤ force g s := by
  have hpath : IsMinOn (fun t : ℝ => energy (transfer g r s t)) (Icc 0 (g s)) 0 := by
    intro t ht
    simpa only [transfer_zero] using hmin (transfer g r s t)
      (transfer_simplex hg r s ht.1 ht.2)
  have htangent : g s ∈ posTangentConeAt (Icc 0 (g s)) (0 : ℝ) := by
    have ht := sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ (0 : ℝ) (g s) ⊆ Icc 0 (g s) by
        rw [segment_eq_Icc (le_of_lt hs)])
    simpa only [sub_zero] using ht
  have hnonneg := hpath.localize.hasFDerivWithinAt_nonneg
    (hasDerivAt_transfer_energy g r s).hasFDerivAt.hasFDerivWithinAt htangent
  change 0 ≤ g s*(force g s-force g r) at hnonneg
  have hdiff : 0 ≤ force g s-force g r := (mul_nonneg_iff_of_pos_left hs).mp hnonneg
  linarith

/-- At positive span some actual gap is positive. -/
theorem simplex_has_positive_gap {N : ℕ} {T : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g) (hT : 0 < T) : ∃ s, 0 < g s := by
  by_contra hno
  have hz : ∀ r, g r = 0 := by
    intro r
    have hn : ¬ 0 < g r := fun h => hno ⟨r, h⟩
    exact le_antisymm (le_of_not_gt hn) (hg.1 r)
  have hsum : (∑ r, g r) = 0 := by simp [hz]
  rw [hg.2] at hsum
  linarith

/-- Equation (2.9), necessary direction, produced from actual minimum inequalities. -/
theorem minimizer_has_kkt {N : ℕ} {T : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g) (hT : 0 < T)
    (hmin : ∀ h : Fin N → ℝ, simplex T h → energy g ≤ energy h) :
    ∃ Λ : ℝ, kkt g Λ := by
  obtain ⟨s, hs⟩ := simplex_has_positive_gap hg hT
  refine ⟨force g s, ?_⟩
  intro r
  have hle := force_le_positive_cut_of_minimizer hg hmin s hs r
  refine ⟨hle, ?_⟩
  intro hr
  exact le_antisymm hle (force_le_positive_cut_of_minimizer hg hmin r hr s)

/-- Necessary and sufficient cut-force conditions, on the original gap simplex. -/
theorem kkt_iff_global_minimum {N : ℕ} {T : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g) (hT : 0 < T) :
    (∃ Λ : ℝ, kkt g Λ) ↔
      ∀ h : Fin N → ℝ, simplex T h → energy g ≤ energy h := by
  constructor
  · rintro ⟨Λ, hk⟩
    exact kkt_global_minimum hg hk
  · exact minimizer_has_kkt hg hT

/-- Necessary conditions are consumed on actual original positional minimizers. -/
theorem ordered_minimizer_has_kkt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    ∃ Λ : ℝ, kkt (adjacent x) Λ := by
  obtain ⟨hleft, hright⟩ := minimizer_full_span hN hx hmin
  have hg := adjacent_simplex hx hleft hright
  apply minimizer_has_kkt hg hT
  intro g hgs
  rw [energy_adjacent, ← energy_positions]
  exact hmin _ (positions_feasible hgs)

/-- Compactness and the transfer proof produce an actual ordered KKT minimizer. -/
theorem exists_ordered_kkt_minimizer {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ x : Fin (N+1) → ℝ, feasible T x ∧ x 0 = 0 ∧ x (Fin.last N) = T ∧
      (∃ Λ : ℝ, kkt (adjacent x) Λ) ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y := by
  obtain ⟨x, hx, hleft, hright, hmin⟩ := exists_full_span_minimizer hN (le_of_lt hT)
  exact ⟨x, hx, hleft, hright, ordered_minimizer_has_kkt hN hT hx hmin, hmin⟩

#print axioms minimizer_has_kkt
#print axioms exists_ordered_kkt_minimizer

run_cmd do
  for name in [``force_le_positive_cut_of_minimizer, ``minimizer_has_kkt,
      ``kkt_iff_global_minimum, ``ordered_minimizer_has_kkt, ``exists_ordered_kkt_minimizer] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
