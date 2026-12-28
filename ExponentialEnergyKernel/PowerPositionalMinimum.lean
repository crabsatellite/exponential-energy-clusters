import ExponentialEnergyKernel.PowerGapConvexity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set

theorem continuous_positionalPowerEnergy {N : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    Continuous (@positionalPowerEnergy N q) := by
  unfold positionalPowerEnergy
  apply continuous_finset_sum
  intro p _
  exact (continuous_powerKernel hq).comp ((continuous_apply p.2).sub (continuous_apply p.1))

/-- Compactness produces minima on the exact original ordered point carrier for every q>0. -/
theorem exists_positionalPower_minimizer {N : ℕ} {T q : ℝ} (hT : 0 ≤ T) (hq : 0 < q) :
    ∃ x : Fin (N+1) → ℝ, feasible T x ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y := by
  have hn : ({x : Fin (N+1) → ℝ | feasible T x} : Set (Fin (N+1) → ℝ)).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    exact ⟨fun _ => ⟨le_rfl, hT⟩, fun _ _ _ => le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_feasible (N := N) T).exists_isMinOn hn
    (continuous_positionalPowerEnergy (le_of_lt hq)).continuousOn
  exact ⟨x, hx, fun y hy => hmin hy⟩

theorem power_spanReduced_pair_distance {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    x p.2-x p.1 ≤ spanReduced T x p.2-spanReduced T x p.1 := by
  have hij : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hi : p.1 ≠ Fin.last N := by
    intro hi
    rw [hi] at hij
    exact (not_lt_of_ge (Fin.le_last p.2)) hij
  by_cases hj : p.2 = Fin.last N
  · rw [hj, spanReduced_last]
    simp only [spanReduced, if_neg hi]
    linarith [(hx.1 (Fin.last N)).2, (hx.1 0).1]
  · simp only [spanReduced, if_neg hi, if_neg hj]
    ring_nf
    exact le_rfl

theorem power_spanReduced_pair_bound {N : ℕ} {T q : ℝ} (hq : 0 < q) {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    powerKernel q (spanReduced T x p.2-spanReduced T x p.1) ≤ powerKernel q (x p.2-x p.1) := by
  have hij : p.1 ≤ p.2 := le_of_lt (Finset.mem_filter.mp hp).2
  have hold : 0 ≤ x p.2-x p.1 := sub_nonneg.mpr (hx.2 hij)
  have hdist := power_spanReduced_pair_distance hx hp
  exact (powerKernel_strictAntiOn hq).antitoneOn hold (hold.trans hdist) hdist

/-- Actual source q>0 minima span the entire original interval, including repeated points. -/
theorem positionalPower_minimizer_full_span {N : ℕ} (hN : 0 < N) {T q : ℝ} (hq : 0 < q)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) :
    x 0 = 0 ∧ x (Fin.last N) = T := by
  have hminred := hmin (spanReduced T x) (spanReduced_feasible hx)
  have hspan : x (Fin.last N)-x 0 = T := by
    by_contra hne
    have hspanlt : x (Fin.last N)-x 0 < T := by
      have hspanle : x (Fin.last N)-x 0 ≤ T := by linarith [(hx.1 (Fin.last N)).2, (hx.1 0).1]
      exact lt_of_le_of_ne hspanle hne
    have hp : ((0 : Fin (N+1)), Fin.last N) ∈ pairs N := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 0 < N
      exact hN
    have hstrict : powerKernel q (spanReduced T x (Fin.last N)-spanReduced T x 0) <
        powerKernel q (x (Fin.last N)-x 0) := by
      rw [spanReduced_last, spanReduced_zero hN, sub_zero]
      exact powerKernel_strictAntiOn hq (sub_nonneg.mpr (hx.2 (Fin.zero_le _)))
        (le_trans (hx.1 0).1 (hx.1 0).2) hspanlt
    have hs := Finset.sum_lt_sum (fun p hp => power_spanReduced_pair_bound hq hx hp)
      ⟨((0 : Fin (N+1)), Fin.last N), hp, hstrict⟩
    exact (not_lt_of_ge hminred) hs
  constructor <;> linarith [(hx.1 (Fin.last N)).2, (hx.1 0).1]

/-- The source gap argument now proves uniqueness for the actual q<=1 positional minimizer. -/
theorem positionalPower_minimizer_unique {N : ℕ} (hN : 0 < N) {T q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {x y : Fin (N+1) → ℝ} (hx : feasible T x) (hy : feasible T y)
    (hmx : ∀ z : Fin (N+1) → ℝ, feasible T z → positionalPowerEnergy q x ≤ positionalPowerEnergy q z)
    (hmy : ∀ z : Fin (N+1) → ℝ, feasible T z → positionalPowerEnergy q y ≤ positionalPowerEnergy q z) :
    x = y := by
  obtain ⟨hxl, hxr⟩ := positionalPower_minimizer_full_span hN hq hx hmx
  obtain ⟨hyl, hyr⟩ := positionalPower_minimizer_full_span hN hq hy hmy
  have hg := adjacent_simplex hx hxl hxr
  have hh := adjacent_simplex hy hyl hyr
  have hmg : ∀ g : Fin N → ℝ, simplex T g → gapPowerEnergy q (adjacent x) ≤ gapPowerEnergy q g := by
    intro g hgap
    rw [gapPowerEnergy_adjacent, ← gapPowerEnergy_positions]
    exact hmx _ (positions_feasible hgap)
  have hmh : ∀ g : Fin N → ℝ, simplex T g → gapPowerEnergy q (adjacent y) ≤ gapPowerEnergy q g := by
    intro g hgap
    rw [gapPowerEnergy_adjacent, ← gapPowerEnergy_positions]
    exact hmy _ (positions_feasible hgap)
  have hgap := gapPower_minimizer_unique hq hq1 hg hh hmg hmh
  funext i
  have hxp := positions_adjacent_map x i
  have hyp := positions_adjacent_map y i
  rw [hgap, hxl, sub_zero] at hxp
  rw [hyl, sub_zero] at hyp
  exact hxp.symm.trans hyp

theorem exists_unique_positionalPower_minimizer {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 ≤ T) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃! x : Fin (N+1) → ℝ, feasible T x ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y := by
  obtain ⟨x, hx, hmin⟩ := exists_positionalPower_minimizer hT hq
  refine ⟨x, ⟨hx, hmin⟩, ?_⟩
  intro y hy
  exact positionalPower_minimizer_unique hN hq hq1 hy.1 hx hy.2 hmin

#print axioms exists_unique_positionalPower_minimizer

run_cmd do
  for name in [``continuous_positionalPowerEnergy, ``exists_positionalPower_minimizer,
      ``power_spanReduced_pair_distance, ``power_spanReduced_pair_bound, ``positionalPower_minimizer_full_span,
      ``positionalPower_minimizer_unique, ``exists_unique_positionalPower_minimizer] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_POSITIONAL_MINIMUM_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
