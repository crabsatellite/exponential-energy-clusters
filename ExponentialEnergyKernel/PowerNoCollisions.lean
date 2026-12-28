import ExponentialEnergyKernel.PowerCollisionDominance
import ExponentialEnergyKernel.PowerPositionalMinimum
import ExponentialEnergyKernel.GeneralKKTNecessary

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The exact source move is feasible and strictly improves any putative zero-gap minimum. -/
theorem subcritical_gap_minimizer_positive {N : ℕ} {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) {g : Fin N → ℝ} (hg : simplex T g)
    (hmin : ∀ y : Fin N → ℝ, simplex T y → gapPowerEnergy q g ≤ gapPowerEnergy q y) :
    ∀ r, 0 < g r := by
  intro r
  by_contra hnot
  have hr : g r = 0 := le_antisymm (le_of_not_gt hnot) (hg.1 r)
  obtain ⟨s, hs⟩ := simplex_has_positive_gap hg hT
  have hdecrease := zero_gap_transfer_eventually_decreases hq hq1 hg.1 r s hr hs
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < g s :=
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hdec, ht, hts⟩ := (hdecrease.and (hpos.and hsmall)).exists
  have hfeasible := transfer_simplex hg r s (le_of_lt ht) (le_of_lt hts)
  exact (not_lt_of_ge (hmin (transfer g r s t) hfeasible)) hdec

/-- Every original pair is distinct for an actual q<1 ordered minimizer. -/
theorem positionalPower_minimizer_strictMono {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hq1 : q < 1) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) :
    StrictMono x := by
  obtain ⟨hl, hr⟩ := positionalPower_minimizer_full_span hN hq hx hmin
  have hg := adjacent_simplex hx hl hr
  have hgapmin : ∀ g : Fin N → ℝ, simplex T g →
      gapPowerEnergy q (adjacent x) ≤ gapPowerEnergy q g := by
    intro g hgap
    rw [gapPowerEnergy_adjacent, ← gapPowerEnergy_positions]
    exact hmin _ (positions_feasible hgap)
  have hpositive := subcritical_gap_minimizer_positive hT hq hq1 hg hgapmin
  apply Fin.strictMono_iff_lt_succ.mpr
  intro r
  exact sub_pos.mp (hpositive r)

#print axioms positionalPower_minimizer_strictMono

run_cmd do
  for name in [``subcritical_gap_minimizer_positive, ``positionalPower_minimizer_strictMono] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_NO_COLLISIONS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
