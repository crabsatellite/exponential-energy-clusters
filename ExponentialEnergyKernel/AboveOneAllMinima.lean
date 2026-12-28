import ExponentialEnergyKernel.AboveOneLocalMinimum

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Uniform compact localization consumes the local source comparison for all
global minima. This is the missing universal uniqueness boundary, not merely
the selected minimizer's persistence. -/
theorem original_all_minima_eq_face_eventually_above_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ a : Fin (N+1) → ℝ, feasible T a → positionalPowerEnergy q x ≤ positionalPowerEnergy q a) →
      x = oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) := by
  let L : Set (ℝ×(Fin (N+1) → ℝ)) := {w | 1 < w.1 → feasible T w.2 →
    (∀ a : Fin (N+1) → ℝ, feasible T a → positionalPowerEnergy w.1 w.2 ≤ positionalPowerEnergy w.1 a) →
      w.2 = oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT w.1)}
  have hlocal : L ∈ nhds ((1 : ℝ),actualPowerMinimizer N T 1) :=
    original_minimum_near_critical_eq_face hN hT
  obtain ⟨s,hs,t,ht,hprod⟩ := mem_nhds_prod_iff.mp hlocal
  have hall := (positionalPower_all_minima_eventually_near_critical hN hT ht).filter_mono
    (show nhdsWithin (1 : ℝ) (Ioi 1) ≤ nhds 1 from nhdsWithin_le_nhds)
  have hqs : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), q ∈ s :=
    (show ∀ᶠ q : ℝ in nhds 1, q ∈ s from hs).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), q ∈ Ioi 1 := self_mem_nhdsWithin
  filter_upwards [hall,hqs,hq1] with q hall hqs hq1
  intro x hx hm
  have hhere : (q,x) ∈ L := hprod (show (q,x) ∈ s ×ˢ t from ⟨hqs,hall x hx hm⟩)
  exact hhere (show 1 < q from hq1) hx hm

#print axioms original_all_minima_eq_face_eventually_above_one

run_cmd do
  for name in [``original_all_minima_eq_face_eventually_above_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_ALL_MINIMA_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
