import ExponentialEnergyKernel.AboveOnePersistenceGeometry
import Mathlib.Topology.Order.LeftRightNhds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Complete literal Theorem 6.1, with n=N+1: one positive q interval for all
original global minima, exact unchanged endpoint multiplicities, simple old
interior points, reflection, and real analyticity of the actual configuration.
No threshold, p=0, n=2, or empty free-displacement case is excluded. -/
theorem persistence_paper {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 1 < q → q < 1+η →
      (∃! x : Fin (N+1) → ℝ, feasible T x ∧
        ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) ∧
      (∀ j : Fin (N+1),
        (actualPowerMinimizer N T q j = 0 ↔ actualPowerMinimizer N T 1 j = 0) ∧
        (actualPowerMinimizer N T q j = T ↔ actualPowerMinimizer N T 1 j = T)) ∧
      (∀ k : OldInteriorIndex N T, simpleInterior T (actualPowerMinimizer N T q) k.val) ∧
      (∀ j : Fin (N+1), actualPowerMinimizer N T q j+actualPowerMinimizer N T q j.rev = T) ∧
      AnalyticAt ℝ (actualPowerMinimizer N T) q := by
  let P : ℝ → Prop := fun q =>
    (∃! x : Fin (N+1) → ℝ, feasible T x ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) ∧
    (∀ j : Fin (N+1),
      (actualPowerMinimizer N T q j = 0 ↔ actualPowerMinimizer N T 1 j = 0) ∧
      (actualPowerMinimizer N T q j = T ↔ actualPowerMinimizer N T 1 j = T)) ∧
    (∀ k : OldInteriorIndex N T, simpleInterior T (actualPowerMinimizer N T q) k.val) ∧
    (∀ j : Fin (N+1), actualPowerMinimizer N T q j+actualPowerMinimizer N T q j.rev = T) ∧
    (actualPowerMinimizer N T q = oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q)) ∧
    AnalyticAt ℝ (fun t : ℝ => oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT t)) q
  have hwithin : nhdsWithin (1 : ℝ) (Ioi 1) ≤ nhds 1 := nhdsWithin_le_nhds
  have hunique := above_one_unique_original_minimum_eventually hN hT
  have hends := above_one_exact_endpoint_membership_eventually hN hT
  have hsimple := (actualMinimum_oldInterior_simple_eventually_above_one hN hT).filter_mono hwithin
  have hsym := above_one_original_reflection_eventually hN hT
  have hface := actualPowerMinimizer_eq_analytic_face_eventually_above_one hN hT
  have ha := (analytic_face_configuration_eventually_analytic hN hT).filter_mono hwithin
  have hP : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), P q := by
    filter_upwards [hunique,hends,hsimple,hsym,hface,ha] with q hu he hs hr hf ha
    exact ⟨hu,he,hs,hr,hf,ha⟩
  obtain ⟨b,hb,hcover⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {q : ℝ | P q} ∈ nhdsWithin 1 (Ioi 1) from hP)
  have hb1 : 1 < b := hb
  refine ⟨b-1,sub_pos.mpr hb1,?_⟩
  intro q hq hqη
  have hqb : q < b := by linarith
  have hqmem : q ∈ Ioo (1 : ℝ) b := ⟨hq,hqb⟩
  have h : P q := hcover hqmem
  have heq : (fun t : ℝ => oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT t))
      =ᶠ[nhds q] actualPowerMinimizer N T := by
    have hneigh : Ioo (1 : ℝ) b ∈ nhds q := isOpen_Ioo.mem_nhds hqmem
    filter_upwards [hneigh] with t ht
    exact (hcover ht).2.2.2.2.1.symm
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.congr heq⟩

#print axioms persistence_paper

run_cmd do
  for name in [``persistence_paper] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PERSISTENCE_PAPER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
