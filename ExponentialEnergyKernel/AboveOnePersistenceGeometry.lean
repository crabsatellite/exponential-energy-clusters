import ExponentialEnergyKernel.AboveOneAllMinima
import ExponentialEnergyKernel.ActualFaceBranchGeometry
import Mathlib.Analysis.Analytic.ChangeOrigin

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem above_one_unique_original_minimum_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1),
      ∃! x : Fin (N+1) → ℝ, feasible T x ∧
        ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y := by
  have hall := original_all_minima_eq_face_eventually_above_one hN hT
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), q ∈ Ioi 1 := self_mem_nhdsWithin
  filter_upwards [hall,hq1] with q hall hq1
  have hqt : 1 < q := hq1
  have hq : 0 < q := by linarith
  have hm := actualPowerMinimizer_spec N (le_of_lt hT) hq
  refine ⟨actualPowerMinimizer N T q,hm,?_⟩
  intro y hy
  exact (hall y hy.1 hy.2).trans (hall _ hm.1 hm.2).symm

/-- Exact equality of endpoint index sets preserves the actual multiplicities,
including threshold equality, rather than merely a count inequality. -/
theorem above_one_exact_endpoint_membership_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), ∀ j : Fin (N+1),
      (actualPowerMinimizer N T q j = 0 ↔ actualPowerMinimizer N T 1 j = 0) ∧
      (actualPowerMinimizer N T q j = T ↔ actualPowerMinimizer N T 1 j = T) := by
  have hface := actualPowerMinimizer_eq_analytic_face_eventually_above_one hN hT
  have hinside := (actualAnalyticFaceBranch_eventually_interior hN hT).filter_mono
    (show nhdsWithin (1 : ℝ) (Ioi 1) ≤ nhds 1 from nhdsWithin_le_nhds)
  filter_upwards [hface,hinside] with q hface hinside
  intro j
  rw [hface]
  unfold oldInteriorFaceConfiguration
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · rw [dif_pos hj]
    have hi := hinside (⟨j,hj⟩ : OldInteriorIndex N T)
    exact ⟨iff_of_false (ne_of_gt hi.1) (ne_of_gt hj.1),
      iff_of_false (ne_of_lt hi.2) (ne_of_lt hj.2)⟩
  · rw [dif_neg hj]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem above_one_original_reflection_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), ∀ j : Fin (N+1),
      actualPowerMinimizer N T q j+actualPowerMinimizer N T q j.rev = T := by
  have hall := original_all_minima_eq_face_eventually_above_one hN hT
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), q ∈ Ioi 1 := self_mem_nhdsWithin
  filter_upwards [hall,hq1] with q hall hq1
  have hqt : 1 < q := hq1
  have hq : 0 < q := by linarith
  have hm := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hmm : ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy q (mirror T (actualPowerMinimizer N T q)) ≤ positionalPowerEnergy q y := by
    intro y hy
    rw [positionalPowerEnergy_mirror]
    exact hm.2 y hy
  have he : mirror T (actualPowerMinimizer N T q) = actualPowerMinimizer N T q :=
    (hall _ (mirror_feasible hm.1) hmm).trans (hall _ hm.1 hm.2).symm
  intro j
  have hj := congrFun he j
  unfold mirror at hj
  linarith

theorem analytic_face_configuration_eventually_analytic {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1,
      AnalyticAt ℝ (fun t : ℝ => oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT t)) q := by
  have ha := (actualAnalyticFaceBranch_analyticAt hN hT).eventually_analyticAt
  filter_upwards [ha] with q hq
  apply AnalyticAt.pi
  intro j
  unfold oldInteriorFaceConfiguration
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj]
    exact ((ContinuousLinearMap.proj (R := ℝ) (⟨j,hj⟩ : OldInteriorIndex N T)).analyticAt
      (actualAnalyticFaceBranch hN hT q)).comp_of_eq hq rfl
  · simp only [dif_neg hj]
    exact analyticAt_const

#print axioms above_one_exact_endpoint_membership_eventually
#print axioms above_one_original_reflection_eventually

run_cmd do
  for name in [``above_one_unique_original_minimum_eventually,
      ``above_one_exact_endpoint_membership_eventually, ``above_one_original_reflection_eventually,
      ``analytic_face_configuration_eventually_analytic] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_PERSISTENCE_GEOMETRY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
