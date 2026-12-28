import ExponentialEnergyKernel.ActualFaceDifferentials
import ExponentialEnergyKernel.PositivePowerAnalytic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

/-- Every original coordinate on the fixed actual endpoint face is analytic in the old coordinates. -/
theorem oldInteriorFaceCoordinate_analyticAt (N : ℕ) (T : ℝ) (j : Fin (N+1))
    (z : ℝ×(OldInteriorIndex N T → ℝ)) :
    AnalyticAt ℝ (fun p : ℝ×(OldInteriorIndex N T → ℝ) => oldInteriorFaceConfiguration N T p.2 j) z := by
  classical
  unfold oldInteriorFaceConfiguration
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj]
    exact ((ContinuousLinearMap.proj (R := ℝ) (⟨j,hj⟩ : OldInteriorIndex N T)).analyticAt z.2).comp analyticAt_snd
  · simp only [dif_neg hj]
    exact analyticAt_const

theorem actualCritical_pair_positive_of_interior {N : ℕ} {T : ℝ} (hT : 0 < T)
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N)
    (hinterior :
      (0 < actualPowerMinimizer N T 1 p.1 ∧ actualPowerMinimizer N T 1 p.1 < T) ∨
      (0 < actualPowerMinimizer N T 1 p.2 ∧ actualPowerMinimizer N T 1 p.2 < T)) :
    0 < actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1 := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hij : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hle := h.1.2 (le_of_lt hij)
  apply sub_pos.mpr
  rcases hinterior with hi | hj
  · have hs := minimizer_interior_simple h.1 h.2 p.1 hi.1 hi.2
    exact lt_of_le_of_ne hle (Ne.symm (hs.2.2 p.2 (Ne.symm (ne_of_lt hij))))
  · have hs := minimizer_interior_simple h.1 h.2 p.2 hj.1 hj.2
    exact lt_of_le_of_ne hle (hs.2.2 p.1 (ne_of_lt hij))

/-- Original colliding critical pairs stay constant on this same original fixed endpoint face. -/
theorem oldInteriorFace_pair_zero_constant {N : ℕ} {T : ℝ} (hT : 0 < T)
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N)
    (hz : actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1 = 0)
    (y : OldInteriorIndex N T → ℝ) :
    oldInteriorFaceConfiguration N T y p.2-oldInteriorFaceConfiguration N T y p.1 = 0 := by
  have hi : ¬ (0 < actualPowerMinimizer N T 1 p.1 ∧ actualPowerMinimizer N T 1 p.1 < T) := by
    intro hi
    have hpos := actualCritical_pair_positive_of_interior hT hp (Or.inl hi)
    rw [hz] at hpos
    linarith
  have hj : ¬ (0 < actualPowerMinimizer N T 1 p.2 ∧ actualPowerMinimizer N T 1 p.2 < T) := by
    intro hj
    have hpos := actualCritical_pair_positive_of_interior hT hp (Or.inr hj)
    rw [hz] at hpos
    linarith
  unfold oldInteriorFaceConfiguration
  rw [dif_neg hj, dif_neg hi]
  exact hz

/-- Source face analyticity includes its pinned coincident pairs, treated as actual constants. -/
theorem actualOldInteriorFaceEnergy_analyticAt {N : ℕ} {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (fun z : ℝ×(OldInteriorIndex N T → ℝ) => oldInteriorFaceEnergy N T z.1 z.2)
      (1, actualOldInteriorCoordinates N T) := by
  classical
  unfold oldInteriorFaceEnergy positionalPowerEnergy
  apply Finset.analyticAt_fun_sum
  intro p hp
  let z : ℝ×(OldInteriorIndex N T → ℝ) := (1, actualOldInteriorCoordinates N T)
  have hdA := (oldInteriorFaceCoordinate_analyticAt N T p.2 z).sub (oldInteriorFaceCoordinate_analyticAt N T p.1 z)
  by_cases hd : 0 < actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1
  · have heval : 0 < oldInteriorFaceConfiguration N T z.2 p.2-oldInteriorFaceConfiguration N T z.2 p.1 := by
      dsimp [z]
      rw [oldInteriorFace_at_critical]
      exact hd
    have hpow := analyticAt_positive_rpow hdA (analyticAt_fst (p := z)) heval
    exact analyticAt_rexp.comp hpow.neg
  · have hz : actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1 = 0 := by
      have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
      have hnonneg := (feasible_pair_distance_mem h.1 hp).1
      exact le_antisymm (le_of_not_gt hd) hnonneg
    have ha : AnalyticAt ℝ (fun _z : ℝ×(OldInteriorIndex N T → ℝ) => (1 : ℝ)) z := analyticAt_const
    apply ha.congr
    have hpos : ∀ᶠ w : ℝ×(OldInteriorIndex N T → ℝ) in nhds z, 0 < w.1 :=
      (continuousAt_fst : ContinuousAt (fun w : ℝ×(OldInteriorIndex N T → ℝ) => w.1) z).tendsto.eventually
        (eventually_gt_nhds (by norm_num : (0 : ℝ) < z.1))
    filter_upwards [hpos] with w hw
    rw [oldInteriorFace_pair_zero_constant hT hp hz]
    unfold powerKernel
    rw [Real.zero_rpow (ne_of_gt hw), neg_zero, Real.exp_zero]

#print axioms actualOldInteriorFaceEnergy_analyticAt

run_cmd do
  for name in [``oldInteriorFaceCoordinate_analyticAt, ``actualCritical_pair_positive_of_interior,
      ``oldInteriorFace_pair_zero_constant, ``actualOldInteriorFaceEnergy_analyticAt] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_ANALYTIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
