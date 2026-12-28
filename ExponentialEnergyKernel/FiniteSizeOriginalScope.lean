import ExponentialEnergyKernel.FiniteSizePaper

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

theorem positionalEnergy_one_point (x : Fin 1 → ℝ) : positionalEnergy x = 0 := by
  have hp : pairs 0 = ∅ := by
    ext p
    have hi : p.1 = 0 := by
      apply Fin.ext
      have h := p.1.isLt
      change p.1.val = 0
      omega
    have hj : p.2 = 0 := by
      apply Fin.ext
      have h := p.2.isLt
      change p.2.val = 0
      omega
    simp [pairs,hi,hj]
  change (∑ p ∈ pairs 0, Real.exp (-(x p.2-x p.1))) = 0
  rw [hp]
  simp

/-- The literal source sequences start at n>=2 (N>0). The excluded N=0
prefix is filled only to consume the existing total-N endpoint, then removed
by a proved eventual equality; no extra source-sequence hypothesis is added. -/
theorem finite_size_original_positive_family {T : ℝ} (hT : 0 < T)
    (x : ∀ N : ℕ, Fin (N+1) → ℝ)
    (hx : ∀ N : ℕ, 0 < N → feasible T (x N))
    (hmin : ∀ N : ℕ, 0 < N → ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalEnergy (x N) ≤ positionalEnergy y) :
    Tendsto (fun N => empiricalProbability (x N)) atTop (nhds (equilibriumProbability T hT)) ∧
      Tendsto (fun N => wassersteinOne (empiricalMeasure (x N)) (equilibriumMeasure T)) atTop (nhds 0) := by
  let X : ∀ N : ℕ, Fin (N+1) → ℝ := fun N =>
    if N = 0 then fun _ => 0 else x N
  have hX : ∀ N : ℕ, feasible T (X N) := by
    intro N
    by_cases hN : N = 0
    · dsimp [X]
      rw [if_pos hN]
      exact ⟨fun _ => ⟨le_rfl,le_of_lt hT⟩,fun _ _ _ => le_rfl⟩
    · dsimp [X]
      rw [if_neg hN]
      exact hx N (Nat.pos_of_ne_zero hN)
  have hMX : ∀ N : ℕ, ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalEnergy (X N) ≤ positionalEnergy y := by
    intro N y hy
    by_cases hN : N = 0
    · subst N
      rw [positionalEnergy_one_point,positionalEnergy_one_point]
    · dsimp [X]
      rw [if_neg hN]
      exact hmin N (Nat.pos_of_ne_zero hN) y hy
  have hlimits := (finite_size_paper hT).2 X hX hMX
  have heq : ∀ᶠ N : ℕ in atTop, X N = x N := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    dsimp [X]
    rw [if_neg (Nat.ne_of_gt hN)]
  constructor
  · exact hlimits.1.congr' (heq.mono (fun _ h => congrArg empiricalProbability h))
  · exact hlimits.2.congr' (heq.mono (fun _ h => congrArg
      (fun a => wassersteinOne (empiricalMeasure a) (equilibriumMeasure T)) h))

#print axioms finite_size_original_positive_family

run_cmd do
  for name in [``positionalEnergy_one_point, ``finite_size_original_positive_family] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "FINITE_SIZE_ORIGINAL_SCOPE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
