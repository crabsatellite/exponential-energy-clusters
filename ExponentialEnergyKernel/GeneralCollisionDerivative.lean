import ExponentialEnergyKernel.GeneralForceIncidence

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- A linear motion of the original positions, used for the exact cluster split. -/
def positionVariation {N : ℕ} (x v : Fin (N+1) → ℝ) (t : ℝ) (k : Fin (N+1)) : ℝ :=
  x k+t*v k

theorem hasDerivAt_positionVariation_energy {N : ℕ} (x v : Fin (N+1) → ℝ) :
    HasDerivAt (fun t : ℝ => positionalEnergy (positionVariation x v t))
      (∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*(v p.1-v p.2)) 0 := by
  unfold positionalEnergy
  apply HasDerivAt.fun_sum
  intro p _
  have h₁ : HasDerivAt (fun t : ℝ => positionVariation x v t p.1) (v p.1) 0 := by
    simpa only [positionVariation, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v p.1)).const_add (x p.1)
  have h₂ : HasDerivAt (fun t : ℝ => positionVariation x v t p.2) (v p.2) 0 := by
    simpa only [positionVariation, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v p.2)).const_add (x p.2)
  simpa only [positionVariation, Pi.sub_apply, Pi.neg_apply, zero_mul, add_zero, neg_sub]
    using (h₂.sub h₁).neg.exp

/-- The source moves the first cluster point left and its last point right. -/
def clusterSplit {N : ℕ} (x : Fin (N+1) → ℝ) (a b : Fin (N+1)) (t : ℝ)
    (k : Fin (N+1)) : ℝ :=
  positionVariation x (fun k => (if k = b then 1 else 0)-(if k = a then 1 else 0)) t k

theorem clusterSplit_zero {N : ℕ} (x : Fin (N+1) → ℝ) (a b : Fin (N+1)) :
    clusterSplit x a b 0 = x := by
  funext k
  simp [clusterSplit, positionVariation]

theorem clusterSplit_derivative_coefficient {N : ℕ} (x : Fin (N+1) → ℝ) (a b : Fin (N+1)) :
    (∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
      (((if p.1 = b then 1 else 0)-(if p.1 = a then 1 else 0))-
       ((if p.2 = b then 1 else 0)-(if p.2 = a then 1 else 0)))) =
      (rightForce x b-leftForce x b)-(rightForce x a-leftForce x a) := by
  rw [← point_gradient_pairing, ← point_gradient_pairing, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The actual signed finite energy derivative for the two-point splitting path. -/
theorem hasDerivAt_clusterSplit_energy {N : ℕ} (x : Fin (N+1) → ℝ) (a b : Fin (N+1)) :
    HasDerivAt (fun t : ℝ => positionalEnergy (clusterSplit x a b t))
      ((rightForce x b-leftForce x b)-(rightForce x a-leftForce x a)) 0 := by
  simpa only [clusterSplit, clusterSplit_derivative_coefficient] using
    hasDerivAt_positionVariation_energy x
      (fun k => (if k = b then (1 : ℝ) else 0)-(if k = a then 1 else 0))

/-- Equal positions have identical external terms; the internal terms increase the left force. -/
theorem leftForce_strict_collision {N : ℕ} (x : Fin (N+1) → ℝ)
    {a b : Fin (N+1)} (hab : a < b) (heq : x a = x b) : leftForce x a < leftForce x b := by
  unfold leftForce
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j < a
    · have hjb := lt_trans hj hab
      simp [hj, hjb, heq]
    · simp only [if_neg hj]
      split_ifs <;> positivity
  · refine ⟨a, Finset.mem_univ _, ?_⟩
    simp [hab, heq]

/-- The same cancellation makes the right force strictly decrease across the cluster. -/
theorem rightForce_strict_collision {N : ℕ} (x : Fin (N+1) → ℝ)
    {a b : Fin (N+1)} (hab : a < b) (heq : x a = x b) : rightForce x b < rightForce x a := by
  unfold rightForce
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : b < j
    · have hja := lt_trans hab hj
      simp [hj, hja, heq]
    · simp only [if_neg hj]
      split_ifs <;> positivity
  · refine ⟨b, Finset.mem_univ _, ?_⟩
    simp [hab, heq]

/-- The manuscript's splitting variation has a strictly negative linear energy term. -/
theorem clusterSplit_derivative_negative {N : ℕ} (x : Fin (N+1) → ℝ)
    {a b : Fin (N+1)} (hab : a < b) (heq : x a = x b) :
    (rightForce x b-leftForce x b)-(rightForce x a-leftForce x a) < 0 := by
  have hl := leftForce_strict_collision x hab heq
  have hr := rightForce_strict_collision x hab heq
  linarith

#print axioms hasDerivAt_clusterSplit_energy
#print axioms clusterSplit_derivative_negative

run_cmd do
  for name in [``hasDerivAt_clusterSplit_energy, ``leftForce_strict_collision,
      ``rightForce_strict_collision, ``clusterSplit_derivative_negative] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
