import ExponentialEnergyKernel.GeneralPointForces

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Original two force recursions give the common force on any actual stationary original block. -/
theorem source_balanced_block_common_force {N : ℕ} (x : Fin (N+1) → ℝ) :
    ∀ j i : Fin (N+1), i ≤ j →
      (∀ k : Fin (N+1), i ≤ k → k ≤ j → leftForce x k = rightForce x k) →
      leftForce x i = leftForce x j := by
  intro j
  refine Fin.induction ?_ ?_ j
  · intro i hi _
    have heq : i = 0 := le_antisymm hi (Fin.zero_le i)
    subst i
    rfl
  · intro r ih i hij hb
    by_cases hieq : i = r.succ
    · subst i
      rfl
    · have hic : i ≤ r.castSucc := by
        change i.val ≤ r.val
        have hijv : i.val ≤ r.val+1 := hij
        have hine : i.val ≠ r.val+1 := by intro he; apply hieq; exact Fin.ext he
        omega
      have hnext : r.castSucc ≤ r.succ := by change r.val ≤ r.val+1; omega
      have hprev := ih i hic (fun k hik hkr => hb k hik (hkr.trans hnext))
      have hstep := balanced_consecutive_forces_equal x r (hb _ hic hnext) (hb _ hij le_rfl)
      exact hprev.trans hstep.symm

/-- Exact source logarithmic spacing telescope, without a full-minimum premise on pinned outer points. -/
theorem source_balanced_block_position_formula {N : ℕ} (x : Fin (N+1) → ℝ) :
    ∀ j i : Fin (N+1), i ≤ j →
      (∀ k : Fin (N+1), i ≤ k → k ≤ j → leftForce x k = rightForce x k) →
      0 < leftForce x i →
      x j = x i+((j.val-i.val : ℕ) : ℝ)*Real.log (1+1/leftForce x i) := by
  intro j
  refine Fin.induction ?_ ?_ j
  · intro i hi _ _
    have heq : i = 0 := le_antisymm hi (Fin.zero_le i)
    subst i
    simp
  · intro r ih i hij hb hu
    by_cases hieq : i = r.succ
    · rw [← hieq]
      simp
    · have hic : i ≤ r.castSucc := by
        change i.val ≤ r.val
        have hijv : i.val ≤ r.val+1 := hij
        have hine : i.val ≠ r.val+1 := by intro he; apply hieq; exact Fin.ext he
        omega
      have hnext : r.castSucc ≤ r.succ := by change r.val ≤ r.val+1; omega
      have hbprev : ∀ k : Fin (N+1), i ≤ k → k ≤ r.castSucc → leftForce x k = rightForce x k :=
        fun k hik hkr => hb k hik (hkr.trans hnext)
      have hprev := ih i hic hbprev hu
      have hf := source_balanced_block_common_force x r.castSucc i hic hbprev
      have huprev : 0 < leftForce x r.castSucc := by rw [← hf]; exact hu
      have hgap := balanced_consecutive_spacing x r (hb _ hic hnext) (hb _ hij le_rfl) huprev
      rw [← hf] at hgap
      have hnat : r.succ.val-i.val = (r.castSucc.val-i.val)+1 := by
        change r.val+1-i.val = (r.val-i.val)+1
        have hiv : i.val ≤ r.val := hic
        omega
      rw [hnat,Nat.cast_add,Nat.cast_one]
      linarith

#print axioms source_balanced_block_position_formula

run_cmd do
  for name in [``source_balanced_block_common_force, ``source_balanced_block_position_formula] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_BALANCED_BLOCK_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
