import ExponentialEnergyKernel.GeneralNoInteriorCollisions

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source's single common force throughout the actual simple interior block. -/
theorem minimizer_interior_common_force {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    ∀ j i : Fin (N+1), i ≤ j → 0 < x i → x j < T → leftForce x i = leftForce x j := by
  intro j
  refine Fin.induction ?_ ?_ j
  · intro i hi _ _
    have heq : i = 0 := le_antisymm hi (Fin.zero_le i)
    subst i
    rfl
  · intro r ih i hij hi0 hjT
    by_cases hieq : i = r.succ
    · subst i
      rfl
    · have hic : i ≤ r.castSucc := by
        change i.val ≤ r.val
        change i.val ≤ r.val+1 at hij
        have hn : i.val ≠ r.val+1 := by
          intro h
          apply hieq
          apply Fin.ext
          exact h
        omega
      have horder := hx.2 hic
      have hnext : r.castSucc ≤ r.succ := by change r.val ≤ r.val+1; omega
      have hnorder := hx.2 hnext
      have hc0 : 0 < x r.castSucc := lt_of_lt_of_le hi0 horder
      have hcT : x r.castSucc < T := lt_of_le_of_lt hnorder hjT
      have hs0 : 0 < x r.succ := lt_of_lt_of_le hc0 hnorder
      have heq := balanced_consecutive_forces_equal x r
        (minimizer_interior_force_balance hx hmin r.castSucc hc0 hcT)
        (minimizer_interior_force_balance hx hmin r.succ hs0 hjT)
      exact (ih i hic hi0 hcT).trans heq.symm

/-- All actual gaps between interior points have the same length. -/
theorem minimizer_interior_uniform_spacing {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (r s : Fin N) (hr0 : 0 < x r.castSucc) (hrT : x r.succ < T)
    (hs0 : 0 < x s.castSucc) (hsT : x s.succ < T) :
    x r.succ-x r.castSucc = x s.succ-x s.castSucc := by
  have hrnext : r.castSucc ≤ r.succ := by change r.val ≤ r.val+1; omega
  have hsnext : s.castSucc ≤ s.succ := by change s.val ≤ s.val+1; omega
  have hrcT : x r.castSucc < T := lt_of_le_of_lt (hx.2 hrnext) hrT
  have hscT : x s.castSucc < T := lt_of_le_of_lt (hx.2 hsnext) hsT
  have hforce : leftForce x r.castSucc = leftForce x s.castSucc := by
    by_cases hrs : r.castSucc ≤ s.castSucc
    · exact minimizer_interior_common_force hx hmin s.castSucc r.castSucc hrs hr0 hscT
    · exact (minimizer_interior_common_force hx hmin r.castSucc s.castSucc
        (le_of_not_ge hrs) hs0 hrcT).symm
  rw [minimizer_interior_spacing hN hx hmin r hr0 hrT,
      minimizer_interior_spacing hN hx hmin s hs0 hsT, hforce]

#print axioms minimizer_interior_common_force
#print axioms minimizer_interior_uniform_spacing

run_cmd do
  for name in [``minimizer_interior_common_force, ``minimizer_interior_uniform_spacing] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
