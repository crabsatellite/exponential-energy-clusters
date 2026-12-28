import ExponentialEnergyKernel.GeneralInteriorIndex

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Telescoping actual interior spacings yields each original position in the block. -/
theorem minimizer_interior_position_from_first {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    ∀ j : Fin (N+1), i ≤ j → j ≤ i.rev →
      x j = x i+((j.val-i.val : ℕ) : ℝ)*Real.log (1+1/leftForce x i) := by
  intro j
  refine Fin.induction ?_ ?_ j
  · intro hij _
    have heq : i = 0 := le_antisymm hij (Fin.zero_le i)
    subst i
    simp
  · intro r ih hij hjrev
    by_cases heq : i = r.succ
    · rw [← heq]
      simp
    · have hic : i ≤ r.castSucc := by
        change i.val ≤ r.val
        change i.val ≤ r.val+1 at hij
        have hn : i.val ≠ r.val+1 := by
          intro h
          apply heq
          apply Fin.ext
          exact h
        omega
      have hnext : r.castSucc ≤ r.succ := by change r.val ≤ r.val+1; omega
      have hcr : r.castSucc ≤ i.rev := hnext.trans hjrev
      have href := firstInterior_reflected_bounds hN hx hmin hi
      have hc0 : 0 < x r.castSucc := lt_of_lt_of_le hi.1 (hx.2 hic)
      have hcT : x r.castSucc < T := lt_of_le_of_lt (hx.2 hcr) href.2
      have hsT : x r.succ < T := lt_of_le_of_lt (hx.2 hjrev) href.2
      have hgap := minimizer_interior_spacing hN hx hmin r hc0 hsT
      have hforce := minimizer_interior_common_force hx hmin r.castSucc i hic hi.1 hcT
      rw [← hforce] at hgap
      have hprev := ih hic hcr
      have hnat : r.succ.val-i.val = (r.castSucc.val-i.val)+1 := by
        change r.val+1-i.val = (r.val-i.val)+1
        have hvalue : i.val ≤ r.val := hic
        omega
      calc
        x r.succ = x r.castSucc+Real.log (1+1/leftForce x i) := by linarith [hgap]
        _ = x i+((r.castSucc.val-i.val : ℕ) : ℝ)*Real.log (1+1/leftForce x i)+
            Real.log (1+1/leftForce x i) := by rw [hprev]
        _ = x i+((r.succ.val-i.val : ℕ) : ℝ)*Real.log (1+1/leftForce x i) := by
          rw [hnat, Nat.cast_add, Nat.cast_one]
          ring

/-- Reflection and the actual p-point block give the paper's span, also for p=1. -/
theorem minimizer_interior_span {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    T = 2*x i+((interiorCount T x-1 : ℕ) : ℝ)*Real.log (1+1/leftForce x i) := by
  have hp := minimizer_interior_position_from_first hN hx hmin hi i.rev
    (firstInterior_le_rev hN hx hmin hi) le_rfl
  rw [interior_index_span_eq_count_sub_one hN hx hmin hi] at hp
  have href := ordered_minimizer_coordinate_symmetry hN hx hmin i
  linarith

theorem minimizer_single_interior_midpoint {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hp : interiorCount T x = 1) : x i = T/2 := by
  have hspan := minimizer_interior_span hN hx hmin hi
  rw [hp] at hspan
  norm_num at hspan
  linarith

#print axioms minimizer_interior_position_from_first
#print axioms minimizer_interior_span

run_cmd do
  for name in [``minimizer_interior_position_from_first, ``minimizer_interior_span,
      ``minimizer_single_interior_midpoint] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
