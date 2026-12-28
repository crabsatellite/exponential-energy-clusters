import ExponentialEnergyKernel.SourceDimensionReduction

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The manuscript's full finite dimension-reducing induction, retaining each original source level. -/
theorem source_collision_matrix_formula (m : ℕ) :
    ∀ (A : Fin (m+1) → Fin (m+1) → ℝ) (B : ℝ), 0 < B → SourceMinRule A → SourceCutEquations A B →
      ∀ i j : Fin (m+1), i < j →
        A i j = ((m+1 : ℕ) : ℝ)*B/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)) := by
  induction m with
  | zero =>
    intro A B hB hmin hcuts i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hv : i.val < j.val := hij
    omega
  | succ m ih =>
    intro A B hB hmin hcuts i j hij
    have hlast := source_last_level (Nat.succ_pos m) hB hmin hcuts
    by_cases hjlast : j = Fin.last (m+1)
    · have hiBound : i.val < m+1 := by rw [hjlast] at hij; exact hij
      let i' : Fin (m+1) := ⟨i.val, hiBound⟩
      have hiEq : i'.castSucc = i := Fin.ext rfl
      rw [hjlast, ← hiEq, hlast i']
      simp only [Fin.val_last]
      have hm1 : (((m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hm2 : (((m+1+1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [hm1, hm2]
      <;> ring
    · have hjBound : j.val < m+1 := by
        have hj := j.isLt
        have hn : j.val ≠ m+1 := by intro he; exact hjlast (Fin.ext he)
        omega
      have hiBound : i.val < m+1 := lt_trans hij hjBound
      let i' : Fin (m+1) := ⟨i.val, hiBound⟩
      let j' : Fin (m+1) := ⟨j.val, hjBound⟩
      have hiEq : i'.castSucc = i := Fin.ext rfl
      have hjEq : j'.castSucc = j := Fin.ext rfl
      by_cases hm : 0 < m
      · have hB' : 0 < B+B/((m+1 : ℕ) : ℝ) := by positivity
        have hsmall := ih (sourceRemoveLast A) (B+B/((m+1 : ℕ) : ℝ)) hB'
          (sourceRemoveLast_minrule hmin) (sourceRemoveLast_cut_equations hm hB hmin hcuts)
          i' j' hij
        have hcoef : ((m+1 : ℕ) : ℝ)*(B+B/((m+1 : ℕ) : ℝ)) = ((m+1+1 : ℕ) : ℝ)*B := by
          have hn : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn]
          <;> push_cast
          <;> ring
        change A i'.castSucc j'.castSucc = _ at hsmall
        rw [hiEq, hjEq, hcoef] at hsmall
        exact hsmall
      · have hmzero : m = 0 := by omega
        have hv : i.val < j.val := hij
        omega

#print axioms source_collision_matrix_formula

run_cmd do
  for name in [``source_collision_matrix_formula] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_COLLISION_INDUCTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
