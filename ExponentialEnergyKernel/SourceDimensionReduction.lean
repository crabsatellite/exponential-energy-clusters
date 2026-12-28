import ExponentialEnergyKernel.SourceLastLevel

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Exactly the paper's removal of the last original cluster index. -/
def sourceRemoveLast {m : ℕ} (A : Fin (m+2) → Fin (m+2) → ℝ) : Fin (m+1) → Fin (m+1) → ℝ :=
  fun i j => A i.castSucc j.castSucc

theorem sourceRemoveLast_minrule {m : ℕ} {A : Fin (m+2) → Fin (m+2) → ℝ}
    (hmin : SourceMinRule A) : SourceMinRule (sourceRemoveLast A) := by
  intro i j k hij hjk
  exact hmin i.castSucc j.castSucc k.castSucc hij hjk

/-- Source cut equation subtracts its r pairs to the removed last index. -/
theorem source_cut_remove_last {m : ℕ} (A : Fin (m+2) → Fin (m+2) → ℝ) (s : Fin m) :
    sourceLimitCutSum A s.castSucc = sourceLimitCutSum (sourceRemoveLast A) s+
      ∑ i : Fin (m+1), if i.val ≤ s.val then A i.castSucc (Fin.last (m+1)) else 0 := by
  unfold sourceLimitCutSum sourceRemoveLast
  rw [Fin.sum_univ_castSucc]
  have hlastzero : (∑ j : Fin (m+2), if (Fin.last (m+1)).val ≤ s.castSucc.val ∧ s.castSucc.val < j.val then
      A (Fin.last (m+1)) j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬ (Fin.last (m+1)).val ≤ s.castSucc.val := by
      simp only [Fin.val_last, Fin.val_castSucc]
      have hs := s.isLt
      omega
    simp only [hn, false_and, if_false]
  rw [hlastzero, add_zero]
  have he : (∑ i : Fin (m+1), ∑ j : Fin (m+2), if i.castSucc.val ≤ s.castSucc.val ∧ s.castSucc.val < j.val then A i.castSucc j else 0) =
      ∑ i : Fin (m+1), ((∑ j : Fin (m+1), if i.val ≤ s.val ∧ s.val < j.val then A i.castSucc j.castSucc else 0)+
        (if i.val ≤ s.val then A i.castSucc (Fin.last (m+1)) else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    have hs : s.val < m+1 := by have h := s.isLt; omega
    simp only [Fin.val_castSucc, Fin.val_last, hs, and_true]
    rfl
  rw [he, Finset.sum_add_distrib]

/-- Literal external-force update B'=B+B/m=(m+1)B/m after removing one original index. -/
theorem sourceRemoveLast_cut_equations {m : ℕ} (hm : 0 < m)
    {A : Fin (m+2) → Fin (m+2) → ℝ} {B : ℝ} (hB : 0 < B)
    (hmin : SourceMinRule A) (hcuts : SourceCutEquations A B) :
    SourceCutEquations (sourceRemoveLast A) (B+B/((m+1 : ℕ) : ℝ)) := by
  have hlast := source_last_level (Nat.succ_pos m) hB hmin hcuts
  intro s
  have hcut := hcuts s.castSucc
  rw [source_cut_remove_last] at hcut
  have hpairSum : (∑ i : Fin (m+1), if i.val ≤ s.val then A i.castSucc (Fin.last (m+1)) else 0) =
      ((s.val+1 : ℕ) : ℝ)*(B/((m+1 : ℕ) : ℝ)) := by
    simp only [hlast]
    have he : (Finset.univ.filter fun i : Fin (m+1) => i.val ≤ s.val) = Finset.Iic s.castSucc := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      rfl
    rw [← Finset.sum_filter, he, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
    rfl
  rw [hpairSum] at hcut
  have hs := s.isLt
  have hnat : m+1-s.castSucc.val = (m-s.val)+1 := by simp only [Fin.val_castSucc]; omega
  rw [hnat] at hcut
  simp only [Nat.cast_add, Nat.cast_one] at hcut
  have hmreal : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hcount : ((m-s.val : ℕ) : ℝ)+((s.val+1 : ℕ) : ℝ) = ((m+1 : ℕ) : ℝ) := by
    have he : (m-s.val)+(s.val+1) = m+1 := by omega
    exact_mod_cast he
  have hdiv : ((m+1 : ℕ) : ℝ)*(B/((m+1 : ℕ) : ℝ)) = B := by field_simp [ne_of_gt hmreal]
  have hscale := congrArg (fun v : ℝ => v*(B/((m+1 : ℕ) : ℝ))) hcount
  simp only [Nat.cast_add, Nat.cast_one] at hscale
  simp only [Nat.cast_add, Nat.cast_one] at hdiv ⊢
  nlinarith only [hcut, hscale, hdiv]

#print axioms sourceRemoveLast_cut_equations

run_cmd do
  for name in [``sourceRemoveLast_minrule, ``source_cut_remove_last, ``sourceRemoveLast_cut_equations] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_DIMENSION_REDUCTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
