import ExponentialEnergyKernel.SourceMinRuleChain
import Mathlib.Algebra.BigOperators.Fin

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Source finite limit force across an original cut in a cluster of m+1 points. -/
def sourceLimitCutSum {m : ℕ} (A : Fin (m+1) → Fin (m+1) → ℝ) (s : Fin m) : ℝ :=
  ∑ i : Fin (m+1), ∑ j : Fin (m+1), if i.val ≤ s.val ∧ s.val < j.val then A i j else 0

def SourceCutEquations {m : ℕ} (A : Fin (m+1) → Fin (m+1) → ℝ) (B : ℝ) : Prop :=
  ∀ s : Fin m, sourceLimitCutSum A s = ((m-s.val : ℕ) : ℝ)*B

/-- The source's exact s(m-s) pair count for a constant crossing value. -/
theorem sourceLimitCutSum_of_constant {m : ℕ} (A : Fin (m+1) → Fin (m+1) → ℝ)
    (s : Fin m) (b : ℝ) (hA : ∀ i j, i ≤ s.castSucc → s.succ ≤ j → A i j = b) :
    sourceLimitCutSum A s = ((s.val+1 : ℕ) : ℝ)*((m-s.val : ℕ) : ℝ)*b := by
  classical
  have he : sourceLimitCutSum A s =
      ∑ i : Fin (m+1), if i ≤ s.castSucc then (∑ j : Fin (m+1), if s.succ ≤ j then b else 0) else 0 := by
    unfold sourceLimitCutSum
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ≤ s.castSucc
    · rw [if_pos hi]
      apply Finset.sum_congr rfl
      intro j _
      have hir : i.val ≤ s.val := hi
      have hjr : s.val < j.val ↔ s.succ ≤ j := by change s.val < j.val ↔ s.val+1 ≤ j.val; omega
      simp only [hjr]
      by_cases hj : s.succ ≤ j
      · rw [if_pos hj, if_pos ⟨hir, hj⟩, hA i j hi hj]
      · simp only [hj, and_false, if_false]
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      have hn : ¬ i.val ≤ s.val := hi
      simp only [hn, false_and, if_false]
  rw [he]
  have hjset : (Finset.univ.filter fun j : Fin (m+1) => s.succ ≤ j) = Finset.Ici s.succ := by ext j; simp
  have hiset : (Finset.univ.filter fun i : Fin (m+1) => i ≤ s.castSucc) = Finset.Iic s.castSucc := by ext i; simp
  have hinner : (∑ j : Fin (m+1), if s.succ ≤ j then b else 0) = ((m-s.val : ℕ) : ℝ)*b := by
    rw [← Finset.sum_filter, hjset, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]
    have hnat : m+1-s.succ.val = m-s.val := by simp only [Fin.val_succ]; omega
    rw [hnat]
  rw [hinner, ← Finset.sum_filter, hiset, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
  simp only [Fin.val_castSucc]
  ring

/-- The source last cut counts exactly m original pairs to its last index. -/
theorem sourceLimitCutSum_last {m : ℕ} (hm : 0 < m)
    (A : Fin (m+1) → Fin (m+1) → ℝ) :
    sourceLimitCutSum A ⟨m-1, by omega⟩ = ∑ i : Fin m, A i.castSucc (Fin.last m) := by
  classical
  let s : Fin m := ⟨m-1, by omega⟩
  have he : ∀ i j : Fin (m+1), i.val ≤ s.val ∧ s.val < j.val ↔
      i < Fin.last m ∧ j = Fin.last m := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    dsimp [s]
    constructor
    · intro h
      refine ⟨?_, Fin.ext ?_⟩
      · change i.val < m
        omega
      · change j.val = m
        omega
    · intro h
      have hiv : i.val < m := h.1
      have hjv := congrArg Fin.val h.2
      simp only [Fin.val_last] at hjv
      omega
  change sourceLimitCutSum A s = _
  unfold sourceLimitCutSum
  have hsum : (∑ i : Fin (m+1), ∑ j : Fin (m+1), if i.val ≤ s.val ∧ s.val < j.val then A i j else 0) =
      ∑ i : Fin (m+1), if i < Fin.last m then A i (Fin.last m) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [he]
    by_cases hi : i < Fin.last m
    · simp only [hi, true_and, if_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, false_and, if_false, Finset.sum_const_zero]
  rw [hsum]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_last, if_true, lt_self_iff_false, if_false, add_zero]

#print axioms sourceLimitCutSum_of_constant

run_cmd do
  for name in [``sourceLimitCutSum_of_constant, ``sourceLimitCutSum_last] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_CUT_COUNT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
