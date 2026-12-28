import ExponentialEnergyKernel.SourcePowerForceIncidence

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Source back-substitution coefficient on the unchanged original zero-based point index. -/
def sourceTriangularModelValue {N : ℕ} (m : ℕ) (B : ℝ) (j : Fin (N+1)) : ℝ :=
  (m : ℝ)*B/((j.val : ℝ)*((j.val : ℝ)+1))

/-- Exact source reciprocal telescoping on the actual original later-point index set. -/
theorem source_later_cluster_reciprocal_telescope (N m : ℕ) (j : Fin (N+1))
    (hm : m ≤ N+1) (hj : j.val < m) :
    (∑ k : Fin (N+1), if j < k ∧ k.val < m then
      (1/(k.val : ℝ)-1/((k.val : ℝ)+1)) else 0) = 1/((j.val : ℝ)+1)-1/(m : ℝ) := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hbase : j.val = m
      · have hs : (∑ k : Fin (N+1), if j < k ∧ k.val < m+1 then
            (1/(k.val : ℝ)-1/((k.val : ℝ)+1)) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hn : ¬ (j < k ∧ k.val < m+1) := by change ¬ (j.val < k.val ∧ k.val < m+1); omega
          rw [if_neg hn]
        rw [hs,hbase,Nat.cast_add,Nat.cast_one,sub_self]
      · have hjm : j.val < m := by omega
        let km : Fin (N+1) := ⟨m,by omega⟩
        let delta : Fin (N+1) → ℝ := fun k => 1/(k.val : ℝ)-1/((k.val : ℝ)+1)
        have he : ∀ k : Fin (N+1),
            (if j < k ∧ k.val < m+1 then delta k else 0) =
              (if j < k ∧ k.val < m then delta k else 0)+(if k = km then delta km else 0) := by
          intro k
          by_cases hk : k.val = m
          · have hkm : k = km := Fin.ext hk
            have hjkm : j < km := hjm
            rw [hkm]
            simp only [km,Fin.val_mk,hjkm,true_and,lt_self_iff_false,if_false,if_true,Nat.lt_succ_self,zero_add]
          · have hnot : k ≠ km := fun heq => hk (congrArg Fin.val heq)
            have hiff : k.val < m+1 ↔ k.val < m := by omega
            simp only [hiff,if_neg hnot,add_zero]
        have hsplit : (∑ k : Fin (N+1), if j < k ∧ k.val < m+1 then delta k else 0) =
            (∑ k : Fin (N+1), if j < k ∧ k.val < m then delta k else 0)+delta km := by
          simp_rw [he]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
        change (∑ k : Fin (N+1), if j < k ∧ k.val < m+1 then delta k else 0) = _
        rw [hsplit]
        have hold := ih (by omega) hjm
        change (∑ k : Fin (N+1), if j < k ∧ k.val < m then delta k else 0) = _ at hold
        rw [hold]
        simp only [delta,km,Fin.val_mk,Nat.cast_add,Nat.cast_one]
        ring

/-- The source finite back-substitution model solves every original triangular row exactly. -/
theorem source_triangular_model_row {N : ℕ} (m : ℕ) (hm : m ≤ N+1) (B : ℝ)
    (j : Fin (N+1)) (hj0 : 0 < j.val) (hjm : j.val < m) :
    (j.val : ℝ)*sourceTriangularModelValue m B j-
      (∑ k : Fin (N+1), if j < k ∧ k.val < m then sourceTriangularModelValue m B k else 0) = B := by
  classical
  have he : (∑ k : Fin (N+1), if j < k ∧ k.val < m then sourceTriangularModelValue m B k else 0) =
      (m : ℝ)*B*(∑ k : Fin (N+1), if j < k ∧ k.val < m then
        (1/(k.val : ℝ)-1/((k.val : ℝ)+1)) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : j < k ∧ k.val < m
    · simp only [if_pos hk]
      unfold sourceTriangularModelValue
      have hk0 : (k.val : ℝ) ≠ 0 := by
        have hkp : 0 < k.val := by have h := (show j.val < k.val from hk.1); omega
        exact ne_of_gt (by exact_mod_cast hkp : (0 : ℝ) < (k.val : ℝ))
      have hk1 : (k.val : ℝ)+1 ≠ 0 := by positivity
      field_simp [hk0,hk1]
      <;> ring
    · simp only [if_neg hk,mul_zero]
  rw [he,source_later_cluster_reciprocal_telescope N m j hm hjm]
  unfold sourceTriangularModelValue
  have hjp : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast hj0
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  field_simp [ne_of_gt hjp,ne_of_gt hmp,show (j.val : ℝ)+1 ≠ 0 by positivity]
  <;> ring

#print axioms source_triangular_model_row

run_cmd do
  for name in [``source_later_cluster_reciprocal_telescope, ``source_triangular_model_row] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_TRIANGULAR_MODEL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
