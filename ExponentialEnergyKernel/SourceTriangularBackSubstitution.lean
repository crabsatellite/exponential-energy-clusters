import ExponentialEnergyKernel.SourceTriangularModel
import ExponentialEnergyKernel.SourceExponentialErrorSum

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Literal finite source back substitution, on the original point indices, with controlled exponential errors. -/
theorem source_triangular_back_substitution {N : ℕ} (m : ℕ) (hm : m ≤ N+1)
    (A : Fin (N+1) → ℝ → ℝ) (B : ℝ → ℝ)
    (hrow : ∀ j : Fin (N+1), 0 < j.val → j.val < m → SourceExponentialError (fun q : ℝ =>
      (j.val : ℝ)*A j q-(∑ k : Fin (N+1), if j < k ∧ k.val < m then A k q else 0)-B q)) :
    ∀ j : Fin (N+1), 0 < j.val → j.val < m →
      SourceExponentialError (fun q : ℝ => A j q-sourceTriangularModelValue m (B q) j) := by
  classical
  suffices hall : ∀ d : ℕ, ∀ j : Fin (N+1), 0 < j.val → j.val < m → m-j.val = d →
      SourceExponentialError (fun q : ℝ => A j q-sourceTriangularModelValue m (B q) j) by
    intro j hj0 hjm
    exact hall (m-j.val) j hj0 hjm rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro j hj0 hjm hd
      let f : Fin (N+1) → ℝ → ℝ := fun k q => if j < k ∧ k.val < m then
        A k q-sourceTriangularModelValue m (B q) k else 0
      have hf : ∀ k ∈ (Finset.univ : Finset (Fin (N+1))), SourceExponentialError (f k) := by
        intro k _
        by_cases hk : j < k ∧ k.val < m
        · have hjk : j.val < k.val := hk.1
          have hk0 : 0 < k.val := by omega
          have hkd : m-k.val < d := by omega
          simpa only [f,if_pos hk] using ih (m-k.val) hkd k hk0 hk.2 rfl
        · simpa only [f,if_neg hk] using SourceExponentialError.zero
      have hsum := source_exponential_error_sum Finset.univ f hf
      have herror := ((hrow j hj0 hjm).add hsum).const_mul (j.val : ℝ)⁻¹
      have hjne : (j.val : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hj0 : (0 : ℝ) < (j.val : ℝ))
      have he : (fun q : ℝ => (j.val : ℝ)⁻¹*
          (((j.val : ℝ)*A j q-(∑ k : Fin (N+1), if j < k ∧ k.val < m then A k q else 0)-B q)+
            (∑ k : Fin (N+1), f k q))) =
          fun q : ℝ => A j q-sourceTriangularModelValue m (B q) j := by
        funext q
        have hsum_eq : (∑ k : Fin (N+1), f k q) =
            (∑ k : Fin (N+1), if j < k ∧ k.val < m then A k q else 0)-
              (∑ k : Fin (N+1), if j < k ∧ k.val < m then sourceTriangularModelValue m (B q) k else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [f]
          split_ifs <;> ring
        have hmodel := source_triangular_model_row m hm (B q) j hj0 hjm
        rw [hsum_eq]
        have hmain : ((j.val : ℝ)*A j q-(∑ k : Fin (N+1), if j < k ∧ k.val < m then A k q else 0)-B q)+
            ((∑ k : Fin (N+1), if j < k ∧ k.val < m then A k q else 0)-
              (∑ k : Fin (N+1), if j < k ∧ k.val < m then sourceTriangularModelValue m (B q) k else 0)) =
            (j.val : ℝ)*(A j q-sourceTriangularModelValue m (B q) j) := by linarith only [hmodel]
        rw [hmain,← mul_assoc,inv_mul_cancel₀ hjne,one_mul]
      rw [he] at herror
      exact herror

#print axioms source_triangular_back_substitution

run_cmd do
  for name in [``source_triangular_back_substitution] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_TRIANGULAR_BACK_SUBSTITUTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
