import ExponentialEnergyKernel.SourceCutCount

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The paper's last-cut comparison forces the least adjacent value to the actual last cut. -/
theorem source_minimal_adjacent_last {m : ℕ} (hm : 0 < m)
    {A : Fin (m+1) → Fin (m+1) → ℝ} {B : ℝ} (hB : 0 < B)
    (hmin : SourceMinRule A) (hcuts : SourceCutEquations A B) (s : Fin m)
    (hs : ∀ r : Fin m, A s.castSucc s.succ ≤ A r.castSucc r.succ) : s.val = m-1 := by
  let b := A s.castSucc s.succ
  have hconst := source_minrule_minimal_cut_constant hmin s hs
  have hcount := sourceLimitCutSum_of_constant A s b hconst
  have hcut := hcuts s
  rw [hcount] at hcut
  have hr : 0 < (m-s.val : ℕ) := by have h := s.isLt; omega
  have hrreal : (0 : ℝ) < ((m-s.val : ℕ) : ℝ) := by exact_mod_cast hr
  have he : ((s.val+1 : ℕ) : ℝ)*b = B := by
    have he' : ((m-s.val : ℕ) : ℝ)*(((s.val+1 : ℕ) : ℝ)*b) =
        ((m-s.val : ℕ) : ℝ)*B := by nlinarith only [hcut]
    exact mul_left_cancel₀ (ne_of_gt hrreal) he'
  have hb : 0 < b := by
    have hprod : 0 < ((s.val+1 : ℕ) : ℝ)*b := by rw [he]; exact hB
    exact (mul_pos_iff_of_pos_left (show (0 : ℝ) < ((s.val+1 : ℕ) : ℝ) by positivity)).mp hprod
  have hlower := source_minrule_adjacent_lower hmin hs
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun i _ => hlower (Fin.last m) i.castSucc (Fin.castSucc_lt_last i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  let lastCut : Fin m := ⟨m-1, by omega⟩
  have hlast := hcuts lastCut
  rw [sourceLimitCutSum_last hm A] at hlast
  have hlastCount : m-lastCut.val = 1 := by dsimp [lastCut]; omega
  rw [hlastCount, Nat.cast_one, one_mul] at hlast
  rw [hlast] at hsum
  have hsreal : ((s.val+1 : ℕ) : ℝ) = (s.val : ℝ)+1 := by norm_cast
  have hms : (m : ℝ) ≤ (s.val : ℝ)+1 := by rw [hsreal] at he; nlinarith [he]
  have hmnat : m ≤ s.val+1 := by exact_mod_cast hms
  have hlt := s.isLt
  omega

/-- Every pair to the last original index has the source value B/(m-1) for m source points. -/
theorem source_last_level {m : ℕ} (hm : 0 < m)
    {A : Fin (m+1) → Fin (m+1) → ℝ} {B : ℝ} (hB : 0 < B)
    (hmin : SourceMinRule A) (hcuts : SourceCutEquations A B) :
    ∀ i : Fin m, A i.castSucc (Fin.last m) = B/(m : ℝ) := by
  obtain ⟨s, hs⟩ := source_adjacent_minimum_exists hm A
  have hsval := source_minimal_adjacent_last hm hB hmin hcuts s hs
  have hsLast : s.succ = Fin.last m := by apply Fin.ext; simp only [Fin.val_succ, Fin.val_last]; omega
  have hconst := source_minrule_minimal_cut_constant hmin s hs
  have hcount := sourceLimitCutSum_of_constant A s (A s.castSucc s.succ) hconst
  have hcut := hcuts s
  rw [hcount] at hcut
  have hleftCount : s.val+1 = m := by have hlt := s.isLt; omega
  have hrightCount : m-s.val = 1 := by omega
  rw [hleftCount, hrightCount, Nat.cast_one, mul_one, one_mul] at hcut
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hb : A s.castSucc s.succ = B/(m : ℝ) := (eq_div_iff (ne_of_gt hmreal)).mpr (by nlinarith only [hcut])
  intro i
  have his : i.castSucc ≤ s.castSucc := by change i.val ≤ s.val; have hi := i.isLt; omega
  have hj : s.succ ≤ Fin.last m := by rw [hsLast]
  exact (hconst i.castSucc (Fin.last m) his hj).trans hb

#print axioms source_last_level

run_cmd do
  for name in [``source_minimal_adjacent_last, ``source_last_level] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_LAST_LEVEL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
