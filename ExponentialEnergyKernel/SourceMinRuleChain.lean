import ExponentialEnergyKernel.GeneralGap
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Source min rule on the original finite cluster indices; only strict ordered pairs are used. -/
def SourceMinRule {m : ℕ} (A : Fin (m+1) → Fin (m+1) → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → A i k = min (A i j) (A j k)

/-- The source's adjacent minimum bounds every original ordered pair, by its literal min rule. -/
theorem source_minrule_adjacent_lower {m : ℕ} {A : Fin (m+1) → Fin (m+1) → ℝ}
    (hmin : SourceMinRule A) {b : ℝ} (hadj : ∀ r : Fin m, b ≤ A r.castSucc r.succ) :
    ∀ j i : Fin (m+1), i < j → b ≤ A i j := by
  intro j
  refine Fin.induction ?_ ?_ j
  · intro i hi
    exact False.elim ((not_lt_of_ge (Fin.zero_le i)) hi)
  · intro r ih i hij
    by_cases he : i = r.castSucc
    · rw [he]
      exact hadj r
    · have hip : i < r.castSucc := by
        have hiVal : i.val < r.val+1 := hij
        have hne : i.val ≠ r.val := by intro hv; exact he (Fin.ext hv)
        change i.val < r.val
        omega
      have hrs : r.castSucc < r.succ := by change r.val < r.val+1; omega
      rw [hmin i r.castSucc r.succ hip hrs]
      exact le_min (ih i hip) (hadj r)

/-- Every pair crossing the source's chosen least adjacent value has exactly that value. -/
theorem source_minrule_minimal_cut_constant {m : ℕ} {A : Fin (m+1) → Fin (m+1) → ℝ}
    (hmin : SourceMinRule A) (s : Fin m)
    (hadj : ∀ r : Fin m, A s.castSucc s.succ ≤ A r.castSucc r.succ) :
    ∀ i j : Fin (m+1), i ≤ s.castSucc → s.succ ≤ j → A i j = A s.castSucc s.succ := by
  have hlower := source_minrule_adjacent_lower hmin hadj
  have hs : s.castSucc < s.succ := by change s.val < s.val+1; omega
  intro i j his hsj
  have hleft : A i s.succ = A s.castSucc s.succ := by
    by_cases he : i = s.castSucc
    · rw [he]
    · have hi : i < s.castSucc := lt_of_le_of_ne his he
      rw [hmin i s.castSucc s.succ hi hs, min_eq_right (hlower _ _ hi)]
  by_cases he : s.succ = j
  · rw [← he]
    exact hleft
  · have hj : s.succ < j := lt_of_le_of_ne hsj he
    have hi : i < s.succ := lt_of_le_of_lt his hs
    rw [hmin i s.succ j hi hj, hleft, min_eq_left (hlower _ _ hj)]

/-- The source least-adjacent choice is produced by a finite minimum, not assumed. -/
theorem source_adjacent_minimum_exists {m : ℕ} (hm : 0 < m)
    (A : Fin (m+1) → Fin (m+1) → ℝ) :
    ∃ s : Fin m, ∀ r : Fin m, A s.castSucc s.succ ≤ A r.castSucc r.succ := by
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ
    (fun r : Fin m => A r.castSucc r.succ) hn
  exact ⟨s, fun r => hs r (Finset.mem_univ _)⟩

#print axioms source_minrule_minimal_cut_constant

run_cmd do
  for name in [``source_minrule_adjacent_lower, ``source_minrule_minimal_cut_constant,
      ``source_adjacent_minimum_exists] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_MIN_RULE_CHAIN_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
