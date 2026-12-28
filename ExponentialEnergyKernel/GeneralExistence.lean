import ExponentialEnergyKernel.GeneralPositionalUniqueness
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Finset

/-- Closedness includes every ordering inequality of the original carrier. -/
theorem isClosed_ordered {N : ℕ} :
    IsClosed {x : Fin (N+1) → ℝ | Monotone x} := by
  have he : {x : Fin (N+1) → ℝ | Monotone x} =
      ⋂ i, ⋂ j, ⋂ (_h : i ≤ j), {x : Fin (N+1) → ℝ | x i ≤ x j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Monotone]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

theorem isClosed_feasible {N : ℕ} (T : ℝ) :
    IsClosed {x : Fin (N+1) → ℝ | feasible T x} := by
  have he : {x : Fin (N+1) → ℝ | feasible T x} =
      (⋂ i, {x : Fin (N+1) → ℝ | 0 ≤ x i ∧ x i ≤ T}) ∩
      {x : Fin (N+1) → ℝ | Monotone x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, feasible]
  rw [he]
  apply IsClosed.inter _ isClosed_ordered
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)

/-- The actual bounded ordered configuration space is compact. -/
theorem isCompact_feasible {N : ℕ} (T : ℝ) :
    IsCompact {x : Fin (N+1) → ℝ | feasible T x} := by
  have hc : IsCompact (Set.Icc (fun _ : Fin (N+1) => (0 : ℝ)) (fun _ => T)) :=
    isCompact_Icc
  apply hc.of_isClosed_subset (isClosed_feasible T)
  intro x hx
  exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩

theorem continuous_positionalEnergy {N : ℕ} :
    Continuous (@positionalEnergy N) := by
  unfold positionalEnergy
  apply continuous_finset_sum
  intro p _
  exact Real.continuous_exp.comp (((continuous_apply p.2).sub (continuous_apply p.1)).neg)

/-- Compactness produces a real minimizer with no KKT or literature premise. -/
theorem exists_positional_minimizer {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : Fin (N+1) → ℝ, feasible T x ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y := by
  have hn : ({x : Fin (N+1) → ℝ | feasible T x} : Set (Fin (N+1) → ℝ)).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    exact ⟨fun _ => ⟨le_rfl, hT⟩, fun _ _ _ => le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_feasible (N := N) T).exists_isMinOn hn
    continuous_positionalEnergy.continuousOn
  exact ⟨x, hx, fun y hy => hmin hy⟩

/-- The paper's full-span assertion for every minimizer, including repeated points. -/
theorem minimizer_full_span {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    x 0 = 0 ∧ x (Fin.last N) = T := by
  have hlo := hmin (spanReduced T x) (spanReduced_feasible hx)
  have hhi := positional_span_reduction hx
  exact (positional_span_reduction_eq_iff hN hx).mp (le_antisymm hhi hlo)

theorem exists_full_span_minimizer {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T) :
    ∃ x : Fin (N+1) → ℝ, feasible T x ∧ x 0 = 0 ∧ x (Fin.last N) = T ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y := by
  obtain ⟨x, hx, hmin⟩ := exists_positional_minimizer (N := N) hT
  obtain ⟨hleft, hright⟩ := minimizer_full_span hN hx hmin
  exact ⟨x, hx, hleft, hright, hmin⟩

#print axioms exists_full_span_minimizer

run_cmd do
  for name in [``isCompact_feasible, ``continuous_positionalEnergy,
      ``exists_positional_minimizer, ``exists_full_span_minimizer] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
