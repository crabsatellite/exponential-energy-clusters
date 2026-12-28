import ExponentialEnergyKernel.ActualPowerMinimizer

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Source compactness and q=1 uniqueness localize any true minimum family from either side. -/
theorem positionalPower_minimum_family_tendsto_critical {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (X : ℝ → (Fin (N+1) → ℝ))
    (hX : ∀ q : ℝ, 0 < q → feasible T (X q) ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q (X q) ≤ positionalPowerEnergy q y) :
    Tendsto X (nhds 1) (nhds (actualPowerMinimizer N T 1)) := by
  have hdomain : ∀ᶠ q : ℝ in nhds 1, 0 < q := eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)
  have hmem : ∀ᶠ q : ℝ in nhds 1, feasible T (X q) := by
    filter_upwards [hdomain] with q hq
    exact (hX q hq).1
  apply (isCompact_feasible (N := N) T).tendsto_nhds_of_unique_mapClusterPt hmem
  intro z hz hcluster
  obtain ⟨ψ,hXψ,hψ⟩ := hcluster.exists_seq_tendsto
  have hfeasseq : ∀ᶠ n : ℕ in atTop, feasible T (X (ψ n)) := hψ.eventually hmem
  have hminseq : ∀ᶠ n : ℕ in atTop, ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy (ψ n) (X (ψ n)) ≤ positionalPowerEnergy (ψ n) y := by
    filter_upwards [hψ.eventually hdomain] with n hn
    exact (hX (ψ n) hn).2
  have hlimit := positionalPower_minimum_sequence_limit ψ (X ∘ ψ) hψ hXψ hfeasseq hminseq
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  exact positional_minimizer_unique hN hlimit.1 hcrit.1 hlimit.2 hcrit.2

/-- Uniform source localization covers every global minimum near one, before uniqueness above one. -/
theorem positionalPower_all_minima_eventually_near_critical {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {s : Set (Fin (N+1) → ℝ)} (hs : s ∈ nhds (actualPowerMinimizer N T 1)) :
    ∀ᶠ q : ℝ in nhds 1, ∀ x : Fin (N+1) → ℝ, feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) → x ∈ s := by
  classical
  let bad : ℝ → Prop := fun q => ∃ x : Fin (N+1) → ℝ, feasible T x ∧
    (∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) ∧ x ∉ s
  let X : ℝ → (Fin (N+1) → ℝ) := fun q => if h : bad q then Classical.choose h else actualPowerMinimizer N T q
  have hX : ∀ q : ℝ, 0 < q → feasible T (X q) ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q (X q) ≤ positionalPowerEnergy q y := by
    intro q hq
    dsimp [X]
    split_ifs with hb
    · exact ⟨(Classical.choose_spec hb).1,(Classical.choose_spec hb).2.1⟩
    · exact actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hXs := (positionalPower_minimum_family_tendsto_critical hN hT X hX).eventually hs
  filter_upwards [hXs] with q hXq
  intro x hx hmin
  by_contra hnot
  have hb : bad q := ⟨x,hx,hmin,hnot⟩
  have hout := (Classical.choose_spec hb).2.2
  have hsame : X q = Classical.choose hb := by dsimp [X]; rw [dif_pos hb]
  rw [hsame] at hXq
  exact hout hXq

#print axioms positionalPower_all_minima_eventually_near_critical

run_cmd do
  for name in [``positionalPower_minimum_family_tendsto_critical,
      ``positionalPower_all_minima_eventually_near_critical] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "POWER_MINIMUM_LOCALIZATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
