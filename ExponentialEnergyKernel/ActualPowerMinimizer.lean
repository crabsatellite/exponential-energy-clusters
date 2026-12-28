import ExponentialEnergyKernel.PowerMinimumLimit

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The actual source minimizing configuration at each admissible q, fixed by source uniqueness for q<=1. -/
def actualPowerMinimizer (N : ℕ) (T q : ℝ) : Fin (N+1) → ℝ :=
  if h : 0 ≤ T ∧ 0 < q then Classical.choose (exists_positionalPower_minimizer (N := N) h.1 h.2)
  else fun _ => 0

theorem actualPowerMinimizer_spec (N : ℕ) {T q : ℝ} (hT : 0 ≤ T) (hq : 0 < q) :
    feasible T (actualPowerMinimizer N T q) ∧
    ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy q (actualPowerMinimizer N T q) ≤ positionalPowerEnergy q y := by
  unfold actualPowerMinimizer
  rw [dif_pos ⟨hT, hq⟩]
  exact Classical.choose_spec (exists_positionalPower_minimizer (N := N) hT hq)

theorem actualPowerMinimizer_at_one_spec (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    feasible T (actualPowerMinimizer N T 1) ∧
    ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalEnergy (actualPowerMinimizer N T 1) ≤ positionalEnergy y := by
  have h := actualPowerMinimizer_spec N hT (by norm_num : (0 : ℝ) < 1)
  refine ⟨h.1, ?_⟩
  intro y hy
  simpa only [positionalPowerEnergy_at_one] using h.2 y hy

/-- The actual source family converges to its actual critical configuration without a family premise. -/
theorem actualPowerMinimizer_tendsto_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualPowerMinimizer N T) (nhdsWithin 1 (Set.Iio 1)) (nhds (actualPowerMinimizer N T 1)) := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  exact subcritical_minimizer_tendsto_critical hN hT (actualPowerMinimizer N T)
    (fun q hq _ => actualPowerMinimizer_spec N (le_of_lt hT) hq) hcrit.1 hcrit.2

theorem actualPowerMinimizer_coordinate_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i : Fin (N+1)) :
    Tendsto (fun q : ℝ => actualPowerMinimizer N T q i) (nhdsWithin 1 (Set.Iio 1))
      (nhds (actualPowerMinimizer N T 1 i)) :=
  (continuous_apply i).continuousAt.tendsto.comp (actualPowerMinimizer_tendsto_at_one hN hT)

/-- Actual source first clause and coordinate convergence, before the still-open collision-rate hierarchy. -/
theorem actual_subcritical_configuration_and_limit {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∀ q : ℝ, 0 < q → q < 1 →
      feasible T (actualPowerMinimizer N T q) ∧
      (∀ y : Fin (N+1) → ℝ, feasible T y →
        positionalPowerEnergy q (actualPowerMinimizer N T q) ≤ positionalPowerEnergy q y) ∧
      StrictMono (actualPowerMinimizer N T q) ∧
      ∀ i : Fin (N+1), actualPowerMinimizer N T q i+actualPowerMinimizer N T q i.rev = T) ∧
    (∀ i : Fin (N+1), Tendsto (fun q : ℝ => actualPowerMinimizer N T q i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (actualPowerMinimizer N T 1 i))) := by
  constructor
  · intro q hq hq1
    have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
    exact ⟨h.1, h.2, positionalPower_minimizer_strictMono hN hT hq hq1 h.1 h.2,
      positionalPower_minimizer_coordinate_symmetry hN hq (le_of_lt hq1) h.1 h.2⟩
  · exact actualPowerMinimizer_coordinate_tendsto hN hT

#print axioms actual_subcritical_configuration_and_limit

run_cmd do
  for name in [``actualPowerMinimizer_spec, ``actualPowerMinimizer_at_one_spec,
      ``actualPowerMinimizer_tendsto_at_one, ``actualPowerMinimizer_coordinate_tendsto,
      ``actual_subcritical_configuration_and_limit] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_POWER_MINIMIZER_LIMIT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
