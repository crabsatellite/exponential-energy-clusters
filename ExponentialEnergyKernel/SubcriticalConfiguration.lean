import ExponentialEnergyKernel.PowerNoCollisions
import ExponentialEnergyKernel.PowerReflection

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Complete first clause of source Theorem 4.1, on all original ordered configurations. -/
theorem subcritical_configuration_paper {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hq1 : q < 1) :
    ∃! x : Fin (N+1) → ℝ, feasible T x ∧
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) ∧
      x 0 = 0 ∧ x (Fin.last N) = T ∧ StrictMono x ∧
      ∀ i : Fin (N+1), x i+x i.rev = T := by
  obtain ⟨x, hx, hmin⟩ := exists_positionalPower_minimizer (le_of_lt hT) hq
  obtain ⟨hl, hr⟩ := positionalPower_minimizer_full_span hN hq hx hmin
  refine ⟨x, ⟨hx, hmin, hl, hr, positionalPower_minimizer_strictMono hN hT hq hq1 hx hmin,
    positionalPower_minimizer_coordinate_symmetry hN hq (le_of_lt hq1) hx hmin⟩, ?_⟩
  intro y hy
  exact positionalPower_minimizer_unique hN hq (le_of_lt hq1) hy.1 hx hy.2.1 hmin

#print axioms subcritical_configuration_paper

run_cmd do
  for name in [``subcritical_configuration_paper] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SUBCRITICAL_CONFIGURATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
