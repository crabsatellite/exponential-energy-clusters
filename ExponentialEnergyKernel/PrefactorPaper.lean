import ExponentialEnergyKernel.ActualCoordinatePrefactor
import ExponentialEnergyKernel.AllEndpointAnalyticPrefactor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal Proposition 4.2: uniform actual relative error, common actual prefactor, and original p=0 value. -/
theorem prefactor_paper {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ∀ j : Fin (N+1), 0 < j → j.val < criticalMultiplicity N T →
        |actualPowerMinimizer N T q j/analyticBranchLevelScale hN hT j q-1| ≤ C*Real.exp (-c/(1-q))) ∧
    (∀ j : Fin (N+1), 0 < j → j.val < criticalMultiplicity N T →
      Tendsto (fun q : ℝ => actualPowerMinimizer N T q j/criticalLevelScale hN hT j q)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.exp (deriv (analyticBranchExternalForce hN hT) 1/analyticBranchExternalForce hN hT 1)))) ∧
    (interiorCount T (actualPowerMinimizer N T 1) = 0 →
      Real.exp (deriv (analyticBranchExternalForce hN hT) 1/analyticBranchExternalForce hN hT 1) = T^(1-T)) := by
  refine ⟨actual_coordinate_uniform_exponential_relative_error hN hT hm hstrict,?_,?_⟩
  · intro j hj0 hjM
    exact actual_coordinate_prefactor_ratio_tendsto hN hT hm hstrict j hj0 hjM
  · intro hp0
    exact analyticBranchExternalForce_all_endpoint_prefactor hN hT hp0

/-- Exact source one-based level transport keeps j(j-1), literal Lambda and the original point carrier. -/
theorem prefactor_original_level_scales {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (level : ℕ) (hl2 : 2 ≤ level) (hlm : level ≤ criticalMultiplicity N T) :
    ∃ j : Fin (N+1), j.val = level-1 ∧ ∀ q : ℝ,
      analyticBranchLevelScale hN hT j q =
        ((criticalMultiplicity N T : ℝ)*analyticBranchExternalForce hN hT q/
          ((level : ℝ)*((level : ℝ)-1)))^(-1/(1-q)) ∧
      criticalLevelScale hN hT j q =
        (criticalLambda hN hT/((level : ℝ)*((level : ℝ)-1)))^(-1/(1-q)) := by
  have hM := (criticalMultiplicity_bounds hN hT).2
  let j : Fin (N+1) := ⟨level-1,by omega⟩
  refine ⟨j,rfl,?_⟩
  intro q
  have hj1 : j.val+1 = level := by dsimp [j]; omega
  have hjreal : (j.val : ℝ) = (level : ℝ)-1 := by
    have he : (j.val : ℝ)+1 = (level : ℝ) := by exact_mod_cast hj1
    linarith
  constructor
  · unfold analyticBranchLevelScale
    rw [hj1,hjreal]
  · unfold criticalLevelScale
    rw [hj1,hjreal]

#print axioms prefactor_paper
#print axioms prefactor_original_level_scales

run_cmd do
  for name in [``prefactor_paper, ``prefactor_original_level_scales] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PROPOSITION_PREFACTOR_PAPER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
