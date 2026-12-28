import ExponentialEnergyKernel.SourceTriangularBackSubstitution
import ExponentialEnergyKernel.ActualTriangularForceError

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Actual original A_j equals mB(q)/[j(j-1)] with exponential error by source finite back substitution. -/
theorem actual_inverse_power_eventual_exponential_model_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (j : Fin (N+1)) (hj0 : 0 < j) (hjM : j.val < criticalMultiplicity N T) :
    SourceExponentialError (fun q : ℝ => actualClusterLevelInversePower N T q j-
      sourceTriangularModelValue (criticalMultiplicity N T) (analyticBranchExternalForce hN hT q) j) := by
  have hM := (criticalMultiplicity_bounds hN hT).2
  apply source_triangular_back_substitution (criticalMultiplicity N T) (by omega)
    (fun k q => actualClusterLevelInversePower N T q k) (analyticBranchExternalForce hN hT) ?_ j hj0 hjM
  intro k hk0 hkM
  exact actual_triangular_force_eventual_exponential_error hN hT hm hstrict k hk0 hkM

#print axioms actual_inverse_power_eventual_exponential_model_error

run_cmd do
  for name in [``actual_inverse_power_eventual_exponential_model_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_INVERSE_POWER_MODEL_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
