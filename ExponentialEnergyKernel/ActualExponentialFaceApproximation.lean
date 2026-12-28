import ExponentialEnergyKernel.FaceApproximationBound
import ExponentialEnergyKernel.EndpointDisplacementBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal source exponentially accurate old-interior approximation by the actual analytic face branch. -/
theorem actualOldCoordinates_eventual_exponential_face_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖actualCurrentOldCoordinates N T q-actualAnalyticFaceBranch hN hT q‖ ≤ C*Real.exp (-c/(1-q)) := by
  obtain ⟨c,hc,hz⟩ := actualEndpointDisplacements_eventual_exponential_bound hN hT hm hstrict
  obtain ⟨K,hY⟩ := actualOldCoordinates_face_error_le_displacement hN hT
  refine ⟨c,(K : ℝ)+1,hc,by positivity,?_⟩
  filter_upwards [hz,hY] with q hz hY
  have h1 := mul_le_mul_of_nonneg_left hz K.coe_nonneg
  have h2 : (K : ℝ)*Real.exp (-c/(1-q)) ≤ ((K : ℝ)+1)*Real.exp (-c/(1-q)) := by
    have hpos := Real.exp_pos (-c/(1-q))
    nlinarith
  exact hY.trans (h1.trans h2)

#print axioms actualOldCoordinates_eventual_exponential_face_error

run_cmd do
  for name in [``actualOldCoordinates_eventual_exponential_face_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EXPONENTIAL_FACE_APPROXIMATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
