import ExponentialEnergyKernel.SourcePositivePairForceSensitivity
import ExponentialEnergyKernel.ActualFaceConfigurationError

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Every actual positive critical-separation force exponentially approximates its original analytic-face force. -/
theorem actual_positive_pair_force_eventual_exponential_face_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (i j : Fin (N+1)) (hd : 0 < actualPairDistance N T 1 i j) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerPairWeight q (actualPairDistance N T q i j)-powerPairWeight q
        (oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j-
          oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) i)| ≤
        C*Real.exp (-c/(1-q)) := by
  obtain ⟨K,hforce⟩ := source_positive_pair_force_eventual_sensitivity
    (actualPowerMinimizer_tendsto_at_one hN hT)
    ((actualAnalyticFaceConfiguration_tendsto_at_one hN hT).mono_left nhdsWithin_le_nhds) i j hd
  obtain ⟨c,C,hc,hC,hconfig⟩ := actualConfiguration_eventual_exponential_face_error hN hT hm hstrict
  refine ⟨c,2*(K : ℝ)*C+1,hc,by positivity,?_⟩
  filter_upwards [hforce,hconfig] with q hforce hconfig
  have h := hforce.trans (mul_le_mul_of_nonneg_left hconfig (by positivity : 0 ≤ 2*(K : ℝ)))
  change |powerPairWeight q (actualPairDistance N T q i j)-powerPairWeight q
      (oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j-
        oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) i)| ≤ _ at h
  exact h.trans (by nlinarith [Real.exp_pos (-c/(1-q))])

#print axioms actual_positive_pair_force_eventual_exponential_face_error

run_cmd do
  for name in [``actual_positive_pair_force_eventual_exponential_face_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_POSITIVE_PAIR_FORCE_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
