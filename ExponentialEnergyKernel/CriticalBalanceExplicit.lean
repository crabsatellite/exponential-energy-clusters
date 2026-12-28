import ExponentialEnergyKernel.ActualCriticalForceBalance
import ExponentialEnergyKernel.CriticalSourceSummandIdentity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter

theorem actualCritical_balance_explicit_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
          criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q)-
        ((criticalMultiplicity N T : ℝ)-1)*
          Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)-
            actualCriticalOuterCoordinate hN hT q*
              Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)))| ≤ C*(1-q) := by
  obtain ⟨C,hC,hbound⟩ := actualCritical_force_balance_epsilon_error hN hT hm hlength
  refine ⟨C,hC,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hbound,hq0,hq1] with q hbound hq hq1
  have ha : 0 < actualCriticalOuterCoordinate hN hT q :=
    actual_coordinate_positive hN hT hq hq1 _ (criticalOuterIndex_positive hN hT hm)
  have hid := critical_source_summand_identity (q := q) (a := actualCriticalOuterCoordinate hN hT q) hq1 ha
  rw [hid] at hbound
  exact hbound

/-- The same equation isolates the original residual F(a) against l(a)(exp(t-a exp(t)-(-a))-1). -/
theorem actualCritical_balance_residual_form {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)-
        ((criticalMultiplicity N T : ℝ)-1)*
          (Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)-
            actualCriticalOuterCoordinate hN hT q*
              Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)))-
            Real.exp (-actualCriticalOuterCoordinate hN hT q))| ≤ C*(1-q) := by
  obtain ⟨C,hC,hbound⟩ := actualCritical_balance_explicit_error hN hT hm hlength
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with q hbound
  have hEq : ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-actualCriticalOuterCoordinate hN hT q) =
      criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q) := by
    unfold criticalReducedEndpointWeight
    rfl
  calc
    _ = |(actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
        criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q))-
      ((criticalMultiplicity N T : ℝ)-1)*
        Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)-
          actualCriticalOuterCoordinate hN hT q*
            Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)))| := by
      rw [← hEq]
      congr 1
      ring
    _ ≤ C*(1-q) := hbound

#print axioms actualCritical_balance_residual_form

run_cmd do
  for name in [``actualCritical_balance_explicit_error, ``actualCritical_balance_residual_form] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_BALANCE_EXPLICIT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
