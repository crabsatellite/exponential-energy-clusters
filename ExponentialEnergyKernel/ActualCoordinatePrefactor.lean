import ExponentialEnergyKernel.ActualCoordinateRelativeError

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- One positive exponent and error constant simultaneously cover every original source cluster level. -/
theorem actual_coordinate_uniform_exponential_relative_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ∀ j : Fin (N+1), 0 < j → j.val < criticalMultiplicity N T →
        |actualPowerMinimizer N T q j/analyticBranchLevelScale hN hT j q-1| ≤ C*Real.exp (-c/(1-q)) := by
  classical
  let f : Fin (N+1) → ℝ → ℝ := fun j q => if 0 < j ∧ j.val < criticalMultiplicity N T then
    |actualPowerMinimizer N T q j/analyticBranchLevelScale hN hT j q-1| else 0
  have hf : ∀ j ∈ (Finset.univ : Finset (Fin (N+1))), SourceExponentialError (f j) := by
    intro j _
    by_cases hj : 0 < j ∧ j.val < criticalMultiplicity N T
    · simpa only [SourceExponentialError,f,if_pos hj,abs_abs] using
        actual_coordinate_eventual_exponential_relative_error hN hT hm hstrict j hj.1 hj.2
    · simpa only [f,if_neg hj] using SourceExponentialError.zero
  have hsum := source_exponential_error_sum Finset.univ f hf
  obtain ⟨c,C,hc,hC,hsum⟩ := hsum
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hsum] with q hsum
  have hnonneg : ∀ j : Fin (N+1), 0 ≤ f j q := by intro j; dsimp [f]; split_ifs <;> positivity
  have hsum0 : 0 ≤ ∑ j : Fin (N+1), f j q := Finset.sum_nonneg (fun j _ => hnonneg j)
  rw [abs_of_nonneg hsum0] at hsum
  intro j hj0 hjM
  have hsingle := Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)
  have h := hsingle.trans hsum
  have hcond : 0 < j ∧ j.val < criticalMultiplicity N T := ⟨hj0,hjM⟩
  simpa only [f,if_pos hcond] using h

/-- Actual coordinate asymptotic has the same literal common analytic prefactor at every original level. -/
theorem actual_coordinate_prefactor_ratio_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (j : Fin (N+1)) (hj0 : 0 < j) (hjM : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => actualPowerMinimizer N T q j/criticalLevelScale hN hT j q)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.exp (deriv (analyticBranchExternalForce hN hT) 1/analyticBranchExternalForce hN hT 1))) := by
  have hrelative := actual_coordinate_eventual_exponential_relative_error hN hT hm hstrict j hj0 hjM
  have hratio : Tendsto (fun q : ℝ => actualPowerMinimizer N T q j/analyticBranchLevelScale hN hT j q)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa only [sub_add_cancel,zero_add] using hrelative.tendsto_zero.add_const 1
  have hpredicted := analyticBranchLevelScale_ratio_tendsto hN hT j hj0
  have hlim := hratio.mul hpredicted
  simp only [one_mul] at hlim
  apply hlim.congr'
  have hBpos := (analyticBranchExternalForce_eventually_positive hN hT).filter_mono
    (show nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhds 1 from nhdsWithin_le_nhds)
  have hmpos : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
  have hjpos : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast (show 0 < j.val from hj0)
  filter_upwards [hBpos] with q hBpos
  have hscale : 0 < analyticBranchLevelScale hN hT j q := by
    unfold analyticBranchLevelScale
    apply Real.rpow_pos_of_pos
    exact div_pos (mul_pos hmpos hBpos) (mul_pos (by positivity) hjpos)
  calc
    (actualPowerMinimizer N T q j/analyticBranchLevelScale hN hT j q)*
        (analyticBranchLevelScale hN hT j q/criticalLevelScale hN hT j q) =
        (actualPowerMinimizer N T q j*((analyticBranchLevelScale hN hT j q)⁻¹*analyticBranchLevelScale hN hT j q))*
          (criticalLevelScale hN hT j q)⁻¹ := by simp only [div_eq_mul_inv]; ring
    _ = actualPowerMinimizer N T q j/criticalLevelScale hN hT j q := by
      rw [inv_mul_cancel₀ (ne_of_gt hscale),mul_one]
      rfl

#print axioms actual_coordinate_prefactor_ratio_tendsto

run_cmd do
  for name in [``actual_coordinate_uniform_exponential_relative_error, ``actual_coordinate_prefactor_ratio_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COORDINATE_PREFACTOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
