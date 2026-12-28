import ExponentialEnergyKernel.ActualInversePowerModelError
import ExponentialEnergyKernel.SourceExponentialErrorTransport
import ExponentialEnergyKernel.AnalyticBranchScalePrefactor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Exact original coordinate recovery from its inverse power and literal predicted base. -/
theorem source_coordinate_scale_ratio_identity {x b q : ℝ} (hx : 0 < x) (hb : 0 < b) (hq : q < 1) :
    x/b^(-1/(1-q)) = Real.exp (-(Real.log (x^(q-1))-Real.log b)/(1-q)) := by
  have he : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  calc
    x/b^(-1/(1-q)) = Real.exp (Real.log x)/Real.exp (Real.log b*(-1/(1-q))) := by
      rw [Real.exp_log hx,Real.rpow_def_of_pos hb]
    _ = Real.exp (Real.log x-Real.log b*(-1/(1-q))) := by rw [Real.exp_sub]
    _ = Real.exp (-(Real.log (x^(q-1))-Real.log b)/(1-q)) := by
      congr 1
      rw [Real.log_rpow hx]
      field_simp [he]
      <;> ring

theorem analyticBranchLevelScale_eq_source_model {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (j : Fin (N+1)) (q : ℝ) :
    analyticBranchLevelScale hN hT j q =
      (sourceTriangularModelValue (criticalMultiplicity N T) (analyticBranchExternalForce hN hT q) j)^(-1/(1-q)) := by
  unfold analyticBranchLevelScale sourceTriangularModelValue
  simp only [Nat.cast_add,Nat.cast_one,mul_comm]

/-- Actual source coordinate relative error, after literal logarithm and negative-epsilon transport. -/
theorem actual_coordinate_eventual_exponential_relative_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (j : Fin (N+1)) (hj0 : 0 < j) (hjM : j.val < criticalMultiplicity N T) :
    SourceExponentialError (fun q : ℝ => actualPowerMinimizer N T q j/analyticBranchLevelScale hN hT j q-1) := by
  have hAj := actual_inverse_power_eventual_exponential_model_error hN hT hm hstrict j hj0 hjM
  let M : ℝ → ℝ := fun q => sourceTriangularModelValue (criticalMultiplicity N T) (analyticBranchExternalForce hN hT q) j
  let a : ℝ := M 1
  have hmpos : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
  have hjpos : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast (show 0 < j.val from hj0)
  have ha : 0 < a := by
    dsimp [a,M,sourceTriangularModelValue]
    exact div_pos (mul_pos hmpos (analyticBranchExternalForce_positive_at_one hN hT)) (mul_pos hjpos (by positivity))
  have hMlim : Tendsto M (nhdsWithin 1 (Set.Iio 1)) (nhds a) := by
    exact (((analyticBranchExternalForce_analyticAt hN hT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul
      (criticalMultiplicity N T : ℝ)).div_const ((j.val : ℝ)*((j.val : ℝ)+1))
  have hAlim : Tendsto (fun q => actualClusterLevelInversePower N T q j) (nhdsWithin 1 (Set.Iio 1)) (nhds a) := by
    have h := hAj.tendsto_zero.add hMlim
    simpa only [M,sub_add_cancel,zero_add] using h
  have hlog := source_log_exponential_error ha hAlim hMlim hAj
  have hrelative := hlog.div_epsilon.neg.exp_sub_one
  obtain ⟨c,C,hc,hC,hrelative⟩ := hrelative
  refine ⟨c,C,hc,hC,?_⟩
  have hMpos := hMlim.eventually (eventually_gt_nhds ha)
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hrelative,hMpos,hq0,hq1] with q hrelative hMpos hq hq1
  have hidentity := source_coordinate_scale_ratio_identity (actual_coordinate_positive hN hT hq hq1 j hj0) hMpos hq1
  rw [analyticBranchLevelScale_eq_source_model hN hT j q]
  change |actualPowerMinimizer N T q j/(M q)^(-1/(1-q))-1| ≤ _
  rw [hidentity]
  simpa only [actualClusterLevelInversePower,neg_div] using hrelative

#print axioms actual_coordinate_eventual_exponential_relative_error

run_cmd do
  for name in [``source_coordinate_scale_ratio_identity, ``analyticBranchLevelScale_eq_source_model,
      ``actual_coordinate_eventual_exponential_relative_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COORDINATE_RELATIVE_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
