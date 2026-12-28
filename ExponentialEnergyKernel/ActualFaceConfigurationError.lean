import ExponentialEnergyKernel.ActualExponentialFaceApproximation
import ExponentialEnergyKernel.ActualFaceBranchGeometry

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original coordinate reconstruction controls every actual endpoint and old interior index. -/
theorem endpointInteriorConfiguration_face_error_le {N : ℕ} {T : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (ya yf : OldInteriorIndex N T → ℝ) :
    ‖endpointInteriorConfiguration N T z ya-oldInteriorFaceConfiguration N T yf‖ ≤
      max ‖z‖ ‖ya-yf‖ := by
  apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg z) (le_max_left _ _))).mpr
  intro j
  unfold endpointInteriorConfiguration oldInteriorFaceConfiguration
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj,Pi.sub_apply]
    exact (norm_le_pi_norm (ya-yf) ⟨j,hj⟩).trans (le_max_right _ _)
  · simp only [dif_neg hj,Pi.sub_apply]
    by_cases hjf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧ j ≠ 0 ∧ j ≠ Fin.last N
    · rw [dif_pos hjf]
      by_cases hj0 : actualPowerMinimizer N T 1 j = 0
      · rw [if_pos hj0,hj0,sub_zero]
        exact (norm_le_pi_norm z ⟨j,hjf⟩).trans (le_max_left _ _)
      · have hjT : actualPowerMinimizer N T 1 j = T := hjf.1.resolve_left hj0
        rw [if_neg hj0,hjT,show T-z ⟨j,hjf⟩-T = -z ⟨j,hjf⟩ by ring,norm_neg]
        exact (norm_le_pi_norm z ⟨j,hjf⟩).trans (le_max_left _ _)
    · rw [dif_neg hjf,sub_self,norm_zero]
      exact le_trans (norm_nonneg z) (le_max_left _ _)

/-- Actual entire original configuration is exponentially close to the constructed fixed face. -/
theorem actualConfiguration_eventual_exponential_face_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖actualPowerMinimizer N T q-oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q)‖ ≤
        C*Real.exp (-c/(1-q)) := by
  obtain ⟨cz,hcz,hz⟩ := actualEndpointDisplacements_eventual_exponential_bound hN hT hm hstrict
  obtain ⟨cy,C,hcy,hC,hy⟩ := actualOldCoordinates_eventual_exponential_face_error hN hT hm hstrict
  let c : ℝ := min cz cy
  refine ⟨c,C+1,lt_min hcz hcy,by linarith,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hz,hy,hq0,hq1] with q hz hy hq hq1
  have he : 0 ≤ 1-q := le_of_lt (sub_pos.mpr hq1)
  have hzE : Real.exp (-cz/(1-q)) ≤ Real.exp (-c/(1-q)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) he)
  have hyE : Real.exp (-cy/(1-q)) ≤ Real.exp (-c/(1-q)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) he)
  have h := endpointInteriorConfiguration_face_error_le (actualEndpointDisplacements N T q)
    (actualCurrentOldCoordinates N T q) (actualAnalyticFaceBranch hN hT q)
  rw [endpointInteriorConfiguration_actual hN hT hq] at h
  apply h.trans
  apply max_le
  · exact (hz.trans hzE).trans (by nlinarith [Real.exp_pos (-c/(1-q))])
  · exact (hy.trans (mul_le_mul_of_nonneg_left hyE (le_of_lt hC))).trans
      (by nlinarith [Real.exp_pos (-c/(1-q))])

#print axioms actualConfiguration_eventual_exponential_face_error

run_cmd do
  for name in [``endpointInteriorConfiguration_face_error_le, ``actualConfiguration_eventual_exponential_face_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_CONFIGURATION_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
