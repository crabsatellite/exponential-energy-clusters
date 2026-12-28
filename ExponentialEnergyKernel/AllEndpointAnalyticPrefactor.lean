import ExponentialEnergyKernel.AnalyticBranchExternalForce

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The source p=0 branch retains its actual empty old-interior sum. -/
theorem analyticBranchExternalForce_all_endpoint {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) (q : ℝ) :
    analyticBranchExternalForce hN hT q = (criticalMultiplicity N T : ℝ)*powerPairWeight q T := by
  have hcard : Fintype.card (OldInteriorIndex N T) = 0 := by
    rw [← Nat.card_eq_fintype_card,oldInteriorIndex_card,hp0]
  letI : IsEmpty (OldInteriorIndex N T) := Fintype.card_eq_zero_iff.mp hcard
  simp only [analyticBranchExternalForce,Finset.univ_eq_empty,Finset.sum_empty,add_zero]

/-- Literal source all-endpoint logarithmic derivative B'(1)/B(1)=(1-T)log T. -/
theorem analyticBranchExternalForce_all_endpoint_log_derivative {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    deriv (analyticBranchExternalForce hN hT) 1/analyticBranchExternalForce hN hT 1 = (1-T)*Real.log T := by
  have hP : HasDerivAt (fun q : ℝ => T^(q-1)) (Real.log T) 1 := by
    simpa only [id_eq,sub_self,Real.rpow_zero,mul_one] using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_rpow hT
  have hQ : HasDerivAt (fun q : ℝ => T^q) (Real.log T*T) 1 := by
    simpa only [id_eq,Real.rpow_one,mul_one] using (hasDerivAt_id (1 : ℝ)).const_rpow hT
  have hE : HasDerivAt (fun q : ℝ => Real.exp (-(T^q))) (-(Real.log T*T)*Real.exp (-T)) 1 := by
    convert hQ.neg.exp using 1 <;> (try simp only [Pi.neg_apply,Real.rpow_one]) <;> ring
  have hweight : HasDerivAt (fun q : ℝ => powerPairWeight q T) ((1-T)*Real.log T*Real.exp (-T)) 1 := by
    convert hP.mul hE using 1 <;> (try simp only [powerPairWeight,sub_self,Real.rpow_zero,Real.rpow_one]) <;> ring
  have hfun : analyticBranchExternalForce hN hT = fun q : ℝ => (criticalMultiplicity N T : ℝ)*powerPairWeight q T := by
    funext q
    exact analyticBranchExternalForce_all_endpoint hN hT hp0 q
  have hB : HasDerivAt (analyticBranchExternalForce hN hT)
      ((criticalMultiplicity N T : ℝ)*((1-T)*Real.log T*Real.exp (-T))) 1 := by
    rw [hfun]
    exact hweight.const_mul _
  rw [hB.deriv,analyticBranchExternalForce_all_endpoint hN hT hp0 1]
  simp only [powerPairWeight,sub_self,Real.rpow_zero,Real.rpow_one,one_mul]
  have hm : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
  field_simp [ne_of_gt hm,ne_of_gt (Real.exp_pos (-T))]
  <;> ring

/-- The actual original common all-endpoint prefactor is exactly T^(1-T). -/
theorem analyticBranchExternalForce_all_endpoint_prefactor {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    Real.exp (deriv (analyticBranchExternalForce hN hT) 1/analyticBranchExternalForce hN hT 1) = T^(1-T) := by
  rw [analyticBranchExternalForce_all_endpoint_log_derivative hN hT hp0,Real.rpow_def_of_pos hT]
  congr 1
  ring

#print axioms analyticBranchExternalForce_all_endpoint_prefactor

run_cmd do
  for name in [``analyticBranchExternalForce_all_endpoint, ``analyticBranchExternalForce_all_endpoint_log_derivative,
      ``analyticBranchExternalForce_all_endpoint_prefactor] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALL_ENDPOINT_ANALYTIC_PREFACTOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
