import ExponentialEnergyKernel.ActualCriticalReducedResidual
import ExponentialEnergyKernel.GeneralForceEnergy

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

theorem actualCritical_all_endpoint_count {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    2*criticalMultiplicity N T = N+1 := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hno : ¬ ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T := by
    intro hex
    have hpos := critical_interior_exists_iff_count_positive.mp hex
    rw [hp0] at hpos
    omega
  exact minimizer_noInterior_even_count hN hT hcrit.1 hcrit.2 hno (criticalFirstPositiveIndex_spec hN hT).1

/-- The original p=0 residual uses its explicit actual right force and actual pinned left force. -/
theorem actualCriticalReducedResidual_all_endpoint_formula {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    ∀ᶠ a : ℝ in nhds 0,
      actualCriticalReducedResidual hN hT a =
        ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-(T-a))+Real.exp (-(T-2*a))-
          ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-a) := by
  have hcount := actualCritical_all_endpoint_count hN hT hp0
  have hs := actualCriticalReducedConfiguration_eventually_symmetric hN hT hm
  filter_upwards [hs] with a hs
  let x := actualCriticalReducedConfiguration hN hT a
  let o := criticalOuterIndex hN hT
  let r : Fin N := ⟨criticalMultiplicity N T-1,by have hM := (criticalMultiplicity_bounds hN hT).2; omega⟩
  have hro : r.castSucc = o := by apply Fin.ext; rfl
  have hrr : r.succ = o.rev := by
    apply Fin.ext
    rw [Fin.val_succ,Fin.val_rev]
    dsimp [r,o,criticalOuterIndex]
    omega
  have hxo : x o = a := by
    change actualCriticalReducedConfiguration hN hT a o = a
    rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a o
      ((actualCritical_zero_iff hN hT o).mpr (criticalOuterIndex_in_cluster hN hT)),if_pos rfl]
  have hxr : x o.rev = T-a := by
    change actualCriticalReducedConfiguration hN hT a o.rev = T-a
    rw [actualCriticalReducedConfiguration_at_critical_T hN hT hm a o.rev
      (criticalOuterIndex_reflected_at_T hN hT),if_pos rfl]
  have hmX : mirror T x = x := by
    funext j
    change T-x j.rev = x j
    have h := hs j
    change x j+x j.rev = T at h
    linarith
  have hL : leftForce x o = criticalReducedEndpointWeight N T a := actualCriticalReduced_outer_left_force hN hT hm a
  have hR : rightForce x o.rev = criticalReducedEndpointWeight N T a := by
    have h := leftForce_mirror T x o
    rw [hmX,hL] at h
    exact h.symm
  have hrec := rightForce_recursion x r
  rw [hro,hrr,hxo,hxr,hR] at hrec
  have hprod : Real.exp (a-(T-a))*Real.exp (-a) = Real.exp (-(T-a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : Real.exp (a-(T-a)) = Real.exp (-(T-2*a)) := by congr 1; ring
  change rightForce x o-leftForce x o = _
  rw [hrec,hL]
  unfold criticalReducedEndpointWeight
  calc
    _ = ((criticalMultiplicity N T : ℝ)-1)*(Real.exp (a-(T-a))*Real.exp (-a))+
        Real.exp (a-(T-a))-((criticalMultiplicity N T : ℝ)-1)*Real.exp (-a) := by ring
    _ = _ := by rw [hprod,he]

theorem actualCritical_all_endpoint_exp_length {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    Real.exp (-T) = ((criticalMultiplicity N T : ℝ)-1)/(criticalMultiplicity N T : ℝ) := by
  have hcount := actualCritical_all_endpoint_count hN hT hp0
  have hc : ((N+1 : ℕ) : ℝ) = 2*(criticalMultiplicity N T : ℝ) := by exact_mod_cast hcount.symm
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hTlog : T = Real.log ((criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1)) := by
    calc
      T = sourceCriticalLength N T := hlength
      _ = _ := by unfold sourceCriticalLength; rw [hc]; ring
  calc
    Real.exp (-T) = Real.exp (-Real.log ((criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1))) :=
      congrArg (fun s : ℝ => Real.exp (-s)) hTlog
    _ = _ := by rw [Real.exp_neg,Real.exp_log (div_pos (by linarith) (by linarith)),inv_div]

theorem actualCriticalReducedResidual_zero_of_all_endpoint {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    actualCriticalReducedResidual hN hT 0 = 0 := by
  have hEq : actualCriticalReducedResidual hN hT =ᶠ[nhds 0] (fun a : ℝ =>
      ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-(T-a))+Real.exp (-(T-2*a))-
        ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-a)) :=
    actualCriticalReducedResidual_all_endpoint_formula hN hT hm hp0
  have hz := Filter.EventuallyEq.eq_of_nhds hEq
  simp only [mul_zero,sub_zero,neg_zero,Real.exp_zero,mul_one] at hz
  rw [hz,actualCritical_all_endpoint_exp_length hN hT hm hlength hp0]
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  field_simp [show (criticalMultiplicity N T : ℝ) ≠ 0 by linarith]
  <;> ring

/-- Direct source p=0 force differentiation gives the same displayed D with n=2m. -/
theorem actualCriticalReducedResidual_hasDerivAt_of_all_endpoint {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hp0 : interiorCount T (actualPowerMinimizer N T 1) = 0) :
    HasDerivAt (actualCriticalReducedResidual hN hT) (criticalResidualSlope N T) 0 := by
  have hE1 : HasDerivAt (fun a : ℝ => Real.exp (-(T-a))) (Real.exp (-T)) 0 := by
    simpa only [id_eq,Pi.neg_apply,sub_zero,neg_neg,mul_one] using ((hasDerivAt_id (0 : ℝ)).const_sub T).neg.exp
  have hE2 : HasDerivAt (fun a : ℝ => Real.exp (-(T-2*a))) (2*Real.exp (-T)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub T).neg.exp using 1
    <;> (try simp only [id_eq,Pi.neg_apply,mul_zero,sub_zero,neg_neg,mul_one]) <;> ring
  have hfn := ((hE1.const_mul ((criticalMultiplicity N T : ℝ)-1)).add hE2).sub
    (criticalReducedEndpointWeight_hasDerivAt_zero N T)
  have hEq : actualCriticalReducedResidual hN hT =ᶠ[nhds 0] (fun a : ℝ =>
      ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-(T-a))+Real.exp (-(T-2*a))-
        ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-a)) :=
    actualCriticalReducedResidual_all_endpoint_formula hN hT hm hp0
  have hactual := hfn.congr_of_eventuallyEq hEq
  convert hactual using 1
  have hcount := actualCritical_all_endpoint_count hN hT hp0
  have hc : ((N+1 : ℕ) : ℝ) = 2*(criticalMultiplicity N T : ℝ) := by exact_mod_cast hcount.symm
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hmne : (criticalMultiplicity N T : ℝ) ≠ 0 := by linarith
  have hfactor : 2*(criticalMultiplicity N T : ℝ)-1 ≠ 0 := by linarith
  have hDvalue : criticalResidualSlope N T =
      ((criticalMultiplicity N T : ℝ)-1)*(2*(criticalMultiplicity N T : ℝ)+1)/(criticalMultiplicity N T : ℝ) := by
    unfold criticalResidualSlope
    rw [hc]
    apply (div_eq_div_iff (mul_ne_zero hmne hfactor) hmne).mpr
    ring
  rw [hDvalue,actualCritical_all_endpoint_exp_length hN hT hm hlength hp0]
  field_simp [hmne]
  <;> ring

#print axioms actualCriticalReducedResidual_hasDerivAt_of_all_endpoint

run_cmd do
  for name in [``actualCritical_all_endpoint_count, ``actualCriticalReducedResidual_all_endpoint_formula,
      ``actualCritical_all_endpoint_exp_length, ``actualCriticalReducedResidual_zero_of_all_endpoint,
      ``actualCriticalReducedResidual_hasDerivAt_of_all_endpoint] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_ALL_ENDPOINT_RESIDUAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
