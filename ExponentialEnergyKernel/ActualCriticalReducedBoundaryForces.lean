import ExponentialEnergyKernel.ActualCriticalReducedForces
import ExponentialEnergyKernel.SourcePowerForceIncidence

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- Original effective weight l(a)+1 at the first old point, counting r pinned points and the actual fixed point a. -/
theorem actualCriticalReducedCommonForce_first_point_formula {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) :
    actualCriticalReducedCommonForce hN hT a =
      Real.exp (a-actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT))*
        (criticalReducedEndpointWeight N T a+1) := by
  classical
  let x := actualCriticalReducedConfiguration hN hT a
  let i := criticalFirstPositiveIndex hN hT
  let o := criticalOuterIndex hN hT
  have hiv : i.val = criticalMultiplicity N T := (criticalFirstPositiveIndex_spec hN hT).2
  have hoi : o < i := by change o.val < i.val; dsimp [o,criticalOuterIndex]; rw [hiv]; omega
  have hozero := (actualCritical_zero_iff hN hT o).mpr (criticalOuterIndex_in_cluster hN hT)
  have hxo : x o = a := by
    change actualCriticalReducedConfiguration hN hT a o = a
    rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a o hozero,if_pos rfl]
  have he : ∀ k : Fin (N+1), (if k < i then Real.exp (x k-x i) else 0) =
      (if k < i then Real.exp (-x i) else 0)+(if k = o then Real.exp (a-x i)-Real.exp (-x i) else 0) := by
    intro k
    by_cases hko : k = o
    · subst k
      rw [if_pos hoi,if_pos hoi,if_pos rfl,hxo]
      ring
    · rw [if_neg hko,add_zero]
      by_cases hki : k < i
      · have hkM : k.val < criticalMultiplicity N T := by rw [← hiv]; exact hki
        have hk0 := (actualCritical_zero_iff hN hT k).mpr hkM
        have hxk : x k = 0 := by
          change actualCriticalReducedConfiguration hN hT a k = 0
          rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a k hk0,if_neg hko]
        rw [if_pos hki,if_pos hki,hxk,zero_sub]
      · rw [if_neg hki,if_neg hki]
  have hsum : leftForce x i = (criticalMultiplicity N T : ℝ)*Real.exp (-x i)+
      (Real.exp (a-x i)-Real.exp (-x i)) := by
    unfold leftForce
    simp_rw [he]
    rw [Finset.sum_add_distrib,source_preceding_point_constant_sum,Finset.sum_ite_eq']
    simp only [Finset.mem_univ,if_true,hiv]
  have hprod : Real.exp (a-x i)*Real.exp (-a) = Real.exp (-x i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change leftForce x i = Real.exp (a-x i)*(criticalReducedEndpointWeight N T a+1)
  rw [hsum]
  unfold criticalReducedEndpointWeight
  calc
    _ = ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-x i)+Real.exp (a-x i) := by ring
    _ = ((criticalMultiplicity N T : ℝ)-1)*(Real.exp (a-x i)*Real.exp (-a))+Real.exp (a-x i) := by rw [hprod]
    _ = _ := by ring

/-- The first original old-point offset is the literal source log((l+1)/v). -/
theorem actualCriticalReduced_first_point_offset {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) :
    actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)-a =
      Real.log ((criticalReducedEndpointWeight N T a+1)/actualCriticalReducedCommonForce hN hT a) := by
  have hf := actualCriticalReducedCommonForce_first_point_formula hN hT hm a
  have hv := actualCriticalReducedCommonForce_positive hN hT a
  have hprod : Real.exp (a-actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT))*
      Real.exp (actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)-a) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hvr : actualCriticalReducedCommonForce hN hT a*
      Real.exp (actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)-a) =
      criticalReducedEndpointWeight N T a+1 := by
    rw [hf]
    calc
      _ = (criticalReducedEndpointWeight N T a+1)*
          (Real.exp (a-actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT))*
            Real.exp (actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)-a)) := by ring
      _ = criticalReducedEndpointWeight N T a+1 := by rw [hprod,mul_one]
  have hr : (criticalReducedEndpointWeight N T a+1)/actualCriticalReducedCommonForce hN hT a =
      Real.exp (actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)-a) :=
    (div_eq_iff (ne_of_gt hv)).mpr (by nlinarith only [hvr])
  rw [hr,Real.log_exp]

/-- Actual left force at the fixed outer point a is exactly l(a)=r exp(-a). -/
theorem actualCriticalReduced_outer_left_force {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) :
    leftForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT) = criticalReducedEndpointWeight N T a := by
  classical
  let o := criticalOuterIndex hN hT
  have hozero := (actualCritical_zero_iff hN hT o).mpr (criticalOuterIndex_in_cluster hN hT)
  have hxo : actualCriticalReducedConfiguration hN hT a o = a := by
    rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a o hozero,if_pos rfl]
  have he : (∑ k : Fin (N+1), if k < o then
      Real.exp (actualCriticalReducedConfiguration hN hT a k-actualCriticalReducedConfiguration hN hT a o) else 0) =
      ∑ k : Fin (N+1), if k < o then Real.exp (-a) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k < o
    · have hkM : k.val < criticalMultiplicity N T := lt_trans hk (criticalOuterIndex_in_cluster hN hT)
      have hk0 := (actualCritical_zero_iff hN hT k).mpr hkM
      rw [if_pos hk,if_pos hk,actualCriticalReducedConfiguration_at_critical_zero hN hT hm a k hk0,
        if_neg (ne_of_lt hk),hxo,zero_sub]
    · rw [if_neg hk,if_neg hk]
  unfold leftForce
  rw [he,source_preceding_point_constant_sum]
  dsimp [o,criticalOuterIndex,criticalReducedEndpointWeight]
  rw [Nat.cast_sub (by omega : 1 ≤ criticalMultiplicity N T),Nat.cast_one]

/-- Original force recursion gives the true right force v(v+1)/(l+1) at a. -/
theorem actualCriticalReduced_outer_right_force_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    ∀ᶠ a : ℝ in nhds 0,
      rightForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT) =
        actualCriticalReducedCommonForce hN hT a*(actualCriticalReducedCommonForce hN hT a+1)/
          (criticalReducedEndpointWeight N T a+1) := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := critical_firstPositive_isInterior_of_exists hN hT hex
  have hirev := firstInterior_le_rev hN hcrit.1 hcrit.2 hi
  have hb := actualCriticalReducedConfiguration_eventually_old_block_balanced hN hT hex
  filter_upwards [hb] with a hb
  let x := actualCriticalReducedConfiguration hN hT a
  let i := criticalFirstPositiveIndex hN hT
  let o := criticalOuterIndex hN hT
  let r : Fin N := ⟨criticalMultiplicity N T-1,by have hM := (criticalMultiplicity_bounds hN hT).2; omega⟩
  have hro : r.castSucc = o := by apply Fin.ext; rfl
  have hri : r.succ = i := by apply Fin.ext; dsimp [r,i]; rw [(criticalFirstPositiveIndex_spec hN hT).2]; omega
  have hbalance : leftForce x i = rightForce x i := hb i le_rfl hirev
  have hxo : x o = a := by
    change actualCriticalReducedConfiguration hN hT a o = a
    rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a o
      ((actualCritical_zero_iff hN hT o).mpr (criticalOuterIndex_in_cluster hN hT)),if_pos rfl]
  have hrec := rightForce_recursion x r
  rw [hro,hri,← hbalance,hxo] at hrec
  have hf := actualCriticalReducedCommonForce_first_point_formula hN hT hm a
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hl0 : 0 < criticalReducedEndpointWeight N T a+1 := by
    unfold criticalReducedEndpointWeight
    have hpos := Real.exp_pos (-a)
    nlinarith [mul_pos (by linarith : 0 < (criticalMultiplicity N T : ℝ)-1) hpos]
  have he : Real.exp (a-x i) = actualCriticalReducedCommonForce hN hT a/(criticalReducedEndpointWeight N T a+1) :=
    (eq_div_iff (ne_of_gt hl0)).mpr hf.symm
  change rightForce x o = _
  rw [hrec,he]
  change (actualCriticalReducedCommonForce hN hT a/(criticalReducedEndpointWeight N T a+1))*
    (actualCriticalReducedCommonForce hN hT a+1) = _
  ring

/-- Literal source residual F(a), with the actual reduced right-minus-left force as consumer. -/
theorem actualCriticalReduced_outer_residual_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    ∀ᶠ a : ℝ in nhds 0,
      rightForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT)-
        leftForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT) =
      (actualCriticalReducedCommonForce hN hT a*(actualCriticalReducedCommonForce hN hT a+1)-
        criticalReducedEndpointWeight N T a*(criticalReducedEndpointWeight N T a+1))/(criticalReducedEndpointWeight N T a+1) := by
  have hr := actualCriticalReduced_outer_right_force_eventually hN hT hm hex
  filter_upwards [hr] with a hr
  rw [hr,actualCriticalReduced_outer_left_force hN hT hm a]
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hn : criticalReducedEndpointWeight N T a+1 ≠ 0 := by
    unfold criticalReducedEndpointWeight
    have hpos := mul_pos (by linarith : 0 < (criticalMultiplicity N T : ℝ)-1) (Real.exp_pos (-a))
    linarith
  field_simp [hn]
  <;> ring

#print axioms actualCriticalReduced_outer_residual_eventually

run_cmd do
  for name in [``actualCriticalReducedCommonForce_first_point_formula, ``actualCriticalReduced_first_point_offset,
      ``actualCriticalReduced_outer_left_force, ``actualCriticalReduced_outer_right_force_eventually,
      ``actualCriticalReduced_outer_residual_eventually] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_BOUNDARY_FORCES_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
