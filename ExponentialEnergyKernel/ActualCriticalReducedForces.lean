import ExponentialEnergyKernel.ActualCriticalReducedOptimizer
import ExponentialEnergyKernel.SourceBalancedBlock

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- Original v(a) is the actual left force at the first true old interior point. -/
def actualCriticalReducedCommonForce {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (a : ℝ) : ℝ :=
  leftForce (actualCriticalReducedConfiguration hN hT a) (criticalFirstPositiveIndex hN hT)

/-- Literal source l(a)=r exp(-a), with r=m-1. -/
def criticalReducedEndpointWeight (N : ℕ) (T a : ℝ) : ℝ :=
  ((criticalMultiplicity N T : ℝ)-1)*Real.exp (-a)

theorem actualCriticalReducedCommonForce_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    0 < actualCriticalReducedCommonForce hN hT a := by
  have hi : (0 : Fin (N+1)) < criticalFirstPositiveIndex hN hT := by
    change 0 < (criticalFirstPositiveIndex hN hT).val
    rw [(criticalFirstPositiveIndex_spec hN hT).2]
    exact (criticalMultiplicity_bounds hN hT).1
  exact leftForce_positive _ hi

theorem actualCriticalReducedCommonForce_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (actualCriticalReducedCommonForce hN hT) 0 := by
  classical
  have hcoords := analyticAt_pi_iff.mp (actualCriticalReducedConfiguration_analyticAt hN hT)
  unfold actualCriticalReducedCommonForce leftForce
  apply Finset.analyticAt_fun_sum
  intro k _
  by_cases hk : k < criticalFirstPositiveIndex hN hT
  · simp only [if_pos hk]
    exact analyticAt_rexp.comp (hcoords k |>.sub (hcoords (criticalFirstPositiveIndex hN hT)))
  · simp only [if_neg hk]
    exact analyticAt_const

/-- The true critical reduced force is r at a=0, from the actual original critical coefficient. -/
theorem actualCriticalReducedCommonForce_at_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    actualCriticalReducedCommonForce hN hT 0 = (criticalMultiplicity N T : ℝ)-1 := by
  rw [actualCriticalReducedCommonForce,actualCriticalReducedConfiguration_at_zero]
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := critical_firstPositive_isInterior_of_exists hN hT hex
  have hu := firstInterior_force_positive hN hcrit.1 hcrit.2 hi
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hLambda := criticalLambda_eq_of_original_critical_length hN hT hm hlength
  unfold criticalLambda at hLambda
  rw [if_pos hex] at hLambda
  have hfactor : (leftForce (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT)-
      ((criticalMultiplicity N T : ℝ)-1))*
      (leftForce (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT)+(criticalMultiplicity N T : ℝ)) = 0 := by
    nlinarith only [hLambda]
  have hn : leftForce (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT)+(criticalMultiplicity N T : ℝ) ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hn)

theorem actualCritical_old_block_iff {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T)
    (k : Fin (N+1)) :
    (0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) ↔
      criticalFirstPositiveIndex hN hT ≤ k ∧ k ≤ (criticalFirstPositiveIndex hN hT).rev := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := critical_firstPositive_isInterior_of_exists hN hT hex
  have he := interiorIndices_eq_interval hN hcrit.1 hcrit.2 hi
  have hmemb : k ∈ interiorIndices T (actualPowerMinimizer N T 1) ↔ k ∈ Finset.Icc
      (criticalFirstPositiveIndex hN hT) (criticalFirstPositiveIndex hN hT).rev := by rw [he]
  simpa only [interiorIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc] using hmemb

theorem actualCriticalReducedConfiguration_eventually_old_block_balanced {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    ∀ᶠ a : ℝ in nhds 0, ∀ k : Fin (N+1), criticalFirstPositiveIndex hN hT ≤ k →
      k ≤ (criticalFirstPositiveIndex hN hT).rev →
      leftForce (actualCriticalReducedConfiguration hN hT a) k = rightForce (actualCriticalReducedConfiguration hN hT a) k := by
  have hs := actualCriticalReducedOldCoordinates_eventually_stationary hN hT
  filter_upwards [hs] with a hs
  intro k hik hki
  have hk := (actualCritical_old_block_iff hN hT hex k).mpr ⟨hik,hki⟩
  have he := congrFun hs (⟨k,hk⟩ : OldInteriorIndex N T)
  change powerRightForce 1 (actualCriticalReducedConfiguration hN hT a) k-
    powerLeftForce 1 (actualCriticalReducedConfiguration hN hT a) k = 0 at he
  rw [powerRightForce_at_one,powerLeftForce_at_one] at he
  exact (sub_eq_zero.mp he).symm

/-- Actual old points share the source v(a), using the original two force recursions. -/
theorem actualCriticalReducedCommonForce_eventually_common {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    ∀ᶠ a : ℝ in nhds 0, ∀ k : OldInteriorIndex N T,
      actualCriticalReducedCommonForce hN hT a = leftForce (actualCriticalReducedConfiguration hN hT a) k.val := by
  have hb := actualCriticalReducedConfiguration_eventually_old_block_balanced hN hT hex
  filter_upwards [hb] with a hb
  intro k
  have hk := (actualCritical_old_block_iff hN hT hex k.val).mp k.property
  exact source_balanced_block_common_force _ k.val _ hk.1 (fun j hij hjk => hb j hij (hjk.trans hk.2))

/-- Exact original old-interior logarithmic block positions, including the singleton p=1 branch. -/
theorem actualCriticalReducedConfiguration_eventual_logarithmic_block {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    ∀ᶠ a : ℝ in nhds 0, ∀ k : OldInteriorIndex N T,
      actualCriticalReducedConfiguration hN hT a k.val =
        actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)+
          ((k.val.val-(criticalFirstPositiveIndex hN hT).val : ℕ) : ℝ)*
            Real.log (1+1/actualCriticalReducedCommonForce hN hT a) := by
  have hb := actualCriticalReducedConfiguration_eventually_old_block_balanced hN hT hex
  filter_upwards [hb] with a hb
  intro k
  have hk := (actualCritical_old_block_iff hN hT hex k.val).mp k.property
  exact source_balanced_block_position_formula _ k.val _ hk.1
    (fun j hij hjk => hb j hij (hjk.trans hk.2)) (actualCriticalReducedCommonForce_positive hN hT a)

#print axioms actualCriticalReducedConfiguration_eventual_logarithmic_block

run_cmd do
  for name in [``actualCriticalReducedCommonForce_positive, ``actualCriticalReducedCommonForce_analyticAt,
      ``actualCriticalReducedCommonForce_at_zero, ``actualCritical_old_block_iff,
      ``actualCriticalReducedConfiguration_eventually_old_block_balanced,
      ``actualCriticalReducedCommonForce_eventually_common, ``actualCriticalReducedConfiguration_eventual_logarithmic_block] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_FORCES_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
