import ExponentialEnergyKernel.ActualCriticalCluster
import ExponentialEnergyKernel.GeneralPrefixCuts

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

def criticalFirstPositiveIndex {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : Fin (N+1) :=
  Classical.choose (actualCritical_firstPositive hN hT)

theorem criticalFirstPositiveIndex_spec {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    firstPositive (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT) ∧
      (criticalFirstPositiveIndex hN hT).val = criticalMultiplicity N T :=
  Classical.choose_spec (actualCritical_firstPositive hN hT)

theorem critical_firstPositive_isInterior_of_exists {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    firstInterior T (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT) := by
  have hi := (criticalFirstPositiveIndex_spec hN hT).1
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  obtain ⟨k, hk0, hkT⟩ := hex
  have hik : criticalFirstPositiveIndex hN hT ≤ k := by
    by_contra hn
    have hz := hi.2 k (lt_of_not_ge hn)
    linarith
  exact ⟨hi.1, (h.1.2 hik).trans_lt hkT, hi.2⟩

theorem critical_interior_exists_iff_count_positive {N : ℕ} {T : ℝ} :
    (∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) ↔
      0 < interiorCount T (actualPowerMinimizer N T 1) := by
  classical
  unfold interiorCount interiorIndices
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Literal two-branch Lambda in the manuscript, using actual u only on its interior branch. -/
def criticalLambda {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : ℝ :=
  if ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T then
    leftForce (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT)*
      (leftForce (actualPowerMinimizer N T 1) (criticalFirstPositiveIndex hN hT)+1)
  else (criticalMultiplicity N T : ℝ)^2*Real.exp (-T)

/-- Source exact Lambda=mB transport consumes both literal branches, including p=0. -/
theorem criticalLambda_eq_m_mul_B {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    criticalLambda hN hT = (criticalMultiplicity N T : ℝ)*criticalExternalForce N T := by
  classical
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := (criticalFirstPositiveIndex_spec hN hT).1
  have hm : (criticalMultiplicity N T : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
    exact ne_of_gt hp
  unfold criticalLambda
  split_ifs with hex
  · have hiI := critical_firstPositive_isInterior_of_exists hN hT hex
    rw [criticalExternalForce_at_firstPositive hN hT hi, firstInterior_external_force hN h.1 h.2 hiI]
    change _ = (criticalMultiplicity N T : ℝ)*(_/(criticalMultiplicity N T : ℝ))
    field_simp [hm]
  · rw [criticalExternalForce_at_firstPositive hN hT hi,
      minimizer_noInterior_external_force hN hT h.1 h.2 hex hi]
    unfold criticalMultiplicity
    ring

theorem criticalExternalForce_eq_Lambda_div_m {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    criticalExternalForce N T = criticalLambda hN hT/(criticalMultiplicity N T : ℝ) := by
  have hm : (criticalMultiplicity N T : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
    exact ne_of_gt hp
  rw [criticalLambda_eq_m_mul_B hN hT]
  field_simp [hm]

theorem criticalExternalForce_lower {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (criticalMultiplicity N T : ℝ)-1 ≤ criticalExternalForce N T := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := (criticalFirstPositiveIndex_spec hN hT).1
  by_cases hm : 2 ≤ criticalMultiplicity N T
  · rw [criticalExternalForce_at_firstPositive hN hT hi]
    exact firstPositive_external_force_lower hN hT h.1 h.2 hi hm
  · have hmpos := (criticalMultiplicity_bounds hN hT).1
    have hmone : criticalMultiplicity N T = 1 := by omega
    rw [hmone]
    norm_num
    exact le_of_lt (criticalExternalForce_positive hN hT)

/-- The literal source first-order bound is proved for both actual critical branches. -/
theorem criticalLambda_lower {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) ≤ criticalLambda hN hT := by
  rw [criticalLambda_eq_m_mul_B hN hT]
  exact mul_le_mul_of_nonneg_left (criticalExternalForce_lower hN hT) (Nat.cast_nonneg _)

#print axioms criticalLambda_lower

run_cmd do
  for name in [``criticalFirstPositiveIndex_spec, ``critical_firstPositive_isInterior_of_exists,
      ``critical_interior_exists_iff_count_positive, ``criticalLambda_eq_m_mul_B,
      ``criticalExternalForce_eq_Lambda_div_m, ``criticalExternalForce_lower, ``criticalLambda_lower] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_FORCE_PARAMETERS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
