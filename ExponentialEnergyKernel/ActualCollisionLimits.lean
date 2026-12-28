import ExponentialEnergyKernel.CriticalClusterRestriction
import ExponentialEnergyKernel.SourceCollisionInduction
import ExponentialEnergyKernel.CriticalForceParameters
import Mathlib.Topology.Bases

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original actual simultaneous subsequential limits consume the exact original source induction. -/
theorem actualInversePowerVector_sequence_formula {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1)))
    (a : (Fin (N+1) × Fin (N+1)) → ℝ)
    (ha : Tendsto (fun n => actualInversePowerVector N T (ψ n)) atTop (nhds a))
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    a (i,j) = (criticalMultiplicity N T : ℝ)*criticalExternalForce N T/
      (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)) := by
  have hc := criticalMultiplicity_sub_add hN hT
  have hi : i.val < criticalMultiplicity N T := lt_trans hij hj
  let i' : Fin (criticalMultiplicity N T-1+1) := ⟨i.val, by omega⟩
  let j' : Fin (criticalMultiplicity N T-1+1) := ⟨j.val, by omega⟩
  have hiEq : criticalClusterIndex hN hT i' = i := Fin.ext rfl
  have hjEq : criticalClusterIndex hN hT j' = j := Fin.ext rfl
  have hformula := source_collision_matrix_formula (criticalMultiplicity N T-1)
    (criticalRestrictedMatrix hN hT a) (criticalExternalForce N T) (criticalExternalForce_positive hN hT)
    (criticalRestrictedMatrix_limit_minrule hN hT ψ hψ a ha)
    (criticalRestrictedMatrix_limit_cuts hN hT ψ hψ a ha) i' j' hij
  unfold criticalRestrictedMatrix at hformula
  rw [hiEq, hjEq] at hformula
  change a (i,j) = ((criticalMultiplicity N T-1+1 : ℕ) : ℝ)*criticalExternalForce N T/
    (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)) at hformula
  rw [hc] at hformula
  exact hformula

def actualCollisionLimitVector (N : ℕ) (T : ℝ) (p : Fin (N+1) × Fin (N+1)) : ℝ :=
  if p.1 < p.2 ∧ p.2.val < criticalMultiplicity N T then
    (criticalMultiplicity N T : ℝ)*criticalExternalForce N T/(((p.2.val+1 : ℕ) : ℝ)*(p.2.val : ℝ)) else 0

/-- Every actual cluster point is the source's same full vector, so all original pair limits are full limits. -/
theorem actualInversePowerVector_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualInversePowerVector N T) (nhdsWithin 1 (Set.Iio 1)) (nhds (actualCollisionLimitVector N T)) := by
  apply (actualInversePowerVector_compact (N := N) T).tendsto_nhds_of_unique_mapClusterPt
    (actualInversePowerVector_eventually_mem hN hT)
  intro a haBound hcluster
  obtain ⟨ψ, ha, hψ⟩ := hcluster.exists_seq_tendsto
  funext p
  unfold actualCollisionLimitVector
  by_cases hp : p.1 < p.2 ∧ p.2.val < criticalMultiplicity N T
  · rw [if_pos hp]
    exact actualInversePowerVector_sequence_formula hN hT ψ hψ a ha p.1 p.2 hp.1 hp.2
  · rw [if_neg hp]
    have h := (continuous_apply p).continuousAt.tendsto.comp ha
    have hz : Tendsto (fun n : ℕ => (0 : ℝ)) atTop (nhds (a p)) := by
      simpa only [Function.comp_def, actualInversePowerVector, if_neg hp] using h
    exact (tendsto_nhds_unique tendsto_const_nhds hz).symm

/-- The literal source Alimits for each actual original pair, with Lambda's two branches proved. -/
theorem actual_inverse_power_tendsto_Lambda {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => (actualPairDistance N T q i j)^(q-1)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))) := by
  have h := (continuous_apply (i,j)).continuousAt.tendsto.comp (actualInversePowerVector_tendsto hN hT)
  have hp : i < j ∧ j.val < criticalMultiplicity N T := ⟨hij, hj⟩
  rw [criticalLambda_eq_m_mul_B hN hT]
  simpa only [Function.comp_def, actualInversePowerVector, actualCollisionLimitVector, if_pos hp] using h

theorem actual_collision_limit_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) :
    0 < criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)) := by
  have hm : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
  have hjpos : 0 < j.val := by have hi : i.val < j.val := hij; omega
  have hjreal : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast hjpos
  rw [criticalLambda_eq_m_mul_B hN hT]
  exact div_pos (mul_pos hm (criticalExternalForce_positive hN hT)) (mul_pos (by positivity) hjreal)

#print axioms actual_inverse_power_tendsto_Lambda

run_cmd do
  for name in [``actualInversePowerVector_sequence_formula, ``actualInversePowerVector_tendsto,
      ``actual_inverse_power_tendsto_Lambda, ``actual_collision_limit_positive] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COLLISION_LIMITS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
