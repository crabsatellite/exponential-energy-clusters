import ExponentialEnergyKernel.CollisionMinRule
import Mathlib.Topology.Order.Compact

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Exact restriction of actual inverse powers to original ordered cluster pairs; other entries are absent. -/
def actualInversePowerVector (N : ℕ) (T q : ℝ) (p : Fin (N+1) × Fin (N+1)) : ℝ :=
  if p.1 < p.2 ∧ p.2.val < criticalMultiplicity N T then (actualPairDistance N T q p.1 p.2)^(q-1) else 0

def actualInversePowerBudget (N : ℕ) (T : ℝ) : ℝ :=
  2*((criticalMultiplicity N T : ℝ)*criticalExternalForce N T+1)

/-- Source boundedness is simultaneous on every actual finite ordered cluster pair. -/
theorem actualInversePowerVector_eventually_mem {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), actualInversePowerVector N T q ∈
      Set.Icc (fun _ : Fin (N+1) × Fin (N+1) => (0 : ℝ)) (fun _ => actualInversePowerBudget N T) := by
  have hB : 0 < criticalExternalForce N T := criticalExternalForce_positive hN hT
  have hC : 0 ≤ actualInversePowerBudget N T := by unfold actualInversePowerBudget; positivity
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hpoint : ∀ p : Fin (N+1) × Fin (N+1), ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      0 ≤ actualInversePowerVector N T q p ∧ actualInversePowerVector N T q p ≤ actualInversePowerBudget N T := by
    intro p
    by_cases hp : p.1 < p.2 ∧ p.2.val < criticalMultiplicity N T
    · have hb := actualCritical_inverse_power_eventual_bound hN hT p.1 p.2 hp.1 hp.2
      filter_upwards [hb, hpos, hlt] with q hb hq hq1
      unfold actualInversePowerVector
      rw [if_pos hp]
      have hnonneg := le_of_lt (Real.rpow_pos_of_pos (actualPairDistance_positive hN hT hq hq1 p.1 p.2 hp.1) (q-1))
      have hcount : ((criticalMultiplicity N T-p.2.val : ℕ) : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by
        exact_mod_cast Nat.sub_le (criticalMultiplicity N T) p.2.val
      have hbound : 2*(((criticalMultiplicity N T-p.2.val : ℕ) : ℝ)*criticalExternalForce N T+1) ≤
          actualInversePowerBudget N T := by
        unfold actualInversePowerBudget
        nlinarith [mul_le_mul_of_nonneg_right hcount (le_of_lt hB)]
      exact ⟨hnonneg, hb.trans hbound⟩
    · exact Eventually.of_forall (fun q => by unfold actualInversePowerVector; rw [if_neg hp]; exact ⟨le_rfl, hC⟩)
  have hall := Filter.eventually_all.mpr hpoint
  filter_upwards [hall] with q hq
  exact ⟨fun p => (hq p).1, fun p => (hq p).2⟩

theorem actualInversePowerVector_compact {N : ℕ} (T : ℝ) :
    IsCompact (Set.Icc (fun _ : Fin (N+1) × Fin (N+1) => (0 : ℝ))
      (fun _ => actualInversePowerBudget N T)) := isCompact_Icc

/-- Every original simultaneous subsequential vector limit consumes the actual inverse-power min rule. -/
theorem actualInversePowerVector_limit_minrule {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1)))
    (a : (Fin (N+1) × Fin (N+1)) → ℝ)
    (ha : Tendsto (fun n => actualInversePowerVector N T (ψ n)) atTop (nhds a))
    (i j k : Fin (N+1)) (hij : i < j) (hjk : j < k) (hk : k.val < criticalMultiplicity N T) :
    a (i,k) = min (a (i,j)) (a (j,k)) := by
  have hi : i < k := hij.trans hjk
  have hjM : j.val < criticalMultiplicity N T := lt_trans hjk hk
  have hA : Tendsto (fun n => (actualPairDistance N T (ψ n) i j)^(ψ n-1)) atTop (nhds (a (i,j))) := by
    have h := (continuous_apply (i,j)).continuousAt.tendsto.comp ha
    have hp : i < j ∧ j.val < criticalMultiplicity N T := ⟨hij, hjM⟩
    simpa only [Function.comp_def, actualInversePowerVector, if_pos hp] using h
  have hB : Tendsto (fun n => (actualPairDistance N T (ψ n) j k)^(ψ n-1)) atTop (nhds (a (j,k))) := by
    have h := (continuous_apply (j,k)).continuousAt.tendsto.comp ha
    have hp : j < k ∧ k.val < criticalMultiplicity N T := ⟨hjk, hk⟩
    simpa only [Function.comp_def, actualInversePowerVector, if_pos hp] using h
  have hC : Tendsto (fun n => (actualPairDistance N T (ψ n) i k)^(ψ n-1)) atTop (nhds (a (i,k))) := by
    have h := (continuous_apply (i,k)).continuousAt.tendsto.comp ha
    have hp : i < k ∧ k.val < criticalMultiplicity N T := ⟨hi, hk⟩
    simpa only [Function.comp_def, actualInversePowerVector, if_pos hp] using h
  exact tendsto_nhds_unique hC (actual_inverse_power_min_rule hN hT i j k hij hjk ψ hψ hA hB)

#print axioms actualInversePowerVector_limit_minrule

run_cmd do
  for name in [``actualInversePowerVector_eventually_mem, ``actualInversePowerVector_compact,
      ``actualInversePowerVector_limit_minrule] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_INVERSE_POWER_VECTOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
