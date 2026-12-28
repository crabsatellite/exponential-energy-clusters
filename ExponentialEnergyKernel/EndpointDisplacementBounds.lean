import ExponentialEnergyKernel.ActualEndpointDisplacements
import ExponentialEnergyKernel.StrictClusterExponentialBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original reflected endpoint displacements are bounded by the actual left cluster outer point. -/
theorem actualEndpointDisplacements_le_outer {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (j : Fin (N+1)) (hj : j.val = criticalMultiplicity N T-1)
    (k : FreeEndpointIndex N T) : actualEndpointDisplacements N T q k ≤ actualPowerMinimizer N T q j := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  unfold actualEndpointDisplacements
  by_cases hk : actualPowerMinimizer N T 1 k.val = 0
  · rw [if_pos hk]
    have hkM := (actualCritical_zero_iff hN hT k.val).mp hk
    have hkj : k.val ≤ j := by change k.val.val ≤ j.val; omega
    exact h.1.2 hkj
  · rw [if_neg hk]
    have hkT : actualPowerMinimizer N T 1 k.val = T := k.property.1.resolve_left hk
    have hc := ordered_minimizer_coordinate_symmetry hN hcrit.1 hcrit.2 k.val
    have hzero : actualPowerMinimizer N T 1 k.val.rev = 0 := by linarith
    have hkM := (actualCritical_zero_iff hN hT k.val.rev).mp hzero
    have hkj : k.val.rev ≤ j := by change k.val.rev.val ≤ j.val; omega
    have hs := positionalPower_minimizer_coordinate_symmetry hN hq (le_of_lt hq1) h.1 h.2 k.val
    have hcoord : T-actualPowerMinimizer N T q k.val = actualPowerMinimizer N T q k.val.rev := by linarith
    rw [hcoord]
    exact h.1.2 hkj

theorem actualEndpointDisplacements_norm_le_outer {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (j : Fin (N+1)) (hj : j.val = criticalMultiplicity N T-1) :
    ‖actualEndpointDisplacements N T q‖ ≤ actualPowerMinimizer N T q j := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  apply (pi_norm_le_iff_of_nonneg (h.1.1 j).1).mpr
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (actualEndpointDisplacements_nonnegative hT hq k)]
  exact actualEndpointDisplacements_le_outer hN hT hq hq1 j hj k

/-- The source's actual endpoint displacement norm inherits the exact original strict-rate exponential scale. -/
theorem actualEndpointDisplacements_eventual_exponential_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖actualEndpointDisplacements N T q‖ ≤ Real.exp (-c/(1-q)) := by
  obtain ⟨j,hj,c,hc,hbound⟩ := actual_strict_cluster_diameter_eventual_exponential_bound hN hT hm hstrict
  refine ⟨c,hc,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hbound,hq0,hq1] with q hbound hq hq1
  exact (actualEndpointDisplacements_norm_le_outer hN hT hq hq1 j hj).trans hbound

#print axioms actualEndpointDisplacements_eventual_exponential_bound

run_cmd do
  for name in [``actualEndpointDisplacements_le_outer, ``actualEndpointDisplacements_norm_le_outer,
      ``actualEndpointDisplacements_eventual_exponential_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_ENDPOINT_DISPLACEMENT_BOUNDS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
