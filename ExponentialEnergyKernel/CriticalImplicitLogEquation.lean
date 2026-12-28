import ExponentialEnergyKernel.CriticalRateLogDivergence
import ExponentialEnergyKernel.CriticalLengthCoefficient
import ExponentialEnergyKernel.CriticalRatioTendsto

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Exact original implicit logarithmic equation, with the true a and t variables. -/
theorem actualCritical_implicit_log_equation {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      let a := actualCriticalOuterCoordinate hN hT q
      let eps := 1-q
      let L := Real.log (1/a)
      let t := eps*L
      L = Real.log (1/eps)-Real.log L-Real.log (a/t) := by
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have ha0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < actualCriticalOuterCoordinate hN hT q := by
    filter_upwards [hq0,hq1] with q hq hq1
    exact actual_coordinate_positive hN hT hq hq1 _ (criticalOuterIndex_positive hN hT hm)
  have ha1 := (actualCriticalOuterCoordinate_tendsto_zero hN hT).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hq1,ha0,ha1] with q hq1 haq ha1
  dsimp
  let a : ℝ := actualCriticalOuterCoordinate hN hT q
  let eps : ℝ := 1-q
  let L : ℝ := Real.log (1/a)
  let t : ℝ := eps*L
  have heps : 0 < eps := sub_pos.mpr hq1
  have hL : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    exact (one_lt_div haq).mpr ha1
  have ht : 0 < t := mul_pos heps hL
  have hfactor : a = eps*L*(a/t) := by
    dsimp [t]
    field_simp [ne_of_gt heps,ne_of_gt hL,ne_of_gt ht]
    <;> ring
  have hlogfactor : Real.log a = Real.log eps+Real.log L+Real.log (a/t) := by
    conv_lhs => rw [hfactor]
    rw [Real.log_mul (ne_of_gt (mul_pos heps hL)) (ne_of_gt (div_pos haq ht))]
    rw [Real.log_mul (ne_of_gt heps) (ne_of_gt hL)]
  have hLdef : Real.log a = -L := by
    dsimp [L]
    rw [one_div,Real.log_inv]
    ring
  have hepslog : Real.log eps = -Real.log (1/eps) := by
    rw [one_div,Real.log_inv]
    ring
  rw [hLdef,hepslog] at hlogfactor
  linarith

#print axioms actualCritical_implicit_log_equation

run_cmd do
  for name in [``actualCritical_implicit_log_equation] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_IMPLICIT_LOG_EQUATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
