import ExponentialEnergyKernel.CriticalBalanceAbsorption
import ExponentialEnergyKernel.CriticalBalanceExplicit
import ExponentialEnergyKernel.ActualCriticalResidualExpansion
import ExponentialEnergyKernel.SourceExpComposedExpansion
import ExponentialEnergyKernel.CriticalRateLogDivergence
import ExponentialEnergyKernel.CriticalOuterScale

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem actualCritical_absorbed_balance_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |criticalResidualSlope N T*actualCriticalOuterCoordinate hN hT q-
        ((criticalMultiplicity N T : ℝ)-1)*((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))| ≤
        C*((1-q)+(actualCriticalOuterCoordinate hN hT q)^2+
          ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))^2) := by
  obtain ⟨C0,hC0,hbal⟩ := actualCritical_force_balance_epsilon_error hN hT hm hlength
  obtain ⟨C1,hC1,hres⟩ := actualCriticalReducedResidual_linear_remainder_bound hN hT hm hlength
  obtain ⟨C3,hC3,hcomp⟩ := source_exp_composed_quadratic_remainder
    (a := actualCriticalOuterCoordinate hN hT)
    (t := fun q : ℝ => (1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))
    (actualCriticalOuterCoordinate_tendsto_zero hN hT)
    (actualCriticalOuterCoordinate_log_rate_tendsto_zero hN hT hm
      (criticalLambda_eq_of_original_critical_length hN hT hm hlength))
    (by
      have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
        (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
      have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
      filter_upwards [hq0,hq1] with q hq hq1
      exact le_of_lt (actual_coordinate_positive hN hT hq hq1 _
        (criticalOuterIndex_positive hN hT hm)))
    (by
      have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
      have hL : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < Real.log (1/actualCriticalOuterCoordinate hN hT q) := by
        have ha := (actualCriticalOuterCoordinate_tendsto_zero hN hT).eventually
          (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
        have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
          (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
        filter_upwards [ha,hq0,hq1] with q ha hq hq1
        exact Real.log_pos ((one_lt_div (actual_coordinate_positive hN hT hq hq1 _
          (criticalOuterIndex_positive hN hT hm))).mpr ha)
      filter_upwards [hq1,hL] with q hq1 hL
      positivity)
  obtain ⟨Ce,hCe,hExp⟩ := source_exp_quadratic_remainder
  let r : ℝ := (criticalMultiplicity N T : ℝ)-1
  have hr0 : 0 ≤ r := by
    dsimp [r]
    have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
    linarith
  have ha := actualCriticalOuterCoordinate_tendsto_zero hN hT
  have hE : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q)-
        r*(1-actualCriticalOuterCoordinate hN hT q)| ≤ r*Ce*(actualCriticalOuterCoordinate hN hT q)^2 := by
    have hq := (ha.neg).eventually (by simpa using hExp)
    filter_upwards [hq] with q hq
    unfold criticalReducedEndpointWeight r
    have hmul : |((criticalMultiplicity N T : ℝ)-1)*
        (Real.exp (-actualCriticalOuterCoordinate hN hT q)-1+
          actualCriticalOuterCoordinate hN hT q)| ≤
        ((criticalMultiplicity N T : ℝ)-1)*(Ce*(actualCriticalOuterCoordinate hN hT q)^2) := by
      rw [abs_mul,abs_of_nonneg hr0]
      have hq' : |Real.exp (-actualCriticalOuterCoordinate hN hT q)-1+
          actualCriticalOuterCoordinate hN hT q| ≤
          Ce*(actualCriticalOuterCoordinate hN hT q)^2 := by
        convert hq using 1 <;> ring
      exact mul_le_mul_of_nonneg_left hq' hr0
    convert hmul using 1 <;> ring
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hresq : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)-
        criticalResidualSlope N T*actualCriticalOuterCoordinate hN hT q| ≤
        C1*(actualCriticalOuterCoordinate hN hT q)^2 := by
    filter_upwards [ha.eventually hres] with q hq
    convert hq using 1 <;> simp only [pow_one]
  let C2 : ℝ := r*Ce
  have hC2 : 0 ≤ C2 := by
    dsimp [C2,r]
    have hr0 : 0 ≤ (criticalMultiplicity N T : ℝ)-1 := by linarith
    exact mul_nonneg hr0 (le_of_lt hCe)
  have hCtotal : 0 < C0+C1+C2+r*C3+1 := by
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    nlinarith
  refine ⟨C0+C1+C2+r*C3+1,hCtotal,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hA1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), actualCriticalOuterCoordinate hN hT q < 1 :=
    (actualCriticalOuterCoordinate_tendsto_zero hN hT).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hbalE : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
          criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q)-
        ((criticalMultiplicity N T : ℝ)-1)*
            Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)-
            actualCriticalOuterCoordinate hN hT q*Real.exp ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)))| ≤ C0*(1-q) := by
    filter_upwards [hbal,hq0,hq1] with q hb hq hq1
    have haq := actual_coordinate_positive hN hT hq hq1 _ (criticalOuterIndex_positive hN hT hm)
    have hid := critical_source_summand_identity hq1 haq
    change powerPairWeight q (actualCriticalOuterCoordinate hN hT q) = _ at hid
    rw [hid] at hb
    exact hb
  filter_upwards [hbalE,hresq,hE,hcomp,hq1,hq0,hA1] with q hbal hres hE hcomp hq1 hq0 ha1
  have haq : 0 ≤ actualCriticalOuterCoordinate hN hT q := by
    exact le_of_lt (actual_coordinate_positive hN hT hq0 hq1 _ (criticalOuterIndex_positive hN hT hm))
  have htq : 0 ≤ (1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q) := by
    have hL := hcomp -- positivity is already an input neighborhood; use direct source factors
    have hqpos : 0 ≤ 1-q := le_of_lt (sub_pos.mpr hq1)
    have hlog : 0 ≤ Real.log (1/actualCriticalOuterCoordinate hN hT q) := by
      have haq : 0 < actualCriticalOuterCoordinate hN hT q := actual_coordinate_positive hN hT hq0 hq1 _ (criticalOuterIndex_positive hN hT hm)
      exact Real.log_nonneg ((one_le_div haq).mpr ha1.le)
    exact mul_nonneg hqpos hlog
  have hD : 0 ≤ criticalResidualSlope N T := le_of_lt (criticalResidualSlope_positive hN hm)
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith
  exact critical_balance_absorption (a := actualCriticalOuterCoordinate hN hT q)
    (t := (1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))
    (eps := 1-q) (D := criticalResidualSlope N T) (r := r)
    (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3)
    haq htq (le_of_lt (sub_pos.mpr hq1)) hD hr
    hbal hres (by simpa only [C2] using hE) hcomp (le_of_lt hC0) (le_of_lt hC1) hC2 (le_of_lt hC3)

#print axioms actualCritical_absorbed_balance_eventually

run_cmd do
  for name in [``actualCritical_absorbed_balance_eventually] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_ABSORBED_BALANCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
