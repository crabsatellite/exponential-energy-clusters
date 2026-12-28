import ExponentialEnergyKernel.ActualCriticalAbsorbedBalance
import ExponentialEnergyKernel.CriticalRatioTendsto
import ExponentialEnergyKernel.CriticalCoarseRatioBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Full actual critical ratio theorem: the original absorbed balance itself supplies the coarse bound. -/
theorem actualCritical_outer_ratio_tendsto_final {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    Tendsto (fun q : ℝ => actualCriticalOuterCoordinate hN hT q /
      ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (((criticalMultiplicity N T : ℝ)-1)/criticalResidualSlope N T)) := by
  obtain ⟨C,hC,hbal⟩ := actualCritical_absorbed_balance_eventually hN hT hm hlength
  let a : ℝ → ℝ := actualCriticalOuterCoordinate hN hT
  let t : ℝ → ℝ := fun q => (1-q)*Real.log (1/a q)
  let eps : ℝ → ℝ := fun q => 1-q
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have ha0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < a q := by
    filter_upwards [hq0,hq1] with q hq hq1
    exact actual_coordinate_positive hN hT hq hq1 _ (criticalOuterIndex_positive hN hT hm)
  have ha1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), a q < 1 :=
    (actualCriticalOuterCoordinate_tendsto_zero hN hT).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hLpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < Real.log (1/a q) := by
    filter_upwards [ha0,ha1] with q haq ha1
    exact Real.log_pos ((one_lt_div haq).mpr ha1)
  have htpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < t q := by
    filter_upwards [hq1,hLpos] with q hq hL
    dsimp [t,eps]
    positivity
  have ht : Tendsto t (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    dsimp [t]
    exact actualCriticalOuterCoordinate_log_rate_tendsto_zero hN hT hm
      (criticalLambda_eq_of_original_critical_length hN hT hm hlength)
  have hteps : Tendsto (fun q => t q/eps q) (nhdsWithin 1 (Set.Iio 1)) atTop := by
    dsimp [t,eps]
    simpa only [div_eq_mul_inv] using actualCritical_t_over_epsilon_tendsto_atTop hN hT hm
  have heps : Tendsto (fun q => eps q/t q) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hteps
    apply hinv.congr'
    filter_upwards [htpos,hq1] with q htq hq1
    dsimp [eps]
    field_simp [ne_of_gt htq,ne_of_gt (sub_pos.mpr hq1)]
    <;> ring
  have hD : 0 < criticalResidualSlope N T := criticalResidualSlope_positive hN hm
  have hr : 0 ≤ (criticalMultiplicity N T : ℝ)-1 := by
    have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
    linarith
  have hsmall : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      a q ≤ criticalResidualSlope N T/(2*C) := by
    have hC0 : 0 < C := hC
    have hlimit : Tendsto a (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := actualCriticalOuterCoordinate_tendsto_zero hN hT
    have hev := hlimit.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < criticalResidualSlope N T/(2*C)))
    filter_upwards [hev] with q hq
    exact le_of_lt hq
  have heps_t : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), eps q ≤ t q := by
    have hL1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 1 ≤ Real.log (1/a q) := by
      have hlog := (actualCriticalOuter_log_inv_tendsto_atTop hN hT hm).eventually
        (eventually_gt_atTop 1)
      filter_upwards [hlog] with q hq
      linarith
    filter_upwards [hL1,hq1] with q hL hq1
    dsimp [eps,t]
    convert mul_le_mul_of_nonneg_left hL (le_of_lt (sub_pos.mpr hq1)) using 1 <;> ring
  have hAM : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      a q ≤ (2*((criticalMultiplicity N T : ℝ)-1+2*C)/criticalResidualSlope N T)*t q := by
    have ht1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), t q ≤ 1 :=
      ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)) |>.mono (fun _ h => le_of_lt h)
    filter_upwards [hsmall,heps_t,htpos,ht1,hbal,ha0,hq1] with q hsmall heps_t htq ht1 hbal haq hq1
    exact critical_coarse_ratio_bound hD hr hC hbal (le_of_lt haq) (le_of_lt htq)
      (by positivity) heps_t (by linarith) hsmall
  let Mfinal : ℝ := 2*((criticalMultiplicity N T : ℝ)-1+2*C)/criticalResidualSlope N T
  have hMfinal : 0 ≤ Mfinal := by
    dsimp [Mfinal]
    have hmnum : 0 ≤ 2*((criticalMultiplicity N T : ℝ)-1+2*C) := by
      have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
      linarith
    exact div_nonneg hmnum (le_of_lt hD)
  exact critical_ratio_tendsto_of_absorbed_balance hD (le_of_lt hC) hMfinal htpos
    (ha0.mono (fun _ h => le_of_lt h)) hAM hbal ht heps

#print axioms actualCritical_outer_ratio_tendsto_final

run_cmd do
  for name in [``actualCritical_outer_ratio_tendsto_final] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_RATIO_FINAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
