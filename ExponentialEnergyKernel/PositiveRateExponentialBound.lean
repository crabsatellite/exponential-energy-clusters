import ExponentialEnergyKernel.ActualConsecutiveRatios

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal source positive logarithmic rate gives an exponential bound on its original distance. -/
theorem positive_rate_eventual_exponential_bound {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < f q)
    (hRate : Tendsto (fun q : ℝ => -(1-q)*Real.log (f q)) (nhdsWithin 1 (Set.Iio 1)) (nhds L)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), f q ≤ Real.exp (-c/(1-q)) := by
  refine ⟨L/2, by linarith, ?_⟩
  have hbound := hRate.eventually (eventually_gt_nhds (by linarith : L/2 < L))
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hbound, hpos, hlt] with q hbound hp hq
  have he : 0 < 1-q := sub_pos.mpr hq
  have hlog : Real.log (f q) ≤ -(L/2)/(1-q) := by
    apply (le_div_iff₀ he).mpr
    nlinarith only [hbound]
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hp] at hexp

/-- Positive separation of source exponential scales yields actual exponential ratio decay. -/
theorem actual_consecutive_ratio_eventual_exponential_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (r : Fin N) (hr : 1 ≤ r.val) (hrM : r.succ.val < criticalMultiplicity N T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      actualPowerMinimizer N T q r.castSucc/actualPowerMinimizer N T q r.succ ≤ Real.exp (-c/(1-q)) := by
  have hrreal : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast (show 0 < r.val by omega)
  have hL : 0 < Real.log (((r.val+2 : ℕ) : ℝ)/(r.val : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using source_consecutive_rate_difference_positive hrreal
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      0 < actualPowerMinimizer N T q r.castSucc/actualPowerMinimizer N T q r.succ := by
    have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    filter_upwards [hq0, hq1] with q hq hq1
    have hp : (0 : Fin (N+1)) < r.castSucc := by change 0 < r.val; omega
    have hn : (0 : Fin (N+1)) < r.succ := by change 0 < r.val+1; omega
    exact div_pos (actual_coordinate_positive hN hT hq hq1 r.castSucc hp)
      (actual_coordinate_positive hN hT hq hq1 r.succ hn)
  exact positive_rate_eventual_exponential_bound hL hpos
    (actual_consecutive_normalized_ratio_tendsto hN hT r hr hrM)

#print axioms positive_rate_eventual_exponential_bound

run_cmd do
  for name in [``positive_rate_eventual_exponential_bound, ``actual_consecutive_ratio_eventual_exponential_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POSITIVE_RATE_EXPONENTIAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
