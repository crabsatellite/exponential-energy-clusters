import ExponentialEnergyKernel.PositiveRateExponentialBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Every original i<j cluster ratio inherits the preceding consecutive-ratio bound by order. -/
theorem actual_cluster_ratio_eventual_exponential_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hjM : j.val < criticalMultiplicity N T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      actualPowerMinimizer N T q i/actualPowerMinimizer N T q j ≤ Real.exp (-c/(1-q)) := by
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  by_cases hi : i = 0
  · refine ⟨1,by norm_num,?_⟩
    filter_upwards [hq0] with q hq
    have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
    rw [hi,(positionalPower_minimizer_full_span hN hq h.1 h.2).1,zero_div]
    exact le_of_lt (Real.exp_pos _)
  · have hip : 0 < i.val := by
      have hne : i.val ≠ 0 := by intro he; apply hi; exact Fin.ext he
      omega
    have hj : 1 < j.val := by have h := (show i.val < j.val from hij); omega
    let r : Fin N := ⟨j.val-1,by omega⟩
    have hrs : r.succ = j := by apply Fin.ext; dsimp [r]; omega
    have hr : 1 ≤ r.val := by dsimp [r]; omega
    obtain ⟨c,hc,hbound⟩ := actual_consecutive_ratio_eventual_exponential_bound hN hT r hr (by simpa only [hrs] using hjM)
    refine ⟨c,hc,?_⟩
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    filter_upwards [hbound,hq0,hq1] with q hbound hq hq1
    have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
    have horder : i ≤ r.castSucc := by change i.val ≤ r.val; dsimp [r]; have h := (show i.val < j.val from hij); omega
    have hden := actual_coordinate_positive hN hT hq hq1 j (by change 0 < j.val; omega)
    rw [hrs] at hbound
    exact (div_le_div_of_nonneg_right (h.1.2 horder) (le_of_lt hden)).trans hbound

/-- All original cluster ratios tend to zero, using the same adjacent source scales and order. -/
theorem actual_cluster_ratio_tendsto_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hjM : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => actualPowerMinimizer N T q i/actualPowerMinimizer N T q j)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  by_cases hi : i = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [hq0] with q hq
    have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
    rw [hi,(positionalPower_minimizer_full_span hN hq h.1 h.2).1,zero_div]
  · have hip : 0 < i.val := by
      have hne : i.val ≠ 0 := by intro he; apply hi; exact Fin.ext he
      omega
    have hj : 1 < j.val := by have h := (show i.val < j.val from hij); omega
    let r : Fin N := ⟨j.val-1,by omega⟩
    have hrs : r.succ = j := by apply Fin.ext; dsimp [r]; omega
    have hr : 1 ≤ r.val := by dsimp [r]; omega
    have hlim := actual_consecutive_ratio_tendsto_zero hN hT r hr (by simpa only [hrs] using hjM)
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hq0] with q hq
      have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
      exact div_nonneg (h.1.1 i).1 (h.1.1 j).1
    · filter_upwards [hq0,hq1] with q hq hq1
      have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
      have horder : i ≤ r.castSucc := by change i.val ≤ r.val; dsimp [r]; have h := (show i.val < j.val from hij); omega
      have hden := actual_coordinate_positive hN hT hq hq1 j (by change 0 < j.val; omega)
      rw [hrs]
      exact div_le_div_of_nonneg_right (h.1.2 horder) (le_of_lt hden)

#print axioms actual_cluster_ratio_eventual_exponential_bound

run_cmd do
  for name in [``actual_cluster_ratio_eventual_exponential_bound, ``actual_cluster_ratio_tendsto_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CLUSTER_RATIO_BOUNDS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
