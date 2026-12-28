import ExponentialEnergyKernel.ActualOrderedTransport

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The paper's actual W1 inverse-count rate, consuming the genuine distance=CDF identity. -/
theorem fixed_length_eventual_wasserstein_bound {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      wassersteinOne (empiricalMeasure x) (equilibriumMeasure T) ≤
        ENNReal.ofReal (T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ)) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_actualCDF_integral hT
  refine ⟨K, ?_⟩
  intro N hKN hN x hx hmin
  rw [actual_wassersteinOne_eq_cdfIntegral hT hx]
  exact ENNReal.ofReal_le_ofReal (hK N hKN hN x hx hmin).2

theorem fixed_length_eventual_wasserstein_real_bound {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      (wassersteinOne (empiricalMeasure x) (equilibriumMeasure T)).toReal ≤
        T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_actualCDF_integral hT
  refine ⟨K, ?_⟩
  intro N hKN hN x hx hmin
  rw [actual_wassersteinOne_eq_cdfIntegral hT hx,
    ENNReal.toReal_ofReal (hK N hKN hN x hx hmin).1]
  exact (hK N hKN hN x hx hmin).2

/-- Elementary rate limit used with the fixed original n=N+1 normalization. -/
theorem original_inverse_count_tendsto (B : ℝ) :
    Tendsto (fun N : ℕ => B/((N+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => ((N+1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv := tendsto_inv_atTop_zero.comp hn
  have hm := hinv.const_mul B
  simpa only [mul_zero, div_eq_mul_inv] using hm

/-- The actual W1 of any sequence of actual source minima tends to zero at fixed T. -/
theorem actual_minimizer_wasserstein_tendsto {T : ℝ} (hT : 0 < T)
    (x : ∀ N : ℕ, Fin (N+1) → ℝ) (hx : ∀ N, feasible T (x N))
    (hmin : ∀ N, ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy (x N) ≤ positionalEnergy y) :
    Tendsto (fun N : ℕ => wassersteinOne (empiricalMeasure (x N)) (equilibriumMeasure T)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_wasserstein_bound hT
  have hbound : ∀ᶠ N : ℕ in atTop,
      wassersteinOne (empiricalMeasure (x N)) (equilibriumMeasure T) ≤
        ENNReal.ofReal (T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max K 1)] with N hN
    exact hK N ((le_max_left _ _).trans hN) (lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hN))
      (x N) (hx N) (hmin N)
  have hzero : Tendsto (fun N : ℕ => ENNReal.ofReal (T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (original_inverse_count_tendsto (T*empiricalCDFBudget T))
    simpa only [ENNReal.ofReal_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall (fun _ => zero_le)) hbound

#print axioms actual_minimizer_wasserstein_tendsto

run_cmd do
  for name in [``fixed_length_eventual_wasserstein_bound, ``fixed_length_eventual_wasserstein_real_bound,
      ``original_inverse_count_tendsto, ``actual_minimizer_wasserstein_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_WASSERSTEIN_RATE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
