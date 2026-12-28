import ExponentialEnergyKernel.WassersteinBound
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology NNReal

def empiricalProbability {N : ℕ} (x : Fin (N+1) → ℝ) : ProbabilityMeasure ℝ :=
  ⟨empiricalMeasure x, inferInstance⟩

def equilibriumProbability (T : ℝ) (hT : 0 < T) : ProbabilityMeasure ℝ :=
  ⟨equilibriumMeasure T, equilibriumMeasure_isProbability hT⟩

theorem actual_minimizer_CDF_tendsto {T : ℝ} (hT : 0 < T)
    (x : ∀ N : ℕ, Fin (N+1) → ℝ) (hx : ∀ N, feasible T (x N))
    (hmin : ∀ N, ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy (x N) ≤ positionalEnergy y)
    (t : ℝ) :
    Tendsto (fun N => cdf (empiricalMeasure (x N)) t) atTop (𝓝 (cdf (equilibriumMeasure T) t)) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_actualCDF_bound hT
  have hbound : ∀ᶠ N : ℕ in atTop,
      |cdf (empiricalMeasure (x N)) t-cdf (equilibriumMeasure T) t| ≤
        empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (max K 1)] with N hN
    exact hK N ((le_max_left _ _).trans hN) (lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hN))
      (x N) (hx N) (hmin N) t
  have habs := squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg
    (cdf (empiricalMeasure (x N)) t-cdf (equilibriumMeasure T) t))) hbound
    (original_inverse_count_tendsto (empiricalCDFBudget T))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

theorem probability_measureReal_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Ioc a b) = cdf μ b-cdf μ a := by
  have hm : μ (Set.Ioc a b) = ENNReal.ofReal (cdf μ b-cdf μ a) := by
    calc
      μ (Set.Ioc a b) = (cdf μ).measure (Set.Ioc a b) := by rw [measure_cdf]
      _ = ENNReal.ofReal (cdf μ b-cdf μ a) := StieltjesFunction.measure_Ioc _ a b
  rw [measureReal_def, hm,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((monotone_cdf μ) hab))]

/-- Convergence is in the actual probability measure weak topology, with original objects. -/
theorem actual_minimizer_empirical_weak_tendsto {T : ℝ} (hT : 0 < T)
    (x : ∀ N : ℕ, Fin (N+1) → ℝ) (hx : ∀ N, feasible T (x N))
    (hmin : ∀ N, ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy (x N) ≤ positionalEnergy y) :
    Tendsto (fun N => empiricalProbability (x N)) atTop (𝓝 (equilibriumProbability T hT)) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a < b ∧ Set.Ioc a b = s}
  have hS : IsPiSystem S := isPiSystem_Ioc (fun a : ℝ => a) (fun b : ℝ => b)
  apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := hs
    exact measurableSet_Ioc
  · intro u hu t htu
    obtain ⟨a, b, hat, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds htu)
    obtain ⟨c, htc, hcb⟩ := exists_between hat.2
    refine ⟨Set.Ioc a c, ⟨a, c, hat.1.trans htc, rfl⟩, Ioc_mem_nhds hat.1 htc, ?_⟩
    intro s hs
    exact hsub ⟨hs.1, hs.2.trans_lt hcb⟩
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := hs
    have hdiff := (actual_minimizer_CDF_tendsto hT x hx hmin b).sub
      (actual_minimizer_CDF_tendsto hT x hx hmin a)
    haveI : IsProbabilityMeasure (equilibriumMeasure T) := equilibriumMeasure_isProbability hT
    have hreal : Tendsto (fun N => (empiricalMeasure (x N)).real (Set.Ioc a b)) atTop
        (𝓝 ((equilibriumMeasure T).real (Set.Ioc a b))) := by
      simpa only [probability_measureReal_Ioc (le_of_lt hab)] using hdiff
    apply NNReal.tendsto_coe.mp
    simpa only [empiricalProbability, equilibriumProbability,
      ProbabilityMeasure.measureReal_eq_coe_coeFn] using hreal

#print axioms actual_minimizer_empirical_weak_tendsto

run_cmd do
  for name in [``actual_minimizer_CDF_tendsto, ``probability_measureReal_Ioc,
      ``actual_minimizer_empirical_weak_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EMPIRICAL_WEAK_CONVERGENCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
