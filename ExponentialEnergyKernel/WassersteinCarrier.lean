import ExponentialEnergyKernel.EquilibriumCDF
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Actual transport plans on the product of the original real-line carriers. -/
structure TransportPlan (μ ν : Measure ℝ) where
  measure : Measure (ℝ×ℝ)
  first_marginal : measure.map Prod.fst = μ
  second_marginal : measure.map Prod.snd = ν

/-- Standard order-one transport cost, with literal real-line distance. -/
def TransportPlan.cost {μ ν : Measure ℝ} (π : TransportPlan μ ν) : ℝ≥0∞ :=
  ∫⁻ p : ℝ×ℝ, ENNReal.ofReal |p.1-p.2| ∂π.measure

/-- The actual W1 transport infimum; no CDF integral is inserted in this definition. -/
def wassersteinOne (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ π : TransportPlan μ ν, π.cost

def productTransportPlan (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TransportPlan μ ν where
  measure := μ.prod ν
  first_marginal := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  second_marginal := by rw [Measure.map_snd_prod, measure_univ, one_smul]

theorem wassersteinOne_le_planCost {μ ν : Measure ℝ} (π : TransportPlan μ ν) :
    wassersteinOne μ ν ≤ π.cost := iInf_le _ π

instance transportPlan_isProbability {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) : IsProbabilityMeasure π.measure := by
  constructor
  have h := congrArg (fun m : Measure ℝ => m Set.univ) π.first_marginal
  change (π.measure.map Prod.fst) Set.univ = μ Set.univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
    measure_univ (μ := μ)] at h
  exact h

/-- Actual marginal support forces every transport plan into the same original compact span. -/
theorem TransportPlan.compact_support {μ ν : Measure ℝ} (π : TransportPlan μ ν) {T : ℝ}
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    π.measure ((Set.Icc 0 T) ×ˢ (Set.Icc 0 T))ᶜ = 0 := by
  have hf := congrArg (fun m : Measure ℝ => m (Set.Icc 0 T)ᶜ) π.first_marginal
  have hg := congrArg (fun m : Measure ℝ => m (Set.Icc 0 T)ᶜ) π.second_marginal
  change (π.measure.map Prod.fst) (Set.Icc 0 T)ᶜ = μ (Set.Icc 0 T)ᶜ at hf
  change (π.measure.map Prod.snd) (Set.Icc 0 T)ᶜ = ν (Set.Icc 0 T)ᶜ at hg
  rw [Measure.map_apply measurable_fst measurableSet_Icc.compl, hμ] at hf
  rw [Measure.map_apply measurable_snd measurableSet_Icc.compl, hν] at hg
  have he : ((Set.Icc 0 T) ×ˢ (Set.Icc 0 T))ᶜ =
      Prod.fst ⁻¹' (Set.Icc 0 T)ᶜ ∪ Prod.snd ⁻¹' (Set.Icc 0 T)ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_preimage, not_and_or]
  rw [he]
  apply le_antisymm ?_ zero_le
  calc
    π.measure (Prod.fst ⁻¹' (Set.Icc 0 T)ᶜ ∪ Prod.snd ⁻¹' (Set.Icc 0 T)ᶜ) ≤
      π.measure (Prod.fst ⁻¹' (Set.Icc 0 T)ᶜ)+π.measure (Prod.snd ⁻¹' (Set.Icc 0 T)ᶜ) := measure_union_le _ _
    _ = 0 := by rw [hf, hg, zero_add]

/-- Compact-support probabilities make the actual transport cost finite. -/
theorem TransportPlan.cost_le_span {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) {T : ℝ} (hT : 0 ≤ T)
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    π.cost ≤ ENNReal.ofReal T := by
  have hs := π.compact_support hμ hν
  have hae : ∀ᵐ p ∂π.measure, p ∈ (Set.Icc 0 T) ×ˢ (Set.Icc 0 T) := by
    rw [ae_iff]
    exact hs
  have hpoint : ∀ᵐ p ∂π.measure, ENNReal.ofReal |p.1-p.2| ≤ ENNReal.ofReal T := by
    filter_upwards [hae] with p hp
    have habs : |p.1-p.2| ≤ T := by
      apply abs_le.mpr
      constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    exact ENNReal.ofReal_le_ofReal habs
  have hbound := lintegral_mono_ae hpoint
  rw [lintegral_const, measure_univ, mul_one] at hbound
  exact hbound

/-- Finiteness for the two literal manuscript probability measures on the original interval. -/
theorem wassersteinOne_actual_finite {N : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x) :
    wassersteinOne (empiricalMeasure x) (equilibriumMeasure T) ≤ ENNReal.ofReal T ∧
      wassersteinOne (empiricalMeasure x) (equilibriumMeasure T) ≠ ⊤ := by
  letI : IsProbabilityMeasure (equilibriumMeasure T) := equilibriumMeasure_isProbability hT
  let π := productTransportPlan (empiricalMeasure x) (equilibriumMeasure T)
  have hb := π.cost_le_span (le_of_lt hT) (empiricalMeasure_compact_support hx)
    (equilibriumMeasure_compact_support hT)
  have hle := (wassersteinOne_le_planCost π).trans hb
  exact ⟨hle, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩

#print axioms wassersteinOne_actual_finite

run_cmd do
  for name in [``productTransportPlan, ``wassersteinOne_le_planCost, ``transportPlan_isProbability,
      ``TransportPlan.compact_support, ``TransportPlan.cost_le_span, ``wassersteinOne_actual_finite] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_WASSERSTEIN_CARRIER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
