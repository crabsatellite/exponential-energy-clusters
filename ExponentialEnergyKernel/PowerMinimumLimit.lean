import ExponentialEnergyKernel.PowerEnergyUniform
import ExponentialEnergyKernel.SubcriticalConfiguration
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Bases

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The literal source compact-limit step: every limit of original q-minima is an original q=1 minimum. -/
theorem positionalPower_minimum_sequence_limit {N : ℕ} {T : ℝ}
    (q : ℕ → ℝ) (x : ℕ → (Fin (N+1) → ℝ)) {z : Fin (N+1) → ℝ}
    (hq : Tendsto q atTop (nhds 1)) (hx : Tendsto x atTop (nhds z))
    (hfeasible : ∀ᶠ n : ℕ in atTop, feasible T (x n))
    (hmin : ∀ᶠ n : ℕ in atTop, ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy (q n) (x n) ≤ positionalPowerEnergy (q n) y) :
    feasible T z ∧ ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy z ≤ positionalEnergy y := by
  have hz := (isClosed_feasible (N := N) T).mem_of_tendsto hx hfeasible
  have huniform : TendstoUniformlyOn (fun n : ℕ => @positionalPowerEnergy N (q n)) positionalEnergy
      atTop {v : Fin (N+1) → ℝ | feasible T v} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hq.eventually (Metric.tendstoUniformlyOn_iff.mp (positionalPowerEnergy_tendstoUniformlyOn_at_one (N := N) T) ε hε)
  have hxwithin : Tendsto x atTop (nhdsWithin z {v : Fin (N+1) → ℝ | feasible T v}) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, hfeasible⟩
  have hactual := huniform.tendsto_comp continuous_positionalEnergy.continuousAt.continuousWithinAt hxwithin
  refine ⟨hz, ?_⟩
  intro y hy
  have hcompetitor := huniform.tendsto_at hy
  have hcompare : ∀ᶠ n : ℕ in atTop,
      positionalPowerEnergy (q n) (x n) ≤ positionalPowerEnergy (q n) y := by
    filter_upwards [hmin] with n hn
    exact hn y hy
  exact le_of_tendsto_of_tendsto hactual hcompetitor hcompare

/-- Compactness and uniqueness consume that every original cluster limit is X(1), exactly as in the source. -/
theorem subcritical_minimizer_tendsto_critical {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (X : ℝ → (Fin (N+1) → ℝ))
    (hX : ∀ q : ℝ, 0 < q → q < 1 → feasible T (X q) ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q (X q) ≤ positionalPowerEnergy q y)
    {x₁ : Fin (N+1) → ℝ} (hx₁ : feasible T x₁)
    (hmin₁ : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x₁ ≤ positionalEnergy y) :
    Tendsto X (nhdsWithin 1 (Set.Iio 1)) (nhds x₁) := by
  have hdomain : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q ∧ q < 1 := by
    have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    exact hpos.and hlt
  have hmem : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), feasible T (X q) := by
    filter_upwards [hdomain] with q hq
    exact (hX q hq.1 hq.2).1
  apply (isCompact_feasible (N := N) T).tendsto_nhds_of_unique_mapClusterPt hmem
  intro z hz hcluster
  obtain ⟨ψ, hXψ, hψ⟩ := hcluster.exists_seq_tendsto
  have hqseq : Tendsto ψ atTop (nhds 1) := (tendsto_nhdsWithin_iff.mp hψ).1
  have hfeasseq : ∀ᶠ n : ℕ in atTop, feasible T (X (ψ n)) := hψ.eventually hmem
  have hminseq : ∀ᶠ n : ℕ in atTop, ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy (ψ n) (X (ψ n)) ≤ positionalPowerEnergy (ψ n) y := by
    filter_upwards [hψ.eventually hdomain] with n hn
    exact (hX (ψ n) hn.1 hn.2).2
  have hlimit := positionalPower_minimum_sequence_limit ψ (X ∘ ψ) hqseq hXψ hfeasseq hminseq
  exact positional_minimizer_unique hN hlimit.1 hx₁ hlimit.2 hmin₁

#print axioms subcritical_minimizer_tendsto_critical

run_cmd do
  for name in [``positionalPower_minimum_sequence_limit, ``subcritical_minimizer_tendsto_critical] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_MINIMUM_LIMIT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
