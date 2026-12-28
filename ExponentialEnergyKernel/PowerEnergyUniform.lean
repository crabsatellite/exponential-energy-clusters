import ExponentialEnergyKernel.PowerKernelUniform
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- Every original pair distance lies in the exact source compact distance interval. -/
theorem feasible_pair_distance_mem {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ pairs N) :
    x p.2-x p.1 ∈ Set.Icc 0 T := by
  have hij : p.1 ≤ p.2 := le_of_lt (Finset.mem_filter.mp hp).2
  constructor
  · exact sub_nonneg.mpr (hx.2 hij)
  · linarith [(hx.1 p.2).2, (hx.1 p.1).1]

/-- The actual original finite pair energy converges uniformly on its actual configuration simplex. -/
theorem positionalPowerEnergy_tendstoUniformlyOn_at_one {N : ℕ} (T : ℝ) :
    TendstoUniformlyOn (fun q : ℝ => @positionalPowerEnergy N q) positionalEnergy
      (nhds 1) {x : Fin (N+1) → ℝ | feasible T x} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < ((pairs N).card : ℝ)+1 := by positivity
  have heps : 0 < ε/(((pairs N).card : ℝ)+1) := div_pos hε hden
  have hkernel := Metric.tendstoUniformlyOn_iff.mp (powerKernel_tendstoUniformlyOn_at_one T)
    (ε/(((pairs N).card : ℝ)+1)) heps
  filter_upwards [hkernel] with q hq
  intro x hx
  rw [Real.dist_eq]
  have hpoint : ∀ p ∈ pairs N,
      |powerKernel 1 (x p.2-x p.1)-powerKernel q (x p.2-x p.1)| ≤ ε/(((pairs N).card : ℝ)+1) := by
    intro p hp
    have h := hq (x p.2-x p.1) (feasible_pair_distance_mem hx hp)
    simpa only [Real.dist_eq] using le_of_lt h
  have hsum := Finset.sum_le_sum hpoint
  have habs := Finset.abs_sum_le_sum_abs
    (fun p : Fin (N+1) × Fin (N+1) => powerKernel 1 (x p.2-x p.1)-powerKernel q (x p.2-x p.1)) (pairs N)
  have he : positionalEnergy x-positionalPowerEnergy q x =
      ∑ p ∈ pairs N, (powerKernel 1 (x p.2-x p.1)-powerKernel q (x p.2-x p.1)) := by
    rw [← positionalPowerEnergy_at_one x]
    unfold positionalPowerEnergy
    rw [Finset.sum_sub_distrib]
  rw [he]
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hstrict : ((pairs N).card : ℝ)*(ε/(((pairs N).card : ℝ)+1)) < ε := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    linarith
  exact lt_of_le_of_lt (habs.trans hsum) hstrict

#print axioms positionalPowerEnergy_tendstoUniformlyOn_at_one

run_cmd do
  for name in [``feasible_pair_distance_mem, ``positionalPowerEnergy_tendstoUniformlyOn_at_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_ENERGY_UNIFORM_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
