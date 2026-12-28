import ExponentialEnergyKernel.PowerKernelConvexity
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Source joint kernel continuity includes the zero-distance edge, since nearby q stays positive. -/
theorem powerKernel_joint_continuousOn (T : ℝ) :
    ContinuousOn (fun p : ℝ×ℝ => powerKernel p.1 p.2)
      ((Set.Icc (1/2) (3/2)) ×ˢ (Set.Icc 0 T)) := by
  intro p hp
  have hq : 0 < p.1 := by linarith [hp.1.1]
  have hr : ContinuousAt (fun p : ℝ×ℝ => p.2^p.1) p :=
    continuousAt_snd.rpow continuousAt_fst (Or.inr hq)
  have he : ContinuousAt (fun p : ℝ×ℝ => powerKernel p.1 p.2) p :=
    Real.continuous_exp.continuousAt.comp hr.neg
  exact he.continuousWithinAt

/-- The source's uniform kernel convergence on the actual compact original distance interval. -/
theorem powerKernel_tendstoUniformlyOn_at_one (T : ℝ) :
    TendstoUniformlyOn (fun q : ℝ => powerKernel q) (powerKernel 1) (nhds 1) (Set.Icc 0 T) := by
  have hcomp : IsCompact ((Set.Icc (1/2 : ℝ) (3/2)) ×ˢ (Set.Icc 0 T)) :=
    isCompact_Icc.prod isCompact_Icc
  have hUC := hcomp.uniformContinuousOn_of_continuous (powerKernel_joint_continuousOn T)
  have h1 : (1 : ℝ) ∈ Set.Icc (1/2) (3/2) := by constructor <;> norm_num
  have h := UniformContinuousOn.tendstoUniformlyOn
    (F := fun q d : ℝ => powerKernel q d) hUC h1
  have hnhds : Set.Icc (1/2 : ℝ) (3/2) ∈ nhds 1 := Icc_mem_nhds (by norm_num) (by norm_num)
  rw [nhdsWithin_eq_nhds.mpr hnhds] at h
  exact h

#print axioms powerKernel_tendstoUniformlyOn_at_one

run_cmd do
  for name in [``powerKernel_joint_continuousOn, ``powerKernel_tendstoUniformlyOn_at_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_KERNEL_UNIFORM_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
