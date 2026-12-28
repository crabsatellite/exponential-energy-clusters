import ExponentialEnergyKernel.GeneralConvexity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The source full positional q=1 Hessian quadratic form, keeping every original pair. -/
def positionalHessianQuadratic {N : ℕ} (x v : Fin (N+1) → ℝ) : ℝ :=
  ∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*(v p.2-v p.1)^2

def positionalDirectionMove {N : ℕ} (x v : Fin (N+1) → ℝ) (t : ℝ) (i : Fin (N+1)) : ℝ :=
  x i+t*v i

def positionalDirectionDerivative {N : ℕ} (x v : Fin (N+1) → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1+t*(v p.2-v p.1)))*(-(v p.2-v p.1))

/-- Literal differentiation in the original positional direction before any face restriction. -/
theorem hasDerivAt_positionalDirectionEnergy {N : ℕ} (x v : Fin (N+1) → ℝ) :
    HasDerivAt (fun t : ℝ => positionalEnergy (positionalDirectionMove x v t))
      (positionalDirectionDerivative x v 0) 0 := by
  unfold positionalEnergy positionalDirectionDerivative
  apply HasDerivAt.fun_sum
  intro p _
  have hp : HasDerivAt (fun t : ℝ => -(x p.2-x p.1+t*(v p.2-v p.1))) (-(v p.2-v p.1)) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (v p.2-v p.1)).const_add (x p.2-x p.1)).neg
  have he : (fun t : ℝ => Real.exp (-((positionalDirectionMove x v t) p.2-(positionalDirectionMove x v t) p.1))) =
      fun t : ℝ => Real.exp (-(x p.2-x p.1+t*(v p.2-v p.1))) := by
    funext t
    congr 1
    unfold positionalDirectionMove
    ring
  rw [he]
  exact hp.exp

/-- Exact second derivative is the manuscript's positive weighted pair-square sum. -/
theorem hasDerivAt_positionalDirectionDerivative {N : ℕ} (x v : Fin (N+1) → ℝ) :
    HasDerivAt (positionalDirectionDerivative x v) (positionalHessianQuadratic x v) 0 := by
  unfold positionalDirectionDerivative positionalHessianQuadratic
  apply HasDerivAt.fun_sum
  intro p _
  have hp : HasDerivAt (fun t : ℝ => -(x p.2-x p.1+t*(v p.2-v p.1))) (-(v p.2-v p.1)) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (v p.2-v p.1)).const_add (x p.2-x p.1)).neg
  have h := hp.exp.mul_const (-(v p.2-v p.1))
  convert h using 1
  simp only [zero_mul, add_zero]
  ring

theorem positionalHessianQuadratic_nonneg {N : ℕ} (x v : Fin (N+1) → ℝ) :
    0 ≤ positionalHessianQuadratic x v := by
  unfold positionalHessianQuadratic
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

/-- Source adjacent-pair terms force a pinned positional variation to vanish if all are zero. -/
theorem pinned_direction_has_nonzero_adjacent {N : ℕ} (v : Fin (N+1) → ℝ) (h0 : v 0 = 0)
    (hv : v ≠ 0) : ∃ r : Fin N, v r.castSucc ≠ v r.succ := by
  by_contra hnot
  have hsame : ∀ r : Fin N, v r.castSucc = v r.succ := by
    intro r
    by_contra he
    exact hnot ⟨r, he⟩
  have hzero : ∀ i : Fin (N+1), v i = 0 := by
    intro i
    refine Fin.induction h0 ?_ i
    intro r ih
    rw [← hsame r]
    exact ih
  apply hv
  funext i
  exact hzero i

/-- The actual source Hessian is positive on every nonzero direction with pinned outer endpoints. -/
theorem positionalHessianQuadratic_positive_pinned {N : ℕ} (x v : Fin (N+1) → ℝ)
    (h0 : v 0 = 0) (hlast : v (Fin.last N) = 0) (hv : v ≠ 0) :
    0 < positionalHessianQuadratic x v := by
  obtain ⟨r, hr⟩ := pinned_direction_has_nonzero_adjacent v h0 hv
  unfold positionalHessianQuadratic
  apply Finset.sum_pos'
  · intro p _
    exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  · have hp : (r.castSucc,r.succ) ∈ pairs N := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change r.val < r.val+1
      omega
    exact ⟨(r.castSucc,r.succ), hp,
      mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hr)))⟩

#print axioms positionalHessianQuadratic_positive_pinned

run_cmd do
  for name in [``hasDerivAt_positionalDirectionEnergy, ``hasDerivAt_positionalDirectionDerivative,
      ``positionalHessianQuadratic_nonneg, ``pinned_direction_has_nonzero_adjacent,
      ``positionalHessianQuadratic_positive_pinned] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POSITIONAL_HESSIAN_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
