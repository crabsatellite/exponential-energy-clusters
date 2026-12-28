import ExponentialEnergyKernel.GeneralReflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The actual left exponential force on point i. -/
def leftForce {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  ∑ j, if j < i then Real.exp (x j-x i) else 0

/-- The actual right exponential force on point i. -/
def rightForce {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  ∑ j, if i < j then Real.exp (x i-x j) else 0

/-- First recursion in equation (2.10), including the previous point itself. -/
theorem leftForce_recursion {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) :
    leftForce x r.succ = Real.exp (x r.castSucc-x r.succ)*(leftForce x r.castSucc+1) := by
  have hnext : r.castSucc < r.succ := by change r.val < r.val+1; omega
  have he : (∑ j : Fin (N+1), if j < r.succ then Real.exp (x j-x r.succ) else 0) =
      ∑ j : Fin (N+1),
        (Real.exp (x r.castSucc-x r.succ)*
          (if j < r.castSucc then Real.exp (x j-x r.castSucc) else 0) +
          (if j = r.castSucc then Real.exp (x r.castSucc-x r.succ) else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < r.castSucc
    · have hs := lt_trans hj hnext
      simp only [if_pos hj, if_pos hs, if_neg (ne_of_lt hj), add_zero]
      rw [← Real.exp_add]
      congr 1
      ring
    · by_cases heq : j = r.castSucc
      · subst j
        simp [hnext]
      · have hs : ¬ j < r.succ := by
          intro hs
          apply heq
          apply Fin.ext
          change j.val = r.val
          change ¬ j.val < r.val at hj
          change j.val < r.val+1 at hs
          omega
        simp [hj, hs, heq]
  unfold leftForce
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

/-- Second recursion in equation (2.10), including the following point itself. -/
theorem rightForce_recursion {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) :
    rightForce x r.castSucc = Real.exp (x r.castSucc-x r.succ)*(rightForce x r.succ+1) := by
  have hnext : r.castSucc < r.succ := by change r.val < r.val+1; omega
  have he : (∑ j : Fin (N+1), if r.castSucc < j then Real.exp (x r.castSucc-x j) else 0) =
      ∑ j : Fin (N+1),
        (Real.exp (x r.castSucc-x r.succ)*
          (if r.succ < j then Real.exp (x r.succ-x j) else 0) +
          (if j = r.succ then Real.exp (x r.castSucc-x r.succ) else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : r.succ < j
    · have hs := lt_trans hnext hj
      simp only [if_pos hj, if_pos hs, if_neg (Ne.symm (ne_of_lt hj)), add_zero]
      rw [← Real.exp_add]
      congr 1
      ring
    · by_cases heq : j = r.succ
      · subst j
        simp [hnext]
      · have hs : ¬ r.castSucc < j := by
          intro hs
          apply heq
          apply Fin.ext
          change j.val = r.val+1
          change ¬ r.val+1 < j.val at hj
          change r.val < j.val at hs
          omega
        simp [hj, hs, heq]
  unfold rightForce
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

/-- The source's two recursions force equality of consecutive balanced forces. -/
theorem balanced_consecutive_forces_equal {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N)
    (hc : leftForce x r.castSucc = rightForce x r.castSucc)
    (hs : leftForce x r.succ = rightForce x r.succ) :
    leftForce x r.succ = leftForce x r.castSucc := by
  have hl := leftForce_recursion x r
  have hr := rightForce_recursion x r
  rw [← hc, ← hs] at hr
  have hfactor : (1+Real.exp (x r.castSucc-x r.succ))*
      (leftForce x r.succ-leftForce x r.castSucc) = 0 := by
    linear_combination hl-hr
  have hn : 1+Real.exp (x r.castSucc-x r.succ) ≠ 0 := by
    have hp := Real.exp_pos (x r.castSucc-x r.succ)
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hn)

/-- The same actual balanced forces give exactly the manuscript's logarithmic spacing. -/
theorem balanced_consecutive_spacing {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N)
    (hc : leftForce x r.castSucc = rightForce x r.castSucc)
    (hs : leftForce x r.succ = rightForce x r.succ)
    (hu : 0 < leftForce x r.castSucc) :
    x r.succ-x r.castSucc = Real.log (1+1/leftForce x r.castSucc) := by
  let u := leftForce x r.castSucc
  let E := Real.exp (x r.castSucc-x r.succ)
  let P := Real.exp (x r.succ-x r.castSucc)
  have hequal := balanced_consecutive_forces_equal x r hc hs
  have hl : u = E*(u+1) := by
    have h := leftForce_recursion x r
    rw [hequal] at h
    exact h
  have hep : E*P = 1 := by
    dsimp [E, P]
    rw [← Real.exp_add]
    have harg : x r.castSucc-x r.succ+(x r.succ-x r.castSucc) = 0 := by ring
    rw [harg, Real.exp_zero]
  have hup : u*P = u+1 := by
    calc
      u*P = (E*(u+1))*P := by rw [← hl]
      _ = (u+1)*(E*P) := by ring
      _ = u+1 := by rw [hep, mul_one]
  have hun : u ≠ 0 := ne_of_gt hu
  have hp : P = (u+1)/u := (eq_div_iff hun).mpr (by nlinarith [hup])
  have hratio : (u+1)/u = 1+1/u := by field_simp
  change x r.succ-x r.castSucc = Real.log (1+1/u)
  rw [← Real.log_exp (x r.succ-x r.castSucc)]
  change Real.log P = Real.log (1+1/u)
  rw [hp, hratio]

#print axioms leftForce_recursion
#print axioms balanced_consecutive_spacing

run_cmd do
  for name in [``leftForce_recursion, ``rightForce_recursion,
      ``balanced_consecutive_forces_equal, ``balanced_consecutive_spacing] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
