import ExponentialEnergyKernel.GeneralConvexity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- A unit amount in one actual consecutive gap. -/
def gapUnit {N : ℕ} (r k : Fin N) : ℝ := if k = r then 1 else 0

/-- The source's transfer from gap s to gap r, preserving total span. -/
def transfer {N : ℕ} (g : Fin N → ℝ) (r s : Fin N) (t : ℝ) (k : Fin N) : ℝ :=
  g k+t*(gapUnit r k-gapUnit s k)

theorem transfer_zero {N : ℕ} (g : Fin N → ℝ) (r s : Fin N) :
    transfer g r s 0 = g := by
  funext k
  simp [transfer]

theorem gapUnit_sum {N : ℕ} (r : Fin N) : (∑ k, gapUnit r k) = 1 := by
  simp [gapUnit]

/-- Every nonnegative transfer not exceeding its donor gap is feasible. -/
theorem transfer_simplex {N : ℕ} {T : ℝ} {g : Fin N → ℝ} (hg : simplex T g)
    (r s : Fin N) {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ g s) :
    simplex T (transfer g r s t) := by
  refine ⟨?_, ?_⟩
  · intro k
    by_cases hrs : r = s
    · subst s
      simpa [transfer] using hg.1 k
    · by_cases hkr : k = r
      · subst k
        have hrs' : r ≠ s := hrs
        simpa [transfer, gapUnit, hrs'] using add_nonneg (hg.1 r) ht
      · by_cases hks : k = s
        · subst k
          simpa [transfer, gapUnit, Ne.symm hrs, sub_eq_add_neg] using sub_nonneg.mpr hts
        · simpa [transfer, gapUnit, hkr, hks] using hg.1 k
  · unfold transfer
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      gapUnit_sum, gapUnit_sum, hg.2]
    ring

theorem distance_gapUnit {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (r : Fin N) :
    distance p (gapUnit r) = if crosses p r then 1 else 0 := by
  unfold distance gapUnit
  have he : (fun k : Fin N => if crosses p k then if k = r then (1 : ℝ) else 0 else 0) =
      (fun k : Fin N => if k = r then if crosses p r then (1 : ℝ) else 0 else 0) := by
    funext k
    by_cases hk : k = r
    · subst k
      simp
    · simp [hk]
  rw [he]
  simp

/-- The signed coefficient records both crossed cuts, with cancellation. -/
def transferCoefficient {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (r s : Fin N) : ℝ :=
  (if crosses p r then 1 else 0)-(if crosses p s then 1 else 0)

theorem distance_transfer {N : ℕ} (p : Fin (N+1) × Fin (N+1))
    (g : Fin N → ℝ) (r s : Fin N) (t : ℝ) :
    distance p (transfer g r s t) = distance p g+t*transferCoefficient p r s := by
  have he : transfer g r s t = (1 : ℝ) • g+t • (gapUnit r-gapUnit s) := by
    funext k
    simp [transfer, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [he, distance_linear]
  have hsub : distance p (gapUnit r-gapUnit s) =
      distance p (gapUnit r)-distance p (gapUnit s) := by
    unfold distance
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [Pi.sub_apply]
  rw [hsub, distance_gapUnit, distance_gapUnit]
  simp [transferCoefficient]

theorem transfer_derivative_coefficient {N : ℕ} (g : Fin N → ℝ) (r s : Fin N) :
    (∑ p ∈ pairs N, Real.exp (-distance p g)*(-transferCoefficient p r s)) =
      force g s-force g r := by
  unfold force
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold transferCoefficient
  split_ifs <;> ring

/-- Differentiating the actual finite energy gives the cut-force difference. -/
theorem hasDerivAt_transfer_energy {N : ℕ} (g : Fin N → ℝ) (r s : Fin N) :
    HasDerivAt (fun t : ℝ => energy (transfer g r s t)) (force g s-force g r) 0 := by
  have hd : HasDerivAt
      (fun t : ℝ => ∑ p ∈ pairs N, Real.exp (-(distance p g+t*transferCoefficient p r s)))
      (∑ p ∈ pairs N, Real.exp (-distance p g)*(-transferCoefficient p r s)) 0 := by
    apply HasDerivAt.fun_sum
    intro p _
    have hlin : HasDerivAt (fun t : ℝ => -(distance p g+t*transferCoefficient p r s))
        (-transferCoefficient p r s) 0 := by
      simpa only [one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (transferCoefficient p r s)).const_add
        (distance p g)).neg
    simpa using hlin.exp
  have hfun : (fun t : ℝ => energy (transfer g r s t)) =
      (fun t : ℝ => ∑ p ∈ pairs N, Real.exp (-(distance p g+t*transferCoefficient p r s))) := by
    funext t
    unfold energy
    apply Finset.sum_congr rfl
    intro p _
    rw [distance_transfer]
  rw [hfun]
  simpa only [transfer_derivative_coefficient] using hd

#print axioms transfer_simplex
#print axioms hasDerivAt_transfer_energy

run_cmd do
  for name in [``transfer_simplex, ``distance_transfer, ``hasDerivAt_transfer_energy] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
