import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- With `N` gaps there are `N+1` points. These are the literal pairs `i<j`. -/
def pairs (N : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The manuscript's crossing condition `i ≤ r < j`. -/
def crosses {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (r : Fin N) : Prop :=
  p.1.val ≤ r.val ∧ r.val < p.2.val

instance {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (r : Fin N) : Decidable (crosses p r) :=
  inferInstanceAs (Decidable (p.1.val ≤ r.val ∧ r.val < p.2.val))

/-- Each pair distance is the sum of its consecutive gaps. -/
def distance {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (g : Fin N → ℝ) : ℝ :=
  ∑ r, if crosses p r then g r else 0

/-- All ordered configurations, including repeated points. -/
def feasible {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ T) ∧ Monotone x

/-- Equation (1.1), `q=1`, without diagonal terms. -/
def positionalEnergy {N : ℕ} (x : Fin (N+1) → ℝ) : ℝ :=
  ∑ p ∈ pairs N, Real.exp (-(x p.2 - x p.1))

/-- The same pair energy in the manuscript's consecutive-gap coordinates. -/
def energy {N : ℕ} (g : Fin N → ℝ) : ℝ :=
  ∑ p ∈ pairs N, Real.exp (-distance p g)

/-- The exact nonnegative fixed-span gap simplex. -/
def simplex {N : ℕ} (T : ℝ) (g : Fin N → ℝ) : Prop :=
  (∀ r, 0 ≤ g r) ∧ ∑ r, g r = T

/-- Equation (2.8): every pair crossing the cut contributes its force. -/
def force {N : ℕ} (g : Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ p ∈ pairs N, if crosses p r then Real.exp (-distance p g) else 0

/-- Exponential convexity supplies precisely the tangent bound used for KKT. -/
theorem exp_tangent (a b : ℝ) :
    Real.exp a + Real.exp a * (b-a) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_nonneg a)
  have hexp : Real.exp a * Real.exp (b-a) = Real.exp b := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at h
  nlinarith

theorem distance_sub {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (g h : Fin N → ℝ) :
    distance p g - distance p h = ∑ r, if crosses p r then g r-h r else 0 := by
  rw [distance, distance, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> ring

/-- Reordering the actual finite crossing sums, with every multiplicity kept. -/
theorem force_pairing {N : ℕ} (g h : Fin N → ℝ) :
    (∑ r, force g r * (g r-h r)) =
      ∑ p ∈ pairs N, Real.exp (-distance p g) * (distance p g-distance p h) := by
  simp only [force, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [distance_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- The general-n supporting inequality in the manuscript's KKT proof. -/
theorem supporting_bound {N : ℕ} (g h : Fin N → ℝ) :
    energy g + (∑ r, force g r * (g r-h r)) ≤ energy h := by
  rw [force_pairing, energy, energy, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  have hb := exp_tangent (-distance p g) (-distance p h)
  convert hb using 1 <;> ring

/-- The cut-force conditions in equation (2.9), on the exact gap carrier. -/
def kkt {N : ℕ} (g : Fin N → ℝ) (Λ : ℝ) : Prop :=
  ∀ r, force g r ≤ Λ ∧ (0 < g r → force g r = Λ)

/-- On a fixed-span simplex the KKT supporting term is nonnegative. -/
theorem kkt_pairing_nonnegative {N : ℕ} {T Λ : ℝ} {g h : Fin N → ℝ}
    (hg : simplex T g) (hh : simplex T h) (hk : kkt g Λ) :
    0 ≤ ∑ r, force g r * (g r-h r) := by
  have hspan : (∑ r, Λ * (g r-h r)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hg.2, hh.2]
    ring
  rw [← hspan]
  apply Finset.sum_le_sum
  intro r _
  by_cases hpos : 0 < g r
  · rw [(hk r).2 hpos]
  · have hz : g r = 0 := le_antisymm (le_of_not_gt hpos) (hg.1 r)
    rw [hz]
    have hprod := mul_le_mul_of_nonneg_right (hk r).1 (hh.1 r)
    nlinarith

/-- Equation (2.9) is sufficient for a global minimum, for every size. -/
theorem kkt_global_minimum {N : ℕ} {T Λ : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g) (hk : kkt g Λ) :
    ∀ h : Fin N → ℝ, simplex T h → energy g ≤ energy h := by
  intro h hh
  have hs := supporting_bound g h
  have hp := kkt_pairing_nonnegative hg hh hk
  linarith

#print axioms kkt_global_minimum

run_cmd do
  for name in [``force_pairing, ``supporting_bound, ``kkt_global_minimum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
