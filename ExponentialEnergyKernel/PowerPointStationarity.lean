import ExponentialEnergyKernel.ActualPowerMinimizer
import ExponentialEnergyKernel.GeneralStationarity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Topology

/-- Literal source pair weight with the common q derivative factor removed. -/
def powerPairWeight (q d : ℝ) : ℝ := d^(q-1)*Real.exp (-(d^q))

def powerLeftForce {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  ∑ p ∈ pairs N, if p.2 = i then powerPairWeight q (x p.2-x p.1) else 0

def powerRightForce {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  ∑ p ∈ pairs N, if p.1 = i then powerPairWeight q (x p.2-x p.1) else 0

theorem powerPairWeight_positive {q d : ℝ} (hd : 0 < d) : 0 < powerPairWeight q d :=
  mul_pos (Real.rpow_pos_of_pos hd _) (Real.exp_pos _)

theorem powerPairWeight_epsilon (q d : ℝ) :
    powerPairWeight q d = d^(-(1-q))*Real.exp (-(d^q)) := by
  unfold powerPairWeight
  congr 2
  ring

theorem powerPoint_gradient_pairing {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    (∑ p ∈ pairs N, powerPairWeight q (x p.2-x p.1)*
      ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) =
      powerRightForce q x i-powerLeftForce q x i := by
  unfold powerRightForce powerLeftForce
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

/-- Differentiate the exact original finite pair energy at an actual collision-free configuration. -/
theorem hasDerivAt_pointMove_powerEnergy {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ)
    (hstrict : StrictMono x) (i : Fin (N+1)) :
    HasDerivAt (fun t : ℝ => positionalPowerEnergy q (pointMove x i t))
      (q*(powerRightForce q x i-powerLeftForce q x i)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ∑ p ∈ pairs N,
      powerKernel q ((pointMove x i t) p.2-(pointMove x i t) p.1))
      (∑ p ∈ pairs N, q*powerPairWeight q (x p.2-x p.1)*
        ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) 0 := by
    apply HasDerivAt.fun_sum
    intro p hp
    have hpdist : 0 < x p.2-x p.1 := sub_pos.mpr (hstrict (Finset.mem_filter.mp hp).2)
    have h₁ : HasDerivAt (fun t : ℝ => pointMove x i t p.1) (if p.1 = i then 1 else 0) 0 := by
      simpa only [pointMove, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if p.1 = i then (1 : ℝ) else 0)).const_add (x p.1)
    have h₂ : HasDerivAt (fun t : ℝ => pointMove x i t p.2) (if p.2 = i then 1 else 0) 0 := by
      simpa only [pointMove, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if p.2 = i then (1 : ℝ) else 0)).const_add (x p.2)
    have houter : HasDerivAt (powerKernel q) (powerKernelDerivative q (x p.2-x p.1))
        ((fun t : ℝ => pointMove x i t p.2-pointMove x i t p.1) 0) := by
      simpa only [pointMove, zero_mul, add_zero] using hasDerivAt_powerKernel (q := q) hpdist
    have h := houter.comp 0 (h₂.sub h₁)
    convert h using 1
    unfold powerKernelDerivative powerPairWeight
    ring
  have he : (∑ p ∈ pairs N, q*powerPairWeight q (x p.2-x p.1)*
      ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) =
      q*(powerRightForce q x i-powerLeftForce q x i) := by
    rw [← powerPoint_gradient_pairing, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  simpa only [positionalPowerEnergy, he] using hd

/-- Actual source interior stationarity, with the common q factor proved to cancel. -/
theorem positionalPower_minimizer_interior_balanced {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hq1 : q < 1) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y)
    (i : Fin (N+1)) (hi0 : 0 < x i) (hiT : x i < T) :
    powerLeftForce q x i = powerRightForce q x i := by
  have hstrict := positionalPower_minimizer_strictMono hN hT hq hq1 hx hmin
  have hi : simpleInterior T x i := by
    refine ⟨hi0, hiT, ?_⟩
    intro j hj he
    exact hj (hstrict.injective he)
  have hlocal : IsLocalMin (fun t : ℝ => positionalPowerEnergy q (pointMove x i t)) 0 := by
    change ∀ᶠ t : ℝ in nhds 0,
      positionalPowerEnergy q (pointMove x i 0) ≤ positionalPowerEnergy q (pointMove x i t)
    rw [pointMove_zero]
    exact (pointMove_eventually_feasible hx hi).mono fun t ht => hmin _ ht
  have hzero := hlocal.hasDerivAt_eq_zero (hasDerivAt_pointMove_powerEnergy q x hstrict i)
  have hdiff : powerRightForce q x i-powerLeftForce q x i = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hq)
  linarith

#print axioms positionalPower_minimizer_interior_balanced

run_cmd do
  for name in [``powerPairWeight_positive, ``powerPairWeight_epsilon, ``powerPoint_gradient_pairing,
      ``hasDerivAt_pointMove_powerEnergy, ``positionalPower_minimizer_interior_balanced] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_POINT_STATIONARITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
