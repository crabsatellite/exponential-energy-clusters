import ExponentialEnergyKernel.AboveOneInteriorStationarity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

/-- The literal power-energy derivative remains valid when other pairs collide:
only pairs incident to the named simple interior point are differentiated. -/
theorem hasDerivAt_pointMove_powerEnergy_simple {N : ℕ} {T q : ℝ}
    {x : Fin (N+1) → ℝ} {i : Fin (N+1)} (hx : feasible T x)
    (hi : simpleInterior T x i) :
    HasDerivAt (fun t : ℝ => positionalPowerEnergy q (pointMove x i t))
      (q*(powerRightForce q x i-powerLeftForce q x i)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ∑ p ∈ pairs N,
      powerKernel q ((pointMove x i t) p.2-(pointMove x i t) p.1))
      (∑ p ∈ pairs N, q*powerPairWeight q (x p.2-x p.1)*
        ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) 0 := by
    apply HasDerivAt.fun_sum
    intro p hp
    have hpord : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h₁ : HasDerivAt (fun t : ℝ => pointMove x i t p.1)
        (if p.1 = i then 1 else 0) 0 := by
      simpa only [pointMove, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if p.1 = i then (1 : ℝ) else 0)).const_add (x p.1)
    have h₂ : HasDerivAt (fun t : ℝ => pointMove x i t p.2)
        (if p.2 = i then 1 else 0) 0 := by
      simpa only [pointMove, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if p.2 = i then (1 : ℝ) else 0)).const_add (x p.2)
    by_cases h1 : p.1 = i
    · have h2 : p.2 ≠ i := by
        intro h2
        rw [h1,h2] at hpord
        exact (lt_irrefl _ hpord)
      have hne : x p.2 ≠ x p.1 := by
        intro he
        apply hi.2.2 p.2 h2
        simpa only [h1] using he
      have hle : x p.1 ≤ x p.2 := hx.2 (le_of_lt hpord)
      have hdist : 0 < x p.2-x p.1 := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
      have houter : HasDerivAt (powerKernel q) (powerKernelDerivative q (x p.2-x p.1))
          ((fun t : ℝ => pointMove x i t p.2-pointMove x i t p.1) 0) := by
        simpa only [pointMove, zero_mul, add_zero] using hasDerivAt_powerKernel (q := q) hdist
      have h := houter.comp 0 (h₂.sub h₁)
      convert h using 1
      unfold powerKernelDerivative powerPairWeight
      ring
    · by_cases h2 : p.2 = i
      · have hne : x p.1 ≠ x p.2 := by
          intro he
          apply hi.2.2 p.1 h1
          simpa only [h2] using he
        have hle : x p.1 ≤ x p.2 := hx.2 (le_of_lt hpord)
        have hdist : 0 < x p.2-x p.1 := sub_pos.mpr (lt_of_le_of_ne hle hne)
        have houter : HasDerivAt (powerKernel q) (powerKernelDerivative q (x p.2-x p.1))
            ((fun t : ℝ => pointMove x i t p.2-pointMove x i t p.1) 0) := by
          simpa only [pointMove, zero_mul, add_zero] using hasDerivAt_powerKernel (q := q) hdist
        have h := houter.comp 0 (h₂.sub h₁)
        convert h using 1
        unfold powerKernelDerivative powerPairWeight
        ring
      · simp only [pointMove, h1, h2, if_neg, zero_mul, add_zero]
        simpa using (hasDerivAt_const (c := powerKernel q (x p.2-x p.1)) (x := (0 : ℝ)))
  have he : (∑ p ∈ pairs N, q*powerPairWeight q (x p.2-x p.1)*
      ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) =
      q*(powerRightForce q x i-powerLeftForce q x i) := by
    rw [← powerPoint_gradient_pairing, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  simpa only [positionalPowerEnergy, he] using hd

/-- Above one stationarity at a simple interior coordinate, without requiring the
whole configuration to be collision-free at endpoint clusters. -/
theorem positionalPower_minimizer_simple_interior_balanced_above_one {N : ℕ}
    {T q : ℝ} (hT : 0 < T) (hq : 0 < q) {x : Fin (N+1) → ℝ}
    (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy q x ≤ positionalPowerEnergy q y)
    (i : Fin (N+1)) (hi : simpleInterior T x i) :
    powerLeftForce q x i = powerRightForce q x i := by
  have hlocal : IsLocalMin (fun t : ℝ => positionalPowerEnergy q (pointMove x i t)) 0 := by
    change ∀ᶠ t : ℝ in nhds 0,
      positionalPowerEnergy q (pointMove x i 0) ≤ positionalPowerEnergy q (pointMove x i t)
    rw [pointMove_zero]
    exact (pointMove_eventually_feasible hx hi).mono (fun t ht => hmin _ ht)
  have hzero := hlocal.hasDerivAt_eq_zero (hasDerivAt_pointMove_powerEnergy_simple hx hi)
  have hdiff : powerRightForce q x i-powerLeftForce q x i = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hq)
  linarith

#print axioms positionalPower_minimizer_simple_interior_balanced_above_one

run_cmd do
  for name in [``hasDerivAt_pointMove_powerEnergy_simple,
      ``positionalPower_minimizer_simple_interior_balanced_above_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_INTERIOR_BALANCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
