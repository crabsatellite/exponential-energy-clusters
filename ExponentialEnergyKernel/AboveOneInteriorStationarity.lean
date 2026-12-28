import ExponentialEnergyKernel.PowerPointStationarity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The literal point-move stationarity argument is valid for every positive q,
including q>1, once the original minimizer is known to be collision-free at the
interior index. -/
theorem positionalPower_minimizer_interior_balanced_above_one {N : ℕ} {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y →
      positionalPowerEnergy q x ≤ positionalPowerEnergy q y)
    (i : Fin (N+1)) (hi0 : 0 < x i) (hiT : x i < T)
    (hstrict : StrictMono x) :
    powerLeftForce q x i = powerRightForce q x i := by
  have hi : simpleInterior T x i := by
    refine ⟨hi0, hiT, ?_⟩
    intro j hj he
    exact hj (hstrict.injective he)
  have hlocal : IsLocalMin (fun t : ℝ => positionalPowerEnergy q (pointMove x i t)) 0 := by
    change ∀ᶠ t : ℝ in nhds 0,
      positionalPowerEnergy q (pointMove x i 0) ≤ positionalPowerEnergy q (pointMove x i t)
    rw [pointMove_zero]
    exact (pointMove_eventually_feasible hx hi).mono (fun t ht => hmin _ ht)
  have hzero := hlocal.hasDerivAt_eq_zero (hasDerivAt_pointMove_powerEnergy q x hstrict i)
  have hdiff : powerRightForce q x i-powerLeftForce q x i = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hq)
  linarith

#print axioms positionalPower_minimizer_interior_balanced_above_one

run_cmd do
  for name in [``positionalPower_minimizer_interior_balanced_above_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_INTERIOR_STATIONARITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
