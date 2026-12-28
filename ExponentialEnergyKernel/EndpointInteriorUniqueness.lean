import ExponentialEnergyKernel.EndpointInteriorOptimization
import ExponentialEnergyKernel.GeneralRigidity
import ExponentialEnergyKernel.GeneralCoordinates

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Original adjacent-gap rigidity gives uniqueness in the fixed original endpoint chart. -/
theorem endpointInterior_stationary_old_unique {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) (yx : OldInteriorIndex N T → ℝ)
    (hstat : coupledOldInteriorStationaryEquation N T ((1,z),yx) = 0)
    (ya : OldInteriorIndex N T → ℝ)
    (heq : positionalEnergy (endpointInteriorConfiguration N T z yx) =
      positionalEnergy (endpointInteriorConfiguration N T z ya)) : ya = yx := by
  let x := endpointInteriorConfiguration N T z yx
  let y := endpointInteriorConfiguration N T z ya
  let v := ya-yx
  have hd : ∀ j : Fin (N+1), y j-x j = oldInteriorDirection N T v j := by
    intro j
    exact congrFun (endpointInteriorConfiguration_old_difference N T z ya yx) j
  have hgrad : (∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
      (oldInteriorDirection N T v p.1-oldInteriorDirection N T v p.2)) = 0 := by
    rw [← originalOldInterior_gradient_pairing N T x v]
    apply Finset.sum_eq_zero
    intro k _
    have he := congrFun hstat k
    change powerRightForce 1 x k.val-powerLeftForce 1 x k.val = 0 at he
    rw [powerRightForce_at_one,powerLeftForce_at_one] at he
    rw [he,mul_zero]
  have hdist : ∀ (u : Fin (N+1) → ℝ) p, p ∈ pairs N → distance p (adjacent u) = u p.2-u p.1 := by
    intro u p hp
    rw [distance_positions _ hp,positions_adjacent_map,positions_adjacent_map]
    ring
  have hpair : (∑ r, force (adjacent x) r*(adjacent x r-adjacent y r)) = 0 := by
    rw [force_pairing]
    have he : (∑ p ∈ pairs N, Real.exp (-distance p (adjacent x))*
        (distance p (adjacent x)-distance p (adjacent y))) =
        ∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
          (oldInteriorDirection N T v p.1-oldInteriorDirection N T v p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hdist x p hp,hdist y p hp]
      congr 1
      linarith only [hd p.1,hd p.2]
    rw [he,hgrad]
  have hs : energy (adjacent x)+(∑ r, force (adjacent x) r*(adjacent x r-adjacent y r)) = energy (adjacent y) := by
    rw [hpair,add_zero,energy_adjacent,energy_adjacent]
    exact heq
  have hadj := (supporting_equality_iff (adjacent x) (adjacent y)).mp hs
  have hzero : y 0-x 0 = 0 := by rw [hd 0,(oldInteriorDirection_pinned hN hT v).1]
  funext k
  have hcoord := congrArg (fun g : Fin N → ℝ => positions g k.val) hadj
  change positions (adjacent x) k.val = positions (adjacent y) k.val at hcoord
  rw [positions_adjacent_map,positions_adjacent_map] at hcoord
  have hxk : x k.val = yx k := by unfold x endpointInteriorConfiguration; rw [dif_pos k.property] <;> rfl
  have hyk : y k.val = ya k := by unfold y endpointInteriorConfiguration; rw [dif_pos k.property] <;> rfl
  rw [hxk,hyk] at hcoord
  linarith

#print axioms endpointInterior_stationary_old_unique

run_cmd do
  for name in [``endpointInterior_stationary_old_unique] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORIGINAL_ENDPOINT_INTERIOR_UNIQUENESS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
