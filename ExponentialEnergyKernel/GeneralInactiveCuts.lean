import ExponentialEnergyKernel.GeneralBoundaryForces

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Source inactive cuts have actual zero consecutive gaps. -/
theorem inactiveCut_gap_zero {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    {i : Fin (N+1)} (hi : firstInterior T x i) (k : Fin N) (hk : k.val+1 < i.val) :
    adjacent x k = 0 := by
  have hleft : k.castSucc < i := by change k.val < i.val; omega
  have hright : k.succ < i := hk
  rw [adjacent, hi.2.2 k.castSucc hleft, hi.2.2 k.succ hright]
  ring

theorem inactiveCut_left_sum {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    {i : Fin (N+1)} (hi : firstInterior T x i) (k : Fin N) (hk : k.val+1 < i.val) :
    cutLeftSum x k = (k.val : ℝ)+1 := by
  have he : (∑ j : Fin (N+1), if j.val ≤ k.val then Real.exp (x j) else 0) =
      ∑ j : Fin (N+1), if j.val ≤ k.val then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ k.val
    · have hji : j < i := by change j.val < i.val; omega
      rw [if_pos hj, if_pos hj, hi.2.2 j hji, Real.exp_zero]
    · rw [if_neg hj, if_neg hj]
  have hp : Finset.univ.filter (fun j : Fin (N+1) => j.val ≤ k.val) = Finset.Iic k.castSucc := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rfl
  unfold cutLeftSum
  rw [he, ← Finset.sum_filter, hp]
  simp [Fin.card_Iic, nsmul_eq_mul]

/-- The right sum has exactly m-r remaining zero points and the external force B. -/
theorem inactiveCut_right_sum {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i)
    (k : Fin N) (hk : k.val+1 < i.val) :
    cutRightSum x k = (endpointMultiplicity x : ℝ)-((k.val : ℝ)+1)+boundaryExternalForce x i := by
  have he : (∑ j : Fin (N+1), if k.val < j.val then Real.exp (-x j) else 0) =
      ∑ j : Fin (N+1),
        ((if k.castSucc < j ∧ j < i then (1 : ℝ) else 0)+
          (if i ≤ j then Real.exp (-x j) else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≤ j
    · have hjk : k.val < j.val := by have hval : i.val ≤ j.val := hij; omega
      have hn : ¬ (k.castSucc < j ∧ j < i) := fun h => (not_lt_of_ge hij) h.2
      simp [hij, hjk, hn]
    · have hji : j < i := lt_of_not_ge hij
      have hz := hi.2.2 j hji
      by_cases hjk : k.val < j.val
      · have hkj : k.castSucc < j := hjk
        simp [hij, hjk, hkj, hji, hz]
      · have hkj : ¬ k.castSucc < j := hjk
        simp [hij, hjk, hkj, hz]
  have hp : Finset.univ.filter (fun j : Fin (N+1) => k.castSucc < j ∧ j < i) =
      Finset.Ioo k.castSucc i := by
    ext j
    simp
  unfold cutRightSum boundaryExternalForce
  rw [he, Finset.sum_add_distrib, ← Finset.sum_filter, hp]
  simp only [Finset.sum_const, Fin.card_Ioo, nsmul_eq_mul, mul_one]
  have hnat : i.val-k.castSucc.val-1 = i.val-(k.val+1) := by change i.val-k.val-1 = i.val-(k.val+1); omega
  rw [hnat, Nat.cast_sub (le_of_lt hk), Nat.cast_add, Nat.cast_one,
    firstInterior_index_eq_multiplicity hx hi]

/-- The manuscript's S_r=r(m-r+B), with source r equal to k.val+1. -/
theorem inactiveCut_force_formula {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i)
    (k : Fin N) (hk : k.val+1 < i.val) :
    positionalCutForce x k = ((k.val : ℝ)+1)*
      ((endpointMultiplicity x : ℝ)-((k.val : ℝ)+1)+boundaryExternalForce x i) := by
  rw [positionalCutForce_factor, inactiveCut_left_sum hi k hk, inactiveCut_right_sum hx hi k hk]

/-- Equation (2.12), on every actual inactive cut in the original cluster. -/
theorem inactiveCut_margin {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i)
    (k : Fin N) (hk : k.val+1 < i.val) :
    (endpointMultiplicity x : ℝ)*boundaryExternalForce x i-positionalCutForce x k =
      ((endpointMultiplicity x : ℝ)-((k.val : ℝ)+1))*
        (boundaryExternalForce x i-((k.val : ℝ)+1)) := by
  rw [inactiveCut_force_formula hx hi k hk]
  ring

#print axioms inactiveCut_force_formula
#print axioms inactiveCut_margin

run_cmd do
  for name in [``inactiveCut_gap_zero, ``inactiveCut_force_formula, ``inactiveCut_margin] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
