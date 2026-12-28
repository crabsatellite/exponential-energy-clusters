import ExponentialEnergyKernel.GeneralScalarSpan
import ExponentialEnergyKernel.GeneralPositionalCuts
import ExponentialEnergyKernel.GeneralKKTNecessary

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The external force on one zero endpoint, excluding its actual zero prefix. -/
def boundaryExternalForce {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  ∑ j, if i ≤ j then Real.exp (-x j) else 0

theorem boundaryExternalForce_eq {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    boundaryExternalForce x i = Real.exp (-x i)*(1+rightForce x i) := by
  have he : (∑ j : Fin (N+1), if i ≤ j then Real.exp (-x j) else 0) =
      ∑ j : Fin (N+1),
        (Real.exp (-x i)*(if i < j then Real.exp (x i-x j) else 0)+
          (if j = i then Real.exp (-x i) else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · have hile := le_of_lt hij
      have hne : j ≠ i := Ne.symm (ne_of_lt hij)
      simp only [if_pos hile, if_pos hij, if_neg hne, add_zero]
      rw [← Real.exp_add]
      congr 1
      ring
    · by_cases heq : j = i
      · subst j
        simp
      · have hnot : ¬ i ≤ j := by
          intro hle
          exact heq (le_antisymm (le_of_not_gt hij) hle)
        simp [hij, heq, hnot]
  unfold boundaryExternalForce rightForce
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

/-- Equation (2.11), with the actual interior force and true endpoint count. -/
theorem firstInterior_external_force {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    boundaryExternalForce x i = leftForce x i*(leftForce x i+1)/(endpointMultiplicity x : ℝ) := by
  have hbalance := minimizer_interior_force_balance hx hmin i hi.1 hi.2.1
  have hB := boundaryExternalForce_eq x i
  rw [← hbalance] at hB
  have hm : (endpointMultiplicity x : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by
      exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
    exact ne_of_gt hp
  have he : Real.exp (-x i) = leftForce x i/(endpointMultiplicity x : ℝ) := by
    apply (eq_div_iff hm).mpr
    rw [firstInterior_leftForce hx hi]
    ring
  rw [hB, he]
  ring

theorem cutLeftSum_before_firstInterior {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (r : Fin N) (hi : firstInterior T x r.succ) :
    cutLeftSum x r = (endpointMultiplicity x : ℝ) := by
  have he : (∑ j : Fin (N+1), if j.val ≤ r.val then Real.exp (x j) else 0) =
      ∑ j : Fin (N+1), if j.val ≤ r.val then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ r.val
    · have hlt : j < r.succ := by change j.val < r.val+1; omega
      rw [if_pos hj, if_pos hj, hi.2.2 j hlt, Real.exp_zero]
    · rw [if_neg hj, if_neg hj]
  have hprefix : Finset.univ.filter (fun j : Fin (N+1) => j.val ≤ r.val) =
      Finset.Iic r.castSucc := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rfl
  unfold cutLeftSum
  rw [he, ← Finset.sum_filter, hprefix]
  simp only [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one,
    firstInterior_index_eq_multiplicity hx hi] <;> rfl

theorem cutRightSum_before_firstInterior {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N) :
    cutRightSum x r = boundaryExternalForce x r.succ := by
  unfold cutRightSum boundaryExternalForce
  apply Finset.sum_congr rfl
  intro j _
  have he : r.val < j.val ↔ r.succ ≤ j := by change r.val < j.val ↔ r.val+1 ≤ j.val; omega
  simp only [he]

/-- The positive boundary cut has exactly m copies of the external force. -/
theorem positionalCutForce_before_firstInterior {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (r : Fin N) (hi : firstInterior T x r.succ) :
    positionalCutForce x r = (endpointMultiplicity x : ℝ)*boundaryExternalForce x r.succ := by
  rw [positionalCutForce_factor, cutLeftSum_before_firstInterior hx r hi,
    cutRightSum_before_firstInterior]

/-- The actual KKT multiplier is Lambda=u(u+1), with no literature premise. -/
theorem firstInterior_kkt_multiplier {N : ℕ} (hN : 0 < N) {T Λ : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (r : Fin N) (hi : firstInterior T x r.succ) (hk : kkt (adjacent x) Λ) :
    Λ = leftForce x r.succ*(leftForce x r.succ+1) := by
  have hnext : r.castSucc < r.succ := by change r.val < r.val+1; omega
  have hz := hi.2.2 r.castSucc hnext
  have hg : 0 < adjacent x r := by
    rw [adjacent, hz, sub_zero]
    exact hi.1
  have heq := (hk r).2 hg
  rw [force_adjacent_eq_positionalCutForce, positionalCutForce_before_firstInterior hx r hi,
    firstInterior_external_force hN hx hmin hi] at heq
  have hm : (endpointMultiplicity x : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by
      exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
    exact ne_of_gt hp
  calc
    Λ = (endpointMultiplicity x : ℝ)*
        (leftForce x r.succ*(leftForce x r.succ+1)/(endpointMultiplicity x : ℝ)) := heq.symm
    _ = leftForce x r.succ*(leftForce x r.succ+1) := by field_simp [hm]

theorem firstInterior_has_explicit_kkt_multiplier {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    ∃ Λ : ℝ, kkt (adjacent x) Λ ∧ Λ = leftForce x i*(leftForce x i+1) := by
  have hn : i ≠ 0 := ne_of_gt (firstInterior_index_positive hN hx hmin hi)
  obtain ⟨r, hir⟩ := Fin.eq_succ_of_ne_zero hn
  subst i
  have hT : 0 < T := lt_trans hi.1 hi.2.1
  obtain ⟨Λ, hk⟩ := ordered_minimizer_has_kkt hN hT hx hmin
  exact ⟨Λ, hk, firstInterior_kkt_multiplier hN hx hmin r hi hk⟩

#print axioms firstInterior_external_force
#print axioms firstInterior_has_explicit_kkt_multiplier

run_cmd do
  for name in [``firstInterior_external_force, ``positionalCutForce_before_firstInterior,
      ``firstInterior_kkt_multiplier, ``firstInterior_has_explicit_kkt_multiplier] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
