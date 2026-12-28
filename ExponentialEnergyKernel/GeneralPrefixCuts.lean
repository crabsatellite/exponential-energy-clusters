import ExponentialEnergyKernel.GeneralForceEnergy
import ExponentialEnergyKernel.GeneralFirstPositive
import Lean.Elab.Tactic.NormCast

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

theorem cutLeftSum_zero_prefix {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1))
    (hzero : ∀ j, j < i → x j = 0) (k : Fin N) (hk : k.val < i.val) :
    cutLeftSum x k = (k.val : ℝ)+1 := by
  have he : (∑ j : Fin (N+1), if j.val ≤ k.val then Real.exp (x j) else 0) =
      ∑ j : Fin (N+1), if j.val ≤ k.val then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ k.val
    · have hji : j < i := by change j.val < i.val; omega
      rw [if_pos hj, if_pos hj, hzero j hji, Real.exp_zero]
    · rw [if_neg hj, if_neg hj]
  have hp : Finset.univ.filter (fun j : Fin (N+1) => j.val ≤ k.val) = Finset.Iic k.castSucc := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rfl
  unfold cutLeftSum
  rw [he, ← Finset.sum_filter, hp]
  simp [Fin.card_Iic, nsmul_eq_mul]

/-- The original zero-prefix force count also holds at the boundary of the p=0 face. -/
theorem cutRightSum_zero_prefix {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1))
    (hzero : ∀ j, j < i → x j = 0) (k : Fin N) (hk : k.val < i.val) :
    cutRightSum x k = (i.val : ℝ)-((k.val : ℝ)+1)+boundaryExternalForce x i := by
  have hki : k.castSucc < i := hk
  have hz := hzero k.castSucc hki
  have he : rightForce x k.castSucc = cutRightSum x k := by
    unfold rightForce cutRightSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [hz, zero_sub, Fin.lt_def, Fin.val_castSucc]
  have h := rightForce_on_zero_prefix x i hzero k.castSucc hki
  rw [he] at h
  simpa only [Fin.val_castSucc, sub_add_eq_sub_sub] using h

theorem positionalCutForce_zero_prefix {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1))
    (hzero : ∀ j, j < i → x j = 0) (k : Fin N) (hk : k.val < i.val) :
    positionalCutForce x k = ((k.val : ℝ)+1)*
      ((i.val : ℝ)-((k.val : ℝ)+1)+boundaryExternalForce x i) := by
  rw [positionalCutForce_factor, cutLeftSum_zero_prefix x i hzero k hk,
    cutRightSum_zero_prefix x i hzero k hk]

theorem zero_prefix_cut_margin {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1))
    (hzero : ∀ j, j < i → x j = 0) (k : Fin N) (hk : k.val < i.val) :
    (i.val : ℝ)*boundaryExternalForce x i-positionalCutForce x k =
      ((i.val : ℝ)-((k.val : ℝ)+1))*(boundaryExternalForce x i-((k.val : ℝ)+1)) := by
  rw [positionalCutForce_zero_prefix x i hzero k hk]
  ring

theorem zero_prefix_boundary_cut {N : ℕ} (x : Fin (N+1) → ℝ) (r : Fin N)
    (hzero : ∀ j, j < r.succ → x j = 0) :
    positionalCutForce x r = (r.succ.val : ℝ)*boundaryExternalForce x r.succ := by
  have hr : r.val < r.succ.val := by change r.val < r.val+1; omega
  rw [positionalCutForce_zero_prefix x r.succ hzero r hr]
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The actual first positive boundary fixes Lambda=mB in either source branch. -/
theorem firstPositive_kkt_multiplier {N : ℕ} {T Λ : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (r : Fin N) (hi : firstPositive x r.succ) (hk : kkt (adjacent x) Λ) :
    Λ = (endpointMultiplicity x : ℝ)*boundaryExternalForce x r.succ := by
  have hnext : r.castSucc < r.succ := by change r.val < r.val+1; omega
  have hz := hi.2 r.castSucc hnext
  have hg : 0 < adjacent x r := by rw [adjacent, hz, sub_zero]; exact hi.1
  have heq := (hk r).2 hg
  rw [force_adjacent_eq_positionalCutForce, zero_prefix_boundary_cut x r hi.2] at heq
  rw [firstPositive_index_eq_multiplicity hx hi]
  exact heq.symm

theorem firstPositive_has_kkt_multiplier {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstPositive x i) :
    ∃ Λ : ℝ, kkt (adjacent x) Λ ∧ Λ = (endpointMultiplicity x : ℝ)*boundaryExternalForce x i := by
  have hn : i ≠ 0 := ne_of_gt (minimizer_firstPositive_index_positive hN hx hmin hi)
  obtain ⟨r, heq⟩ := Fin.eq_succ_of_ne_zero hn
  subst i
  obtain ⟨Λ, hk⟩ := ordered_minimizer_has_kkt hN hT hx hmin
  exact ⟨Λ, hk, firstPositive_kkt_multiplier hx r hi hk⟩

/-- The source's last zero-prefix cut supplies B>=m-1 without an interior-point premise. -/
theorem firstPositive_external_force_lower {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstPositive x i) (hm : 2 ≤ endpointMultiplicity x) :
    (endpointMultiplicity x : ℝ)-1 ≤ boundaryExternalForce x i := by
  have hi2 : 2 ≤ i.val := by rwa [firstPositive_index_eq_multiplicity hx hi] at hm
  let k : Fin N := ⟨i.val-2, by have hilt := i.isLt; omega⟩
  have hkval : k.val < i.val := by dsimp [k]; omega
  have hnat : k.val+1 = i.val-1 := by dsimp [k]; omega
  have hreal : (k.val : ℝ)+1 = (i.val : ℝ)-1 := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    change ((k.val+1 : ℕ) : ℝ) = ((i.val-1 : ℕ) : ℝ) at hcast
    have hi1 : 1 ≤ i.val := by omega
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hi1, Nat.cast_one] at hcast
    exact hcast
  obtain ⟨Λ, hk, hΛ⟩ := firstPositive_has_kkt_multiplier hN hT hx hmin hi
  have hineq := (hk k).1
  rw [force_adjacent_eq_positionalCutForce, hΛ, firstPositive_index_eq_multiplicity hx hi] at hineq
  have hmargin := zero_prefix_cut_margin x i hi.2 k hkval
  rw [hreal] at hmargin
  rw [firstPositive_index_eq_multiplicity hx hi]
  nlinarith

#print axioms firstPositive_has_kkt_multiplier
#print axioms firstPositive_external_force_lower

run_cmd do
  for name in [``positionalCutForce_zero_prefix, ``firstPositive_has_kkt_multiplier,
      ``firstPositive_external_force_lower] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
