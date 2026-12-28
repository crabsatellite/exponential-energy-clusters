import ExponentialEnergyKernel.GeneralBoundaryForces

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The source's final summation counts each original pair once as a left force. -/
theorem positionalEnergy_eq_sum_leftForce {N : ℕ} (x : Fin (N+1) → ℝ) :
    positionalEnergy x = ∑ j, leftForce x j := by
  symm
  simp_rw [← leftForce_pair_incidence x]
  rw [Finset.sum_comm]
  unfold positionalEnergy
  apply Finset.sum_congr rfl
  intro p _
  simp

/-- On a true zero prefix the left force is exactly the number of earlier copies. -/
theorem leftForce_on_zero_prefix {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1))
    (hzero : ∀ k, k < i → x k = 0) (j : Fin (N+1)) (hj : j < i) :
    leftForce x j = (j.val : ℝ) := by
  have hzj := hzero j hj
  have he : (∑ k : Fin (N+1), if k < j then Real.exp (x k-x j) else 0) =
      ∑ k : Fin (N+1), if k < j then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k < j
    · rw [if_pos hk, if_pos hk, hzero k (lt_trans hk hj), hzj]
      simp
    · rw [if_neg hk, if_neg hk]
  have hp : Finset.univ.filter (fun k : Fin (N+1) => k < j) = Finset.Iio j := by ext k; simp
  unfold leftForce
  rw [he, ← Finset.sum_filter, hp]
  simp [Fin.card_Iio, nsmul_eq_mul]

/-- Right force on a prefix point includes remaining zero copies and the actual B. -/
theorem rightForce_on_zero_prefix {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1))
    (hzero : ∀ k, k < i → x k = 0) (j : Fin (N+1)) (hj : j < i) :
    rightForce x j = (i.val : ℝ)-(j.val : ℝ)-1+boundaryExternalForce x i := by
  have hzj := hzero j hj
  have he : (∑ k : Fin (N+1), if j < k then Real.exp (x j-x k) else 0) =
      ∑ k : Fin (N+1),
        ((if j < k ∧ k < i then (1 : ℝ) else 0)+
          (if i ≤ k then Real.exp (-x k) else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : i ≤ k
    · have hjk := lt_of_lt_of_le hj hik
      have hn : ¬ (j < k ∧ k < i) := fun h => (not_lt_of_ge hik) h.2
      simp [hik, hjk, hn, hzj]
    · have hki : k < i := lt_of_not_ge hik
      have hzk := hzero k hki
      by_cases hjk : j < k
      · simp [hik, hki, hjk, hzj, hzk]
      · simp [hik, hjk]
  have hp : Finset.univ.filter (fun k : Fin (N+1) => j < k ∧ k < i) = Finset.Ioo j i := by
    ext k
    simp
  unfold rightForce boundaryExternalForce
  rw [he, Finset.sum_add_distrib, ← Finset.sum_filter, hp]
  simp only [Finset.sum_const, Fin.card_Ioo, nsmul_eq_mul, mul_one]
  have hjval : j.val < i.val := hj
  have hnat : i.val-j.val-1 = i.val-(j.val+1) := by omega
  rw [hnat, Nat.cast_sub (Nat.succ_le_of_lt hjval)]
  simp only [Nat.cast_succ]
  ring

/-- Exact reflection transports point forces in the original pair kernel. -/
theorem leftForce_mirror {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    leftForce (mirror T x) i = rightForce x i.rev := by
  unfold leftForce rightForce
  apply Finset.sum_nbij' Fin.rev Fin.rev
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun j _ => Fin.rev_rev j) (fun j _ => Fin.rev_rev j)
  intro j _
  by_cases hj : j < i
  · have hr : i.rev < j.rev := Fin.rev_lt_rev.mpr hj
    simp only [if_pos hj, if_pos hr, mirror]
    congr 1 <;> ring
  · have hr : ¬ i.rev < j.rev := fun h => hj (Fin.rev_lt_rev.mp h)
    simp [hj, hr]

theorem minimizer_reflected_leftForce {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (j : Fin (N+1)) : leftForce x j.rev = rightForce x j := by
  have h := leftForce_mirror T x j.rev
  rw [ordered_minimizer_reflection hN hx hmin, Fin.rev_rev] at h
  exact h

/-- Pairing actual endpoint forces gives the source's internal count and external B. -/
theorem minimizer_endpoint_pair_force {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (i : Fin (N+1)) (hzero : ∀ k, k < i → x k = 0)
    (j : Fin (N+1)) (hj : j < i) :
    leftForce x j+leftForce x j.rev = (i.val : ℝ)-1+boundaryExternalForce x i := by
  rw [leftForce_on_zero_prefix x i hzero j hj, minimizer_reflected_leftForce hN hx hmin j,
    rightForce_on_zero_prefix x i hzero j hj]
  ring

#print axioms positionalEnergy_eq_sum_leftForce
#print axioms minimizer_endpoint_pair_force

run_cmd do
  for name in [``positionalEnergy_eq_sum_leftForce, ``rightForce_on_zero_prefix,
      ``leftForce_mirror, ``minimizer_endpoint_pair_force] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
