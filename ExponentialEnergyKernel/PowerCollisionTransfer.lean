import ExponentialEnergyKernel.PowerGapConvexity
import ExponentialEnergyKernel.GeneralTransfer

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The source's affected shortening pairs, all crossing the actual positive donor gap. -/
def donorPairEnergy {N : ℕ} (q : ℝ) (g : Fin N → ℝ) (r s : Fin N) (t : ℝ) : ℝ :=
  ∑ p ∈ pairs N, if crosses p s ∧ ¬ crosses p r then powerKernel q (distance p g-t) else 0

theorem adjacent_pair_crosses_iff {N : ℕ} (r s : Fin N) :
    crosses (r.castSucc, r.succ) s ↔ s = r := by
  simp only [crosses, Fin.val_castSucc, Fin.val_succ]
  constructor
  · intro h
    apply Fin.ext
    omega
  · intro h
    subst s
    exact ⟨le_rfl, Nat.lt_succ_self _⟩

/-- Any original pair crossing a positive donor already has positive distance. -/
theorem distance_ge_crossed_gap {N : ℕ} {g : Fin N → ℝ} (hg : ∀ k, 0 ≤ g k)
    {p : Fin (N+1) × Fin (N+1)} {s : Fin N} (hs : crosses p s) : g s ≤ distance p g := by
  unfold distance
  have hmem : s ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have h := Finset.single_le_sum (f := fun k : Fin N => if crosses p k then g k else 0)
    (fun k _ => by
      change 0 ≤ if crosses p k then g k else 0
      split_ifs; exact hg k; exact le_rfl) hmem
  simpa only [if_pos hs] using h

theorem donorPairEnergy_hasDerivAt {N : ℕ} {q : ℝ} (g : Fin N → ℝ) (r s : Fin N)
    (hg : ∀ k, 0 ≤ g k) (hs : 0 < g s) :
    HasDerivAt (donorPairEnergy q g r s)
      (∑ p ∈ pairs N, if crosses p s ∧ ¬ crosses p r then -powerKernelDerivative q (distance p g) else 0) 0 := by
  unfold donorPairEnergy
  apply HasDerivAt.fun_sum
  intro p _
  by_cases hp : crosses p s ∧ ¬ crosses p r
  · simp only [if_pos hp]
    have hd : 0 < distance p g := hs.trans_le (distance_ge_crossed_gap hg hp.1)
    have hlin : HasDerivAt (fun t : ℝ => distance p g-t) (-1) 0 := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const 0 (distance p g)).sub (hasDerivAt_id 0)
    have houter : HasDerivAt (powerKernel q) (powerKernelDerivative q (distance p g)) ((fun t : ℝ => distance p g-t) 0) := by
      simpa only [sub_zero] using hasDerivAt_powerKernel (q := q) hd
    simpa only [Function.comp_def, mul_neg_one] using houter.comp 0 hlin
  · simp only [if_neg hp]
    exact hasDerivAt_const 0 0

/-- The exact original zero-gap move is bounded by one adjacent collision gain and its smooth donor energy. -/
theorem zero_gap_transfer_energy_bound {N : ℕ} {q : ℝ} (hq : 0 < q) {g : Fin N → ℝ}
    (hg : ∀ k, 0 ≤ g k) (r s : Fin N) (hrs : r ≠ s) (hr : g r = 0) {t : ℝ} (ht : 0 ≤ t) :
    gapPowerEnergy q (transfer g r s t)-gapPowerEnergy q g ≤
      powerKernel q t-1+donorPairEnergy q g r s t-donorPairEnergy q g r s 0 := by
  have hp_adj : (r.castSucc, r.succ) ∈ pairs N := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change r.val < r.val+1
    omega
  have hz : powerKernel q 0 = 1 := by
    unfold powerKernel
    rw [Real.zero_rpow (ne_of_gt hq), neg_zero, Real.exp_zero]
  have hpoint : ∀ p ∈ pairs N,
      powerKernel q (distance p (transfer g r s t))-powerKernel q (distance p g) ≤
      (if p = (r.castSucc, r.succ) then powerKernel q t-1 else 0)+
      (if crosses p s ∧ ¬ crosses p r then powerKernel q (distance p g-t)-powerKernel q (distance p g) else 0) := by
    intro p _
    rw [distance_transfer]
    by_cases heq : p = (r.castSucc, r.succ)
    · subst p
      have hrx : crosses (r.castSucc, r.succ) r := (adjacent_pair_crosses_iff r r).mpr rfl
      have hsx : ¬ crosses (r.castSucc, r.succ) s := by rw [adjacent_pair_crosses_iff]; exact Ne.symm hrs
      simp [transferCoefficient, hrx, hsx, distance_adjacent, hr, hz]
    · rw [if_neg heq]
      by_cases hpr : crosses p r
      · by_cases hps : crosses p s
        · simp [transferCoefficient, hpr, hps]
        · have hd := distance_nonnegative hg p
          have hnew : 0 ≤ distance p g+t := add_nonneg hd ht
          have hle := (powerKernel_strictAntiOn hq).antitoneOn hd hnew (by linarith : distance p g ≤ distance p g+t)
          simp only [transferCoefficient, hpr, hps, if_true, if_false, sub_zero, mul_one,
            not_true_eq_false, and_false, zero_add]
          linarith
      · by_cases hps : crosses p s
        · simp [transferCoefficient, hpr, hps, sub_eq_add_neg]
        · simp [transferCoefficient, hpr, hps]
  have hsum := Finset.sum_le_sum hpoint
  have he : (∑ p ∈ pairs N, if crosses p s ∧ ¬ crosses p r then
      powerKernel q (distance p g-t)-powerKernel q (distance p g) else 0) =
      donorPairEnergy q g r s t-donorPairEnergy q g r s 0 := by
    unfold donorPairEnergy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp only [sub_zero, sub_self]
  rw [Finset.sum_add_distrib, he] at hsum
  simp only [Finset.sum_ite_eq', if_pos hp_adj] at hsum
  simp only [Finset.sum_sub_distrib] at hsum
  unfold gapPowerEnergy
  linarith only [hsum]

#print axioms zero_gap_transfer_energy_bound

run_cmd do
  for name in [``adjacent_pair_crosses_iff, ``distance_ge_crossed_gap,
      ``donorPairEnergy_hasDerivAt, ``zero_gap_transfer_energy_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_COLLISION_TRANSFER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
