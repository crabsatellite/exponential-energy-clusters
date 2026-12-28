import ExponentialEnergyKernel.PowerPointStationarity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Source r+1..m stationary block, expressed on the original zero-based Fin indices. -/
def clusterStationaryBlock (N r m : ℕ) : Finset (Fin (N+1)) :=
  Finset.univ.filter fun j => r ≤ j.val ∧ j.val < m

def clusterCutWeight {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (r m : ℕ) : ℝ :=
  ∑ p ∈ pairs N, if p.1.val < r ∧ r ≤ p.2.val ∧ p.2.val < m then
    powerPairWeight q (x p.2-x p.1) else 0

def clusterExternalWeight {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (r m : ℕ) : ℝ :=
  ∑ p ∈ pairs N, if r ≤ p.1.val ∧ p.1.val < m ∧ m ≤ p.2.val then
    powerPairWeight q (x p.2-x p.1) else 0

/-- Exact cancellation of all internal forces in the source stationary block. -/
theorem cluster_force_cancellation {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (r m : ℕ) :
    (∑ j ∈ clusterStationaryBlock N r m, (powerLeftForce q x j-powerRightForce q x j)) =
      clusterCutWeight q x r m-clusterExternalWeight q x r m := by
  classical
  unfold powerLeftForce powerRightForce
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  unfold clusterCutWeight clusterExternalWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, clusterStationaryBlock,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have horder : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
  split_ifs <;> (first | omega | ring)

/-- The original q<1 minimum supplies every stationary equation used in the actual cluster cut. -/
theorem positionalPower_minimizer_cluster_cut {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hq1 : q < 1) {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y)
    (r m : ℕ) (hr : 0 < r) (hm : m ≤ N) :
    clusterCutWeight q x r m = clusterExternalWeight q x r m := by
  have hstrict := positionalPower_minimizer_strictMono hN hT hq hq1 hx hmin
  obtain ⟨hl, hright⟩ := positionalPower_minimizer_full_span hN hq hx hmin
  have hzero : (∑ j ∈ clusterStationaryBlock N r m, (powerLeftForce q x j-powerRightForce q x j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjrm := (Finset.mem_filter.mp hj).2
    have hj0 : (0 : Fin (N+1)) < j := by change 0 < j.val; omega
    have hjN : j < Fin.last N := by change j.val < N; omega
    have hpos : 0 < x j := by have h := hstrict hj0; rw [hl] at h; exact h
    have hTj : x j < T := by have h := hstrict hjN; rw [hright] at h; exact h
    rw [positionalPower_minimizer_interior_balanced hN hT hq hq1 hx hmin j hpos hTj, sub_self]
  rw [cluster_force_cancellation] at hzero
  linarith

#print axioms positionalPower_minimizer_cluster_cut

run_cmd do
  for name in [``cluster_force_cancellation, ``positionalPower_minimizer_cluster_cut] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_CLUSTER_CUT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
