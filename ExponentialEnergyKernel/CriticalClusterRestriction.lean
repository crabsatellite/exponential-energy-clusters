import ExponentialEnergyKernel.ActualLimitCutEquations
import ExponentialEnergyKernel.SourceCutCount

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

theorem criticalMultiplicity_sub_add {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    criticalMultiplicity N T-1+1 = criticalMultiplicity N T := by
  have h := (criticalMultiplicity_bounds hN hT).1
  omega

/-- Exact original zero-prefix restriction; each cluster index keeps its original zero-based value. -/
def criticalClusterIndex {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i : Fin (criticalMultiplicity N T-1+1)) : Fin (N+1) :=
  ⟨i.val, by
    have hi := i.isLt
    have hcount := criticalMultiplicity_sub_add hN hT
    have hm := (criticalMultiplicity_bounds hN hT).2
    omega⟩

theorem criticalClusterIndex_val {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i : Fin (criticalMultiplicity N T-1+1)) : (criticalClusterIndex hN hT i).val = i.val := rfl

def criticalRestrictedMatrix {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (a : (Fin (N+1) × Fin (N+1)) → ℝ) :
    Fin (criticalMultiplicity N T-1+1) → Fin (criticalMultiplicity N T-1+1) → ℝ :=
  fun i j => a (criticalClusterIndex hN hT i, criticalClusterIndex hN hT j)

/-- Exact transport of the source finite cut, before invoking its dimension-reducing argument. -/
theorem criticalRestrictedMatrix_cut_transport {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (a : (Fin (N+1) × Fin (N+1)) → ℝ) (s : Fin (criticalMultiplicity N T-1)) :
    sourceLimitCutSum (criticalRestrictedMatrix hN hT a) s =
      originalLimitCutSum a (s.val+1) (criticalMultiplicity N T) := by
  classical
  unfold sourceLimitCutSum criticalRestrictedMatrix originalLimitCutSum
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun p _ => (criticalClusterIndex hN hT p.1, criticalClusterIndex hN hT p.2))
  · intro p hp
    have hmask := (Finset.mem_filter.mp hp).2
    have hj := p.2.isLt
    have hcount := criticalMultiplicity_sub_add hN hT
    have hjM : p.2.val < criticalMultiplicity N T := by omega
    have horder : criticalClusterIndex hN hT p.1 < criticalClusterIndex hN hT p.2 := by
      change p.1.val < p.2.val
      omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, horder⟩, ?_⟩
    change p.1.val < s.val+1 ∧ s.val+1 ≤ p.2.val ∧ p.2.val < criticalMultiplicity N T
    omega
  · intro p hp q hq he
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun p : Fin (N+1) × Fin (N+1) => p.1.val) he
    · apply Fin.ext
      exact congrArg (fun p : Fin (N+1) × Fin (N+1) => p.2.val) he
  · intro p hp
    have hmask := (Finset.mem_filter.mp hp).2
    have hcluster := criticalMultiplicity_sub_add hN hT
    let i : Fin (criticalMultiplicity N T-1+1) := ⟨p.1.val, by omega⟩
    let j : Fin (criticalMultiplicity N T-1+1) := ⟨p.2.val, by omega⟩
    have hij : (i,j) ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (criticalMultiplicity N T-1+1) × Fin (criticalMultiplicity N T-1+1) => p.1.val ≤ s.val ∧ s.val < p.2.val) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      dsimp [i,j]
      omega
    refine ⟨(i,j), hij, ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> rfl
  · intro p _
    rfl

theorem criticalRestrictedMatrix_limit_minrule {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1)))
    (a : (Fin (N+1) × Fin (N+1)) → ℝ)
    (ha : Tendsto (fun n => actualInversePowerVector N T (ψ n)) atTop (nhds a)) :
    SourceMinRule (criticalRestrictedMatrix hN hT a) := by
  intro i j k hij hjk
  have hk : (criticalClusterIndex hN hT k).val < criticalMultiplicity N T := by
    have h := k.isLt
    have hcount := criticalMultiplicity_sub_add hN hT
    change k.val < criticalMultiplicity N T
    omega
  exact actualInversePowerVector_limit_minrule hN hT ψ hψ a ha
    (criticalClusterIndex hN hT i) (criticalClusterIndex hN hT j) (criticalClusterIndex hN hT k) hij hjk hk

theorem criticalRestrictedMatrix_limit_cuts {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1)))
    (a : (Fin (N+1) × Fin (N+1)) → ℝ)
    (ha : Tendsto (fun n => actualInversePowerVector N T (ψ n)) atTop (nhds a)) :
    SourceCutEquations (criticalRestrictedMatrix hN hT a) (criticalExternalForce N T) := by
  intro s
  rw [criticalRestrictedMatrix_cut_transport hN hT a s]
  have hs := s.isLt
  have hcount : criticalMultiplicity N T-(s.val+1) = criticalMultiplicity N T-1-s.val := by omega
  have hrm : s.val+1 ≤ criticalMultiplicity N T := by omega
  rw [actualInversePowerVector_limit_cut hN hT ψ hψ a ha (s.val+1) (Nat.succ_pos _) hrm, hcount]

#print axioms criticalRestrictedMatrix_limit_cuts

run_cmd do
  for name in [``criticalMultiplicity_sub_add, ``criticalClusterIndex_val,
      ``criticalRestrictedMatrix_cut_transport, ``criticalRestrictedMatrix_limit_minrule,
      ``criticalRestrictedMatrix_limit_cuts] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_CLUSTER_RESTRICTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
