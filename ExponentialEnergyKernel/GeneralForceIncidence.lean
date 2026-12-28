import ExponentialEnergyKernel.GeneralPointForces
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Every right-force term is one actual pair starting at the named point. -/
theorem rightForce_pair_incidence {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    (∑ p ∈ pairs N, if p.1 = i then Real.exp (-(x p.2-x p.1)) else 0) =
      rightForce x i := by
  unfold rightForce
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p.2) (fun j => (i, j))
  · intro p hp
    obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hp
    have hlt := (Finset.mem_filter.mp hp).2
    rw [hi] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  · intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  · intro p hp
    apply Prod.ext
    · exact (Finset.mem_filter.mp hp).2.symm
    · rfl
  · intro j _
    rfl
  · intro p hp
    have hi := (Finset.mem_filter.mp hp).2
    rw [hi]
    congr 1
    ring

/-- Every left-force term is one actual pair ending at the named point. -/
theorem leftForce_pair_incidence {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    (∑ p ∈ pairs N, if p.2 = i then Real.exp (-(x p.2-x p.1)) else 0) =
      leftForce x i := by
  unfold leftForce
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p.1) (fun j => (j, i))
  · intro p hp
    obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hp
    have hlt := (Finset.mem_filter.mp hp).2
    rw [hi] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  · intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  · intro p hp
    apply Prod.ext
    · rfl
    · exact (Finset.mem_filter.mp hp).2.symm
  · intro j _
    rfl
  · intro p hp
    have hi := (Finset.mem_filter.mp hp).2
    rw [hi]
    congr 1
    ring

/-- A displacement of the named original point, without changing other coordinates. -/
def pointMove {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) (t : ℝ)
    (k : Fin (N+1)) : ℝ := x k+t*(if k = i then 1 else 0)

theorem pointMove_zero {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    pointMove x i 0 = x := by
  funext k
  simp [pointMove]

theorem point_gradient_pairing {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    (∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
      ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) =
      rightForce x i-leftForce x i := by
  rw [← rightForce_pair_incidence, ← leftForce_pair_incidence, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

/-- The derivative in a point coordinate is the literal right-minus-left force. -/
theorem hasDerivAt_pointMove_energy {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    HasDerivAt (fun t : ℝ => positionalEnergy (pointMove x i t))
      (rightForce x i-leftForce x i) 0 := by
  have hd : HasDerivAt
      (fun t : ℝ => ∑ p ∈ pairs N,
        Real.exp (-((pointMove x i t) p.2-(pointMove x i t) p.1)))
      (∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
        ((if p.1 = i then 1 else 0)-(if p.2 = i then 1 else 0))) 0 := by
    apply HasDerivAt.fun_sum
    intro p _
    have h₁ : HasDerivAt (fun t : ℝ => pointMove x i t p.1)
        (if p.1 = i then 1 else 0) 0 := by
      simpa only [pointMove, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if p.1 = i then (1 : ℝ) else 0)).const_add (x p.1)
    have h₂ : HasDerivAt (fun t : ℝ => pointMove x i t p.2)
        (if p.2 = i then 1 else 0) 0 := by
      simpa only [pointMove, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if p.2 = i then (1 : ℝ) else 0)).const_add (x p.2)
    simpa only [pointMove, Pi.sub_apply, Pi.neg_apply, zero_mul, add_zero, neg_sub]
      using (h₂.sub h₁).neg.exp
  simpa only [positionalEnergy, point_gradient_pairing] using hd

#print axioms point_gradient_pairing
#print axioms hasDerivAt_pointMove_energy

run_cmd do
  for name in [``rightForce_pair_incidence, ``leftForce_pair_incidence,
      ``point_gradient_pairing, ``hasDerivAt_pointMove_energy] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
