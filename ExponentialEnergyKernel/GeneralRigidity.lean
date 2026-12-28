import ExponentialEnergyKernel.GeneralTransport

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Strictness of the exponential tangent bound, without extra hypotheses. -/
theorem exp_tangent_eq_iff (a b : ℝ) :
    Real.exp a + Real.exp a * (b-a) = Real.exp b ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    have hs : b-a+1 < Real.exp (b-a) :=
      Real.add_one_lt_exp (sub_ne_zero.mpr (Ne.symm hne))
    have hscaled := mul_lt_mul_of_pos_left hs (Real.exp_pos a)
    have hexp : Real.exp a * Real.exp (b-a) = Real.exp b := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp] at hscaled
    nlinarith
  · intro hab
    subst b
    ring

/-- A nonnegative tangent deficit for each original pair. -/
def deficit {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (g h : Fin N → ℝ) : ℝ :=
  Real.exp (-distance p h) -
    (Real.exp (-distance p g) + Real.exp (-distance p g) * (distance p g-distance p h))

theorem deficit_nonnegative {N : ℕ} (p : Fin (N+1) × Fin (N+1)) (g h : Fin N → ℝ) :
    0 ≤ deficit p g h := by
  have hb := exp_tangent (-distance p g) (-distance p h)
  unfold deficit
  nlinarith

theorem deficit_sum {N : ℕ} (g h : Fin N → ℝ) :
    (∑ p ∈ pairs N, deficit p g h) =
      energy h - (energy g + ∑ r, force g r * (g r-h r)) := by
  rw [force_pairing]
  unfold deficit energy
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Adjacent-pair strictness gives equality rigidity for the whole pair energy. -/
theorem supporting_equality_iff {N : ℕ} (g h : Fin N → ℝ) :
    energy g + (∑ r, force g r * (g r-h r)) = energy h ↔ g = h := by
  constructor
  · intro heq
    have hsum : (∑ p ∈ pairs N, deficit p g h) = 0 := by
      rw [deficit_sum, heq]
      ring
    have hevery := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (_ : p ∈ pairs N) => deficit_nonnegative p g h)).mp hsum
    funext r
    have hp : (r.castSucc, r.succ) ∈ pairs N := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change r.val < r.val+1
      omega
    have hd := hevery _ hp
    have ht : Real.exp (-distance (r.castSucc, r.succ) g) +
        Real.exp (-distance (r.castSucc, r.succ) g) *
          (-distance (r.castSucc, r.succ) h - -distance (r.castSucc, r.succ) g) =
        Real.exp (-distance (r.castSucc, r.succ) h) := by
      unfold deficit at hd
      linarith
    have he := (exp_tangent_eq_iff _ _).mp ht
    rw [distance_adjacent, distance_adjacent] at he
    linarith
  · intro heq
    subst h
    simp

/-- A certified KKT configuration is the unique global gap minimizer. -/
theorem kkt_unique_minimum {N : ℕ} {T Λ : ℝ} {g : Fin N → ℝ}
    (hg : simplex T g) (hk : kkt g Λ) :
    ∀ h : Fin N → ℝ, simplex T h → (energy h = energy g ↔ h = g) := by
  intro h hh
  constructor
  · intro heq
    have hs := supporting_bound g h
    have hp := kkt_pairing_nonnegative hg hh hk
    have he : energy g + (∑ r, force g r * (g r-h r)) = energy h := by
      linarith
    exact ((supporting_equality_iff g h).mp he).symm
  · intro heq
    subst h
    rfl

#print axioms supporting_equality_iff
#print axioms kkt_unique_minimum

run_cmd do
  for name in [``supporting_equality_iff, ``kkt_unique_minimum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
