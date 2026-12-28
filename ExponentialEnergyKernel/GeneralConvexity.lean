import ExponentialEnergyKernel.GeneralExistence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Finset

theorem distance_linear {N : ℕ} (p : Fin (N+1) × Fin (N+1))
    (g h : Fin N → ℝ) (a b : ℝ) :
    distance p (a • g+b • h) = a*distance p g+b*distance p h := by
  unfold distance
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The manuscript's strict gap convexity: adjacent pairs supply strictness. -/
theorem strictConvexOn_energy {N : ℕ} : StrictConvexOn ℝ Set.univ (@energy N) := by
  refine ⟨convex_univ, ?_⟩
  intro g _ h _ hne a b ha hb hab
  have hle : ∀ p ∈ pairs N,
      Real.exp (-distance p (a • g+b • h)) ≤
        a*Real.exp (-distance p g)+b*Real.exp (-distance p h) := by
    intro p _
    have hconv := convexOn_exp.2 (Set.mem_univ (-distance p g))
      (Set.mem_univ (-distance p h)) (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul] at hconv
    rw [distance_linear]
    convert hconv using 1 <;> congr 1 <;> ring
  have hsome : ∃ r, g r ≠ h r := by
    by_contra hno
    apply hne
    funext r
    by_contra hr
    exact hno ⟨r, hr⟩
  obtain ⟨r, hr⟩ := hsome
  have hp : (r.castSucc, r.succ) ∈ pairs N := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change r.val < r.val+1
    omega
  have hstrict : Real.exp (-distance (r.castSucc, r.succ) (a • g+b • h)) <
      a*Real.exp (-distance (r.castSucc, r.succ) g)+
        b*Real.exp (-distance (r.castSucc, r.succ) h) := by
    have hdist : -distance (r.castSucc, r.succ) g ≠ -distance (r.castSucc, r.succ) h := by
      rw [distance_adjacent, distance_adjacent]
      intro heq
      apply hr
      linarith
    have hs := strictConvexOn_exp.2 (Set.mem_univ (-distance (r.castSucc, r.succ) g))
      (Set.mem_univ (-distance (r.castSucc, r.succ) h)) hdist ha hb hab
    simp only [smul_eq_mul] at hs
    rw [distance_linear]
    convert hs using 1 <;> congr 1 <;> ring
  have hsum := Finset.sum_lt_sum hle ⟨(r.castSucc, r.succ), hp, hstrict⟩
  simpa only [energy, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

theorem convex_simplex {N : ℕ} (T : ℝ) :
    Convex ℝ {g : Fin N → ℝ | simplex T g} := by
  intro g hg h hh a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro r
    exact add_nonneg (mul_nonneg ha (hg.1 r)) (mul_nonneg hb (hh.1 r))
  · change (∑ r : Fin N, (a*g r+b*h r)) = T
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg.2, hh.2]
    rw [← add_mul, hab, one_mul]

theorem gap_minimizer_unique {N : ℕ} {T : ℝ} {g h : Fin N → ℝ}
    (hg : simplex T g) (hh : simplex T h)
    (hmg : ∀ y : Fin N → ℝ, simplex T y → energy g ≤ energy y)
    (hmh : ∀ y : Fin N → ℝ, simplex T y → energy h ≤ energy y) : g = h := by
  have hc := strictConvexOn_energy.subset (Set.subset_univ {g : Fin N → ℝ | simplex T g})
    (convex_simplex (N := N) T)
  exact hc.eq_of_isMinOn (fun y hy => hmg y hy) (fun y hy => hmh y hy) hg hh

/-- Uniqueness of the original minimizer, with no KKT premise. -/
theorem positional_minimizer_unique {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x y : Fin (N+1) → ℝ} (hx : feasible T x) (hy : feasible T y)
    (hmx : ∀ z : Fin (N+1) → ℝ, feasible T z → positionalEnergy x ≤ positionalEnergy z)
    (hmy : ∀ z : Fin (N+1) → ℝ, feasible T z → positionalEnergy y ≤ positionalEnergy z) :
    x = y := by
  obtain ⟨hxl, hxr⟩ := minimizer_full_span hN hx hmx
  obtain ⟨hyl, hyr⟩ := minimizer_full_span hN hy hmy
  have hg := adjacent_simplex hx hxl hxr
  have hh := adjacent_simplex hy hyl hyr
  have hmg : ∀ g : Fin N → ℝ, simplex T g → energy (adjacent x) ≤ energy g := by
    intro g hg
    rw [energy_adjacent, ← energy_positions]
    exact hmx _ (positions_feasible hg)
  have hmh : ∀ g : Fin N → ℝ, simplex T g → energy (adjacent y) ≤ energy g := by
    intro g hg
    rw [energy_adjacent, ← energy_positions]
    exact hmy _ (positions_feasible hg)
  have hgap := gap_minimizer_unique hg hh hmg hmh
  funext i
  have hxp := positions_adjacent_map x i
  have hyp := positions_adjacent_map y i
  rw [hgap, hxl, sub_zero] at hxp
  rw [hyl, sub_zero] at hyp
  exact hxp.symm.trans hyp

/-- The existence-and-uniqueness clause of Theorem 2.1 for all n>=2. -/
theorem exists_unique_ordered_minimizer {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T) :
    ∃! x : Fin (N+1) → ℝ, feasible T x ∧
      ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y := by
  obtain ⟨x, hx, hmin⟩ := exists_positional_minimizer (N := N) hT
  refine ⟨x, ⟨hx, hmin⟩, ?_⟩
  intro y hy
  exact positional_minimizer_unique hN hy.1 hx hy.2 hmin

#print axioms strictConvexOn_energy
#print axioms exists_unique_ordered_minimizer

run_cmd do
  for name in [``strictConvexOn_energy, ``positional_minimizer_unique,
      ``exists_unique_ordered_minimizer] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
