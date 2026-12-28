import ExponentialEnergyKernel.PowerKernelConvexity
import ExponentialEnergyKernel.GeneralConvexity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Finset

theorem distance_nonnegative {N : ℕ} {g : Fin N → ℝ} (hg : ∀ r, 0 ≤ g r)
    (p : Fin (N+1) × Fin (N+1)) : 0 ≤ distance p g := by
  unfold distance
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · exact hg r
  · exact le_rfl

theorem gapPowerEnergy_positions {N : ℕ} (q : ℝ) (g : Fin N → ℝ) :
    positionalPowerEnergy q (positions g) = gapPowerEnergy q g := by
  unfold positionalPowerEnergy gapPowerEnergy
  apply Finset.sum_congr rfl
  intro p hp
  rw [distance_positions g hp]

/-- The manuscript's same strict gap-convexity argument, on every literal nonnegative fixed-span simplex. -/
theorem strictConvexOn_gapPowerEnergy {N : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (T : ℝ) :
    StrictConvexOn ℝ {g : Fin N → ℝ | simplex T g} (gapPowerEnergy q) := by
  refine ⟨convex_simplex T, ?_⟩
  intro g hg h hh hne a b ha hb hab
  have hk := powerKernel_strictConvexOn hq hq1
  have hle : ∀ p ∈ pairs N, powerKernel q (distance p (a • g+b • h)) ≤
      a*powerKernel q (distance p g)+b*powerKernel q (distance p h) := by
    intro p _
    have hconv := hk.convexOn.2 (distance_nonnegative hg.1 p) (distance_nonnegative hh.1 p)
      (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul] at hconv
    rw [distance_linear]
    exact hconv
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
  have hstrict : powerKernel q (distance (r.castSucc, r.succ) (a • g+b • h)) <
      a*powerKernel q (distance (r.castSucc, r.succ) g)+b*powerKernel q (distance (r.castSucc, r.succ) h) := by
    have hdist : distance (r.castSucc, r.succ) g ≠ distance (r.castSucc, r.succ) h := by
      simpa only [distance_adjacent] using hr
    have hs := hk.2 (distance_nonnegative hg.1 (r.castSucc, r.succ))
      (distance_nonnegative hh.1 (r.castSucc, r.succ)) hdist ha hb hab
    simp only [smul_eq_mul] at hs
    rw [distance_linear]
    exact hs
  have hsum := Finset.sum_lt_sum hle ⟨(r.castSucc, r.succ), hp, hstrict⟩
  simpa only [gapPowerEnergy, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

theorem gapPower_minimizer_unique {N : ℕ} {q T : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {g h : Fin N → ℝ} (hg : simplex T g) (hh : simplex T h)
    (hmg : ∀ y : Fin N → ℝ, simplex T y → gapPowerEnergy q g ≤ gapPowerEnergy q y)
    (hmh : ∀ y : Fin N → ℝ, simplex T y → gapPowerEnergy q h ≤ gapPowerEnergy q y) : g = h := by
  exact (strictConvexOn_gapPowerEnergy hq hq1 T).eq_of_isMinOn
    (fun y hy => hmg y hy) (fun y hy => hmh y hy) hg hh

#print axioms gapPower_minimizer_unique

run_cmd do
  for name in [``distance_nonnegative, ``gapPowerEnergy_positions,
      ``strictConvexOn_gapPowerEnergy, ``gapPower_minimizer_unique] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_GAP_CONVEXITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
