import ExponentialEnergyKernel.PowerCollisionTransfer
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem positive_rpow_tendsto_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ => t^q) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hzero : Tendsto (fun t : ℝ => t^q) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ)^q)) :=
    (Real.continuousAt_rpow_const (0 : ℝ) q (Or.inr (le_of_lt hq))).tendsto.mono_left nhdsWithin_le_nhds
  have hzero' : Tendsto (fun t : ℝ => t^q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.zero_rpow (ne_of_gt hq)] using hzero
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hzero', ?_⟩
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  exact Real.rpow_pos_of_pos ht q

/-- The source adjacent collision gains -t^q to first order, on the actual right-sided t range. -/
theorem collision_gain_normalized_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ => (powerKernel q t-1)/t^q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-1) 0 := by
    simpa only [Pi.neg_apply, id_eq, neg_zero, Real.exp_zero, one_mul] using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hs : Tendsto (fun v : ℝ => (Real.exp (-v)-1)/v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    simpa only [zero_add, neg_zero, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using he.tendsto_slope_zero_right
  exact hs.comp (positive_rpow_tendsto_zero hq)

/-- The source's O(t) donor change is o(t^q) exactly for its 0<q<1 range. -/
theorem smooth_change_over_subcritical_power {F : ℝ → ℝ} {D q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hF : HasDerivAt F D 0) :
    Tendsto (fun t : ℝ => (F t-F 0)/t^q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hs : Tendsto (fun t : ℝ => (F t-F 0)/t) (nhdsWithin 0 (Set.Ioi 0)) (nhds D) := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using hF.tendsto_slope_zero_right
  have hqpos : 0 < 1-q := by linarith
  have hp := (tendsto_nhdsWithin_iff.mp (positive_rpow_tendsto_zero hqpos)).1
  have hm : Tendsto (fun t : ℝ => ((F t-F 0)/t)*t^(1-q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using hs.mul hp
  apply hm.congr'
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  rw [Real.rpow_sub ht 1 q, Real.rpow_one]
  field_simp [ne_of_gt ht, ne_of_gt (Real.rpow_pos_of_pos ht q)] <;> ring

/-- Combined source collision gain dominates every smooth finite donor compensation. -/
theorem collision_change_normalized_tendsto {F : ℝ → ℝ} {D q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hF : HasDerivAt F D 0) :
    Tendsto (fun t : ℝ => (powerKernel q t-1+F t-F 0)/t^q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  have h := (collision_gain_normalized_tendsto hq).add (smooth_change_over_subcritical_power hq hq1 hF)
  have he : (fun t : ℝ => (powerKernel q t-1+F t-F 0)/t^q) =
      fun t : ℝ => (powerKernel q t-1)/t^q+(F t-F 0)/t^q := by
    funext t
    ring
  rw [he]
  simpa only [add_zero] using h

/-- The actual original zero-gap move strictly lowers energy on a right neighborhood. -/
theorem zero_gap_transfer_eventually_decreases {N : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {g : Fin N → ℝ} (hg : ∀ k, 0 ≤ g k) (r s : Fin N) (hr : g r = 0) (hs : 0 < g s) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      gapPowerEnergy q (transfer g r s t) < gapPowerEnergy q g := by
  have hrs : r ≠ s := by intro he; rw [he] at hr; linarith
  have hderiv := donorPairEnergy_hasDerivAt (q := q) g r s hg hs
  have hlimit := collision_change_normalized_tendsto hq hq1 hderiv
  have hneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (powerKernel q t-1+donorPairEnergy q g r s t-donorPairEnergy q g r s 0)/t^q < 0 :=
    hlimit.eventually (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  filter_upwards [hneg, hpos] with t hneg ht
  have hpow : 0 < t^q := Real.rpow_pos_of_pos ht q
  have hchange : powerKernel q t-1+donorPairEnergy q g r s t-donorPairEnergy q g r s 0 < 0 := by
    have hc := (div_lt_iff₀ hpow).mp hneg
    simpa only [zero_mul] using hc
  have hbound := zero_gap_transfer_energy_bound hq hg r s hrs hr (le_of_lt ht)
  linarith

#print axioms zero_gap_transfer_eventually_decreases

run_cmd do
  for name in [``positive_rpow_tendsto_zero, ``collision_gain_normalized_tendsto,
      ``smooth_change_over_subcritical_power, ``collision_change_normalized_tendsto,
      ``zero_gap_transfer_eventually_decreases] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_COLLISION_DOMINANCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
