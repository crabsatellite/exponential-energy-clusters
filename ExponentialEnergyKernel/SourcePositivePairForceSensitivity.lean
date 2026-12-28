import ExponentialEnergyKernel.PositivePowerAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

/-- Smooth positive-distance original forces have a bounded sensitivity at fixed q. -/
theorem source_positive_pair_force_eventual_sensitivity {N : ℕ} {x0 : Fin (N+1) → ℝ}
    {X Y : ℝ → (Fin (N+1) → ℝ)}
    (hX : Tendsto X (nhdsWithin 1 (Set.Iio 1)) (nhds x0))
    (hY : Tendsto Y (nhdsWithin 1 (Set.Iio 1)) (nhds x0))
    (i j : Fin (N+1)) (hd : 0 < x0 j-x0 i) :
    ∃ K : ℝ≥0, ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerPairWeight q (X q j-X q i)-powerPairWeight q (Y q j-Y q i)| ≤
        (2*(K : ℝ))*‖X q-Y q‖ := by
  have hc : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => powerPairWeight p.1 p.2) (1,x0 j-x0 i) :=
    (powerPairWeight_analyticAt_positive (q := (1 : ℝ)) hd).contDiffAt
  obtain ⟨K,s,hs,hLip⟩ := hc.exists_lipschitzOnWith
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hXd := ((continuous_apply j).continuousAt.tendsto.comp hX).sub
    ((continuous_apply i).continuousAt.tendsto.comp hX)
  have hYd := ((continuous_apply j).continuousAt.tendsto.comp hY).sub
    ((continuous_apply i).continuousAt.tendsto.comp hY)
  have hXin := (hq.prodMk_nhds hXd).eventually hs
  have hYin := (hq.prodMk_nhds hYd).eventually hs
  refine ⟨K,?_⟩
  filter_upwards [hXin,hYin] with q hXin hYin
  have h := hLip.dist_le_mul (q,X q j-X q i) hXin (q,Y q j-Y q i) hYin
  have hdist : dist (q,X q j-X q i) (q,Y q j-Y q i) =
      |(X q j-X q i)-(Y q j-Y q i)| := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
  rw [hdist,Real.dist_eq] at h
  have hcoord : |(X q j-X q i)-(Y q j-Y q i)| ≤ 2*‖X q-Y q‖ := by
    rw [← Real.norm_eq_abs]
    calc
      _ = ‖(X q-Y q) j-(X q-Y q) i‖ := by congr 1; simp only [Pi.sub_apply]; ring
      _ ≤ ‖(X q-Y q) j‖+‖(X q-Y q) i‖ := norm_sub_le _ _
      _ ≤ ‖X q-Y q‖+‖X q-Y q‖ := add_le_add (norm_le_pi_norm _ j) (norm_le_pi_norm _ i)
      _ = 2*‖X q-Y q‖ := by ring
  calc
    _ ≤ (K : ℝ)*|(X q j-X q i)-(Y q j-Y q i)| := h
    _ ≤ (K : ℝ)*(2*‖X q-Y q‖) := mul_le_mul_of_nonneg_left hcoord K.coe_nonneg
    _ = (2*(K : ℝ))*‖X q-Y q‖ := by ring

#print axioms source_positive_pair_force_eventual_sensitivity

run_cmd do
  for name in [``source_positive_pair_force_eventual_sensitivity] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POSITIVE_PAIR_FORCE_SENSITIVITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
