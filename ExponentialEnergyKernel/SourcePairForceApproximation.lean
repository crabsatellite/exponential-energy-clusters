import ExponentialEnergyKernel.PositivePowerAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

/-- The two literal small corrections in the source pair force, after factoring out A_j. -/
def sourcePairForceFactor (w : (ℝ×ℝ)×ℝ) : ℝ :=
  (1-w.1.2)^(w.1.1-1)*Real.exp (-w.2)

theorem sourcePairForceFactor_analyticAt :
    AnalyticAt ℝ sourcePairForceFactor (((1 : ℝ),0),0) := by
  have hq : AnalyticAt ℝ (fun w : (ℝ×ℝ)×ℝ => w.1.1) ((1,0),0) :=
    analyticAt_fst.comp analyticAt_fst
  have hr : AnalyticAt ℝ (fun w : (ℝ×ℝ)×ℝ => w.1.2) ((1,0),0) :=
    analyticAt_snd.comp analyticAt_fst
  have hp : AnalyticAt ℝ (fun w : (ℝ×ℝ)×ℝ => (1-w.1.2)^(w.1.1-1)) ((1,0),0) :=
    analyticAt_positive_rpow (analyticAt_const.sub hr)
    (hq.sub analyticAt_const) (by norm_num : (0 : ℝ) < 1-0)
  exact hp.mul (analyticAt_rexp.comp analyticAt_snd.neg)

/-- Uniform bounded smooth correction along the source ratio and small pair-power parameters. -/
theorem sourcePairForceFactor_eventual_error {r u : ℝ → ℝ}
    (hr : Tendsto r (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (hu : Tendsto u (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    ∃ K : ℝ≥0, ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |sourcePairForceFactor ((q,r q),u q)-1| ≤ (K : ℝ)*max |r q| |u q| := by
  have hc : ContDiffAt ℝ 1 sourcePairForceFactor (((1 : ℝ),0),0) :=
    sourcePairForceFactor_analyticAt.contDiffAt
  obtain ⟨K,s,hs,hLip⟩ := hc.exists_lipschitzOnWith
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hsmall := ((hq.prodMk_nhds hr).prodMk_nhds hu).eventually hs
  have hbase := ((hq.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))).prodMk_nhds
    (tendsto_const_nhds (x := (0 : ℝ)))).eventually hs
  refine ⟨K,?_⟩
  filter_upwards [hsmall,hbase] with q hsmall hbase
  have h := hLip.dist_le_mul ((q,r q),u q) hsmall ((q,0),0) hbase
  have hdist : dist ((q,r q),u q) ((q,0),0) = max |r q| |u q| := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg (r q))]
  rw [hdist, Real.dist_eq] at h
  simpa only [sourcePairForceFactor, sub_zero, Real.one_rpow, neg_zero, Real.exp_zero, mul_one] using h

/-- Exact original factorization x_j-x_i=x_j(1-x_i/x_j), consumed by the force estimate. -/
theorem source_pair_force_factorization {q x y : ℝ} (hx : 0 < x) (hy : y < x) :
    powerPairWeight q (x-y) =
      x^(q-1)*sourcePairForceFactor ((q,y/x),(x-y)^q) := by
  have hr : 0 < 1-y/x := by
    apply sub_pos.mpr
    exact (div_lt_one hx).mpr hy
  have he : x-y = x*(1-y/x) := by field_simp [ne_of_gt hx] <;> ring
  unfold powerPairWeight sourcePairForceFactor
  rw [he, Real.mul_rpow (le_of_lt hx) (le_of_lt hr)]
  ring

/-- The source pair power inherits exponential smallness, uniformly for q near one. -/
theorem source_small_distance_power_bound {q d c : ℝ} (hq : (1/2 : ℝ) ≤ q) (hq1 : q < 1)
    (hd : 0 ≤ d) (hc : 0 < c) (hbound : d ≤ Real.exp (-c/(1-q))) :
    d^q ≤ Real.exp (-(c/2)/(1-q)) := by
  have he : 0 < 1-q := sub_pos.mpr hq1
  have hq0 : 0 ≤ q := by linarith
  have h := Real.rpow_le_rpow hd hbound hq0
  rw [← Real.exp_mul] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right he).mpr
  nlinarith only [hq,hc]

#print axioms sourcePairForceFactor_eventual_error

run_cmd do
  for name in [``sourcePairForceFactor_analyticAt, ``sourcePairForceFactor_eventual_error,
      ``source_pair_force_factorization, ``source_small_distance_power_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_PAIR_FORCE_APPROXIMATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
