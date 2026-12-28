import ExponentialEnergyKernel.SourceExponentialErrorSum
import ExponentialEnergyKernel.PositivePowerAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem source_exponential_scale_linear_bound {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    Real.exp (-c/e) ≤ e/c := by
  have hbound := (Real.mul_exp_neg_le_exp_neg_one (c/e)).trans
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have hfactor : Real.exp (-c/e) = (e/c)*((c/e)*Real.exp (-(c/e))) := by
    rw [neg_div]
    field_simp [ne_of_gt hc,ne_of_gt he]
  rw [hfactor]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hbound (le_of_lt (div_pos he hc))

/-- The source reciprocal epsilon loss is absorbed by decreasing the positive exponential constant. -/
theorem source_exponential_reciprocal_bound {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    Real.exp (-c/e)/e ≤ (2/c)*Real.exp (-(c/2)/e) := by
  let y : ℝ := c/(2*e)
  have hy : -(c/2)/e = -y := by dsimp [y]; ring
  have hbound := (Real.mul_exp_neg_le_exp_neg_one y).trans
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have hsplit : Real.exp (-c/e) = Real.exp (-y)*Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [y]
    ring
  have hfactor : Real.exp (-c/e)/e = (2/c)*(y*Real.exp (-y))*Real.exp (-y) := by
    rw [hsplit]
    dsimp [y]
    field_simp [ne_of_gt hc,ne_of_gt he]
    <;> ring
  rw [hfactor,hy]
  calc
    _ ≤ ((2/c)*1)*Real.exp (-y) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound (by positivity)) (le_of_lt (Real.exp_pos _))
    _ = (2/c)*Real.exp (-y) := by ring

theorem SourceExponentialError.tendsto_zero {f : ℝ → ℝ} (hf : SourceExponentialError f) :
    Tendsto f (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  obtain ⟨c,C,hc,hC,hf⟩ := hf
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hupper : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), |f q| ≤ (C/c)*(1-q) := by
    filter_upwards [hf,hq1] with q hf hq1
    have hscale := source_exponential_scale_linear_bound hc (sub_pos.mpr hq1)
    have h := hf.trans (mul_le_mul_of_nonneg_left hscale (le_of_lt hC))
    convert h using 1 <;> ring
  have hlim : Tendsto (fun q : ℝ => (C/c)*(1-q)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [sub_self,mul_zero] using (hq.const_sub 1).const_mul (C/c)
  have habs := squeeze_zero' (Eventually.of_forall fun q => abs_nonneg (f q)) hupper hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

theorem SourceExponentialError.div_epsilon {f : ℝ → ℝ} (hf : SourceExponentialError f) :
    SourceExponentialError (fun q : ℝ => f q/(1-q)) := by
  obtain ⟨c,C,hc,hC,hf⟩ := hf
  refine ⟨c/2,C*(2/c)+1,by linarith,by positivity,?_⟩
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hf,hq1] with q hf hq1
  have he : 0 < 1-q := sub_pos.mpr hq1
  have hscale := source_exponential_reciprocal_bound hc he
  calc
    |f q/(1-q)| = |f q|/(1-q) := by rw [abs_div,abs_of_pos he]
    _ ≤ (C*Real.exp (-c/(1-q)))/(1-q) := div_le_div_of_nonneg_right hf (le_of_lt he)
    _ = C*(Real.exp (-c/(1-q))/(1-q)) := by ring
    _ ≤ C*((2/c)*Real.exp (-(c/2)/(1-q))) := mul_le_mul_of_nonneg_left hscale (le_of_lt hC)
    _ ≤ (C*(2/c)+1)*Real.exp (-(c/2)/(1-q)) := by nlinarith [Real.exp_pos (-(c/2)/(1-q))]

/-- Literal source logarithm transport on a shared positive limit preserves exponential errors. -/
theorem source_log_exponential_error {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto f (nhdsWithin 1 (Set.Iio 1)) (nhds a))
    (hg : Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhds a))
    (herror : SourceExponentialError (fun q : ℝ => f q-g q)) :
    SourceExponentialError (fun q : ℝ => Real.log (f q)-Real.log (g q)) := by
  have hc : ContDiffAt ℝ 1 Real.log a := (analyticAt_log ha).contDiffAt
  obtain ⟨K,s,hs,hLip⟩ := hc.exists_lipschitzOnWith
  obtain ⟨c,C,hc,hC,herror⟩ := herror
  refine ⟨c,(K : ℝ)*C+1,hc,by positivity,?_⟩
  have hfs := hf.eventually hs
  have hgs := hg.eventually hs
  filter_upwards [herror,hfs,hgs] with q herror hfs hgs
  have h := hLip.dist_le_mul (f q) hfs (g q) hgs
  rw [Real.dist_eq,Real.dist_eq] at h
  exact (h.trans (mul_le_mul_of_nonneg_left herror K.coe_nonneg)).trans
    (by nlinarith [Real.exp_pos (-c/(1-q))])

theorem SourceExponentialError.exp_sub_one {f : ℝ → ℝ} (hf : SourceExponentialError f) :
    SourceExponentialError (fun q : ℝ => Real.exp (f q)-1) := by
  have hc : ContDiffAt ℝ 1 Real.exp 0 := (analyticAt_rexp (x := (0 : ℝ))).contDiffAt
  obtain ⟨K,s,hs,hLip⟩ := hc.exists_lipschitzOnWith
  have hfs := hf.tendsto_zero.eventually hs
  have hzero : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
  obtain ⟨c,C,hc,hC,hf⟩ := hf
  refine ⟨c,(K : ℝ)*C+1,hc,by positivity,?_⟩
  filter_upwards [hf,hfs] with q hf hfs
  have h := hLip.dist_le_mul (f q) hfs 0 hzero
  simp only [Real.dist_eq,Real.exp_zero,sub_zero] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hf K.coe_nonneg)).trans
    (by nlinarith [Real.exp_pos (-c/(1-q))])

#print axioms source_log_exponential_error

run_cmd do
  for name in [``source_exponential_scale_linear_bound, ``source_exponential_reciprocal_bound,
      ``SourceExponentialError.tendsto_zero, ``SourceExponentialError.div_epsilon,
      ``source_log_exponential_error, ``SourceExponentialError.exp_sub_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_EXPONENTIAL_ERROR_TRANSPORT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
