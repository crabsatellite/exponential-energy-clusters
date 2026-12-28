import ExponentialEnergyKernel.PowerPointStationarity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- Exact source log/exp transport is consumed before claiming analyticity of the positive-distance power. -/
theorem analyticAt_positive_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => (f y)^(g y)) x := by
  have hlog : AnalyticAt ℝ (fun y => Real.log (f y)) x := (analyticAt_log hpos).comp hf
  have he : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y)*g y)) x :=
    analyticAt_rexp.comp (hlog.mul hg)
  apply he.congr
  have hpositive : ∀ᶠ y in nhds x, 0 < f y := hf.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)
  filter_upwards [hpositive] with y hy
  exact (Real.rpow_def_of_pos hy (g y)).symm

theorem powerKernel_analyticAt_positive {q d : ℝ} (hd : 0 < d) :
    AnalyticAt ℝ (fun p : ℝ×ℝ => powerKernel p.1 p.2) (q,d) := by
  have hp : AnalyticAt ℝ (fun p : ℝ×ℝ => p.2^p.1) (q,d) :=
    analyticAt_positive_rpow analyticAt_snd analyticAt_fst hd
  exact analyticAt_rexp.comp hp.neg

/-- Literal removed-q force weight is analytic jointly in q and every positive original distance. -/
theorem powerPairWeight_analyticAt_positive {q d : ℝ} (hd : 0 < d) :
    AnalyticAt ℝ (fun p : ℝ×ℝ => powerPairWeight p.1 p.2) (q,d) := by
  have hp : AnalyticAt ℝ (fun p : ℝ×ℝ => p.2^(p.1-1)) (q,d) :=
    analyticAt_positive_rpow analyticAt_snd (analyticAt_fst.sub analyticAt_const) hd
  exact hp.mul (powerKernel_analyticAt_positive (q := q) hd)

#print axioms powerPairWeight_analyticAt_positive

run_cmd do
  for name in [``analyticAt_positive_rpow, ``powerKernel_analyticAt_positive,
      ``powerPairWeight_analyticAt_positive] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POSITIVE_POWER_ANALYTIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
