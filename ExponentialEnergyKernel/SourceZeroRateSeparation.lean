import ExponentialEnergyKernel.SourceExponentialErrorTransport

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Source exponential inner scales remain exponential after division by every fixed zero-rate outer power. -/
theorem source_exponential_over_zero_rate_power {rho a : ℝ → ℝ}
    (hrho : SourceExponentialError rho)
    (hapos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < a q)
    (hzero : Tendsto (fun q : ℝ => (1-q)*Real.log (1/a q)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (k : ℝ) (hk : 0 < k) : SourceExponentialError (fun q : ℝ => rho q/(a q)^k) := by
  obtain ⟨c,C,hc,hC,hrho⟩ := hrho
  refine ⟨c/2,C,by linarith,hC,?_⟩
  have hlog := (hzero.const_mul k).eventually (eventually_lt_nhds (by linarith : k*0 < c/2))
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hrho,hapos,hlog,hq1] with q hrho hapos hlog hq1
  have he : 0 < 1-q := sub_pos.mpr hq1
  have hlogbound : k*Real.log (1/a q) ≤ (c/2)/(1-q) := by
    apply (le_div_iff₀ he).mpr
    nlinarith only [hlog]
  have hpower : |rho q/(a q)^k| = |rho q| * Real.exp (k*Real.log (1/a q)) := by
    rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos hapos k),Real.rpow_def_of_pos hapos,
      div_eq_mul_inv,← Real.exp_neg]
    simp only [one_div,Real.log_inv]
    congr 2
    ring
  rw [hpower]
  calc
    _ ≤ (C*Real.exp (-c/(1-q)))*Real.exp ((c/2)/(1-q)) :=
      mul_le_mul hrho (Real.exp_le_exp.mpr hlogbound) (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = C*Real.exp (-(c/2)/(1-q)) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring

/-- Literal source rho/a^k=o(epsilon), proved by zero-rate logarithms and exponential absorption. -/
theorem source_zero_rate_inner_negligibility {rho a : ℝ → ℝ}
    (hrho : SourceExponentialError rho)
    (hapos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < a q)
    (hzero : Tendsto (fun q : ℝ => (1-q)*Real.log (1/a q)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (k : ℝ) (hk : 0 < k) :
    Tendsto (fun q : ℝ => (rho q/(a q)^k)/(1-q)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
  (source_exponential_over_zero_rate_power hrho hapos hzero k hk).div_epsilon.tendsto_zero

#print axioms source_zero_rate_inner_negligibility

run_cmd do
  for name in [``source_exponential_over_zero_rate_power, ``source_zero_rate_inner_negligibility] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_ZERO_RATE_SEPARATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
