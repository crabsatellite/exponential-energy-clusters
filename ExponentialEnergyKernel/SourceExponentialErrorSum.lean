import ExponentialEnergyKernel.PositiveRateExponentialBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- The exact source exponentially small error convention, with constants fixed before q. -/
def SourceExponentialError (f : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), |f q| ≤ C*Real.exp (-c/(1-q))

theorem source_exponential_scale_mono {a b q : ℝ} (hab : b ≤ a) (hq : q < 1) :
    Real.exp (-a/(1-q)) ≤ Real.exp (-b/(1-q)) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab) (le_of_lt (sub_pos.mpr hq)))

theorem SourceExponentialError.zero : SourceExponentialError (fun _ : ℝ => 0) := by
  refine ⟨1,1,by norm_num,by norm_num,Eventually.of_forall ?_⟩
  intro q
  simpa only [abs_zero,one_mul] using le_of_lt (Real.exp_pos (-1/(1-q)))

theorem SourceExponentialError.add {f g : ℝ → ℝ} (hf : SourceExponentialError f)
    (hg : SourceExponentialError g) : SourceExponentialError (fun q : ℝ => f q+g q) := by
  obtain ⟨cf,Cf,hcf,hCf,hf⟩ := hf
  obtain ⟨cg,Cg,hcg,hCg,hg⟩ := hg
  refine ⟨min cf cg,Cf+Cg,lt_min hcf hcg,by linarith,?_⟩
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hf,hg,hq1] with q hf hg hq1
  have hEf := source_exponential_scale_mono (min_le_left cf cg) hq1
  have hEg := source_exponential_scale_mono (min_le_right cf cg) hq1
  calc
    |f q+g q| ≤ |f q|+|g q| := abs_add_le _ _
    _ ≤ Cf*Real.exp (-cf/(1-q))+Cg*Real.exp (-cg/(1-q)) := add_le_add hf hg
    _ ≤ Cf*Real.exp (-(min cf cg)/(1-q))+Cg*Real.exp (-(min cf cg)/(1-q)) :=
      add_le_add (mul_le_mul_of_nonneg_left hEf (le_of_lt hCf)) (mul_le_mul_of_nonneg_left hEg (le_of_lt hCg))
    _ = (Cf+Cg)*Real.exp (-(min cf cg)/(1-q)) := by ring

theorem SourceExponentialError.neg {f : ℝ → ℝ} (hf : SourceExponentialError f) :
    SourceExponentialError (fun q : ℝ => -f q) := by
  simpa only [SourceExponentialError,abs_neg] using hf

theorem SourceExponentialError.const_mul {f : ℝ → ℝ} (hf : SourceExponentialError f) (a : ℝ) :
    SourceExponentialError (fun q : ℝ => a*f q) := by
  obtain ⟨c,C,hc,hC,hf⟩ := hf
  refine ⟨c,|a| * C+1,hc,by positivity,?_⟩
  filter_upwards [hf] with q hf
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hf (abs_nonneg a)).trans
    (by nlinarith [Real.exp_pos (-c/(1-q))])

/-- Finite original-source force errors share one positive exponent after decreasing it. -/
theorem source_exponential_error_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, SourceExponentialError (f i)) :
    SourceExponentialError (fun q : ℝ => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using SourceExponentialError.zero
  | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha] using hfa.add hfs

#print axioms source_exponential_error_sum

run_cmd do
  for name in [``source_exponential_scale_mono, ``SourceExponentialError.zero, ``SourceExponentialError.add,
      ``SourceExponentialError.neg, ``SourceExponentialError.const_mul, ``source_exponential_error_sum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_EXPONENTIAL_ERROR_SUM_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
