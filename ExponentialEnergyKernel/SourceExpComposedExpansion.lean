import ExponentialEnergyKernel.SourceExpQuadraticExpansion

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal source composite expansion exp(t-a exp(t))=1+t-a+O(a^2+t^2). -/
theorem source_exp_composed_quadratic_remainder {a t : ℝ → ℝ}
    (ha : Tendsto a (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (ht : Tendsto t (nhdsWithin 1 (Set.Iio 1)) (nhds 0))
    (ha_nonneg : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 ≤ a q)
    (ht_nonneg : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 ≤ t q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |Real.exp (t q-a q*Real.exp (t q))-(1+t q-a q)| ≤ C*(a q^2+t q^2) := by
  obtain ⟨C,hC,hquadratic⟩ := source_exp_quadratic_remainder
  have harg : Tendsto (fun q : ℝ => t q-a q*Real.exp (t q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have he := (Real.continuous_exp.continuousAt.tendsto.comp ht)
    simpa only [Function.comp_apply,sub_zero,mul_zero,zero_mul,Real.exp_zero] using ht.sub (ha.mul he)
  have hexpbound : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), Real.exp (t q) ≤ 2 :=
    ((Real.continuous_exp.continuousAt.tendsto.comp ht).eventually
      (eventually_lt_nhds (by norm_num : Real.exp (0 : ℝ) < 2))).mono (fun _ h => le_of_lt h)
  have hsmall : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      a q ≤ 1 ∧ t q ≤ 1 := by
    have ha1 := ha.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    have ht1 := ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [ha1,ht1,ha_nonneg,ht_nonneg] with q ha1 ht1 ha0 ht0
    exact ⟨le_of_lt ha1,le_of_lt ht1⟩
  have hquad := harg.eventually hquadratic
  have hlin := ht.eventually hquadratic
  refine ⟨9*C+2,by positivity,?_⟩
  filter_upwards [hquad,hlin,hexpbound,hsmall,ha_nonneg,ht_nonneg] with q hquad hlin hexpbound hsmall ha0 ht0
  rcases hsmall with ⟨ha1,ht1⟩
  have hza : |t q-a q*Real.exp (t q)| ≤ t q+2*a q := by
    calc
      |t q-a q*Real.exp (t q)| ≤ |t q|+|a q*Real.exp (t q)| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (t q) (-(a q*Real.exp (t q)))
      _ ≤ t q+2*a q := by
        rw [abs_of_nonneg ht0,abs_mul,abs_of_nonneg ha0,abs_of_pos (Real.exp_pos _)]
        nlinarith
  have hza2 : (t q-a q*Real.exp (t q))^2 ≤ 2*t q^2+8*a q^2 := by
    have hzsq : |t q-a q*Real.exp (t q)|^2 ≤ (t q+2*a q)^2 := by
      exact (sq_le_sq₀ (abs_nonneg _) (by nlinarith [ha0,ht0])).mpr hza
    have hta : (t q+2*a q)^2 ≤ 2*t q^2+8*a q^2 := by
      nlinarith [sq_nonneg (t q-2*a q)]
    calc
      _ = |t q-a q*Real.exp (t q)|^2 := by rw [sq_abs]
      _ ≤ (t q+2*a q)^2 := hzsq
      _ ≤ 2*t q^2+8*a q^2 := hta
  have hzt : |Real.exp (t q)-1-t q| ≤ C*t q^2 := hlin
  have hzt1 : |Real.exp (t q)-1| ≤ (C+1)*t q := by
    calc
      _ ≤ |Real.exp (t q)-1-t q|+|t q| := by
        calc
          _ = |(Real.exp (t q)-1-t q)+t q| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      _ ≤ C*t q^2+t q := by rw [abs_of_nonneg ht0]; exact add_le_add hzt (le_rfl)
      _ ≤ (C+1)*t q := by
        have ht2 : t q^2 ≤ t q := by nlinarith
        nlinarith
  have hfirst : |Real.exp (t q-a q*Real.exp (t q))-1-(t q-a q*Real.exp (t q))| ≤ C*(2*t q^2+8*a q^2) := by
    exact hquad.trans (mul_le_mul_of_nonneg_left hza2 (le_of_lt hC))
  have hsecond : |(t q-a q*Real.exp (t q))-(t q-a q)| ≤ (C+1)*(a q^2+t q^2) := by
    rw [show (t q-a q*Real.exp (t q))-(t q-a q) = -a q*(Real.exp (t q)-1) by ring,abs_mul,abs_neg,abs_of_nonneg ha0]
    calc
      _ ≤ a q*((C+1)*t q) := mul_le_mul_of_nonneg_left hzt1 ha0
      _ ≤ (C+1)/2*(a q^2+t q^2) := by nlinarith [sq_nonneg (a q-t q)]
      _ ≤ (C+1)*(a q^2+t q^2) := by
        have hCp : 0 ≤ C+1 := by linarith
        nlinarith [sq_nonneg (a q),sq_nonneg (t q)]
  calc
    _ = |(Real.exp (t q-a q*Real.exp (t q))-1-(t q-a q*Real.exp (t q)))+
        ((t q-a q*Real.exp (t q))-(t q-a q))| := by congr 1 <;> ring
    _ ≤ |Real.exp (t q-a q*Real.exp (t q))-1-(t q-a q*Real.exp (t q))|+
        |(t q-a q*Real.exp (t q))-(t q-a q)| := abs_add_le _ _
    _ ≤ C*(2*t q^2+8*a q^2)+(C+1)*(a q^2+t q^2) := add_le_add hfirst hsecond
    _ ≤ (9*C+2)*(a q^2+t q^2) := by nlinarith [sq_nonneg (a q),sq_nonneg (t q)]

#print axioms source_exp_composed_quadratic_remainder

run_cmd do
  for name in [``source_exp_composed_quadratic_remainder] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_EXP_COMPOSED_EXPANSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
