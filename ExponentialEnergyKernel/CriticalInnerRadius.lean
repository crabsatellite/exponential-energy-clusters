import ExponentialEnergyKernel.CriticalLengthCoefficient

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

def criticalInnerIndex {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : Fin (N+1) :=
  ⟨criticalMultiplicity N T-2,by have hM := (criticalMultiplicity_bounds hN hT).2; omega⟩

/-- Literal source rho=x_(m-1) for m>2 and rho=0 for m=2. -/
def actualCriticalInnerRadius {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (q : ℝ) : ℝ :=
  if 2 < criticalMultiplicity N T then actualPowerMinimizer N T q (criticalInnerIndex hN hT) else 0

/-- The critical inner source radius remains exponentially small, including the literal m=2 zero branch. -/
theorem actualCriticalInnerRadius_eventual_exponential_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      actualCriticalInnerRadius hN hT q ≤ Real.exp (-c/(1-q)) := by
  by_cases hlarge : 2 < criticalMultiplicity N T
  · have hLambda := criticalLambda_eq_of_original_critical_length hN hT hm hlength
    have hj0 : (0 : Fin (N+1)) < criticalInnerIndex hN hT := by change 0 < criticalMultiplicity N T-2; omega
    have hjM : (criticalInnerIndex hN hT).val < criticalMultiplicity N T := by dsimp [criticalInnerIndex]; omega
    have hsucc : (criticalInnerIndex hN hT).val+1 = criticalMultiplicity N T-1 := by dsimp [criticalInnerIndex]; omega
    have hmreal : (3 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast (show 3 ≤ criticalMultiplicity N T by omega)
    have hden : (((criticalInnerIndex hN hT).val+1 : ℕ) : ℝ)*((criticalInnerIndex hN hT).val : ℝ) =
        ((criticalMultiplicity N T : ℝ)-1)*((criticalMultiplicity N T : ℝ)-2) := by
      rw [hsucc]
      dsimp [criticalInnerIndex]
      rw [Nat.cast_sub (by omega : 1 ≤ criticalMultiplicity N T),Nat.cast_sub (by omega : 2 ≤ criticalMultiplicity N T)]
      norm_num
    have hdenpos : 0 < (((criticalInnerIndex hN hT).val+1 : ℕ) : ℝ)*((criticalInnerIndex hN hT).val : ℝ) := by
      rw [hden]
      exact mul_pos (by linarith) (by linarith)
    have hL : 0 < Real.log (criticalLambda hN hT/
        ((((criticalInnerIndex hN hT).val+1 : ℕ) : ℝ)*((criticalInnerIndex hN hT).val : ℝ))) := by
      apply Real.log_pos
      apply (lt_div_iff₀ hdenpos).mpr
      rw [hLambda,hden]
      nlinarith only [hmreal]
    have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < actualCriticalInnerRadius hN hT q := by
      filter_upwards [hq0,hq1] with q hq hq1
      rw [actualCriticalInnerRadius,if_pos hlarge]
      exact actual_coordinate_positive hN hT hq hq1 _ hj0
    have hRate := actual_logarithmic_rate_tendsto hN hT 0 (criticalInnerIndex hN hT) hj0 hjM
    have hRadiusRate : Tendsto (fun q : ℝ => -(1-q)*Real.log (actualCriticalInnerRadius hN hT q))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.log (criticalLambda hN hT/
          ((((criticalInnerIndex hN hT).val+1 : ℕ) : ℝ)*((criticalInnerIndex hN hT).val : ℝ))))) := by
      apply hRate.congr'
      filter_upwards [hq0] with q hq
      rw [actualPairDistance_from_zero hN hT hq,actualCriticalInnerRadius,if_pos hlarge]
    exact positive_rate_eventual_exponential_bound hL hpos hRadiusRate
  · refine ⟨1,by norm_num,Eventually.of_forall ?_⟩
    intro q
    rw [actualCriticalInnerRadius,if_neg hlarge]
    exact le_of_lt (Real.exp_pos _)

#print axioms actualCriticalInnerRadius_eventual_exponential_bound

run_cmd do
  for name in [``actualCriticalInnerRadius_eventual_exponential_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_INNER_RADIUS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
