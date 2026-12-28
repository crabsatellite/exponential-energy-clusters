import ExponentialEnergyKernel.SourcePairForceApproximation
import ExponentialEnergyKernel.ActualClusterRatioBounds
import ExponentialEnergyKernel.StrictClusterExponentialBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The literal source A_j(q)=x_j(q)^(-epsilon), with the original zero-based index. -/
def actualClusterLevelInversePower (N : ℕ) (T q : ℝ) (j : Fin (N+1)) : ℝ :=
  (actualPowerMinimizer N T q j)^(q-1)

/-- Actual original pair force is A_j plus an exponentially small error, by the source factorization. -/
theorem actual_cluster_pair_force_eventual_exponential_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (i j : Fin (N+1)) (hij : i < j) (hjM : j.val < criticalMultiplicity N T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerPairWeight q (actualPairDistance N T q i j)-actualClusterLevelInversePower N T q j| ≤
        C*Real.exp (-c/(1-q)) := by
  have hiM : i.val < criticalMultiplicity N T := lt_trans hij hjM
  have hj0 : (0 : Fin (N+1)) < j := by change 0 < j.val; have h := (show i.val < j.val from hij); omega
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hdlim := actualCritical_inside_distance_tendsto_zero hN hT i j hiM hjM
  have hulim : Tendsto (fun q : ℝ => (actualPairDistance N T q i j)^q)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [Real.rpow_one] using hdlim.rpow hq (Or.inr (by norm_num : (0 : ℝ) < 1))
  obtain ⟨K,hfactor⟩ := sourcePairForceFactor_eventual_error
    (actual_cluster_ratio_tendsto_zero hN hT i j hij hjM) hulim
  obtain ⟨cr,hcr,hratio⟩ := actual_cluster_ratio_eventual_exponential_bound hN hT i j hij hjM
  obtain ⟨cd,hcd,hdist⟩ := actual_strict_cluster_pair_eventual_exponential_bound hN hT hstrict i j hij hjM
  have hA := actualCritical_inverse_power_eventual_bound hN hT 0 j hj0 hjM
  let D : ℝ := 2*(((criticalMultiplicity N T-j.val : ℕ) : ℝ)*criticalExternalForce N T+1)
  have hD : 0 < D := by dsimp [D]; have hB := criticalExternalForce_positive hN hT; positivity
  let c : ℝ := min cr (cd/2)
  have hc : 0 < c := lt_min hcr (by linarith)
  refine ⟨c,D*(K : ℝ)+1,hc,by positivity,?_⟩
  have hqhalf : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), (1/2 : ℝ) ≤ q :=
    ((eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono fun _ h => le_of_lt h
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hfactor,hratio,hdist,hA,hqhalf,hq1] with q hfactor hratio hdist hA hqhalf hq1
  have hq0 : 0 < q := by linarith
  have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hq0
  have hjpos := actual_coordinate_positive hN hT hq0 hq1 j hj0
  have hdpos := actualPairDistance_positive hN hT hq0 hq1 i j hij
  have hratio0 : 0 ≤ actualPowerMinimizer N T q i/actualPowerMinimizer N T q j :=
    div_nonneg (hmin.1.1 i).1 (le_of_lt hjpos)
  have hu0 : 0 ≤ (actualPairDistance N T q i j)^q := le_of_lt (Real.rpow_pos_of_pos hdpos q)
  have hu := source_small_distance_power_bound hqhalf hq1 (le_of_lt hdpos) hcd hdist
  have he : 0 < 1-q := sub_pos.mpr hq1
  have hrE : Real.exp (-cr/(1-q)) ≤ Real.exp (-c/(1-q)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) (le_of_lt he))
  have huE : Real.exp (-(cd/2)/(1-q)) ≤ Real.exp (-c/(1-q)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) (le_of_lt he))
  have hmax : max |actualPowerMinimizer N T q i/actualPowerMinimizer N T q j|
      |(actualPairDistance N T q i j)^q| ≤ Real.exp (-c/(1-q)) := by
    rw [abs_of_nonneg hratio0,abs_of_nonneg hu0]
    exact max_le (hratio.trans hrE) (hu.trans huE)
  rw [actualPairDistance_from_zero hN hT hq0 j] at hA
  have hA0 : 0 ≤ actualClusterLevelInversePower N T q j := le_of_lt (Real.rpow_pos_of_pos hjpos _)
  have hAupper : actualClusterLevelInversePower N T q j ≤ D := hA
  have hF := source_pair_force_factorization (q := q) hjpos
    (positionalPower_minimizer_strictMono hN hT hq0 hq1 hmin.1 hmin.2 hij)
  change powerPairWeight q (actualPairDistance N T q i j) =
    actualClusterLevelInversePower N T q j*sourcePairForceFactor
      ((q,actualPowerMinimizer N T q i/actualPowerMinimizer N T q j),(actualPairDistance N T q i j)^q) at hF
  rw [hF]
  rw [show actualClusterLevelInversePower N T q j*sourcePairForceFactor
      ((q,actualPowerMinimizer N T q i/actualPowerMinimizer N T q j),(actualPairDistance N T q i j)^q)-
      actualClusterLevelInversePower N T q j = actualClusterLevelInversePower N T q j*(sourcePairForceFactor
      ((q,actualPowerMinimizer N T q i/actualPowerMinimizer N T q j),(actualPairDistance N T q i j)^q)-1) by ring]
  rw [abs_mul,abs_of_nonneg hA0]
  calc
    _ ≤ actualClusterLevelInversePower N T q j*((K : ℝ)*max
        |actualPowerMinimizer N T q i/actualPowerMinimizer N T q j| |(actualPairDistance N T q i j)^q|) :=
      mul_le_mul_of_nonneg_left hfactor hA0
    _ ≤ actualClusterLevelInversePower N T q j*((K : ℝ)*Real.exp (-c/(1-q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax K.coe_nonneg) hA0
    _ ≤ D*((K : ℝ)*Real.exp (-c/(1-q))) :=
      mul_le_mul_of_nonneg_right hAupper (by positivity)
    _ ≤ (D*(K : ℝ)+1)*Real.exp (-c/(1-q)) := by nlinarith [Real.exp_pos (-c/(1-q))]

#print axioms actual_cluster_pair_force_eventual_exponential_error

run_cmd do
  for name in [``actual_cluster_pair_force_eventual_exponential_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CLUSTER_PAIR_FORCE_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
