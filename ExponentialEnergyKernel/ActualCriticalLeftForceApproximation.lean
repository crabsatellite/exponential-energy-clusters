import ExponentialEnergyKernel.CriticalLeftForceDerivativeBound
import ExponentialEnergyKernel.ActualCriticalRightForceComparison
import ExponentialEnergyKernel.ActualCriticalSeparation
import ExponentialEnergyKernel.SourcePowerForceIncidence

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- Every actual point before the outer cluster point lies below the literal inner radius. -/
theorem actualCritical_left_coordinate_le_inner {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (o : Fin (N+1)) (ho : o.val = criticalMultiplicity N T-1)
    (j : Fin (N+1)) (hj : j < o) :
    actualPowerMinimizer N T q j ≤ actualCriticalInnerRadius hN hT q := by
  have hM := (criticalMultiplicity_bounds hN hT).2
  by_cases hlarge : 2 < criticalMultiplicity N T
  · rw [actualCriticalInnerRadius,if_pos hlarge]
    have hinner : j.val ≤ criticalMultiplicity N T-2 := by
      change j.val < o.val at hj
      rw [ho] at hj
      change j.val < criticalMultiplicity N T-1 at hj
      omega
    exact (actualPowerMinimizer_spec N (le_of_lt hT) hq).1.2 hinner
  · rw [actualCriticalInnerRadius,if_neg hlarge]
    have hm : criticalMultiplicity N T = 2 := by omega
    have hj0 : actualPowerMinimizer N T 1 j = 0 := by
      apply (actualCritical_zero_iff hN hT j).mpr
      change j.val < o.val at hj
      rw [ho] at hj
      omega
    have hspan := positionalPower_minimizer_full_span hN hq
      (actualPowerMinimizer_spec N (le_of_lt hT) hq).1
      (actualPowerMinimizer_spec N (le_of_lt hT) hq).2
    have hjzero : j = 0 := by
      apply Fin.ext
      change j.val = 0
      change j.val < o.val at hj
      rw [ho] at hj
      omega
    rw [hjzero,hspan.1]

/-- Near the critical outer zero-rate layer, all left-cluster distances lie in [a/2,a]. -/
theorem actualCritical_left_distance_eventually_interval {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (j : Fin (N+1)) (hj : j < criticalOuterIndex hN hT) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      let a := actualCriticalOuterCoordinate hN hT q
      let d := actualPairDistance N T q j (criticalOuterIndex hN hT)
      a/2 ≤ d ∧ d ≤ a := by
  have hratio := (actualCriticalInnerRadius_over_outer_power_negligible hN hT hm hlength 1 (by norm_num)).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2))
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hratio,hq0,hq1] with q hratio hq hq1
  dsimp
  let o := criticalOuterIndex hN hT
  let a := actualCriticalOuterCoordinate hN hT q
  have ha : 0 < a := actual_coordinate_positive hN hT hq hq1 o (criticalOuterIndex_positive hN hT hm)
  have hinner := actualCritical_left_coordinate_le_inner hN hT hq o rfl j hj
  have hd : 0 < actualPairDistance N T q j o := actualPairDistance_positive hN hT hq hq1 j o hj
  have hdo : actualPairDistance N T q j o = a-actualPowerMinimizer N T q j := by rfl
  rw [hdo]
  constructor
  · have he : 0 < 1-q := sub_pos.mpr hq1
    have hratio' : actualCriticalInnerRadius hN hT q / a / (1-q) < (1/2 : ℝ) := by
      simpa only [Real.rpow_one,div_div,one_mul] using hratio
    have hratioa : actualCriticalInnerRadius hN hT q / a < (1/2 : ℝ) := by
      have hh := (div_lt_iff₀ he).mp hratio'
      nlinarith
    have hri : actualCriticalInnerRadius hN hT q ≤ a/2 := by
      have hh := (div_lt_iff₀ ha).mp hratioa
      linarith
    nlinarith
  · have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hq
    exact sub_le_self a (hmin.1.1 j).1

/-- The true original left force is exponentially/epsilon close to r times the source summand at a. -/
theorem actualCritical_left_force_eventual_epsilon_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerLeftForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT)-
        ((criticalMultiplicity N T : ℝ)-1)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q)| ≤ C*(1-q) := by
  let o := criticalOuterIndex hN hT
  obtain ⟨Cρ,hCρ,hρ⟩ := actualCriticalInnerRadius_exponential_error hN hT hm hlength
  have hρeps : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      actualCriticalInnerRadius hN hT q / actualCriticalOuterCoordinate hN hT q ≤ 1-q := by
    have hlim := actualCriticalInnerRadius_over_outer_power_negligible hN hT hm hlength 1 (by norm_num)
    have hev := hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    have hq1' : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    have hq0' : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev,hq1',hq0'] with q hev hq1' hq0'
    have he : 0 < 1-q := sub_pos.mpr hq1'
    have haq : 0 < actualCriticalOuterCoordinate hN hT q :=
      actual_coordinate_positive hN hT hq0' hq1' _ (criticalOuterIndex_positive hN hT hm)
    have hsimp : (actualCriticalInnerRadius hN hT q /
        actualCriticalOuterCoordinate hN hT q ^ (1 : ℝ)) / (1-q) =
        (actualCriticalInnerRadius hN hT q / actualCriticalOuterCoordinate hN hT q)/(1-q) := by
      simp only [Real.rpow_one]
    rw [hsimp] at hev
    have hh := (div_lt_iff₀ he).mp hev
    have hh' := (div_lt_iff₀ haq).mp hh
    have hh'' : actualCriticalInnerRadius hN hT q < (1-q)*actualCriticalOuterCoordinate hN hT q := by
      simpa only [one_mul] using hh'
    exact (div_le_iff₀ haq).mpr (le_of_lt hh'')
  have hA := (actualCriticalOuterCoordinate_inverse_power_tendsto_one hN hT hm
    (criticalLambda_eq_of_original_critical_length hN hT hm hlength)).eventually
      (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  have ha1 := (actualCriticalOuterCoordinate_tendsto_zero hN hT).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hqhalf : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), (1/2 : ℝ) ≤ q :=
    ((eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => le_of_lt h)
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hCpos : 0 < 24*((criticalMultiplicity N T : ℝ)-1)+1 := by nlinarith
  refine ⟨24*((criticalMultiplicity N T : ℝ)-1)+1,hCpos,?_⟩
  have hd_all : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), ∀ j : Fin (N+1), j < o →
      let a := actualCriticalOuterCoordinate hN hT q
      let d := actualPairDistance N T q j o
      a/2 ≤ d ∧ d ≤ a := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j < o
    · exact (actualCritical_left_distance_eventually_interval hN hT hm hlength j hj).mono
        (fun q h => fun _ => h)
    · exact Eventually.of_forall (fun _ hj' => (hj hj').elim)
  filter_upwards [hρeps,hA,ha1,hqhalf,hq1,hd_all] with q hρeps hA ha1 hqhalf hq1 hd_all
  have hq0 : 0 < q := by linarith
  have ha : 0 < actualCriticalOuterCoordinate hN hT q := actual_coordinate_positive hN hT hq0 hq1 o (criticalOuterIndex_positive hN hT hm)
  let f : Fin (N+1) → ℝ := fun j => if j < o then
      powerPairWeight q (actualPairDistance N T q j o)-powerPairWeight q (actualCriticalOuterCoordinate hN hT q) else 0
  have hsum : (∑ j : Fin (N+1), f j) = powerLeftForce q (actualPowerMinimizer N T q) o-
      ((criticalMultiplicity N T : ℝ)-1)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q) := by
    unfold f
    rw [powerLeftForce_eq_point_sum]
    have hsplit : (∑ j : Fin (N+1), if j < o then
        powerPairWeight q (actualPairDistance N T q j o)-powerPairWeight q (actualCriticalOuterCoordinate hN hT q) else 0) =
        (∑ j : Fin (N+1), if j < o then powerPairWeight q (actualPairDistance N T q j o) else 0)-
        (∑ j : Fin (N+1), if j < o then powerPairWeight q (actualCriticalOuterCoordinate hN hT q) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j < o <;> simp [hj]
    rw [hsplit]
    have hcount : (∑ j : Fin (N+1), if j < o then
        powerPairWeight q (actualCriticalOuterCoordinate hN hT q) else 0) =
        ((criticalMultiplicity N T : ℝ)-1)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q) := by
      rw [source_preceding_point_constant_sum]
      change (o.val : ℝ)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q) = _
      rw [show o.val = criticalMultiplicity N T-1 by rfl]
      rw [Nat.cast_sub (by omega : 1 ≤ criticalMultiplicity N T),Nat.cast_one]
    rw [hcount]
    have hdist_sum : (∑ j : Fin (N+1), if j < o then
        powerPairWeight q (actualPairDistance N T q j o) else 0) =
        (∑ j : Fin (N+1), if j < o then
          powerPairWeight q (actualPowerMinimizer N T q o-actualPowerMinimizer N T q j) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j < o
      · simp only [if_pos hj]
        change powerPairWeight q (actualPowerMinimizer N T q o-actualPowerMinimizer N T q j) =
          powerPairWeight q (actualPowerMinimizer N T q o-actualPowerMinimizer N T q j)
        rfl
      · simp only [if_neg hj]
    rw [hdist_sum]
  rw [← hsum]
  have hnonneg : ∀ j : Fin (N+1), 0 ≤ |f j| := fun j => abs_nonneg _
  have hbound : ∀ j : Fin (N+1), |f j| ≤ if j < o then 24/actualCriticalOuterCoordinate hN hT q *
      (actualPowerMinimizer N T q j) else 0 := by
    intro j
    by_cases hj : j < o
    · rw [if_pos hj]
      have hinterval := hd_all j hj
      have hda : actualPairDistance N T q j o ≤ actualCriticalOuterCoordinate hN hT q := hinterval.2
      have hAq : (actualCriticalOuterCoordinate hN hT q)^(q-1) ≤ 2 := le_of_lt hA
      have hmv := critical_left_weight_mean_value_bound hqhalf (le_of_lt hq1) ha (le_of_lt ha1) hinterval.1 hda hAq
      have hdiff : actualCriticalOuterCoordinate hN hT q-actualPairDistance N T q j o =
          actualPowerMinimizer N T q j := by
        unfold actualCriticalOuterCoordinate actualPairDistance
        ring
      rw [hdiff] at hmv
      simpa only [f,if_pos hj] using hmv
    · rw [if_neg hj]
      dsimp [f]
      simp only [if_neg hj,abs_zero,le_refl]
  have hsumabs : |∑ j : Fin (N+1), f j| ≤ ∑ j : Fin (N+1), |f j| := Finset.abs_sum_le_sum_abs _ _
  have hsumupper : (∑ j : Fin (N+1), |f j|) ≤
      ∑ j : Fin (N+1), if j < o then 24/actualCriticalOuterCoordinate hN hT q *
        (actualPowerMinimizer N T q j) else 0 := Finset.sum_le_sum (fun j _ => hbound j)
  have hcoord : ∀ j : Fin (N+1), 0 ≤ actualPowerMinimizer N T q j :=
    fun j => (actualPowerMinimizer_spec N (le_of_lt hT) hq0).1.1 j |>.1
  have hsumcoord : (∑ j : Fin (N+1), if j < o then actualPowerMinimizer N T q j else 0) ≤
      ((criticalMultiplicity N T : ℝ)-1)*actualCriticalInnerRadius hN hT q := by
    calc
      _ ≤ ∑ j : Fin (N+1), if j < o then actualCriticalInnerRadius hN hT q else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j < o
        · simpa only [if_pos hj] using actualCritical_left_coordinate_le_inner hN hT hq0 o rfl j hj
        · simpa only [if_neg hj] using (le_rfl : 0 ≤ (0 : ℝ))
      _ = ((criticalMultiplicity N T : ℝ)-1)*actualCriticalInnerRadius hN hT q := by
        rw [source_preceding_point_constant_sum]
        change (o.val : ℝ)*actualCriticalInnerRadius hN hT q = _
        rw [show o.val = criticalMultiplicity N T-1 by rfl]
        rw [Nat.cast_sub (by omega : 1 ≤ criticalMultiplicity N T),Nat.cast_one]
  have hsumupper' : (∑ j : Fin (N+1), |f j|) ≤
      (24/actualCriticalOuterCoordinate hN hT q) *
        (∑ j : Fin (N+1), if j < o then actualPowerMinimizer N T q j else 0) := by
    calc
      _ ≤ ∑ j : Fin (N+1), if j < o then 24/actualCriticalOuterCoordinate hN hT q *
          actualPowerMinimizer N T q j else 0 := hsumupper
      _ = (24/actualCriticalOuterCoordinate hN hT q) *
          (∑ j : Fin (N+1), if j < o then actualPowerMinimizer N T q j else 0) := by
        symm
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j < o <;> simp [hj]
  have hmul := mul_le_mul_of_nonneg_left hsumcoord (by positivity :
    0 ≤ 24/actualCriticalOuterCoordinate hN hT q)
  have hforce0 : (24/actualCriticalOuterCoordinate hN hT q) *
      (∑ j : Fin (N+1), if j < o then actualPowerMinimizer N T q j else 0) ≤
      24*((criticalMultiplicity N T : ℝ)-1)*(1-q) := by
    calc
      _ ≤ (24/actualCriticalOuterCoordinate hN hT q) *
          (((criticalMultiplicity N T : ℝ)-1)*actualCriticalInnerRadius hN hT q) := hmul
      _ = 24*((criticalMultiplicity N T : ℝ)-1)*
          (actualCriticalInnerRadius hN hT q/actualCriticalOuterCoordinate hN hT q) := by
        field_simp [ne_of_gt ha]
        <;> ring
      _ ≤ 24*((criticalMultiplicity N T : ℝ)-1)*(1-q) :=
        mul_le_mul_of_nonneg_left hρeps (by
          have hm' : 0 ≤ (criticalMultiplicity N T : ℝ)-1 := by linarith
          positivity)
  have hfinal := hsumabs.trans (hsumupper'.trans hforce0)
  exact hfinal.trans (by
    have he : 0 ≤ 1-q := le_of_lt (sub_pos.mpr hq1)
    nlinarith only [he])

#print axioms actualCritical_left_force_eventual_epsilon_error

run_cmd do
  for name in [``actualCritical_left_coordinate_le_inner, ``actualCritical_left_distance_eventually_interval,
      ``actualCritical_left_force_eventual_epsilon_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_LEFT_FORCE_APPROXIMATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
