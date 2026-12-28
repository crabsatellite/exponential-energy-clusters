import ExponentialEnergyKernel.ClusterWeightBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Source exact inverse-power transport of the larger summand, on positive original distances. -/
theorem inverse_power_max_eq_min {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : e ≤ 0) :
    (max a b)^e = min (a^e) (b^e) := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab, min_eq_right (Real.rpow_le_rpow_of_nonpos ha hab he)]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    rw [max_eq_left hba, min_eq_left (Real.rpow_le_rpow_of_nonpos hb hba he)]

/-- Exactly the manuscript's bounds by the larger summand and twice that summand. -/
theorem inverse_power_sum_min_bounds {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : e ≤ 0) :
    (2 : ℝ)^e*min (a^e) (b^e) ≤ (a+b)^e ∧ (a+b)^e ≤ min (a^e) (b^e) := by
  have hm : 0 < max a b := lt_of_lt_of_le ha (le_max_left _ _)
  have hlo : max a b ≤ a+b := max_le (by linarith) (by linarith)
  have hhi : a+b ≤ 2*max a b := by linarith [le_max_left a b, le_max_right a b]
  have hlower := Real.rpow_le_rpow_of_nonpos (add_pos ha hb) hhi he
  have hupper := Real.rpow_le_rpow_of_nonpos hm hlo he
  have hfactor : (2*max a b)^e = (2 : ℝ)^e*(max a b)^e :=
    Real.mul_rpow (by norm_num) (le_of_lt hm)
  rw [hfactor, inverse_power_max_eq_min ha hb he] at hlower
  rw [inverse_power_max_eq_min ha hb he] at hupper
  exact ⟨hlower, hupper⟩

/-- Original distances add exactly, keeping all three original point indices. -/
theorem actualPairDistance_add (N : ℕ) (T q : ℝ) (i j k : Fin (N+1)) :
    actualPairDistance N T q i k = actualPairDistance N T q i j+actualPairDistance N T q j k := by
  unfold actualPairDistance
  ring

/-- Literal source min rule along every original subsequence with adjacent inverse-power limits. -/
theorem actual_inverse_power_min_rule {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j k : Fin (N+1)) (hij : i < j) (hjk : j < k)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1))) {A B : ℝ}
    (hA : Tendsto (fun n => (actualPairDistance N T (ψ n) i j)^((ψ n)-1)) atTop (nhds A))
    (hB : Tendsto (fun n => (actualPairDistance N T (ψ n) j k)^((ψ n)-1)) atTop (nhds B)) :
    Tendsto (fun n => (actualPairDistance N T (ψ n) i k)^((ψ n)-1)) atTop (nhds (min A B)) := by
  have hq : Tendsto ψ atTop (nhds 1) := (tendsto_nhdsWithin_iff.mp hψ).1
  have he : Tendsto (fun n => ψ n-1) atTop (nhds 0) := by
    simpa only [sub_self] using hq.sub_const 1
  have htwo : Tendsto (fun n => (2 : ℝ)^(ψ n-1)) atTop (nhds 1) := by
    have h := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := (0 : ℝ)) (by norm_num)).tendsto.comp he
    simpa only [Real.rpow_zero] using h
  have hmin := hA.min hB
  have hlower : Tendsto (fun n => (2 : ℝ)^(ψ n-1)*min
      ((actualPairDistance N T (ψ n) i j)^(ψ n-1)) ((actualPairDistance N T (ψ n) j k)^(ψ n-1)))
      atTop (nhds (min A B)) := by simpa only [one_mul] using htwo.mul hmin
  have hdomain : ∀ᶠ n : ℕ in atTop, 0 < ψ n ∧ ψ n < 1 := by
    have hpos := hq.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    have hlt := (tendsto_nhdsWithin_iff.mp hψ).2
    exact hpos.and hlt
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ)^(ψ n-1)*min ((actualPairDistance N T (ψ n) i j)^(ψ n-1))
        ((actualPairDistance N T (ψ n) j k)^(ψ n-1)) ≤ (actualPairDistance N T (ψ n) i k)^(ψ n-1) ∧
      (actualPairDistance N T (ψ n) i k)^(ψ n-1) ≤ min
        ((actualPairDistance N T (ψ n) i j)^(ψ n-1)) ((actualPairDistance N T (ψ n) j k)^(ψ n-1)) := by
    filter_upwards [hdomain] with n hn
    rw [actualPairDistance_add N T (ψ n) i j k]
    exact inverse_power_sum_min_bounds (actualPairDistance_positive hN hT hn.1 hn.2 i j hij)
      (actualPairDistance_positive hN hT hn.1 hn.2 j k hjk) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hmin (hbounds.mono fun _ h => h.1)
    (hbounds.mono fun _ h => h.2)

#print axioms actual_inverse_power_min_rule

run_cmd do
  for name in [``inverse_power_max_eq_min, ``inverse_power_sum_min_bounds,
      ``actualPairDistance_add, ``actual_inverse_power_min_rule] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COLLISION_MIN_RULE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
