import ExponentialEnergyKernel.GeneralAllEndpointValue
import ExponentialEnergyKernel.GeneralPrefixCuts
import ExponentialEnergyKernel.GeneralThresholdOrder
import Lean.Elab.Tactic.NormCast

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The displayed endpoint-branch upper bound keeps m=1 as actual +infinity. -/
def endpointLengthCap (m : ℕ) : WithTop ℝ :=
  if m = 1 then ⊤ else (Real.log ((m : ℝ)/((m : ℝ)-1)) : WithTop ℝ)

theorem endpointLengthCap_bound_iff (m : ℕ) (hm : 0 < m) {T : ℝ} :
    (T : WithTop ℝ) ≤ endpointLengthCap m ↔
      m = 1 ∨ (2 ≤ m ∧ T ≤ Real.log ((m : ℝ)/((m : ℝ)-1))) := by
  by_cases hmone : m = 1
  · simp [endpointLengthCap, hmone]
  · have hm2 : 2 ≤ m := by omega
    simp [endpointLengthCap, hmone, hm2]

/-- The original all-endpoint cut criterion gives the exact logarithmic length bound. -/
theorem minimizer_noInterior_length_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) {i : Fin (N+1)} (hi : firstPositive x i)
    (hm : 2 ≤ endpointMultiplicity x) :
    T ≤ Real.log ((endpointMultiplicity x : ℝ)/((endpointMultiplicity x : ℝ)-1)) := by
  have hB := firstPositive_external_force_lower hN hT hx hmin hi hm
  rw [minimizer_noInterior_external_force hN hT hx hmin hno hi] at hB
  have hmr : (2 : ℝ) ≤ (endpointMultiplicity x : ℝ) := by exact_mod_cast hm
  have hden : 0 < (endpointMultiplicity x : ℝ)-1 := by linarith
  have hep : Real.exp (-T)*Real.exp T = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hscaled := mul_le_mul_of_nonneg_right hB (Real.exp_nonneg T)
  have hcancel : (endpointMultiplicity x : ℝ)*Real.exp (-T)*Real.exp T = (endpointMultiplicity x : ℝ) := by
    rw [mul_assoc, hep, mul_one]
  rw [hcancel] at hscaled
  have hexp : Real.exp T ≤ (endpointMultiplicity x : ℝ)/((endpointMultiplicity x : ℝ)-1) :=
    (le_div_iff₀ hden).mpr (by nlinarith [hscaled])
  have hlog := Real.log_le_log (Real.exp_pos T) hexp
  simpa only [Real.log_exp] using hlog

theorem even_last_threshold_value (m : ℕ) (hm : 2 ≤ m) :
    lengthThreshold (2*m) (m-1) = (Real.log ((m : ℝ)/((m : ℝ)-1)) : WithTop ℝ) := by
  have hmone : 1 ≤ m := by omega
  have hmne : m-1 ≠ 0 := by omega
  have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdenne : (m : ℝ)-1 ≠ 0 := by linarith
  simp only [lengthThreshold, if_neg hmne]
  have htwo : ((2*m : ℕ) : ℝ) = 2*(m : ℝ) := by norm_cast
  have he : finiteLengthThreshold (2*m) (m-1) = Real.log ((m : ℝ)/((m : ℝ)-1)) := by
    rw [finiteLengthThreshold, Nat.cast_sub hmone, Nat.cast_one, htwo]
    have hc : 2*(m : ℝ)-2*((m : ℝ)-1)-1 = 1 := by ring
    rw [hc, one_mul]
    have hr : 1+1/((m : ℝ)-1) = (m : ℝ)/((m : ℝ)-1) := by field_simp [hdenne] <;> ring
    rw [hr]
  rw [he]

/-- The actual p=0 branch retains the source's m=1 infinite-bound convention. -/
theorem minimizer_noInterior_length_criterion {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) :
    endpointMultiplicity x = 1 ∨
      (2 ≤ endpointMultiplicity x ∧
        T ≤ Real.log ((endpointMultiplicity x : ℝ)/((endpointMultiplicity x : ℝ)-1))) := by
  obtain ⟨i, hi⟩ := minimizer_firstPositive_exists hN hT hx hmin
  have hmpos : 0 < endpointMultiplicity x := by
    rw [firstPositive_index_eq_multiplicity hx hi]
    exact minimizer_firstPositive_index_positive hN hx hmin hi
  by_cases hmone : endpointMultiplicity x = 1
  · exact Or.inl hmone
  · have hm : 2 ≤ endpointMultiplicity x := by omega
    exact Or.inr ⟨hm, minimizer_noInterior_length_bound hN hT hx hmin hno hi hm⟩

/-- A source even-n length criterion excludes the actual interior branch. -/
theorem even_short_length_noInterior {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (m : ℕ) (hmpos : 0 < m) (hn : N+1 = 2*m)
    (hbound : m = 1 ∨ (2 ≤ m ∧ T ≤ Real.log ((m : ℝ)/((m : ℝ)-1)))) :
    ¬ ∃ k, 0 < x k ∧ x k < T := by
  intro hex
  obtain ⟨i, hi⟩ := exists_firstInterior hx hex
  have hc := actual_interior_point_count hN hx hmin hi
  have ha := firstInterior_multiplicity_positive hN hx hmin hi
  have hp := interiorCount_positive hi
  rcases hbound with hmone | ⟨hm, hlen⟩
  · rw [hn, hmone] at hc
    omega
  · have hindex : endpointMultiplicity x ≤ m-1 := by omega
    have hlast : 2*(m-1)+1 ≤ N+1 := by omega
    have horder := lengthThreshold_antitone_admissible (N+1) (endpointMultiplicity x) (m-1) hindex hlast
    have hTupper : (T : WithTop ℝ) ≤ lengthThreshold (N+1) (m-1) := by
      rw [hn, even_last_threshold_value m hm]
      exact_mod_cast hlen
    have hsel := (minimizer_length_selection hN hx hmin hi).1
    exact (not_le_of_gt hsel) (hTupper.trans horder)

/-- The source's full if-clause: every even-n short-length minimizer has the displayed endpoint blocks and value. -/
theorem even_short_length_endpoint_characterization {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (m : ℕ) (hmpos : 0 < m) (hn : N+1 = 2*m)
    (hbound : m = 1 ∨ (2 ≤ m ∧ T ≤ Real.log ((m : ℝ)/((m : ℝ)-1)))) :
    endpointMultiplicity x = m ∧
      (∀ j : Fin (N+1), x j = if j.val < m then 0 else T) ∧
      positionalEnergy x = (m : ℝ)*((m : ℝ)-1)+(m : ℝ)^2*Real.exp (-T) := by
  have hno := even_short_length_noInterior hN hT hx hmin m hmpos hn hbound
  obtain ⟨hm, hc, hp, hpos, hval⟩ := minimizer_all_endpoint_data hN hT hx hmin hno
  have heq : endpointMultiplicity x = m := by omega
  exact ⟨heq, by simpa only [heq] using hpos, by simpa only [heq] using hval⟩

#print axioms minimizer_noInterior_length_criterion
#print axioms even_short_length_endpoint_characterization

run_cmd do
  for name in [``minimizer_noInterior_length_criterion, ``even_short_length_noInterior,
      ``even_short_length_endpoint_characterization, ``endpointLengthCap_bound_iff] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
