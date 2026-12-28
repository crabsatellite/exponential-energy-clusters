import ExponentialEnergyKernel.GeneralAllEndpointCriterion
import ExponentialEnergyKernel.GeneralInteriorValue
import ExponentialEnergyKernel.GeneralThresholdCoverage

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The manuscript's even-n short-length if-clause; m=1 means an infinite bound. -/
def endpointRegime (n : ℕ) (T : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ n = 2*m ∧ (T : WithTop ℝ) ≤ endpointLengthCap m

def orderedMinimum {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) : Prop :=
  feasible T x ∧ ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y

/-- The exact all-endpoint original positions and displayed value. -/
def endpointDescription {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) : Prop :=
  ∃ m : ℕ, m = endpointMultiplicity x ∧ 0 < m ∧ 2*m = N+1 ∧ interiorCount T x = 0 ∧
    (T : WithTop ℝ) ≤ endpointLengthCap m ∧
    (∀ j : Fin (N+1), x j = if j.val < m then 0 else T) ∧
    positionalEnergy x = (m : ℝ)*((m : ℝ)-1)+(m : ℝ)^2*Real.exp (-T)

/-- All source interior-branch counts, ranges, unique parameters, positions and value. -/
def interiorDescription {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) : Prop :=
  ∃ (m p : ℕ) (u : ℝ), m = endpointMultiplicity x ∧ p = interiorCount T x ∧
    0 < m ∧ m ≤ N/2 ∧ 0 < p ∧ 2*m+p = N+1 ∧
    0 < u ∧ (m : ℝ)-1 ≤ u ∧ u < (m : ℝ) ∧
    lengthThreshold (N+1) m < (T : WithTop ℝ) ∧
    (T : WithTop ℝ) ≤ lengthThreshold (N+1) (m-1) ∧
    scalarLength m p u = T ∧
    (∀ v : ℝ, 0 < v → scalarLength m p v = T → v = u) ∧
    (∀ k : ℕ, 0 < k → 2*k+1 ≤ N+1 →
      lengthThreshold (N+1) k < (T : WithTop ℝ) →
      (T : WithTop ℝ) ≤ lengthThreshold (N+1) (k-1) → k = m) ∧
    (∀ j : Fin (N+1), x j = if j.val < m then 0
      else if j.val < N+1-m then Real.log ((m : ℝ)/u)+((j.val-m : ℕ) : ℝ)*Real.log (1+1/u)
      else T) ∧
    positionalEnergy x = u^2+((p : ℝ)+1)*u+(m : ℝ)*((m : ℝ)-1) ∧
    (p = 1 → Real.log ((m : ℝ)/u) = T/2)

theorem minimizer_noInterior_endpointRegime {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) : endpointRegime (N+1) T := by
  obtain ⟨hm, hc, _, _, _⟩ := minimizer_all_endpoint_data hN hT hx hmin hno
  have hbound := minimizer_noInterior_length_criterion hN hT hx hmin hno
  exact ⟨endpointMultiplicity x, hm, hc.symm, (endpointLengthCap_bound_iff _ hm).mpr hbound⟩

theorem minimizer_endpoint_description {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hr : endpointRegime (N+1) T) : endpointDescription T x := by
  obtain ⟨m, hm, hn, hcap⟩ := hr
  have hbound := (endpointLengthCap_bound_iff m hm).mp hcap
  have hno := even_short_length_noInterior hN hT hx hmin m hm hn hbound
  have hc := even_short_length_endpoint_characterization hN hT hx hmin m hm hn hbound
  exact ⟨m, hc.1.symm, hm, hn.symm, noInterior_count_zero hno, hcap, hc.2.1, hc.2.2⟩

theorem minimizer_interior_description {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hr : ¬ endpointRegime (N+1) T) : interiorDescription T x := by
  classical
  have hex : ∃ k, 0 < x k ∧ x k < T := by
    by_contra hno
    exact hr (minimizer_noInterior_endpointRegime hN hT hx hmin hno)
  obtain ⟨i, hi⟩ := exists_firstInterior hx hex
  have ht := minimizer_paper_threshold_data hN hx hmin hi
  refine ⟨endpointMultiplicity x, interiorCount T x, leftForce x i, rfl, rfl,
    ht.1, ht.2.1, interiorCount_positive hi, actual_interior_point_count hN hx hmin hi,
    firstInterior_force_positive hN hx hmin hi, firstInterior_force_lower hN hx hmin hi,
    firstInterior_force_lt_multiplicity hN hx hmin hi, ht.2.2.1, ht.2.2.2,
    (minimizer_actual_scalar_equation hN hx hmin hi).symm,
    (fun v hv heq => firstInterior_scalar_solution_unique hN hx hmin hi hv heq),
    (fun k hk hkr hkl hku => minimizer_threshold_multiplicity_unique hN hx hmin hi hk hkr hkl hku),
    minimizer_original_scalar_configuration hN hx hmin hi,
    minimizer_interior_exact_energy hN hx hmin hi, ?_⟩
  intro hp
  have hmid := minimizer_single_interior_midpoint hN hx hmin hi hp
  have hlog := firstInterior_log_position hN hx hmin hi
  linarith

/-- Manuscript Theorem 2.1: literal unique ordered minimizer and both complete cases. -/
theorem exact_configuration_paper {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃! x : Fin (N+1) → ℝ, orderedMinimum T x ∧
      (endpointRegime (N+1) T → endpointDescription T x) ∧
      (¬ endpointRegime (N+1) T → interiorDescription T x) := by
  obtain ⟨x, hx, hmin⟩ := exists_positional_minimizer (N := N) (le_of_lt hT)
  refine ⟨x, ⟨⟨hx, hmin⟩, minimizer_endpoint_description hN hT hx hmin,
    minimizer_interior_description hN hT hx hmin⟩, ?_⟩
  intro y hy
  exact positional_minimizer_unique hN hy.1.1 hx hy.1.2 hmin

/-- The exact source theorem and its explicit admissible-interval coverage consumer. -/
theorem exact_configuration_with_interval_coverage {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∃! x : Fin (N+1) → ℝ, orderedMinimum T x ∧
      (endpointRegime (N+1) T → endpointDescription T x) ∧
      (¬ endpointRegime (N+1) T → interiorDescription T x)) ∧
    (3 ≤ N+1 → lengthThreshold (N+1) ((N+1-1)/2) < (T : WithTop ℝ) →
      ∃! m : ℕ, 0 < m ∧ m ≤ (N+1-1)/2 ∧
        lengthThreshold (N+1) m < (T : WithTop ℝ) ∧
        (T : WithTop ℝ) ≤ lengthThreshold (N+1) (m-1)) := by
  exact ⟨exact_configuration_paper hN hT, fun hn hf => threshold_intervals_cover (N+1) hn hf⟩

#print axioms exact_configuration_paper
#check exact_configuration_paper

run_cmd do
  let axioms := (← Lean.collectAxioms ``exact_configuration_paper).toList
  for axiomName in axioms do
    unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "Unexpected axiom {axiomName} in exact_configuration_paper"
  let coverageAxioms := (← Lean.collectAxioms ``exact_configuration_with_interval_coverage).toList
  for axiomName in coverageAxioms do
    unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "Unexpected axiom {axiomName} in exact_configuration_with_interval_coverage"
  Lean.logInfo "THEOREM_2_1_SCOPE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
