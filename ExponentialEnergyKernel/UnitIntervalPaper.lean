import ExponentialEnergyKernel.UnitIntervalThresholds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source's n=2 exception is the only all-endpoint possibility at T=1. -/
theorem unitLength_not_endpointRegime (n : ℕ) (hn : 3 ≤ n) : ¬ endpointRegime n 1 := by
  intro hr
  obtain ⟨a, ha, hcount, hcap⟩ := hr
  have hcandidate := unitMultiplicity_threshold_data n hn
  by_cases haone : a = 1
  · rw [haone] at hcount
    omega
  · have ha2 : 2 ≤ a := by omega
    have hle : unitMultiplicity n ≤ a-1 := by omega
    have hlast : 2*(a-1)+1 ≤ n := by omega
    have he : lengthThreshold n (a-1) = endpointLengthCap a := by
      rw [hcount, even_last_threshold_value a ha2]
      simp only [endpointLengthCap, if_neg haone]
    have hupper : (1 : WithTop ℝ) ≤ lengthThreshold n (a-1) := by rw [he]; exact hcap
    have horder := lengthThreshold_antitone_admissible n (unitMultiplicity n) (a-1) hle hlast
    exact (not_le_of_gt hcandidate.2.2.1) (hupper.trans horder)

/-- Corollary 2.2 consumes the integral bounds and all three source residues on actual minima. -/
theorem unit_interval_endpoint_multiplicity {N : ℕ} (hN : 0 < N)
    {x : Fin (N+1) → ℝ} (hx : feasible 1 x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible 1 y → positionalEnergy x ≤ positionalEnergy y) :
    endpointMultiplicity x = unitMultiplicity (N+1) := by
  by_cases htwo : N = 1
  · have hn : N+1 = 2*(1 : ℕ) := by simp [htwo]
    have he := even_short_length_endpoint_characterization hN (by norm_num) hx hmin
      1 (by norm_num) hn (Or.inl rfl)
    simpa [unitMultiplicity, htwo] using he.1
  · have hn : 3 ≤ N+1 := by omega
    have hnot := unitLength_not_endpointRegime (N+1) hn
    have hex : ∃ k, 0 < x k ∧ x k < 1 := by
      by_contra hno
      exact hnot (minimizer_noInterior_endpointRegime hN (by norm_num) hx hmin hno)
    obtain ⟨i, hi⟩ := exists_firstInterior hx hex
    have hc := unitMultiplicity_threshold_data (N+1) hn
    exact (minimizer_threshold_multiplicity_unique hN hx hmin hi hc.1 hc.2.1
      hc.2.2.1 hc.2.2.2).symm

theorem unit_interval_both_endpoint_multiplicities {N : ℕ} (hN : 0 < N)
    {x : Fin (N+1) → ℝ} (hx : feasible 1 x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible 1 y → positionalEnergy x ≤ positionalEnergy y) :
    Nat.card {i : Fin (N+1) // x i = 0} = unitMultiplicity (N+1) ∧
      Nat.card {i : Fin (N+1) // x i = 1} = unitMultiplicity (N+1) := by
  have hleft := unit_interval_endpoint_multiplicity hN hx hmin
  have heq := ordered_minimizer_endpoint_multiplicities hN hx hmin
  change endpointMultiplicity x = Nat.card {i : Fin (N+1) // x i = 1} at heq
  exact ⟨hleft, heq.symm.trans hleft⟩

/-- Literal unit-interval corollary, including the unique original ordered minimizer. -/
theorem unit_interval_one_third_paper {N : ℕ} (hN : 0 < N) :
    ∃! x : Fin (N+1) → ℝ, orderedMinimum 1 x ∧
      Nat.card {i : Fin (N+1) // x i = 0} = (N+2)/3 ∧
      Nat.card {i : Fin (N+1) // x i = 1} = (N+2)/3 := by
  obtain ⟨x, hx, huniq⟩ := exact_configuration_paper hN (by norm_num : (0 : ℝ) < 1)
  have hcounts := unit_interval_both_endpoint_multiplicities hN hx.1.1 hx.1.2
  have he : unitMultiplicity (N+1) = (N+2)/3 := by unfold unitMultiplicity; congr 1 <;> omega
  refine ⟨x, ⟨hx.1, ?_, ?_⟩, ?_⟩
  · simpa only [he] using hcounts.1
  · simpa only [he] using hcounts.2
  · intro y hy
    exact positional_minimizer_unique hN hy.1.1 hx.1.1 hy.1.2 hx.1.2

#print axioms unit_interval_one_third_paper
#check unit_interval_one_third_paper

run_cmd do
  for name in [``unit_interval_endpoint_multiplicity, ``unit_interval_one_third_paper] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "COROLLARY_2_2_SCOPE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
