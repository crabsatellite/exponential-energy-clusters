import ExponentialEnergyKernel.GeneralAllEndpointGeometry
import ExponentialEnergyKernel.GeneralEnergyBlocks

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Direct counting gives B=m exp(-T) on the source's empty-interior face. -/
theorem minimizer_noInterior_external_force {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) {i : Fin (N+1)} (hi : firstPositive x i) :
    boundaryExternalForce x i = (endpointMultiplicity x : ℝ)*Real.exp (-T) := by
  have he : (∑ j : Fin (N+1), if i ≤ j then Real.exp (-x j) else 0) =
      ∑ j : Fin (N+1), if i ≤ j then Real.exp (-T) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≤ j
    · have hp := noInterior_configuration_at_firstPositive hx hno hi j
      have hjT : x j = T := by simpa [not_lt_of_ge hij] using hp
      rw [if_pos hij, if_pos hij, hjT]
    · rw [if_neg hij, if_neg hij]
  have hs : Finset.univ.filter (fun j : Fin (N+1) => i ≤ j) = Finset.Ici i := by ext j; simp
  have hc := minimizer_noInterior_even_count hN hT hx hmin hno hi
  have hnat : N+1-i.val = endpointMultiplicity x := by
    rw [firstPositive_index_eq_multiplicity hx hi] at hc ⊢
    have hilt := i.isLt
    omega
  unfold boundaryExternalForce
  rw [he, ← Finset.sum_filter, hs]
  simp only [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]
  rw [hnat]

/-- The original m(m-1)+m^2 exp(-T) value for every actual all-endpoint minimizer. -/
theorem minimizer_noInterior_exact_energy {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) {i : Fin (N+1)} (hi : firstPositive x i) :
    positionalEnergy x = (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1)+
      (endpointMultiplicity x : ℝ)^2*Real.exp (-T) := by
  have hadj := minimizer_noInterior_adjacent_blocks hN hT hx hmin hno hi
  have hcover : i.val ≤ i.rev.val+1 := le_of_eq hadj
  have hlt : i.rev < i := by change i.rev.val < i.val; omega
  have hempty : Finset.Icc i i.rev = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hji := Finset.mem_Icc.mp hj
    exact (not_le_of_gt hlt) (hji.1.trans hji.2)
  have hsum := sum_original_three_blocks (leftForce x) i i.rev hcover
  rw [hempty, Finset.sum_empty, add_zero] at hsum
  have hend := minimizer_endpoint_leftForce_sum hN hx hmin i hi.2
  rw [← firstPositive_index_eq_multiplicity hx hi] at hend
  rw [positionalEnergy_eq_sum_leftForce, hsum, hend,
    minimizer_noInterior_external_force hN hT hx hmin hno hi]
  ring

/-- The p=0 geometry and value are generated from actual minimizers without a regularity premise. -/
theorem minimizer_all_endpoint_data {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hno : ¬ ∃ k, 0 < x k ∧ x k < T) :
    0 < endpointMultiplicity x ∧ 2*endpointMultiplicity x = N+1 ∧ interiorCount T x = 0 ∧
      (∀ j : Fin (N+1), x j = if j.val < endpointMultiplicity x then 0 else T) ∧
      positionalEnergy x = (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1)+
        (endpointMultiplicity x : ℝ)^2*Real.exp (-T) := by
  obtain ⟨i, hi⟩ := minimizer_firstPositive_exists hN hT hx hmin
  have hm : 0 < endpointMultiplicity x := by
    rw [firstPositive_index_eq_multiplicity hx hi]
    exact minimizer_firstPositive_index_positive hN hx hmin hi
  exact ⟨hm, minimizer_noInterior_even_count hN hT hx hmin hno hi, noInterior_count_zero hno,
    noInterior_original_endpoint_configuration hx hno hi,
    minimizer_noInterior_exact_energy hN hT hx hmin hno hi⟩

#print axioms minimizer_noInterior_exact_energy
#print axioms minimizer_all_endpoint_data

run_cmd do
  for name in [``minimizer_noInterior_external_force, ``minimizer_noInterior_exact_energy,
      ``minimizer_all_endpoint_data] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
