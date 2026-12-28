import ExponentialEnergyKernel.GeneralEnergyBlocks
import ExponentialEnergyKernel.GeneralLengthSelection
import Lean.Elab.Tactic.NormCast

#check ExponentialEnergyKernel.GeneralGap.minimizer_interior_energy_blocks

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The exact displayed minimum energy, obtained by the source's left-force sum. -/
theorem minimizer_interior_exact_energy {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    positionalEnergy x = (leftForce x i)^2+((interiorCount T x : ℝ)+1)*leftForce x i+
      (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1) := by
  have hmne : (endpointMultiplicity x : ℝ) ≠ 0 := by
    have hm : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by
      exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
    exact ne_of_gt hm
  have hscaled : (endpointMultiplicity x : ℝ)*boundaryExternalForce x i =
      leftForce x i*(leftForce x i+1) := by
    rw [firstInterior_external_force hN hx hmin hi]
    field_simp [hmne]
  have hblocks := minimizer_interior_energy_blocks hN hx hmin hi
  calc
    positionalEnergy x = (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1)+
        (endpointMultiplicity x : ℝ)*boundaryExternalForce x i+
        (interiorCount T x : ℝ)*leftForce x i := by nlinarith [hblocks]
    _ = (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1)+
        leftForce x i*(leftForce x i+1)+(interiorCount T x : ℝ)*leftForce x i := by rw [hscaled]
    _ = (leftForce x i)^2+((interiorCount T x : ℝ)+1)*leftForce x i+
        (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1) := by ring

/-- The actual interior branch combines source parameters, positions, thresholds and value. -/
theorem minimizer_interior_characterization {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (hex : ∃ k, 0 < x k ∧ x k < T) :
    ∃ i : Fin (N+1), firstInterior T x i ∧
      0 < endpointMultiplicity x ∧ endpointMultiplicity x ≤ N/2 ∧ 0 < interiorCount T x ∧
      2*endpointMultiplicity x+interiorCount T x = N+1 ∧
      0 < leftForce x i ∧ (endpointMultiplicity x : ℝ)-1 ≤ leftForce x i ∧
      leftForce x i < (endpointMultiplicity x : ℝ) ∧
      lengthThreshold (N+1) (endpointMultiplicity x) < (T : WithTop ℝ) ∧
      (T : WithTop ℝ) ≤ lengthThreshold (N+1) (endpointMultiplicity x-1) ∧
      scalarLength (endpointMultiplicity x) (interiorCount T x) (leftForce x i) = T ∧
      (∀ v : ℝ, 0 < v → scalarLength (endpointMultiplicity x) (interiorCount T x) v = T →
        v = leftForce x i) ∧
      (∀ j : Fin (N+1), x j =
        if j.val < endpointMultiplicity x then 0
        else if j.val < N+1-endpointMultiplicity x then
          Real.log ((endpointMultiplicity x : ℝ)/leftForce x i)+
            ((j.val-endpointMultiplicity x : ℕ) : ℝ)*Real.log (1+1/leftForce x i)
        else T) ∧
      positionalEnergy x = (leftForce x i)^2+((interiorCount T x : ℝ)+1)*leftForce x i+
        (endpointMultiplicity x : ℝ)*((endpointMultiplicity x : ℝ)-1) := by
  obtain ⟨i, hi⟩ := exists_firstInterior hx hex
  have ht := minimizer_paper_threshold_data hN hx hmin hi
  exact ⟨i, hi, ht.1, ht.2.1, interiorCount_positive hi,
    actual_interior_point_count hN hx hmin hi, firstInterior_force_positive hN hx hmin hi,
    firstInterior_force_lower hN hx hmin hi, firstInterior_force_lt_multiplicity hN hx hmin hi,
    ht.2.2.1, ht.2.2.2, (minimizer_actual_scalar_equation hN hx hmin hi).symm,
    (fun v hv heq => firstInterior_scalar_solution_unique hN hx hmin hi hv heq),
    minimizer_original_scalar_configuration hN hx hmin hi, minimizer_interior_exact_energy hN hx hmin hi⟩

#print axioms minimizer_interior_exact_energy
#print axioms minimizer_interior_characterization

run_cmd do
  for name in [``minimizer_interior_exact_energy, ``minimizer_interior_characterization] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
