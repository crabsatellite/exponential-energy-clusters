import ExponentialEnergyKernel.FiniteSizeEnergy
import ExponentialEnergyKernel.EmpiricalWeakConvergence

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

/-- Full literal Theorem 3.1: original minima, actual phase, energy remainder, real W1 and weak convergence. -/
theorem finite_size_paper {T : ℝ} (hT : 0 < T) :
    (∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      (∃ i, firstInterior T x i) ∧
      (∀ i : Fin (N+1), firstInterior T x i →
        integerPhase (endpointMultiplicity x) (leftForce x i) ∈ Set.Icc (-1/2) (1/2) ∧
        |positionalEnergy x-finiteSizeEnergyPolynomial T ((N+1 : ℕ) : ℝ)
          (integerPhase (endpointMultiplicity x) (leftForce x i))| ≤
          centerInversionBudget (T+2)/((N+1 : ℕ) : ℝ)^2) ∧
      wassersteinOne (empiricalMeasure x) (equilibriumMeasure T) ≤
        ENNReal.ofReal (T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ)) ∧
      (wassersteinOne (empiricalMeasure x) (equilibriumMeasure T)).toReal ≤
        T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ)) ∧
    (∀ (x : ∀ N : ℕ, Fin (N+1) → ℝ), (∀ N, feasible T (x N)) →
      (∀ N, ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy (x N) ≤ positionalEnergy y) →
      Tendsto (fun N => empiricalProbability (x N)) atTop (𝓝 (equilibriumProbability T hT)) ∧
      Tendsto (fun N => wassersteinOne (empiricalMeasure (x N)) (equilibriumMeasure T)) atTop (𝓝 0)) := by
  obtain ⟨K₁, hK₁⟩ := fixed_length_eventual_finite_size_energy hT
  obtain ⟨K₂, hK₂⟩ := fixed_length_eventual_wasserstein_bound hT
  obtain ⟨K₃, hK₃⟩ := fixed_length_eventual_wasserstein_real_bound hT
  constructor
  · refine ⟨max K₁ (max K₂ K₃), ?_⟩
    intro N hKN hN x hx hmin
    have hN₁ : K₁ ≤ N := (le_max_left _ _).trans hKN
    have hN₂ : K₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hKN)
    have hN₃ : K₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hKN)
    obtain ⟨hex, he⟩ := hK₁ N hN₁ hN x hx hmin
    refine ⟨hex, ?_, hK₂ N hN₂ hN x hx hmin, hK₃ N hN₃ hN x hx hmin⟩
    intro i hi
    exact ⟨minimizer_integer_phase_bounds hN hx hmin hi, he i hi⟩
  · intro x hx hmin
    exact ⟨actual_minimizer_empirical_weak_tendsto hT x hx hmin,
      actual_minimizer_wasserstein_tendsto hT x hx hmin⟩

#print axioms finite_size_paper

run_cmd do
  for name in [``finite_size_paper] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "FINITE_SIZE_PAPER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
