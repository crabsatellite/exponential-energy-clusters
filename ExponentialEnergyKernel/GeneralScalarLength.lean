import ExponentialEnergyKernel.GeneralScalarSpan

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The exact right-hand side of the displayed scalar span equation. -/
def scalarLength (m p : ℕ) (u : ℝ) : ℝ :=
  2*Real.log ((m : ℝ)/u)+((p : ℝ)-1)*Real.log (1+1/u)

/-- The source's scalar span is strictly decreasing on all u>0. -/
theorem scalarLength_strictAnti (m p : ℕ) (hm : 0 < m) (hp : 1 ≤ p) :
    StrictAntiOn (scalarLength m p) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpone : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hcoef : 0 ≤ (p : ℝ)-1 := by linarith
  have hfirst := Real.log_lt_log (div_pos hmreal hv)
    (div_lt_div_of_pos_left hmreal hu huv)
  have hrecip := one_div_le_one_div_of_le hu (le_of_lt huv)
  have harg : 0 < 1+1/v := add_pos (by norm_num) (one_div_pos.mpr hv)
  have hargle : 1+1/v ≤ 1+1/u := by linarith [hrecip]
  have hsecond := Real.log_le_log harg hargle
  have h₁ : 2*Real.log ((m : ℝ)/v) < 2*Real.log ((m : ℝ)/u) :=
    mul_lt_mul_of_pos_left hfirst (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left hsecond hcoef
  exact add_lt_add_of_lt_of_le h₁ h₂

theorem scalarLength_solution_unique (m p : ℕ) (hm : 0 < m) (hp : 1 ≤ p)
    {T u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (heu : scalarLength m p u = T) (hev : scalarLength m p v = T) : u = v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := scalarLength_strictAnti m p hm hp hu hv h
    rw [heu, hev] at hs
    exact (lt_irrefl T) hs
  · have hs := scalarLength_strictAnti m p hm hp hv hu h
    rw [hev, heu] at hs
    exact (lt_irrefl T) hs

/-- The original minimizer's force is the unique positive solution for its actual m,p. -/
theorem firstInterior_scalar_solution_unique {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) {v : ℝ} (hv : 0 < v)
    (hev : scalarLength (endpointMultiplicity x) (interiorCount T x) v = T) : v = leftForce x i := by
  have heu : scalarLength (endpointMultiplicity x) (interiorCount T x) (leftForce x i) = T :=
    (minimizer_actual_scalar_equation hN hx hmin hi).symm
  exact (scalarLength_solution_unique (endpointMultiplicity x) (interiorCount T x)
    (firstInterior_multiplicity_positive hN hx hmin hi)
    (Nat.succ_le_of_lt (interiorCount_positive hi))
    (firstInterior_force_positive hN hx hmin hi) hv heu hev).symm

theorem scalarLength_at_m (m p : ℕ) (hm : 0 < m) :
    scalarLength m p (m : ℝ) = ((p : ℝ)-1)*Real.log (1+1/(m : ℝ)) := by
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  simp [scalarLength, hmne]

theorem scalarLength_at_m_sub_one (m p : ℕ) (hm : 2 ≤ m) :
    scalarLength m p ((m : ℝ)-1) = ((p : ℝ)+1)*Real.log (1+1/((m : ℝ)-1)) := by
  have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ)-1 ≠ 0 := by linarith
  have hratio : (m : ℝ)/((m : ℝ)-1) = 1+1/((m : ℝ)-1) := by
    field_simp [hmne] <;> ring
  rw [scalarLength, hratio]
  ring

#print axioms scalarLength_strictAnti
#print axioms firstInterior_scalar_solution_unique

run_cmd do
  for name in [``scalarLength_strictAnti, ``firstInterior_scalar_solution_unique,
      ``scalarLength_at_m, ``scalarLength_at_m_sub_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
