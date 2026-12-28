import ExponentialEnergyKernel.ExactConfigurationPaper
import Lean.Elab.Tactic.NormCast

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The paper's floor, on the actual point count n. -/
def unitMultiplicity (n : ℕ) : ℕ := (n+1)/3

/-- The exact three source integer residues n=3m+s, s in {-1,0,1}. -/
theorem unitMultiplicity_source_residues (n : ℕ) (hn : 3 ≤ n) :
    0 < unitMultiplicity n ∧ 2*unitMultiplicity n+1 ≤ n ∧
      ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧
        (n : ℤ) = 3*(unitMultiplicity n : ℤ)+s := by
  have hm : 0 < unitMultiplicity n := by unfold unitMultiplicity; omega
  have hp : 2*unitMultiplicity n+1 ≤ n := by unfold unitMultiplicity; omega
  have hcases : n = 3*unitMultiplicity n-1 ∨
      n = 3*unitMultiplicity n ∨ n = 3*unitMultiplicity n+1 := by
    unfold unitMultiplicity
    omega
  refine ⟨hm, hp, ?_⟩
  rcases hcases with h | h | h
  · refine ⟨-1, Or.inl rfl, ?_⟩
    have hnat : n+1 = 3*unitMultiplicity n := by omega
    have hcast : (n : ℤ)+1 = 3*(unitMultiplicity n : ℤ) := by exact_mod_cast hnat
    omega
  · refine ⟨0, Or.inr (Or.inl rfl), ?_⟩
    have hcast : (n : ℤ) = 3*(unitMultiplicity n : ℤ) := by exact_mod_cast h
    simpa using hcast
  · refine ⟨1, Or.inr (Or.inr rfl), ?_⟩
    exact_mod_cast h

/-- All three residues retain the same real coefficient bounds used in the source. -/
theorem unitMultiplicity_real_coefficient_bounds (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ)-2*(unitMultiplicity n : ℝ)-1 ≤ (unitMultiplicity n : ℝ) ∧
      (unitMultiplicity n : ℝ) ≤ (n : ℝ)-2*(unitMultiplicity n : ℝ)+1 := by
  obtain ⟨hm, hp, s, hs, hcount⟩ := unitMultiplicity_source_residues n hn
  have hreal : (n : ℝ) = 3*(unitMultiplicity n : ℝ)+(s : ℝ) := by exact_mod_cast hcount
  have hsbound : (-1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := by
    rcases hs with h | h | h <;> subst s <;> norm_num
  constructor <;> linarith [hsbound.1, hsbound.2]

#print axioms unitMultiplicity_source_residues
#print axioms unitMultiplicity_real_coefficient_bounds

run_cmd do
  for name in [``unitMultiplicity_source_residues, ``unitMultiplicity_real_coefficient_bounds] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
