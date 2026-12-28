import ExponentialEnergyKernel.GeneralLengthSelection
import Lean.Elab.Tactic.NormCast

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source's finite thresholds decrease strictly throughout the admissible range. -/
theorem finiteLengthThreshold_strict_order (n m k : ℕ) (hm : 0 < m)
    (hmk : m < k) (hk : 2*k+1 ≤ n) : finiteLengthThreshold n k < finiteLengthThreshold n m := by
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmkreal : (m : ℝ) < (k : ℝ) := by exact_mod_cast hmk
  have hkreal : (0 : ℝ) < (k : ℝ) := lt_trans hmreal hmkreal
  have hkrange : 2*(k : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hcoefk : 0 ≤ (n : ℝ)-2*(k : ℝ)-1 := by linarith
  have hcoeflt : (n : ℝ)-2*(k : ℝ)-1 < (n : ℝ)-2*(m : ℝ)-1 := by linarith
  have hcoefm : 0 < (n : ℝ)-2*(m : ℝ)-1 := lt_of_le_of_lt hcoefk hcoeflt
  have hklog : 0 < Real.log (1+1/(k : ℝ)) := by
    apply Real.log_pos
    have hrec : (0 : ℝ) < 1/(k : ℝ) := one_div_pos.mpr hkreal
    linarith
  have hrecip := one_div_lt_one_div_of_lt hmreal hmkreal
  have harglt : 1+1/(k : ℝ) < 1+1/(m : ℝ) := by linarith
  have hargpos : 0 < 1+1/(k : ℝ) := add_pos (by norm_num) (one_div_pos.mpr hkreal)
  have hloglt := Real.log_lt_log hargpos harglt
  have hfirst := mul_lt_mul_of_pos_right hcoeflt hklog
  have hsecond := mul_le_mul_of_nonneg_left (le_of_lt hloglt) (le_of_lt hcoefm)
  exact lt_of_lt_of_le hfirst hsecond

theorem lengthThreshold_strict_order (n m k : ℕ) (hmk : m < k) (hk : 2*k+1 ≤ n) :
    lengthThreshold n k < lengthThreshold n m := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le m) hmk
  have hkne := ne_of_gt hkpos
  by_cases hmzero : m = 0
  · subst m
    simp [lengthThreshold, hkne]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hmzero
    simp only [lengthThreshold, if_neg hkne, if_neg hmzero, WithTop.coe_lt_coe]
    exact finiteLengthThreshold_strict_order n m k hmpos hmk hk

theorem lengthThreshold_antitone_admissible (n m k : ℕ) (hmk : m ≤ k) (hk : 2*k+1 ≤ n) :
    lengthThreshold n k ≤ lengthThreshold n m := by
  rcases lt_or_eq_of_le hmk with h | h
  · exact le_of_lt (lengthThreshold_strict_order n m k h hk)
  · subst k
    exact le_rfl

/-- Source intervals with strict lower and inclusive upper endpoints do not overlap. -/
theorem length_interval_multiplicity_unique (n : ℕ) {T : ℝ} {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hmrange : 2*m+1 ≤ n) (hkrange : 2*k+1 ≤ n)
    (hmlower : lengthThreshold n m < (T : WithTop ℝ))
    (hmupper : (T : WithTop ℝ) ≤ lengthThreshold n (m-1))
    (hklower : lengthThreshold n k < (T : WithTop ℝ))
    (hkupper : (T : WithTop ℝ) ≤ lengthThreshold n (k-1)) : m = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hmk : m ≤ k-1 := by omega
    have hprev : 2*(k-1)+1 ≤ n := by omega
    have hbound := lengthThreshold_antitone_admissible n m (k-1) hmk hprev
    have hcontr := hkupper.trans hbound
    exact (not_le_of_gt hmlower) hcontr
  · have hkm : k ≤ m-1 := by omega
    have hprev : 2*(m-1)+1 ≤ n := by omega
    have hbound := lengthThreshold_antitone_admissible n k (m-1) hkm hprev
    have hcontr := hmupper.trans hbound
    exact (not_le_of_gt hklower) hcontr

/-- The actual interior multiplicity is the unique paper-admissible threshold index. -/
theorem minimizer_threshold_multiplicity_unique {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) {k : ℕ} (hk : 0 < k) (hkrange : 2*k+1 ≤ N+1)
    (hklower : lengthThreshold (N+1) k < (T : WithTop ℝ))
    (hkupper : (T : WithTop ℝ) ≤ lengthThreshold (N+1) (k-1)) : k = endpointMultiplicity x := by
  have ht := minimizer_paper_threshold_data hN hx hmin hi
  have hmrange : 2*endpointMultiplicity x+1 ≤ N+1 := by omega
  exact (length_interval_multiplicity_unique (N+1) ht.1 hk hmrange hkrange
    ht.2.2.1 ht.2.2.2 hklower hkupper).symm

#print axioms length_interval_multiplicity_unique
#print axioms minimizer_threshold_multiplicity_unique

run_cmd do
  for name in [``finiteLengthThreshold_strict_order, ``lengthThreshold_strict_order,
      ``length_interval_multiplicity_unique, ``minimizer_threshold_multiplicity_unique] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
