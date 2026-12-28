import ExponentialEnergyKernel.ActualGridCDFCount
import ExponentialEnergyKernel.GeneralParameterRange

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

def actualCDFCount {N : ℕ} (x : Fin (N+1) → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => x j ≤ t).card

def countCDF {N : ℕ} (x : Fin (N+1) → ℝ) (t : ℝ) : ℝ :=
  (actualCDFCount x t : ℝ)/((N+1 : ℕ) : ℝ)

def equilibriumCDF (T t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < T then (t+1)/(T+2) else 1

/-- The full original CDF counts the true left cluster and true interior points for 0<=t<T. -/
theorem actualCDFCount_partition {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    actualCDFCount x t = endpointMultiplicity x+actualInteriorCDFCount T x t := by
  classical
  have he : (Finset.univ.filter fun j => x j ≤ t) =
      zeroIndices x ∪ ((interiorIndices T x).filter fun j => x j ≤ t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      zeroIndices, interiorIndices]
    constructor
    · intro hj
      by_cases hz : x j = 0
      · exact Or.inl hz
      · exact Or.inr ⟨⟨lt_of_le_of_ne (hx.1 j).1 (Ne.symm hz), hj.trans_lt htT⟩, hj⟩
    · intro hj
      rcases hj with hz | hj
      · rw [hz]; exact ht0
      · exact hj.2
  have hd : Disjoint (zeroIndices x) ((interiorIndices T x).filter fun j => x j ≤ t) := by
    apply Finset.disjoint_left.mpr
    intro j hjz hjI
    have hz : x j = 0 := (Finset.mem_filter.mp hjz).2
    have hpos : 0 < x j := (Finset.mem_filter.mp (Finset.mem_filter.mp hjI).1).2.1
    linarith
  unfold actualCDFCount actualInteriorCDFCount
  rw [he, Finset.card_union_of_disjoint hd, ← endpointMultiplicity_eq_card]

theorem actualCDFCount_below {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {t : ℝ} (ht : t < 0) : actualCDFCount x t = 0 := by
  have hs : (Finset.univ.filter fun j => x j ≤ t) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _ hj
    linarith [(hx.1 j).1]
  unfold actualCDFCount
  rw [hs, Finset.card_empty]

theorem actualCDFCount_above {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {t : ℝ} (ht : T ≤ t) : actualCDFCount x t = N+1 := by
  have hs : (Finset.univ.filter fun j => x j ≤ t) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro j _
    exact (hx.1 j).2.trans ht
  unfold actualCDFCount
  rw [hs, Finset.card_univ, Fintype.card_fin]

/-- The source range m<=u+1 gives a<=h for the actual original first point. -/
theorem minimizer_first_offset_le_spacing {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) :
    x i ≤ Real.log (1+1/leftForce x i) := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hm := firstInterior_force_lower hN hx hmin hi
  have hratio : (endpointMultiplicity x : ℝ)/leftForce x i ≤ 1+1/leftForce x i := by
    apply (div_le_iff₀ hu).mpr
    have he : (1+1/leftForce x i)*leftForce x i = leftForce x i+1 := by field_simp [ne_of_gt hu]
    rw [he]
    linarith
  have hmreal : (0 : ℝ) < (endpointMultiplicity x : ℝ) := by
    exact_mod_cast firstInterior_multiplicity_positive hN hx hmin hi
  rw [firstInterior_log_position hN hx hmin hi]
  exact Real.log_le_log (div_pos hmreal hu) hratio

/-- On the original reflected span the truncated quotient differs from t/h by at most one. -/
theorem grid_truncated_span_error {p a h T t : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hah : a ≤ h) (hh : 0 < h) (hspan : T = 2*a+(p-1)*h)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |min p (max 0 ((t-a)/h))-t/h| ≤ 1 := by
  have htdiv : 0 ≤ t/h := div_nonneg ht0 (le_of_lt hh)
  by_cases hta : t < a
  · have hr : (t-a)/h ≤ 0 := le_of_lt (div_neg_of_neg_of_pos (sub_neg.mpr hta) hh)
    rw [max_eq_left hr, min_eq_right hp, zero_sub, abs_neg, abs_of_nonneg htdiv]
    apply (div_le_iff₀ hh).mpr
    linarith
  · have hat : a ≤ t := le_of_not_gt hta
    have hr : 0 ≤ (t-a)/h := div_nonneg (sub_nonneg.mpr hat) (le_of_lt hh)
    rw [max_eq_right hr]
    by_cases hrp : (t-a)/h ≤ p
    · rw [min_eq_right hrp]
      have he : (t-a)/h-t/h = -(a/h) := by ring
      rw [he, abs_neg, abs_of_nonneg (div_nonneg ha (le_of_lt hh))]
      exact (div_le_iff₀ hh).mpr (by simpa only [one_mul] using hah)
    · have hpr : p ≤ (t-a)/h := le_of_lt (lt_of_not_ge hrp)
      rw [min_eq_left hpr]
      have hpth : p ≤ t/h := by
        have he := (le_div_iff₀ hh).mp hpr
        apply (le_div_iff₀ hh).mpr
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hpth)]
      have hupper : t/h ≤ p+1 := by
        apply (div_le_iff₀ hh).mpr
        rw [hspan] at htT
        nlinarith
      linarith

/-- The paper's full span and original grid count give a uniform count error of at most two. -/
theorem minimizer_interior_count_linear_error {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |(actualInteriorCDFCount T x t : ℝ)-t/Real.log (1+1/leftForce x i)| ≤ 2 := by
  have hu := firstInterior_force_positive hN hx hmin hi
  have hh : 0 < Real.log (1+1/leftForce x i) :=
    Real.log_pos (by have h := one_div_pos.mpr hu; linarith)
  have hspan := minimizer_interior_span hN hx hmin hi
  have hp : 1 ≤ interiorCount T x := Nat.succ_le_of_lt (interiorCount_positive hi)
  rw [Nat.cast_sub hp, Nat.cast_one] at hspan
  have htrunc := grid_truncated_span_error (show 0 ≤ (interiorCount T x : ℝ) by positivity)
    (le_of_lt hi.1) (minimizer_first_offset_le_spacing hN hx hmin hi) hh hspan ht0 htT
  have hcount := minimizer_actualInteriorCDFCount_error hN hx hmin hi t
  have he : (actualInteriorCDFCount T x t : ℝ)-t/Real.log (1+1/leftForce x i) =
      ((actualInteriorCDFCount T x t : ℝ)-min (interiorCount T x : ℝ)
        (max 0 ((t-x i)/Real.log (1+1/leftForce x i))))+
      (min (interiorCount T x : ℝ) (max 0 ((t-x i)/Real.log (1+1/leftForce x i)))-
        t/Real.log (1+1/leftForce x i)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

#print axioms minimizer_interior_count_linear_error

run_cmd do
  for name in [``actualCDFCount_partition, ``actualCDFCount_below, ``actualCDFCount_above,
      ``minimizer_first_offset_le_spacing, ``grid_truncated_span_error,
      ``minimizer_interior_count_linear_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "COUNT_CDF_GEOMETRY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
