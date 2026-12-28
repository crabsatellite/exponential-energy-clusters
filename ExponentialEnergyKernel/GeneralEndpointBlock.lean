import ExponentialEnergyKernel.GeneralGridStructure
import Mathlib.Order.Interval.Finset.Fin

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The actual left-endpoint multiplicity in the original configuration. -/
def endpointMultiplicity {N : ℕ} (x : Fin (N+1) → ℝ) : ℕ :=
  Nat.card {i : Fin (N+1) // x i = 0}

def zeroIndices {N : ℕ} (x : Fin (N+1) → ℝ) : Finset (Fin (N+1)) := by
  classical
  exact Finset.univ.filter fun i => x i = 0

def interiorIndices {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) : Finset (Fin (N+1)) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i ∧ x i < T

/-- The source's first interior point, with the actual zero prefix. -/
def firstInterior {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : Prop :=
  0 < x i ∧ x i < T ∧ ∀ j, j < i → x j = 0

theorem endpointMultiplicity_eq_card {N : ℕ} (x : Fin (N+1) → ℝ) :
    endpointMultiplicity x = (zeroIndices x).card := by
  classical
  unfold endpointMultiplicity zeroIndices
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A nonempty actual interior block supplies its first index, not an assumed grid. -/
theorem exists_firstInterior {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (hex : ∃ k, 0 < x k ∧ x k < T) :
    ∃ i : Fin (N+1), firstInterior T x i := by
  classical
  obtain ⟨k, hk⟩ := hex
  let C := interiorIndices T x
  have hkC : k ∈ C := by simpa [C, interiorIndices] using hk
  have hC : C.Nonempty := ⟨k, hkC⟩
  let i := C.min' hC
  have hiC : i ∈ C := Finset.min'_mem C hC
  have hi : 0 < x i ∧ x i < T := (Finset.mem_filter.mp hiC).2
  refine ⟨i, hi.1, hi.2, ?_⟩
  intro j hji
  by_contra hzero
  have hj0 : 0 < x j := lt_of_le_of_ne (hx.1 j).1 (Ne.symm hzero)
  have hjT : x j < T := lt_of_le_of_lt (hx.2 (le_of_lt hji)) hi.2
  have hjC : j ∈ C := by simp [C, interiorIndices, hj0, hjT]
  have hij : i ≤ j := Finset.min'_le C j hjC
  exact (not_le_of_gt hji) hij

theorem firstInterior_zero_iff {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i) (j : Fin (N+1)) :
    x j = 0 ↔ j < i := by
  constructor
  · intro hj
    by_contra hnot
    have hij : i ≤ j := le_of_not_gt hnot
    have hle := hx.2 hij
    rw [hj] at hle
    linarith [hi.1]
  · exact hi.2.2 j

/-- The endpoint cluster is exactly the original prefix before the first interior point. -/
theorem zeroIndices_eq_prefix {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i) :
    zeroIndices x = Finset.Iio i := by
  classical
  ext j
  simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  exact firstInterior_zero_iff hx hi j

/-- Zero-based first-interior index equals the real endpoint multiplicity. -/
theorem firstInterior_index_eq_multiplicity {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i) :
    endpointMultiplicity x = i.val := by
  rw [endpointMultiplicity_eq_card, zeroIndices_eq_prefix hx hi, Fin.card_Iio]

/-- Direct counting of the literal left-force sum gives the source's m exp(-a)=u. -/
theorem firstInterior_leftForce {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : firstInterior T x i) :
    leftForce x i = (endpointMultiplicity x : ℝ)*Real.exp (-x i) := by
  have he : (∑ j : Fin (N+1), if j < i then Real.exp (x j-x i) else 0) =
      ∑ j : Fin (N+1), if j < i then Real.exp (-x i) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · rw [if_pos hj, if_pos hj, hi.2.2 j hj]
      simp
    · rw [if_neg hj, if_neg hj]
  unfold leftForce
  rw [he, ← Finset.sum_filter]
  have hprefix : Finset.univ.filter (fun j : Fin (N+1) => j < i) = Finset.Iio i := by
    ext j
    simp
  rw [hprefix]
  simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul,
    firstInterior_index_eq_multiplicity hx hi]

#print axioms exists_firstInterior
#print axioms firstInterior_leftForce

run_cmd do
  for name in [``exists_firstInterior, ``firstInterior_index_eq_multiplicity,
      ``firstInterior_leftForce] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
