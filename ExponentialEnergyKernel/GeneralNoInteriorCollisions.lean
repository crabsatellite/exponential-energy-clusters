import ExponentialEnergyKernel.GeneralCollisionFeasibility
import ExponentialEnergyKernel.GeneralStationarity
import Mathlib.Data.Finset.Max

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter Set Finset
open scoped Topology

/-- A feasible outward split with a negative first-order term contradicts actual minimality. -/
theorem no_minimizer_interior_cluster {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {a b : Fin (N+1)} (hab : a < b) (heq : x a = x b)
    (ha0 : 0 < x a) (hbT : x b < T)
    (hleft : ∀ j, j < a → x j < x a) (hright : ∀ j, b < j → x b < x j) : False := by
  have hpath : IsLocalMinOn (fun t : ℝ => positionalEnergy (clusterSplit x a b t)) (Ici 0) 0 := by
    change ∀ᶠ t : ℝ in 𝓝[Ici 0] 0,
      positionalEnergy (clusterSplit x a b 0) ≤ positionalEnergy (clusterSplit x a b t)
    rw [clusterSplit_zero]
    exact (clusterSplit_eventually_feasible hx hab heq ha0 hbT hleft hright).mono
      fun t ht => hmin _ ht
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) (0 : ℝ) := by
    have hseg : segment ℝ (0 : ℝ) 1 ⊆ Ici 0 := by
      rw [segment_eq_Icc zero_le_one]
      exact fun _ ht => ht.1
    simpa only [sub_zero] using sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg := hpath.hasFDerivWithinAt_nonneg
    (hasDerivAt_clusterSplit_energy x a b).hasFDerivAt.hasFDerivWithinAt htangent
  change 0 ≤ (1 : ℝ)*((rightForce x b-leftForce x b)-(rightForce x a-leftForce x a)) at hnonneg
  have hnegative := clusterSplit_derivative_negative x hab heq
  linarith

/-- Every actual interior position in a minimizer has multiplicity one. -/
theorem minimizer_interior_simple {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (i : Fin (N+1)) (hi0 : 0 < x i) (hiT : x i < T) : simpleInterior T x i := by
  classical
  refine ⟨hi0, hiT, ?_⟩
  intro j hji heq
  let C : Finset (Fin (N+1)) := Finset.univ.filter fun k => x k = x i
  have hiC : i ∈ C := by simp [C]
  have hjC : j ∈ C := by simp [C, heq]
  have hC : C.Nonempty := ⟨i, hiC⟩
  let a := C.min' hC
  let b := C.max' hC
  have haC : a ∈ C := Finset.min'_mem C hC
  have hbC : b ∈ C := Finset.max'_mem C hC
  have hai : a ≤ i := Finset.min'_le C i hiC
  have haj : a ≤ j := Finset.min'_le C j hjC
  have hib : i ≤ b := Finset.le_max' C i hiC
  have hjb : j ≤ b := Finset.le_max' C j hjC
  have hab : a < b := by
    have hable : a ≤ b := Finset.min'_le_max' C hC
    by_contra hn
    have hba : b ≤ a := le_of_not_gt hn
    have hi : i = a := le_antisymm (hib.trans hba) hai
    have hj : j = a := le_antisymm (hjb.trans hba) haj
    exact hji (hj.trans hi.symm)
  have hax : x a = x i := (Finset.mem_filter.mp haC).2
  have hbx : x b = x i := (Finset.mem_filter.mp hbC).2
  have hleft : ∀ k, k < a → x k < x a := by
    intro k hka
    have hle := hx.2 (le_of_lt hka)
    apply lt_of_le_of_ne hle
    intro hkeq
    have hkC : k ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq.trans hax⟩
    have hak : a ≤ k := Finset.min'_le C k hkC
    exact (not_le_of_gt hka) hak
  have hright : ∀ k, b < k → x b < x k := by
    intro k hbk
    have hle := hx.2 (le_of_lt hbk)
    apply lt_of_le_of_ne hle
    intro hkeq
    have hkC : k ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq.symm.trans hbx⟩
    have hkb : k ≤ b := Finset.le_max' C k hkC
    exact (not_le_of_gt hbk) hkb
  exact no_minimizer_interior_cluster hx hmin hab (hax.trans hbx.symm)
    (by rw [hax]; exact hi0) (by rw [hbx]; exact hiT) hleft hright

/-- The source's interior force balance now needs no separately assumed simplicity. -/
theorem minimizer_interior_force_balance {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (i : Fin (N+1)) (hi0 : 0 < x i) (hiT : x i < T) :
    leftForce x i = rightForce x i :=
  simple_interior_minimizer_balanced hx (minimizer_interior_simple hx hmin i hi0 hiT) hmin

/-- The exact logarithmic spacing of consecutive actual interior minimizer points. -/
theorem minimizer_interior_spacing {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (r : Fin N) (ha0 : 0 < x r.castSucc) (hbT : x r.succ < T) :
    x r.succ-x r.castSucc = Real.log (1+1/leftForce x r.castSucc) := by
  have hnext : r.castSucc ≤ r.succ := by change r.val ≤ r.val+1; omega
  have horder := hx.2 hnext
  exact minimizer_consecutive_interior_spacing hN hx hmin r
    (minimizer_interior_simple hx hmin r.castSucc ha0 (lt_of_le_of_lt horder hbT))
    (minimizer_interior_simple hx hmin r.succ (lt_of_lt_of_le ha0 horder) hbT)

#print axioms minimizer_interior_simple
#print axioms minimizer_interior_spacing

run_cmd do
  for name in [``no_minimizer_interior_cluster, ``minimizer_interior_simple,
      ``minimizer_interior_force_balance, ``minimizer_interior_spacing] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
