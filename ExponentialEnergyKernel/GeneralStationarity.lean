import ExponentialEnergyKernel.GeneralForceIncidence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- An actual simple interior coordinate, on the source's original interval. -/
def simpleInterior {N : ℕ} (T : ℝ) (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : Prop :=
  0 < x i ∧ x i < T ∧ ∀ j, j ≠ i → x j ≠ x i

theorem continuous_pointMove_coordinate {N : ℕ} (x : Fin (N+1) → ℝ)
    (i k : Fin (N+1)) : Continuous (fun t : ℝ => pointMove x i t k) := by
  unfold pointMove
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- Moving one simple interior point in either direction remains feasible for small t. -/
theorem pointMove_eventually_feasible {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : simpleInterior T x i) :
    ∀ᶠ t : ℝ in 𝓝 0, feasible T (pointMove x i t) := by
  have hb : ∀ k : Fin (N+1), ∀ᶠ t : ℝ in 𝓝 0,
      0 ≤ pointMove x i t k ∧ pointMove x i t k ≤ T := by
    intro k
    by_cases hk : k = i
    · subst k
      have hc := (continuous_pointMove_coordinate x i i).continuousAt (x := (0 : ℝ))
      have hlo := (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 from continuous_const.continuousAt).eventually_lt
        hc (by simpa [pointMove] using hi.1)
      have hhi := hc.eventually_lt
        (show ContinuousAt (fun _ : ℝ => T) 0 from continuous_const.continuousAt)
        (by simpa [pointMove] using hi.2.1)
      filter_upwards [hlo, hhi] with t hlo hhi
      exact ⟨le_of_lt hlo, le_of_lt hhi⟩
    · exact Filter.Eventually.of_forall fun t => by simpa [pointMove, hk] using hx.1 k
  have ho : ∀ a b : Fin (N+1), ∀ᶠ t : ℝ in 𝓝 0,
      a ≤ b → pointMove x i t a ≤ pointMove x i t b := by
    intro a b
    by_cases hab : a ≤ b
    · by_cases heq : a = b
      · subst b
        exact Filter.Eventually.of_forall fun _ _ => le_rfl
      · by_cases ha : a = i
        · subst a
          have hb : b ≠ i := Ne.symm heq
          have hlt : x i < x b := lt_of_le_of_ne (hx.2 hab) (Ne.symm (hi.2.2 b hb))
          have hevent := ((continuous_pointMove_coordinate x i i).continuousAt (x := (0 : ℝ))).eventually_lt
            ((continuous_pointMove_coordinate x i b).continuousAt (x := (0 : ℝ)))
            (by simpa [pointMove] using hlt)
          exact hevent.mono fun _ h _ => le_of_lt h
        · by_cases hb : b = i
          · subst b
            have hlt : x a < x i := lt_of_le_of_ne (hx.2 hab) (hi.2.2 a ha)
            have hevent := ((continuous_pointMove_coordinate x i a).continuousAt (x := (0 : ℝ))).eventually_lt
              ((continuous_pointMove_coordinate x i i).continuousAt (x := (0 : ℝ)))
              (by simpa [pointMove] using hlt)
            exact hevent.mono fun _ h _ => le_of_lt h
          · exact Filter.Eventually.of_forall fun t _ => by
              simpa [pointMove, ha, hb] using hx.2 hab
    · exact Filter.Eventually.of_forall fun _ h => (hab h).elim
  have hball := Filter.eventually_all.mpr hb
  have hoall := Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (ho a))
  filter_upwards [hball, hoall] with t hbt hot
  exact ⟨hbt, fun a b hab => hot a b hab⟩

/-- The source's force balance at an actual simple interior minimizer. -/
theorem simple_interior_minimizer_balanced {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {i : Fin (N+1)} (hi : simpleInterior T x i)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) :
    leftForce x i = rightForce x i := by
  have hlocal : IsLocalMin (fun t : ℝ => positionalEnergy (pointMove x i t)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0,
      positionalEnergy (pointMove x i 0) ≤ positionalEnergy (pointMove x i t)
    rw [pointMove_zero]
    exact (pointMove_eventually_feasible hx hi).mono fun t ht => hmin _ ht
  have hzero := hlocal.hasDerivAt_eq_zero (hasDerivAt_pointMove_energy x i)
  linarith

theorem leftForce_positive {N : ℕ} (x : Fin (N+1) → ℝ) {i : Fin (N+1)} (hi : 0 < i) :
    0 < leftForce x i := by
  unfold leftForce
  apply Finset.sum_pos'
  · intro j _
    split_ifs <;> positivity
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    simpa [hi] using Real.exp_pos (x 0-x i)

/-- Equation (2.10) is consumed on two consecutive simple interior minimizer points. -/
theorem minimizer_consecutive_interior_spacing {N : ℕ} (hN : 0 < N) {T : ℝ}
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    (r : Fin N) (hc : simpleInterior T x r.castSucc) (hs : simpleInterior T x r.succ) :
    x r.succ-x r.castSucc = Real.log (1+1/leftForce x r.castSucc) := by
  have hleft := (minimizer_full_span hN hx hmin).1
  have hn : r.castSucc ≠ 0 := by
    intro hn
    have hp := hc.1
    rw [hn, hleft] at hp
    linarith
  have hindex : (0 : Fin (N+1)) < r.castSucc :=
    lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hn)
  exact balanced_consecutive_spacing x r
    (simple_interior_minimizer_balanced hx hc hmin)
    (simple_interior_minimizer_balanced hx hs hmin) (leftForce_positive x hindex)

#print axioms simple_interior_minimizer_balanced
#print axioms minimizer_consecutive_interior_spacing

run_cmd do
  for name in [``pointMove_eventually_feasible, ``simple_interior_minimizer_balanced,
      ``minimizer_consecutive_interior_spacing] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
