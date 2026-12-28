import ExponentialEnergyKernel.AboveOneActualNoSplit

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original endpoint displacements of any configuration, for the all-minimizer
consumer; the critical endpoint index carrier is unchanged. -/
def endpointDisplacementsOf (N : ℕ) (T : ℝ) (x : Fin (N+1) → ℝ)
    (k : FreeEndpointIndex N T) : ℝ :=
  if actualPowerMinimizer N T 1 k.val = 0 then x k.val else T-x k.val

def oldCoordinatesOf (N : ℕ) (T : ℝ) (x : Fin (N+1) → ℝ)
    (k : OldInteriorIndex N T) : ℝ := x k.val

theorem continuous_endpointDisplacementsOf (N : ℕ) (T : ℝ) :
    Continuous (endpointDisplacementsOf N T) := by
  apply continuous_pi
  intro k
  unfold endpointDisplacementsOf
  split_ifs
  · exact continuous_apply k.val
  · exact continuous_const.sub (continuous_apply k.val)

theorem continuous_oldCoordinatesOf (N : ℕ) (T : ℝ) : Continuous (oldCoordinatesOf N T) := by
  apply continuous_pi
  intro k
  exact continuous_apply k.val

theorem endpointDisplacementsOf_at_critical (N : ℕ) (T : ℝ) :
    endpointDisplacementsOf N T (actualPowerMinimizer N T 1) = 0 := by
  funext k
  unfold endpointDisplacementsOf
  by_cases hk : actualPowerMinimizer N T 1 k.val = 0
  · rw [if_pos hk,hk]
    rfl
  · rw [if_neg hk,k.property.1.resolve_left hk,sub_self]
    rfl

/-- Full-span original configurations reconstruct in exactly the source chart. -/
theorem endpointInteriorConfiguration_of_original {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (x : Fin (N+1) → ℝ) (hspan : x 0 = 0 ∧ x (Fin.last N) = T) :
    endpointInteriorConfiguration N T (endpointDisplacementsOf N T x) (oldCoordinatesOf N T x) = x := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hspancrit := minimizer_full_span hN hcrit.1 hcrit.2
  funext j
  unfold endpointInteriorConfiguration oldCoordinatesOf
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · rw [dif_pos hj]
  · rw [dif_neg hj]
    by_cases hf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧
        j ≠ 0 ∧ j ≠ Fin.last N
    · rw [dif_pos hf]
      unfold endpointDisplacementsOf
      split_ifs <;> simp
    · rw [dif_neg hf]
      have hend := critical_nonInterior_isEndpoint hT j hj
      have hout : j = 0 ∨ j = Fin.last N := by
        by_cases h0 : j = 0
        · exact Or.inl h0
        · right
          by_contra hlast
          exact hf ⟨hend,h0,hlast⟩
      rcases hout with rfl | rfl
      · rw [hspancrit.1,hspan.1]
      · rw [hspancrit.2,hspan.2]

theorem endpointDisplacementsOf_nonnegative {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) (k : FreeEndpointIndex N T) :
    0 ≤ endpointDisplacementsOf N T x k := by
  unfold endpointDisplacementsOf
  split_ifs
  · exact (hx.1 k.val).1
  · exact sub_nonneg.mpr (hx.1 k.val).2

/-- Simplicity near X(1) holds for every original configuration in one
neighborhood, independently of the chosen minimizing family. -/
theorem original_oldInterior_simple_near_critical {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ x : Fin (N+1) → ℝ in nhds (actualPowerMinimizer N T 1),
      ∀ k : OldInteriorIndex N T, simpleInterior T x k.val := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  apply Filter.eventually_all.mpr
  intro k
  have hk := minimizer_interior_simple hcrit.1 hcrit.2 k.val k.property.1 k.property.2
  have hklim : Tendsto (fun x : Fin (N+1) → ℝ => x k.val)
      (nhds (actualPowerMinimizer N T 1)) (nhds (actualPowerMinimizer N T 1 k.val)) :=
    (continuous_apply k.val).continuousAt.tendsto
  have hinside := (hklim.eventually (eventually_gt_nhds k.property.1)).and
    (hklim.eventually (eventually_lt_nhds k.property.2))
  have hne : ∀ j : Fin (N+1), ∀ᶠ x : Fin (N+1) → ℝ in nhds (actualPowerMinimizer N T 1),
      j ≠ k.val → x j ≠ x k.val := by
    intro j
    by_cases hj : j = k.val
    · exact Eventually.of_forall (fun _ hn => (hn hj).elim)
    · have hd : Tendsto (fun x : Fin (N+1) → ℝ => x j-x k.val)
          (nhds (actualPowerMinimizer N T 1))
          (nhds (actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 k.val)) :=
        ((continuous_apply j).sub (continuous_apply k.val)).continuousAt.tendsto
      have hev := hd.eventually (eventually_ne_nhds (sub_ne_zero.mpr (hk.2.2 j hj)))
      exact hev.mono (fun _ hn _ => sub_ne_zero.mp hn)
  have hall := Filter.eventually_all.mpr hne
  filter_upwards [hinside,hall] with x hi hne
  exact ⟨hi.1,hi.2,hne⟩

#print axioms original_oldInterior_simple_near_critical

run_cmd do
  for name in [``continuous_endpointDisplacementsOf, ``continuous_oldCoordinatesOf,
      ``endpointDisplacementsOf_at_critical, ``endpointInteriorConfiguration_of_original,
      ``endpointDisplacementsOf_nonnegative, ``original_oldInterior_simple_near_critical] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_ORIGINAL_CHART_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
