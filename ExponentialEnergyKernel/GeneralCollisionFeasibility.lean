import ExponentialEnergyKernel.GeneralCollisionDerivative

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

theorem continuous_clusterSplit_coordinate {N : ℕ} (x : Fin (N+1) → ℝ)
    (a b k : Fin (N+1)) : Continuous (fun t : ℝ => clusterSplit x a b t k) := by
  unfold clusterSplit positionVariation
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- Feasibility of the literal outward split of an interior cluster's first/last points. -/
theorem clusterSplit_eventually_feasible {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) {a b : Fin (N+1)} (hab : a < b) (heq : x a = x b)
    (ha0 : 0 < x a) (hbT : x b < T)
    (hleft : ∀ j, j < a → x j < x a) (hright : ∀ j, b < j → x b < x j) :
    ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, feasible T (clusterSplit x a b t) := by
  have htpos : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, 0 ≤ t := self_mem_nhdsWithin
  have hb : ∀ k : Fin (N+1), ∀ᶠ t : ℝ in 𝓝[Ici 0] 0,
      0 ≤ clusterSplit x a b t k ∧ clusterSplit x a b t k ≤ T := by
    intro k
    by_cases hk : k = a ∨ k = b
    · have hk0 : 0 < x k := by rcases hk with h | h <;> subst k <;> linarith
      have hkT : x k < T := by rcases hk with h | h <;> subst k <;> linarith
      have hc := (continuous_clusterSplit_coordinate x a b k).continuousAt (x := (0 : ℝ))
      have hlo := (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 from continuous_const.continuousAt).eventually_lt
        hc (by simpa [clusterSplit, positionVariation] using hk0)
      have hhi := hc.eventually_lt
        (show ContinuousAt (fun _ : ℝ => T) 0 from continuous_const.continuousAt)
        (by simpa [clusterSplit, positionVariation] using hkT)
      have hevent : ∀ᶠ t : ℝ in 𝓝 0,
          0 ≤ clusterSplit x a b t k ∧ clusterSplit x a b t k ≤ T := by
        filter_upwards [hlo, hhi] with t hlo hhi
        exact ⟨le_of_lt hlo, le_of_lt hhi⟩
      exact hevent.filter_mono nhdsWithin_le_nhds
    · have hka : k ≠ a := fun h => hk (Or.inl h)
      have hkb : k ≠ b := fun h => hk (Or.inr h)
      exact Filter.Eventually.of_forall fun t => by
        simpa [clusterSplit, positionVariation, hka, hkb] using hx.1 k
  have ho : ∀ u v : Fin (N+1), ∀ᶠ t : ℝ in 𝓝[Ici 0] 0,
      u ≤ v → clusterSplit x a b t u ≤ clusterSplit x a b t v := by
    intro u v
    by_cases huv : u ≤ v
    · by_cases he : u = v
      · subst v
        exact Filter.Eventually.of_forall fun _ _ => le_rfl
      · have hlt : u < v := lt_of_le_of_ne huv he
        by_cases hva : v = a
        · subst v
          have hstrict := hleft u hlt
          have hevent := ((continuous_clusterSplit_coordinate x a b u).continuousAt (x := (0 : ℝ))).eventually_lt
            ((continuous_clusterSplit_coordinate x a b a).continuousAt (x := (0 : ℝ)))
            (by simpa [clusterSplit, positionVariation] using hstrict)
          exact (hevent.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => le_of_lt h
        · by_cases hub : u = b
          · subst u
            have hstrict := hright v hlt
            have hevent := ((continuous_clusterSplit_coordinate x a b b).continuousAt (x := (0 : ℝ))).eventually_lt
              ((continuous_clusterSplit_coordinate x a b v).continuousAt (x := (0 : ℝ)))
              (by simpa [clusterSplit, positionVariation] using hstrict)
            exact (hevent.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => le_of_lt h
          · exact htpos.mono fun t ht _ => by
              have hdown : clusterSplit x a b t u ≤ x u := by
                by_cases hua : u = a
                · subst u
                  simp [clusterSplit, positionVariation, ne_of_lt hab]
                  linarith
                · simp [clusterSplit, positionVariation, hua, hub]
              have hup : x v ≤ clusterSplit x a b t v := by
                by_cases hvb : v = b
                · subst v
                  simp [clusterSplit, positionVariation, Ne.symm (ne_of_lt hab)]
                  linarith
                · simp [clusterSplit, positionVariation, hva, hvb]
              exact hdown.trans ((hx.2 huv).trans hup)
    · exact Filter.Eventually.of_forall fun _ h => (huv h).elim
  have hball := Filter.eventually_all.mpr hb
  have hoall := Filter.eventually_all.mpr (fun u => Filter.eventually_all.mpr (ho u))
  filter_upwards [hball, hoall] with t hbt hot
  exact ⟨hbt, fun u v huv => hot u v huv⟩

#print axioms clusterSplit_eventually_feasible

run_cmd do
  let axioms := (← Lean.collectAxioms ``clusterSplit_eventually_feasible).toList
  for axiomName in axioms do
    unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "Unexpected axiom {axiomName} in clusterSplit_eventually_feasible"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
