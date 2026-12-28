import ExponentialEnergyKernel.ActualCriticalReducedBoundaryForces
import ExponentialEnergyKernel.ActualCriticalReducedSymmetry

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The literal source reduced-length equation, from actual old force recursion and original reflection. -/
theorem actualCriticalReduced_length_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    ∀ᶠ a : ℝ in nhds 0,
      T-2*a = 2*Real.log ((criticalReducedEndpointWeight N T a+1)/actualCriticalReducedCommonForce hN hT a)+
        ((interiorCount T (actualPowerMinimizer N T 1) : ℝ)-1)*Real.log (1+1/actualCriticalReducedCommonForce hN hT a) := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := critical_firstPositive_isInterior_of_exists hN hT hex
  let hkrev : OldInteriorIndex N T := ⟨(criticalFirstPositiveIndex hN hT).rev,firstInterior_reflected_bounds hN hcrit.1 hcrit.2 hi⟩
  have hspan := interior_index_span_eq_count_sub_one hN hcrit.1 hcrit.2 hi
  have hcast := interiorCount_cast_sub_one hi
  have hb := actualCriticalReducedConfiguration_eventual_logarithmic_block hN hT hex
  have hs := actualCriticalReducedConfiguration_eventually_symmetric hN hT hm
  filter_upwards [hb,hs] with a hb hs
  have hposition := hb hkrev
  change actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT).rev =
    actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT)+
      (((criticalFirstPositiveIndex hN hT).rev.val-(criticalFirstPositiveIndex hN hT).val : ℕ) : ℝ)*
        Real.log (1+1/actualCriticalReducedCommonForce hN hT a) at hposition
  rw [hspan,hcast] at hposition
  have hsym := hs (criticalFirstPositiveIndex hN hT)
  have hoffset := actualCriticalReduced_first_point_offset hN hT hm a
  linarith only [hposition,hsym,hoffset]

/-- The source p=1 midpoint is retained by the actual reduced branch. -/
theorem actualCriticalReduced_single_old_midpoint_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hp : interiorCount T (actualPowerMinimizer N T 1) = 1) :
    ∀ᶠ a : ℝ in nhds 0,
      actualCriticalReducedConfiguration hN hT a (criticalFirstPositiveIndex hN hT) = T/2 := by
  have hex := critical_interior_exists_iff_count_positive.mpr (by rw [hp]; norm_num)
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := critical_firstPositive_isInterior_of_exists hN hT hex
  have hspan := interior_index_span_eq_count_sub_one hN hcrit.1 hcrit.2 hi
  rw [hp] at hspan
  have horder := firstInterior_le_rev hN hcrit.1 hcrit.2 hi
  have he : (criticalFirstPositiveIndex hN hT).rev = criticalFirstPositiveIndex hN hT := by
    apply Fin.ext
    have hv := (show (criticalFirstPositiveIndex hN hT).val ≤ (criticalFirstPositiveIndex hN hT).rev.val from horder)
    omega
  have hs := actualCriticalReducedConfiguration_eventually_symmetric hN hT hm
  filter_upwards [hs] with a hs
  have hsym := hs (criticalFirstPositiveIndex hN hT)
  rw [he] at hsym
  linarith

#print axioms actualCriticalReduced_length_eventually

run_cmd do
  for name in [``actualCriticalReduced_length_eventually, ``actualCriticalReduced_single_old_midpoint_eventually] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_LENGTH_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
