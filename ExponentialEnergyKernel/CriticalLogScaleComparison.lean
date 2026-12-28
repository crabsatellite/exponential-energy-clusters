import ExponentialEnergyKernel.CriticalLogCorrectionBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The original implicit equation gives L=O(R), hence log L=o(R). -/
theorem critical_log_scale_correction_tendsto_zero {L R u : ℝ → ℝ} {l : Filter ℝ} {u₀ : ℝ}
    (hL : Tendsto L l atTop) (hR : Tendsto R l atTop)
    (hu : Tendsto u l (nhds u₀)) (hu₀ : 0 < u₀)
    (hEq : ∀ᶠ q : ℝ in l, L q = R q-Real.log (L q)-Real.log (u q)) :
    Tendsto (fun q : ℝ => Real.log (L q)/R q) l (nhds 0) := by
  have hlog : Tendsto (fun q : ℝ => Real.log (u q)) l (nhds (Real.log u₀)) :=
    (Real.continuousAt_log (ne_of_gt hu₀)).tendsto.comp hu
  let B : ℝ := |Real.log u₀|+1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hlogLower : -B < Real.log u₀ := by
    dsimp [B]
    calc
      -(|Real.log u₀|+1) < -|Real.log u₀| := by linarith
      _ ≤ Real.log u₀ := neg_abs_le _
  have hlower : ∀ᶠ q : ℝ in l, -B ≤ Real.log (u q) :=
    (hlog.eventually (eventually_gt_nhds hlogLower)).mono (fun _ h => le_of_lt h)
  have hL1 : ∀ᶠ q : ℝ in l, 1 ≤ L q :=
    (hL.eventually (eventually_gt_atTop 1)).mono (fun _ h => le_of_lt h)
  have hRB : ∀ᶠ q : ℝ in l, B ≤ R q :=
    (hR.eventually (eventually_gt_atTop B)).mono (fun _ h => le_of_lt h)
  have hbig : L =O[l] R := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨2, ?_⟩
    filter_upwards [hEq,hlower,hL1,hRB] with q hEq hlow hLq hRq
    have hlogLq : 0 ≤ Real.log (L q) := Real.log_nonneg hLq
    have hLnonneg : 0 ≤ L q := by linarith
    have hRnonneg : 0 ≤ R q := by linarith
    simp only [Real.norm_eq_abs,abs_of_nonneg hLnonneg,abs_of_nonneg hRnonneg]
    linarith
  have hsmall : (fun q : ℝ => Real.log (L q)) =o[l] L := by
    simpa only [Function.comp_apply,id_eq] using Real.isLittleO_log_id_atTop.comp_tendsto hL
  exact (hsmall.trans_isBigO hbig).tendsto_div_nhds_zero

#print axioms critical_log_scale_correction_tendsto_zero

run_cmd do
  for name in [``critical_log_scale_correction_tendsto_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_LOG_SCALE_COMPARISON_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
