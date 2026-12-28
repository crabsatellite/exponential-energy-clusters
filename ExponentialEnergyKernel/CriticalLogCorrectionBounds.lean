import ExponentialEnergyKernel.CriticalLogRatioEquation

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- A logarithm converging to a finite positive value is negligible over any diverging positive scale. -/
theorem critical_log_over_diverging_scale_tendsto_zero {u R : ℝ → ℝ} {l : Filter ℝ} {u₀ : ℝ}
    (hu : Tendsto u l (nhds u₀)) (hu₀ : 0 < u₀) (hR : Tendsto R l atTop) :
    Tendsto (fun q : ℝ => Real.log (u q)/R q) l (nhds 0) := by
  have hlog : Tendsto (fun q : ℝ => Real.log (u q)) l (nhds (Real.log u₀)) :=
    (Real.continuousAt_log (ne_of_gt hu₀)).tendsto.comp hu
  let B : ℝ := |Real.log u₀|+1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hlogUpper : Real.log u₀ < B := by
    dsimp [B]
    exact (le_abs_self _).trans_lt (lt_add_of_pos_right _ (by norm_num))
  have hlogLower : -B < Real.log u₀ := by
    dsimp [B]
    calc
      -(|Real.log u₀| + 1) < -|Real.log u₀| := by linarith
      _ ≤ Real.log u₀ := neg_abs_le _
  have hupper : ∀ᶠ q : ℝ in l, Real.log (u q) ≤ B :=
    (hlog.eventually (eventually_lt_nhds hlogUpper)).mono (fun _ h => le_of_lt h)
  have hlower : ∀ᶠ q : ℝ in l, -B ≤ Real.log (u q) :=
    (hlog.eventually (eventually_gt_nhds hlogLower)).mono (fun _ h => le_of_lt h)
  exact tendsto_bdd_div_atTop_nhds_zero hlower hupper hR

#print axioms critical_log_over_diverging_scale_tendsto_zero

run_cmd do
  for name in [``critical_log_over_diverging_scale_tendsto_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_LOG_CORRECTION_BOUNDS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
