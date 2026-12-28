import ExponentialEnergyKernel.PowerKernelCurvature

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The cusp correction from one split endpoint pair, in the literal exponential-power kernel. -/
theorem exponential_power_cusp_lower_bound {d δ d₀ : ℝ}
    (hd : 0 < d) (hd₀ : d ≤ d₀) (hd₀pos : 0 < d₀) (hd₀lt : d₀ < 1)
    (hδ : 0 < δ) :
    Real.exp (-d^(1+δ))-Real.exp (-d) ≥
      Real.exp (-d₀)*min (Real.exp (-1)) (1-Real.exp (-1))*d*
        min (δ*Real.log (1/d)) 1 := by
  have hdlt : d < 1 := lt_of_le_of_lt hd₀ hd₀lt
  have hlog : 0 < Real.log (1/d) := Real.log_pos ((one_lt_div hd).mpr hdlt)
  let b : ℝ := δ*Real.log (1/d)
  have hb : 0 < b := mul_pos hδ hlog
  have hpow : d^(1+δ) = d*Real.exp (-b) := by
    rw [Real.rpow_def_of_pos hd]
    dsimp [b]
    rw [show Real.log d*(1+δ) = Real.log d-δ*Real.log (1/d) by
      rw [one_div,Real.log_inv]
      ring]
    rw [Real.exp_sub,Real.exp_log hd]
    rw [div_eq_mul_inv, ← Real.exp_neg]
  have hexpmono : Real.exp (-d₀) ≤ Real.exp (-d) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hdiff : 0 ≤ d-d*Real.exp (-b) := by
    have he : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hmain : Real.exp (-d*Real.exp (-b))-Real.exp (-d) ≥
      Real.exp (-d₀)*d*(1-Real.exp (-b)) := by
    have hadd := Real.add_one_le_exp (d-d*Real.exp (-b))
    have hpos : 0 < Real.exp (-d) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hadd (le_of_lt hpos)
    rw [mul_add, mul_one] at hmul
    have hexp : Real.exp (-d)*Real.exp (d-d*Real.exp (-b)) =
        Real.exp (-d*Real.exp (-b)) := by rw [← Real.exp_add]; ring_nf
    rw [hexp] at hmul
    have hfactor : Real.exp (-d)*(d-d*Real.exp (-b)) =
        Real.exp (-d)*d*(1-Real.exp (-b)) := by ring
    rw [hfactor] at hmul
    have hmain0 : Real.exp (-d)*d*(1-Real.exp (-b)) ≤
        Real.exp (-d*Real.exp (-b))-Real.exp (-d) := by linarith
    have hcoef := mul_le_mul_of_nonneg_right hexpmono
      (mul_nonneg (le_of_lt hd) (by
        have := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith : -b ≤ 0))
        exact this))
    nlinarith
  have hmain' : Real.exp (-(d*Real.exp (-b)))-Real.exp (-d) ≥
      Real.exp (-d₀)*d*(1-Real.exp (-b)) := by
    have harg : -d*Real.exp (-b) = -(d*Real.exp (-b)) := by ring
    rw [harg] at hmain
    exact hmain
  have hsmall : min (Real.exp (-1)) (1-Real.exp (-1))*min b 1 ≤ 1-Real.exp (-b) := by
    by_cases hb1 : b ≤ 1
    · have hlin := Real.add_one_le_exp b
      have hmul := mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos (-b)))
      have hexp_prod : Real.exp (-b)*Real.exp b = 1 := by
        rw [← Real.exp_add]
        simp
      rw [hexp_prod] at hmul
      have he : Real.exp (-1)*b ≤ Real.exp (-b)*b := by
        have := Real.exp_le_exp.mpr (by linarith : -1 ≤ -b)
        exact mul_le_mul_of_nonneg_right this (le_of_lt hb)
      have hfactor : Real.exp (-1)*b ≤ 1-Real.exp (-b) := by linarith
      have hmin : min b 1 = b := min_eq_left hb1
      rw [hmin]
      have hc : min (Real.exp (-1)) (1-Real.exp (-1)) ≤ Real.exp (-1) := min_le_left _ _
      have hc' := mul_le_mul_of_nonneg_right hc (le_of_lt hb)
      nlinarith
    · have hb1' : 1 ≤ b := le_of_not_ge hb1
      have hmin : min b 1 = 1 := min_eq_right hb1'
      rw [hmin]
      have he : Real.exp (-b) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hc : min (Real.exp (-1)) (1-Real.exp (-1)) ≤ 1-Real.exp (-1) := min_le_right _ _
      nlinarith
  rw [hpow]
  have hprod := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (le_of_lt hd) (le_of_lt (Real.exp_pos (-d₀))))
  change Real.exp (-d₀)*min (Real.exp (-1)) (1-Real.exp (-1))*d*
      min (δ*Real.log (1/d)) 1 ≤ Real.exp (-(d*Real.exp (-b)))-Real.exp (-d)
  calc
    Real.exp (-d₀)*min (Real.exp (-1)) (1-Real.exp (-1))*d*
        min (δ*Real.log (1/d)) 1 ≤
        Real.exp (-d₀)*d*(min (Real.exp (-1)) (1-Real.exp (-1))*min b 1) := by
          dsimp [b]
          simp only [one_div, mul_assoc, mul_comm, mul_left_comm]
          exact le_rfl
    _ ≤ Real.exp (-d₀)*d*(1-Real.exp (-b)) := by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hprod
    _ ≤ Real.exp (-(d*Real.exp (-b)))-Real.exp (-d) := hmain'

#print axioms exponential_power_cusp_lower_bound

run_cmd do
  for name in [``exponential_power_cusp_lower_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_CUSP_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
