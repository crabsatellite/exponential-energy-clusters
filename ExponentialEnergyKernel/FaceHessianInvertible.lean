import ExponentialEnergyKernel.FaceHessianOperator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Operator.Banach

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Checked source positivity forces the actual Hessian kernel to vanish. -/
theorem oldInteriorHessianOperator_map_eq_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (v : OldInteriorIndex N T → ℝ) (hv : oldInteriorHessianOperator N T v = 0) : v = 0 := by
  have hpair := oldInteriorHessianOperator_pairing N T v
  rw [hv] at hpair
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hpair
  by_contra hn
  have hpos := actualOldInteriorHessian_positive hN hT v hn
  linarith

theorem oldInteriorHessianOperator_injective {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Function.Injective (oldInteriorHessianOperator N T) := by
  intro v w he
  have hz : oldInteriorHessianOperator N T (v-w) = 0 := by rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp (oldInteriorHessianOperator_map_eq_zero hN hT (v-w) hz)

theorem oldInteriorHessianOperator_surjective {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Function.Surjective (oldInteriorHessianOperator N T) :=
  (LinearMap.injective_iff_surjective (f := (oldInteriorHessianOperator N T).toLinearMap)).mp
    (oldInteriorHessianOperator_injective hN hT)

/-- The actual finite-dimensional source Hessian is a Banach isomorphism, including p=0. -/
theorem oldInteriorHessianOperator_isInvertible {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (oldInteriorHessianOperator N T).IsInvertible := by
  have hinj := oldInteriorHessianOperator_injective hN hT
  have hsurj := oldInteriorHessianOperator_surjective hN hT
  let i := ContinuousLinearEquiv.ofBijective (oldInteriorHessianOperator N T)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨i, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

#print axioms oldInteriorHessianOperator_isInvertible

run_cmd do
  for name in [``oldInteriorHessianOperator_map_eq_zero, ``oldInteriorHessianOperator_injective,
      ``oldInteriorHessianOperator_surjective, ``oldInteriorHessianOperator_isInvertible] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_HESSIAN_INVERTIBLE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
