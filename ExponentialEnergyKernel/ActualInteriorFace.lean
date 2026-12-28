import ExponentialEnergyKernel.CriticalForceParameters
import ExponentialEnergyKernel.PositionalHessianQuadratic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Literal old interior indices of the actual original critical minimum. -/
def OldInteriorIndex (N : ℕ) (T : ℝ) : Type :=
  {i : Fin (N+1) // 0 < actualPowerMinimizer N T 1 i ∧ actualPowerMinimizer N T 1 i < T}

def actualOldInteriorCoordinates (N : ℕ) (T : ℝ) : OldInteriorIndex N T → ℝ :=
  fun i => actualPowerMinimizer N T 1 i.val

/-- Original face keeps the same original indices and pins all actual critical endpoint points. -/
def oldInteriorFaceConfiguration (N : ℕ) (T : ℝ) (y : OldInteriorIndex N T → ℝ) (j : Fin (N+1)) : ℝ :=
  if hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then y ⟨j,hj⟩
  else actualPowerMinimizer N T 1 j

def oldInteriorDirection (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) (j : Fin (N+1)) : ℝ :=
  if hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then v ⟨j,hj⟩ else 0

def oldInteriorHessianQuadratic (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) : ℝ :=
  positionalHessianQuadratic (actualPowerMinimizer N T 1) (oldInteriorDirection N T v)

theorem oldInteriorFace_at_critical (N : ℕ) (T : ℝ) :
    oldInteriorFaceConfiguration N T (actualOldInteriorCoordinates N T) = actualPowerMinimizer N T 1 := by
  funext j
  unfold oldInteriorFaceConfiguration actualOldInteriorCoordinates
  split_ifs <;> rfl

theorem oldInteriorDirection_at_index (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) (i : OldInteriorIndex N T) :
    oldInteriorDirection N T v i.val = v i := by
  unfold oldInteriorDirection
  rw [dif_pos i.property]
  rfl

theorem oldInteriorDirection_nonzero {N : ℕ} {T : ℝ} (v : OldInteriorIndex N T → ℝ) (hv : v ≠ 0) :
    oldInteriorDirection N T v ≠ 0 := by
  intro he
  apply hv
  funext i
  have h := congrFun he i.val
  rw [oldInteriorDirection_at_index] at h
  exact h

theorem oldInteriorDirection_pinned {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (v : OldInteriorIndex N T → ℝ) : oldInteriorDirection N T v 0 = 0 ∧
      oldInteriorDirection N T v (Fin.last N) = 0 := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hspan := minimizer_full_span hN h.1 h.2
  have hleft : ¬ (0 < actualPowerMinimizer N T 1 0 ∧ actualPowerMinimizer N T 1 0 < T) := by
    rw [hspan.1]
    simp
  have hright : ¬ (0 < actualPowerMinimizer N T 1 (Fin.last N) ∧ actualPowerMinimizer N T 1 (Fin.last N) < T) := by
    rw [hspan.2]
    simp
  unfold oldInteriorDirection
  rw [dif_neg hleft, dif_neg hright]
  exact ⟨rfl,rfl⟩

/-- Original face direction transport is exact before taking its source second derivative. -/
theorem oldInteriorFace_direction_transport (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) (t : ℝ) :
    oldInteriorFaceConfiguration N T (fun i => actualOldInteriorCoordinates N T i+t*v i) =
      positionalDirectionMove (actualPowerMinimizer N T 1) (oldInteriorDirection N T v) t := by
  funext j
  unfold oldInteriorFaceConfiguration oldInteriorDirection positionalDirectionMove actualOldInteriorCoordinates
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj]
  · simp only [dif_neg hj, mul_zero, add_zero]

/-- The actual old-interior face has the exact source positive-definite Hessian, including its p=0 space. -/
theorem actualOldInteriorHessian_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (v : OldInteriorIndex N T → ℝ) (hv : v ≠ 0) : 0 < oldInteriorHessianQuadratic N T v := by
  have hpin := oldInteriorDirection_pinned hN hT v
  exact positionalHessianQuadratic_positive_pinned (actualPowerMinimizer N T 1) (oldInteriorDirection N T v)
    hpin.1 hpin.2 (oldInteriorDirection_nonzero v hv)

#print axioms actualOldInteriorHessian_positive

run_cmd do
  for name in [``oldInteriorFace_at_critical, ``oldInteriorDirection_at_index,
      ``oldInteriorDirection_nonzero, ``oldInteriorDirection_pinned, ``oldInteriorFace_direction_transport,
      ``actualOldInteriorHessian_positive] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_OLD_INTERIOR_FACE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
