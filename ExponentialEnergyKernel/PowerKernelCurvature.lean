import ExponentialEnergyKernel.GeneralCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Literal kernel exp(-d^q) from the source, including d=0. -/
def powerKernel (q d : ℝ) : ℝ := Real.exp (-(d^q))

def powerKernelDerivative (q d : ℝ) : ℝ := -q*d^(q-1)*Real.exp (-(d^q))

/-- The source positional energy keeps every original pair and all repeated points. -/
def positionalPowerEnergy {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) : ℝ :=
  ∑ p ∈ pairs N, powerKernel q (x p.2-x p.1)

def gapPowerEnergy {N : ℕ} (q : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ p ∈ pairs N, powerKernel q (distance p g)

theorem positionalPowerEnergy_at_one {N : ℕ} (x : Fin (N+1) → ℝ) :
    positionalPowerEnergy 1 x = positionalEnergy x := by
  simp only [positionalPowerEnergy, positionalEnergy, powerKernel, Real.rpow_one]

/-- Exact source coordinate transport before using a q-power gap argument. -/
theorem gapPowerEnergy_adjacent {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) :
    gapPowerEnergy q (adjacent x) = positionalPowerEnergy q x := by
  unfold gapPowerEnergy positionalPowerEnergy
  apply Finset.sum_congr rfl
  intro p hp
  have he := distance_positions (adjacent x) hp
  rw [positions_adjacent_map, positions_adjacent_map] at he
  have hd : distance p (adjacent x) = x p.2-x p.1 := by linarith
  rw [hd]

theorem hasDerivAt_powerKernel {q d : ℝ} (hd : 0 < d) :
    HasDerivAt (powerKernel q) (powerKernelDerivative q d) d := by
  have hp := Real.hasDerivAt_rpow_const (x := d) (p := q) (Or.inl (ne_of_gt hd))
  have he := hp.neg.exp
  convert he using 1
  dsimp [powerKernelDerivative]
  ring

/-- The manuscript's exact second derivative formula at every positive original pair distance. -/
theorem hasDerivAt_powerKernelDerivative {q d : ℝ} (hd : 0 < d) :
    HasDerivAt (powerKernelDerivative q)
      (q*Real.exp (-(d^q))*d^(q-2)*(q*d^q+1-q)) d := by
  have hp := Real.hasDerivAt_rpow_const (x := d) (p := q-1) (Or.inl (ne_of_gt hd))
  have hk := hasDerivAt_powerKernel (q := q) hd
  have hp' : HasDerivAt (fun x : ℝ => x^(q-1)) ((q-1)*d^(q-2)) d := by
    have he : q-1-1 = q-2 := by ring
    simpa only [he] using hp
  have hs := ((hasDerivAt_const d (-q)).mul hp').mul hk
  have hpow : d^(q-1)*d^(q-1) = d^(q-2)*d^q := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1
    ring
  convert hs using 1
  dsimp [powerKernel, powerKernelDerivative]
  linear_combination -(q^2*Real.exp (-(d^q)))*hpow

/-- Strict positivity on the source's exact 0<q<=1 range, not on q>1. -/
theorem powerKernel_curvature_positive {q d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    0 < q*Real.exp (-(d^q))*d^(q-2)*(q*d^q+1-q) := by
  have hpow := Real.rpow_pos_of_pos hd q
  have hbracket : 0 < q*d^q+1-q := by nlinarith
  exact mul_pos (mul_pos (mul_pos hq (Real.exp_pos _)) (Real.rpow_pos_of_pos hd _)) hbracket

#print axioms hasDerivAt_powerKernelDerivative

run_cmd do
  for name in [``positionalPowerEnergy_at_one, ``gapPowerEnergy_adjacent,
      ``hasDerivAt_powerKernel, ``hasDerivAt_powerKernelDerivative, ``powerKernel_curvature_positive] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_POWER_KERNEL_CURVATURE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
