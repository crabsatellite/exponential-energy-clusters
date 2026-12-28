import ExponentialEnergyKernel.GeneralThresholdOrder

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The source's admissible intervals cover every length above the final finite threshold. -/
theorem threshold_intervals_cover (n : ℕ) (hn : 3 ≤ n) {T : ℝ}
    (hfinal : lengthThreshold n ((n-1)/2) < (T : WithTop ℝ)) :
    ∃! m : ℕ, 0 < m ∧ m ≤ (n-1)/2 ∧
      lengthThreshold n m < (T : WithTop ℝ) ∧
      (T : WithTop ℝ) ≤ lengthThreshold n (m-1) := by
  classical
  let M := (n-1)/2
  have hM : 0 < M := by dsimp [M]; omega
  let C : Finset ℕ := (Finset.range (M+1)).filter fun k =>
    0 < k ∧ lengthThreshold n k < (T : WithTop ℝ)
  have hMC : M ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), hM, hfinal⟩
  have hC : C.Nonempty := ⟨M, hMC⟩
  let m := C.min' hC
  have hmC : m ∈ C := Finset.min'_mem C hC
  obtain ⟨hmrange, hmpos, hmlower⟩ := Finset.mem_filter.mp hmC
  have hmle : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hmrange)
  have hmupper : (T : WithTop ℝ) ≤ lengthThreshold n (m-1) := by
    by_cases hmone : m = 1
    · simp [hmone, lengthThreshold]
    · have hm2 : 2 ≤ m := by omega
      by_contra hnot
      have hprevlower : lengthThreshold n (m-1) < (T : WithTop ℝ) := lt_of_not_ge hnot
      have hprevC : m-1 ∈ C := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by omega), by omega, hprevlower⟩
      have hcontr : m ≤ m-1 := Finset.min'_le C (m-1) hprevC
      omega
  have hmr : 2*m+1 ≤ n := by dsimp [M] at hmle; omega
  refine ⟨m, ⟨hmpos, hmle, hmlower, hmupper⟩, ?_⟩
  intro k hk
  have hkr : 2*k+1 ≤ n := by omega
  exact (length_interval_multiplicity_unique n hmpos hk.1 hmr hkr
    hmlower hmupper hk.2.2.1 hk.2.2.2).symm

theorem odd_final_threshold_zero (m : ℕ) (hm : 0 < m) : lengthThreshold (2*m+1) m = (0 : WithTop ℝ) := by
  have hmne := ne_of_gt hm
  simp only [lengthThreshold, if_neg hmne]
  have hc : ((2*m+1 : ℕ) : ℝ)-2*(m : ℝ)-1 = 0 := by push_cast; ring
  simp [finiteLengthThreshold, hc]

/-- On odd n the final threshold is zero, so every positive length has exactly one source interval. -/
theorem odd_threshold_intervals_cover (m : ℕ) (hm : 0 < m) {T : ℝ} (hT : 0 < T) :
    ∃! k : ℕ, 0 < k ∧ k ≤ m ∧
      lengthThreshold (2*m+1) k < (T : WithTop ℝ) ∧
      (T : WithTop ℝ) ≤ lengthThreshold (2*m+1) (k-1) := by
  have hn : 3 ≤ 2*m+1 := by omega
  have hlast : (2*m+1-1)/2 = m := by omega
  have hfinal : lengthThreshold (2*m+1) ((2*m+1-1)/2) < (T : WithTop ℝ) := by
    rw [hlast, odd_final_threshold_zero m hm]
    exact_mod_cast hT
  have h := threshold_intervals_cover (2*m+1) hn hfinal
  simpa only [hlast] using h

#print axioms threshold_intervals_cover
#print axioms odd_threshold_intervals_cover

run_cmd do
  for name in [``threshold_intervals_cover, ``odd_threshold_intervals_cover] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
