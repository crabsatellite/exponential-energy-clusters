import ExponentialEnergyKernel.SourceExpComposedExpansion

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal source balance algebra: residual, endpoint, composite exponential and force errors combine without changing signs. -/
theorem critical_balance_absorption {a t F l E eps : ℝ} {D r C0 C1 C2 C3 : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (heps : 0 ≤ eps) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hbal : |F+l-r*E| ≤ C0*eps)
    (hres : |F-D*a| ≤ C1*a^2)
    (hl : |l-r*(1-a)| ≤ C2*a^2)
    (hcomp : |E-(1+t-a)| ≤ C3*(a^2+t^2))
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) :
    |D*a-r*t| ≤ (C0+C1+C2+r*C3+1)*(eps+a^2+t^2) := by
  have hid : D*a-r*t = (D*a-F)+(F+l-r*E)+r*(E-(1+t-a))+(r*(1-a)-l) := by ring
  have htri := abs_add_le (D*a-F) ((F+l-r*E)+r*(E-(1+t-a))+(r*(1-a)-l))
  have htri2 := abs_add_le (F+l-r*E) (r*(E-(1+t-a))+(r*(1-a)-l))
  have htri3 := abs_add_le (r*(E-(1+t-a))) (r*(1-a)-l)
  have hR : |r*(E-(1+t-a))| ≤ r*C3*(a^2+t^2) := by
    calc
      _ = r*|E-(1+t-a)| := by rw [abs_mul,abs_of_nonneg hr]
      _ ≤ r*C3*(a^2+t^2) := by
        have hh := mul_le_mul_of_nonneg_left hcomp hr
        simpa [mul_assoc] using hh
  have hres' : |D*a-F| ≤ C1*a^2 := by simpa only [abs_sub_comm] using hres
  have hl' : |r*(1-a)-l| ≤ C2*a^2 := by simpa only [abs_sub_comm] using hl
  rw [hid]
  have h23 : |r*(E-(1+t-a))+(r*(1-a)-l)| ≤
      |r*(E-(1+t-a))|+|r*(1-a)-l| := abs_add_le _ _
  have h2' : |F+l-r*E+(r*(E-(1+t-a))+(r*(1-a)-l))| ≤
      |F+l-r*E|+|r*(E-(1+t-a))+(r*(1-a)-l)| := abs_add_le _ _
  have h2'' : |F+l-r*E+(r*(E-(1+t-a))+(r*(1-a)-l))| ≤
      |F+l-r*E|+|r*(E-(1+t-a))|+|r*(1-a)-l| := by
    calc
      _ ≤ |F+l-r*E|+|r*(E-(1+t-a))+(r*(1-a)-l)| := h2'
      _ ≤ |F+l-r*E|+(|r*(E-(1+t-a))|+|r*(1-a)-l|) := add_le_add le_rfl h23
      _ = _ := by ring
  have hboundExpanded : |D*a-r*t| ≤
      (C0+C1+C2+r*C3+1)*(eps+a^2+t^2) := by
        rw [hid]
        calc
          _ ≤ |D*a-F|+|F+l-r*E+(r*(E-(1+t-a))+(r*(1-a)-l))| := by
            have hh := abs_add_le (D*a-F) (F+l-r*E+(r*(E-(1+t-a))+(r*(1-a)-l)))
            convert hh using 1 <;> ring
          _ ≤ |D*a-F|+|F+l-r*E|+|r*(E-(1+t-a))|+|r*(1-a)-l| := by
            calc
              _ ≤ |D*a-F|+(|F+l-r*E|+|r*(E-(1+t-a))|+|r*(1-a)-l|) :=
                add_le_add le_rfl h2''
              _ = _ := by ring
          _ ≤ C1*a^2+(C0*eps+r*C3*(a^2+t^2)+C2*a^2) := by
            have hh := add_le_add hres' (add_le_add (add_le_add hbal hR) hl')
            simpa only [add_assoc,add_left_comm,add_comm] using hh
          _ ≤ (C0+C1+C2+r*C3+1)*(eps+a^2+t^2) := by
            let S : ℝ := eps+a^2+t^2
            have hS : 0 ≤ S := by dsimp [S]; positivity
            have heS : eps ≤ S := by dsimp [S]; nlinarith [sq_nonneg a,sq_nonneg t]
            have haS : a^2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg t]
            have htS : t^2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg a]
            have hats : a^2+t^2 ≤ S := by dsimp [S]; nlinarith [heps,sq_nonneg a,sq_nonneg t]
            have h0 := mul_le_mul_of_nonneg_left heS hC0
            have h1 := mul_le_mul_of_nonneg_left haS hC1
            have h2 := mul_le_mul_of_nonneg_left haS hC2
            have h3 := mul_le_mul_of_nonneg_left hats (mul_nonneg hr hC3)
            nlinarith
  rw [← hid]
  exact hboundExpanded

#print axioms critical_balance_absorption

run_cmd do
  for name in [``critical_balance_absorption] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_BALANCE_ABSORPTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
