import ExponentialEnergyKernel.ExactConfigurationPaper
import ExponentialEnergyKernel.UnitIntervalPaper
import ExponentialEnergyKernel.FiniteSizePaper
import ExponentialEnergyKernel.FiniteSizeOriginalScope
import ExponentialEnergyKernel.CollisionRatesPaper
import ExponentialEnergyKernel.PrefactorPaper
import ExponentialEnergyKernel.CriticalOuterPaper
import ExponentialEnergyKernel.PersistencePaper

namespace ExponentialEnergyKernel.GeneralGap

-- Unified import and transitive axiom contract for all seven manuscript rows.
-- Source correspondence and hostile acceptance are separate required audits.
#check exact_configuration_paper
#check exact_configuration_with_interval_coverage
#check unit_interval_one_third_paper
#check finite_size_paper
#check finite_size_original_positive_family
#check collision_rates_paper
#check collision_rates_with_literal_Lambda
#check prefactor_paper
#check prefactor_original_level_scales
#check critical_outer_paper
#check persistence_paper

#print axioms exact_configuration_paper
#print axioms exact_configuration_with_interval_coverage
#print axioms unit_interval_one_third_paper
#print axioms finite_size_paper
#print axioms finite_size_original_positive_family
#print axioms collision_rates_paper
#print axioms collision_rates_with_literal_Lambda
#print axioms prefactor_paper
#print axioms prefactor_original_level_scales
#print axioms critical_outer_paper
#print axioms persistence_paper

run_cmd do
  for name in [``exact_configuration_paper, ``exact_configuration_with_interval_coverage,
      ``unit_interval_one_third_paper, ``finite_size_paper, ``finite_size_original_positive_family,
      ``collision_rates_paper,
      ``collision_rates_with_literal_Lambda, ``prefactor_paper, ``prefactor_original_level_scales,
      ``critical_outer_paper, ``persistence_paper] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "WHOLE_PAPER_SEVEN_ROWS_KERNEL_ROOT=true ALLOWED_AXIOM_AUDIT_OK=true"

end ExponentialEnergyKernel.GeneralGap
