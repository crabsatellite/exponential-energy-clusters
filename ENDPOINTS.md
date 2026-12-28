# Manuscript endpoints

Configurations are ordered n-point tuples on [0,T], n>=2 and T>0, allowing
repeated points. The energy sums exp(-(x_j-x_i)^q) over i<j, with no diagonal
or extra normalization. Internal N=n-1 and zero-based index j represents
manuscript level j+1. All declarations below are in
ExponentialEnergyKernel.GeneralGap and are imported by WholePaperKernelRoot.

| Manuscript result | Proved consuming declaration |
| --- | --- |
| Theorem 2.1: unique critical minimizer, actual multiplicities, scalar equation, positions and energy, including the all-endpoint case | exact_configuration_paper; exact_configuration_with_interval_coverage |
| Corollary 2.2: floor((n+1)/3) points at each unit-interval endpoint | unit_interval_one_third_paper |
| Theorem 3.1: finite-size energy correction, true Wasserstein estimate and probability-measure convergence, fixed T | finite_size_paper; finite_size_original_positive_family |
| Theorem 4.1: subcritical uniqueness/no collisions, convergence and log(Lambda/(j(j-1))) collision rates on both endpoint clusters | collision_rates_paper; collision_rates_with_literal_Lambda |
| Proposition 4.2: common prefactor and original one-based level scales away from thresholds | prefactor_paper; prefactor_original_level_scales |
| Theorem 5.1: threshold outer scale m(n-1)/((2m-1)(n+1)) times (1-q)log(1/(1-q)), with positive inner rates | critical_outer_paper |
| Theorem 6.1: one eta>0 before all nearby q>1, unique global minimum, unchanged endpoint index sets, simple symmetric analytic interiors | persistence_paper |

The all-endpoint, empty-interior, n=2 and exact-threshold cases remain in scope.
The source question in Emmerich arXiv:2603.28179v2 Appendix A.3 is addressed
at T=1. Conjectures A.1/A.2, the global-q phase diagram and joint n/q limits
are outside this article's scope.
