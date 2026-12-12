import Passage

/-! Transitive axiom dependencies of the public theorems, grouped by source file. -/

-- Passage/Rates.lean
#print axioms Passage.param_uniform
#print axioms Passage.param_strict
#print axioms Passage.param_eq_lower_iff
#print axioms Passage.pair_at_sum
#print axioms Passage.feasible

-- Passage/Bounds.lean
#print axioms Passage.skew_gap
#print axioms Passage.kurt_gap
#print axioms Passage.skew_increasing
#print axioms Passage.kurt_increasing
#print axioms Passage.skew_strict
#print axioms Passage.kurt_strict
#print axioms Passage.vertex_order
#print axioms Passage.optimal
#print axioms Passage.switches

-- Passage/Jets.lean
#print axioms Passage.jet_solution

-- Passage/Branch.lean
#print axioms Passage.disc_zero
#print axioms Passage.root_zero
#print axioms Passage.regular
#print axioms Passage.formulas

-- Passage/Renewal.lean
#print axioms Passage.renewal_quadratic
#print axioms Passage.renewal_iff
#print axioms Passage.renewal_unique
#print axioms Passage.branch_nonneg
#print axioms Passage.renewal_branch

-- Passage/PassageLimit.lean
#print axioms Passage.trunc_error
#print axioms Passage.passage_limit

-- Passage/Envelope.lean
#print axioms Passage.domain
#print axioms Passage.joint_iff
#print axioms Passage.sharp
#print axioms Passage.uniform_switches

-- Passage/Threshold.lean
#print axioms Passage.affinity_thresholds

-- Passage/Theorem.lean
#print axioms Passage.transitions
#print axioms Passage.positive_third
#print axioms Passage.same_image
#print axioms Passage.representative
#print axioms Passage.fixed_affinity

-- Passage/JumpLaw.lean
#print axioms Passage.channel_eval
#print axioms Passage.channel_normalized
#print axioms Passage.Rates.forward
#print axioms Passage.Rates.backward
#print axioms Passage.Rates.q_pos
#print axioms Passage.Rates.q_lt_p
#print axioms Passage.Rates.total_pos
#print axioms Passage.Rates.gap_pos
#print axioms Passage.Rates.scale_pos
#print axioms Passage.Rates.paths_eq_trunc
#print axioms Passage.Rates.scale_identity
#print axioms Passage.Rates.paths_tendsto
#print axioms Passage.Rates.total_mass

-- Passage/Transform.lean
#print axioms Passage.Rates.bias_gt
#print axioms Passage.Rates.variance_bounds
#print axioms Passage.Rates.variance_pos
#print axioms Passage.Rates.paths_near_zero
#print axioms Passage.Rates.logPassage_germ
#print axioms Passage.Rates.cumulant_scale

-- Passage/Physical.lean
#print axioms Passage.Rates.affinity_eq
#print axioms Passage.Rates.affinity_pos
#print axioms Passage.Rates.first_four
#print axioms Passage.Rates.metrics
#print axioms Passage.Rates.threshold_independent
#print axioms Passage.physical_iff
#print axioms Passage.physical_envelopes

-- Passage/Tradeoff.lean
#print axioms Passage.skew_decreasing
#print axioms Passage.kurt_decreasing
#print axioms Passage.frontier
#print axioms Passage.lower_envelopes

-- Passage/Endpoints.lean
#print axioms Passage.endpoint_differences
#print axioms Passage.lower_attainment
#print axioms Passage.cross_decreasing
#print axioms Passage.cross_unique

-- Passage/Identification.lean
#print axioms Passage.reflected_order
#print axioms Passage.joint_injective

-- Passage/Joint.lean
#print axioms Passage.Rates.normalized
#print axioms Passage.physical_joint

-- Passage/Recovery.lean
#print axioms Passage.Rates.bias_of_affinity
#print axioms Passage.Rates.parameter_bounds
#print axioms Passage.Rates.variance_identified
#print axioms Passage.Rates.rescaled_transform
#print axioms Passage.Rates.transform_identified

-- Passage/Examples.lean
#print axioms Passage.log16_margin
#print axioms Passage.log25_margin
#print axioms Passage.skew_witness
#print axioms Passage.kurt_witness
