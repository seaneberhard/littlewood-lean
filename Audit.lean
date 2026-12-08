import Littlewood
import Lean.Util.CollectAxioms

/-
Run with lake env lean Audit.lean. Check every theorem declaration imported from
a Littlewood module, including private lemmas. Named hypotheses in theorem
types remain visible to callers and are not axioms.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name info =>
    match env.getModuleIdxFor? name with
    | none => names
    | some idx =>
      if (info matches .thmInfo _) && env.allImportedModuleNames[idx.toNat]!.getRoot == `Littlewood then
        names.push name
      else names
  if names.isEmpty then throwError "No project declarations found"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  for name in names do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"
      used := used.insert axiomName
  logInfo m!"Checked {names.size} project theorem declarations. Axioms used: {used.toArray.qsort Name.lt}"

#print axioms Littlewood.cyclic_rigidity
#print axioms Littlewood.integral_scaleMass
#print axioms Littlewood.powerInverse_of_reconstruction
#print axioms Littlewood.strongLittlewood_of_reconstruction
#print axioms Littlewood.torus_chord_rigidity
#print axioms Littlewood.exact_minimum_of_gap

#check Littlewood.inverseLittlewood_of_reconstruction
#check Littlewood.strongLittlewood_of_reconstruction
#check Littlewood.exact_minimum_of_gap

#print axioms Littlewood.compress_progressions
#print axioms Littlewood.counterexamples_of_not_reconstruction
#print axioms Littlewood.local_approximation_exists
#print axioms Littlewood.extract_from_local_scales
#print axioms Littlewood.finite_volume_classes
#print axioms Littlewood.controlled_class_sum
#print axioms Littlewood.dilate_separation

#print axioms Littlewood.localized_littlewood
#print axioms BSG_self'
#print axioms Littlewood.primeGreenRuzsa
#print axioms Littlewood.inverseLittlewood
#print axioms Littlewood.strongAsymptotic
#print axioms Littlewood.exactGap_of_positive_diagrams
#print axioms Littlewood.cyclic_bsg_extract
#print axioms Littlewood.thickInverse_of_greenRuzsa
#print axioms Littlewood.first_difference_cutoff
#print axioms Littlewood.class_residual_bound
#print axioms Littlewood.heavy_class_selection
#print axioms Littlewood.eventually_heavy_budget

#print axioms Littlewood.progression_shift_law
#print axioms Littlewood.mixed_fourier_overlap
#print axioms Littlewood.subset_correlation_decay
#print axioms Littlewood.expected_heavy_damping
#print axioms Littlewood.shifts_for_counterexamples
#print axioms Littlewood.simultaneous_pair_selection
#print axioms Littlewood.dense_arc_endpoints

#print axioms Littlewood.linfty_half_line_localization
#print axioms Littlewood.different_class_prefix_decay
#print axioms Littlewood.remainder_prefix_bound
#print axioms Littlewood.extract_from_local_scales_with_bounds
#print axioms Littlewood.boolean_progression_sum
#print axioms Littlewood.integer_small_support_shift_energy
#print axioms Littlewood.approximate_periods

#print axioms Littlewood.random_single_period
#print axioms Littlewood.smallDifferencesInverse_of_deterministic
#print axioms Littlewood.one_direction_sampling
#print axioms Littlewood.simultaneous_quantization
#print axioms Littlewood.window_oscillation
#print axioms Littlewood.rounded_progression_groups
#print axioms Littlewood.block_modulus
#print axioms Littlewood.exceptional_block_cover
#print axioms Littlewood.extend_block_labels
#print axioms Littlewood.rounded_reconstruction
#print axioms Littlewood.deterministic_integer_inverse
#print axioms Littlewood.independent_integer_differences
#print axioms Littlewood.smallDifferencesInverse_proved
#print axioms Littlewood.counterexample_shift_laws
#print axioms Littlewood.classPiece_split
#print axioms Littlewood.heavy_classes_at_log_scale
#print axioms Littlewood.reconstruction_partition
#print axioms Littlewood.ReconstructionPartition.vanishing_light_shifts
#print axioms Littlewood.counterexample_windows
#print axioms Littlewood.reconstruction_of_greenRuzsa
#print axioms Littlewood.powerInverse_of_greenRuzsa
#print axioms Littlewood.inverseLittlewood_of_greenRuzsa
#print axioms Littlewood.strongLittlewood_of_greenRuzsa
#print axioms Littlewood.inverse_power_bound
#print axioms Littlewood.progression_window_comparison
#print axioms Littlewood.linked_class_modulus
#print axioms Littlewood.two_frequency_integral
#print axioms Littlewood.progression_pair_overlap
#print axioms Littlewood.separation_penalty_integral
#print axioms Littlewood.support_card_cover
#print axioms Littlewood.linked_pair_loss
#print axioms Littlewood.add_class_windows
#print axioms Littlewood.distinguished_class_lower
#print axioms Littlewood.progression_lower_of_linked_windows
#print axioms Littlewood.strongLittlewood_of_linked
#print axioms Littlewood.cyclic_endpoint_mean
#print axioms Littlewood.dirichlet_half_arc
#print axioms Littlewood.single_linked_window_lower
#print axioms Littlewood.progression_sharp_lower
#print axioms Littlewood.strongLittlewood_of_multiple
#print axioms Littlewood.progression_log_asymptotic
#print axioms Littlewood.inverse_boolean_approximation
#print axioms Littlewood.inverse_dense_progression
#print axioms Littlewood.separated_frequency_average
#print axioms Littlewood.refine_common_step
#print axioms Littlewood.residue_window_projection
#print axioms Littlewood.fibre_window_le
#print axioms Littlewood.strongLittlewood_of_intervals
#print axioms Littlewood.surviving_jumps
#print axioms Littlewood.interval_scale_lower
#print axioms Littlewood.intervalWindowLower_proved
#print axioms Littlewood.strongAsymptotic_of_primeGreenRuzsa
#print axioms Littlewood.generalReconstruction_of_primeGreenRuzsa
#print axioms Littlewood.progression_lower_proved
#print axioms Littlewood.sharp_additive_lower
#print axioms Littlewood.strong_additive_of_primeGreenRuzsa
#print axioms Littlewood.inverse_colour_discrepancy
#print axioms Littlewood.dirichlet_fixed_shift
#print axioms Littlewood.dirichlet_length_difference
#print axioms Littlewood.excess_reconstruction
#print axioms Littlewood.near_minimizer_exact
#print axioms Littlewood.exact_gap_reduction
#print axioms Littlewood.small_norm_discrepancy_optimal
#print axioms Littlewood.cyclic_three_endpoint_gap
#print axioms Littlewood.rigid_residue_interval
#print axioms Littlewood.grouped_scale_dichotomy
#print axioms Littlewood.residuePrefix_move_energy
#print axioms Littlewood.common_step_cluster_dichotomy
#print axioms Littlewood.residue_spectrum_comparison
#print axioms Littlewood.distance_le_modulated_error
#print axioms Littlewood.strongStability_of_progressionStability
#print axioms Littlewood.single_progression_of_strongStability
#print axioms Littlewood.stable_grid_scale
#print axioms Littlewood.stable_linked_window_proved
#print axioms Littlewood.stableProgressionLower_proved
#print axioms Littlewood.strongStability_of_primeGreenRuzsa
#print axioms Littlewood.near_minimizer_single_progression
#print axioms Littlewood.exact_gap_bounded_defects
#print axioms Littlewood.defect_sequence_of_no_gap
#print axioms Littlewood.subsequential_torus_law
#print axioms Littlewood.normIncrement_weak_limit
#print axioms Littlewood.DefectSequence.limit_excess
#print axioms Littlewood.off_lattice_orthogonality
#print axioms Littlewood.projected_norm_gain
#print axioms Littlewood.resonant_excess_le
#print axioms Littlewood.DefectSequence.resonant_diagram
#print axioms Littlewood.DefectSequence.diagram_energy
#print axioms Littlewood.nonpositive_diagram_of_no_gap
#print axioms Littlewood.integrated_kernel_difference
#print axioms Littlewood.Diagrams.Diagram.layer_energy
#print axioms Littlewood.Diagrams.Diagram.interval_evaluation
#print axioms Littlewood.Diagrams.Diagram.interval_energy_zero
#print axioms Littlewood.DefectSequence.off_lattice_of_interval
#print axioms Littlewood.weighted_alignment
#print axioms Littlewood.chord_product
#print axioms Littlewood.two_coefficient_test
#print axioms Littlewood.DefectSequence.noninterval_limit
#print axioms Littlewood.exact_gap_of_diagram_positivity
#print axioms Littlewood.Diagrams.Diagram.wide_of_not_simple
#print axioms Littlewood.Diagrams.uniform_diagram_gap
#print axioms Littlewood.Diagrams.exact_gap_of_scale_bounds
#print axioms Littlewood.geometricMean_add
#print axioms Littlewood.log_chord_integrable_mean
#print axioms Littlewood.polynomial_log_mean
#print axioms Littlewood.laurent_extreme_coefficients
#print axioms Littlewood.integer_laurent_mahler
#print axioms Littlewood.twoTerm_geometric_mean
#print axioms Littlewood.twoTerm_sqrt_plus_minus
#print axioms Littlewood.log_twoTerm_log_deriv
#print axioms Littlewood.monotone_twoTermSlope
#print axioms Littlewood.Diagrams.Quadrature.mean_inv_affine_chord
#print axioms Littlewood.Diagrams.annular_quartic_bound
#print axioms Littlewood.Diagrams.paired_node_sum
#print axioms Littlewood.Diagrams.Quadrature.test_quartic_quadrature
#print axioms Littlewood.Diagrams.Quadrature.slice_mean
#print axioms Littlewood.Diagrams.Quadrature.geometric_mean_quadrature
#print axioms Littlewood.Diagrams.Quadrature.eight_node_margins
#print axioms Littlewood.reflected_endpoint_bound
#print axioms Littlewood.reflected_root_bound
#print axioms Littlewood.mahler_endpoint_estimate
#print axioms Littlewood.mahler_endpoint_remainder

#print axioms Littlewood.Diagrams.Diagram.mahler_bound
#print axioms Littlewood.Diagrams.Diagram.bisection_at_scale
#print axioms Littlewood.Diagrams.Diagram.tail_bisection
#print axioms Littlewood.Diagrams.Diagram.band_margin_of_thresholds
#print axioms Littlewood.Diagrams.pure_row_gain
#print axioms Littlewood.Diagrams.mixed_row_gain
#print axioms Littlewood.Diagrams.Diagram.tangent_bound
#print axioms Littlewood.Diagrams.Diagram.exposed_edge
#print axioms Littlewood.Diagrams.primitive_coordinates
#print axioms Littlewood.Diagrams.Diagram.edgeTransfer_formula
#check Littlewood.Diagrams.exact_gap_of_band_thresholds
#print axioms Littlewood.Diagrams.exact_gap_of_band_thresholds
#print axioms Littlewood.Diagrams.Diagram.low_mahler_bound
#print axioms Littlewood.Diagrams.Diagram.low_of_large_mahler
#print axioms Littlewood.Diagrams.uniform_gap_of_remaining_estimates
#check Littlewood.Diagrams.exact_gap_of_remaining_estimates
#print axioms Littlewood.Diagrams.exact_gap_of_remaining_estimates
#print axioms Littlewood.Diagrams.Diagram.edgeTransfer_eval

#print axioms Littlewood.Diagrams.Diagram.wide_edge_comparison
#print axioms Littlewood.Diagrams.FaceComparison.positive_floor
#print axioms Littlewood.Diagrams.FaceComparison.mahler_floor
#print axioms Littlewood.Diagrams.FaceComparison.mixed_low
#print axioms Littlewood.Diagrams.FaceComparison.spread_bounds
#print axioms Littlewood.Diagrams.FaceComparison.chord_band
#print axioms Littlewood.Diagrams.Diagram.band_two_scales
#print axioms Littlewood.Diagrams.Diagram.band_mahler_cutoffs
#check Littlewood.exactGap_of_remaining_faces
#print axioms Littlewood.exactGap_of_remaining_faces

#print axioms Littlewood.Diagrams.pencil_interior_estimate
#print axioms Littlewood.Diagrams.SignedFace.model_alternative
#print axioms Littlewood.Diagrams.Diagram.wide_model_floors
#print axioms Littlewood.Diagrams.wide_low_of_equal_chord
#print axioms Littlewood.Diagrams.FaceComparison.interior_band
#print axioms Littlewood.Diagrams.Diagram.wide_band_of_auxiliary
#check Littlewood.exactGap_of_model_estimates
#print axioms Littlewood.exactGap_of_model_estimates

#print axioms Littlewood.Diagrams.equalChordLowEstimate_proved
#print axioms Littlewood.Diagrams.Diagram.wide_low_bound
#print axioms Littlewood.Diagrams.wideLowBound_proved
#print axioms Littlewood.Diagrams.Diagram.wide_auxiliary_scales
#print axioms Littlewood.Diagrams.Diagram.interval_auxiliary_scales
#check Littlewood.exactGap_of_simple_rays
#print axioms Littlewood.exactGap_of_simple_rays

#print axioms Littlewood.Diagrams.dyadic_induction_nonwide
#check Littlewood.exactGap_of_nonwide_tail
#print axioms Littlewood.exactGap_of_nonwide_tail

#print axioms Littlewood.Diagrams.Diagram.nonwide_strip
#print axioms Littlewood.Diagrams.Diagram.strip_presentation
#print axioms Littlewood.Diagrams.Diagram.nonwide_auxiliary_scales
#print axioms Littlewood.Diagrams.auxiliaryScaleBounds_proved
#print axioms Littlewood.Diagrams.Diagram.wide_band_margin
#print axioms Littlewood.Diagrams.wideBisectionBound_proved
#print axioms Littlewood.Diagrams.Diagram.single_scale_bounds
#print axioms Littlewood.Diagrams.SimpleRay.chord_weighted_excess
#print axioms Littlewood.Diagrams.Diagram.simple_ray_energy
#print axioms Littlewood.Diagrams.Diagram.nonwide_low_bound
#print axioms Littlewood.Diagrams.Diagram.noninterval_low_bound
#print axioms Littlewood.Diagrams.uniform_gap_of_nonwide_tail

#print axioms Littlewood.InverseLayer.Series.coefficient_layer
#print axioms Littlewood.InverseLayer.Series.integrated_lower
#print axioms Littlewood.InverseLayer.Series.weighted_coefficients_le_excess
#print axioms Littlewood.InverseLayer.Series.tail_lower
#print axioms Littlewood.Diagrams.Diagram.simple_ray_energy_gap
#print axioms Littlewood.Diagrams.Diagram.simple_ray_tail_bound
#print axioms Littlewood.Diagrams.simpleRayBounds_proved
#print axioms Littlewood.Diagrams.Diagram.noninterval_energy_gap
#print axioms Littlewood.Diagrams.Diagram.energy_rigidity
#check Littlewood.exactGap
#print axioms Littlewood.exactGap
#check Littlewood.exactMinimum
#print axioms Littlewood.exactMinimum
