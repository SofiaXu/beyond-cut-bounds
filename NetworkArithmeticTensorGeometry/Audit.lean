import NetworkArithmeticTensorGeometry.Protocol.Influence
import NetworkArithmeticTensorGeometry.Applications
import NetworkArithmeticTensorGeometry.Arithmetic.Sharpness
import NetworkArithmeticTensorGeometry.Arithmetic.SumRate
import NetworkArithmeticTensorGeometry.CATZero
import NetworkArithmeticTensorGeometry.Collectives.TreeReduce
import NetworkArithmeticTensorGeometry.Examples
import NetworkArithmeticTensorGeometry.Protocol.IndexRank
import NetworkArithmeticTensorGeometry.Protocol.Spectral
import NetworkArithmeticTensorGeometry.SumGap
import NetworkArithmeticTensorGeometry.Triangle
import NetworkArithmeticTensorGeometry.FourPoint
import NetworkArithmeticTensorGeometry.FiniteCertificate
import NetworkArithmeticTensorGeometry.K23
import NetworkArithmeticTensorGeometry.K23.RankLoss
import NetworkArithmeticTensorGeometry.K23.RealDivisible
import NetworkArithmeticTensorGeometry.K23.WeightedAsym
import Lean.Util.CollectAxioms

/-! # Trust boundary

Check the complete transitive axiom set of each declaration in imported
research modules, including private declarations and auxiliary proofs.
Also check the imported upstream proof modules. A failure is a build error.
-/

#print axioms OAI.LinearAlgebra.SpectralBooks.Crossing.cutMatrix_rank_le_of_restriction
#print axioms OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutMatrix_rank_product
#print axioms OAI.LinearAlgebra.SpectralBooks.rank_kronecker
#print axioms OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum
#print axioms OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.maskDiagonal_union_restricts_mul
#print axioms OAI.LinearAlgebra.SpectralBooks.SiteTensor.maskDiagonal_log_price
#print axioms OAI.Optimization.LinearProgramming.PrimalDual.optimizationReply_nonempty
#print axioms Matrix.rank_submatrix_le
#print axioms Matrix.exists_submatrix_det_ne_zero
#print axioms Matrix.rank_map
#print axioms NATG.SharedFamily.rank_flatten
#print axioms NATG.Network.tree_exact_cost
#print axioms NATG.Network.asymptoticCost_eq_spectralCost
#print axioms NATG.SharedFamily.rank_two_errors
#print axioms NATG.Network.arithmetic_bounds
#print axioms NATG.SquareGap.single_price_gap
#print axioms NATG.SquareGap.single_price_maximum
#print axioms NATG.Network.asymptoticCost_eq_cutBound_of_card_le_four
#print axioms NATG.Network.cutBound_eq_routingCost_of_card_le_four
#print axioms NATG.Network.singleShot_exact_of_card_le_four
#print axioms NATG.Network.exists_finite_spectral_certificate_independent
#print axioms NATG.Network.spectralCost_eq_sSup_finiteDual
#print axioms NATG.Network.spectralCost_attained_of_price_pos
#print axioms NATG.Network.complementary_slackness
#print axioms NATG.K23.strict_gap
#print axioms NATG.K23.five_point_quantitative
#print axioms NATG.K23.five_point_imbalance_bound
#print axioms NATG.K23.five_point_near_extremizer
#print axioms NATG.K23.five_point_equality_iff
#print axioms NATG.K23.five_point_extremal_metric_rigidity
#print axioms NATG.K23.optimal_single_price_catZero_rigidity
#print axioms NATG.K23.optimal_single_price_spectral_rigidity
#print axioms NATG.K23.LeafCycle.cut_decomposition
#print axioms NATG.K23.LeafCycle.five_point_strong
#print axioms NATG.K23.LeafCycle.five_point
#print axioms NATG.K23.LeafCycle.violates_quadrilateral
#print axioms NATG.K23.LeafCycle.no_spectral_realization
#print axioms NATG.K23.LeafCycle.incomparable
#print axioms NATG.K23.two_error_lower
#print axioms NATG.K23.norm_lower_mixed
#print axioms NATG.K23.two_error_lower_mixed
#print axioms NATG.K23.nonzero_error_with_lift
#print axioms NATG.SharedFamily.nonzero_error_with_lift
#print axioms NATG.K23.arithmetic_bounds
#print axioms NATG.K23.integral_divisible_lower
#print axioms NATG.K23.real_divisible_lower
#print axioms NATG.K23.real_divisible_sum_lower
#print axioms NATG.K23.real_divisible_sum_rate
#print axioms NATG.K23.weighted_five_point_of_segments
#print axioms NATG.K23.weighted_five_point_quantitative
#print axioms NATG.K23.weighted_asymptotic_price_general
#print axioms NATG.K23.weighted_strict_gap
#print axioms NATG.K23.weighted_five_point_fails_of_gt_five_fourths
#print axioms NATG.K23.weighted_asymptotic_gt_book_of_gt_five_fourths
#print axioms NATG.Protocol.restricts_resource
#print axioms NATG.Distribution.exact_blockCost
#print axioms NATG.Separation.index_algebraic_optimal

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for pkgName in [`NetworkArithmeticTensorGeometry, `OAI, `FixedPointTheorems, `Lemmata] do
    let mut mods : Nat := 0
    let mut count : Nat := 0
    for idx in [:env.header.moduleNames.size] do
      let modName := env.header.moduleNames[idx]!
      unless pkgName.isPrefixOf modName do continue
      mods := mods + 1
      for decl in env.header.moduleData[idx]!.constNames do
        let deps ← collectAxioms decl
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unapproved axiom {dep} in {decl} from {modName}"
        count := count + 1
    if count == 0 then throwError "No declarations checked for {pkgName}"
    logInfo m!"Axiom audit of {pkgName} passed for {count} declarations in {mods} modules"
