import NetworkArithmeticTensorGeometry

/- Read-only queries for the six certXiv claims, in the order of the
   manuscript's verification index. No theorem is introduced here. -/

-- spectral-cost
#check NATG.Network.asymptoticCost_eq_spectralCost
#print axioms NATG.Network.asymptoticCost_eq_spectralCost

-- four-site-routing
#check NATG.Network.singleShot_exact_of_card_le_four
#print axioms NATG.Network.singleShot_exact_of_card_le_four

-- five-site-cost
#check NATG.K23.asymptotic_price
#print axioms NATG.K23.asymptotic_price

-- four-way-separation
#check NATG.K23.strict_gap
#print axioms NATG.K23.strict_gap

-- real-divisible
#check NATG.K23.real_divisible_lower
#print axioms NATG.K23.real_divisible_lower

-- ordinary-sum
#check NATG.K23.real_divisible_sum_lower
#print axioms NATG.K23.real_divisible_sum_lower

-- The two ways to control the relative error in Theorem 2.16(iv).
#print NATG.SharedFamily.StableApprox
#check NATG.Network.stable_cost_rate
#check NATG.Network.bounded_error_cost_rate

-- Geometric necessity, existence and local consequences.
#check NATG.SpectralPoint.catZero_realization
#check OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
#check OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.catZero
#check OAI.LinearAlgebra.SpectralBooks.exists_planarBook_prices_of_plane
#check NATG.K23.book_exists
#check NATG.K23.certificate_of_book
#check NATG.K23.five_point_extremal_metric_rigidity
#check NATG.K23.weighted_asymptotic_price_general

-- Arithmetic inputs and the quantifier order for the mesh limit.
#check NATG.robustPrice
#print NATG.Lift
#print NATG.PriceTransfer
#check NATG.PriceTransfer.protect
#check NATG.PriceTransfer.pair
#print NATG.K23.GridBound
#print NATG.K23.Qualified
#check NATG.K23.grid_bound
#check NATG.K23.grid_pair
#check NATG.K23.qualified_grid_limit
#check NATG.K23.grid_tip_distance
#check NATG.K23.grid_cost_lower
#check NATG.K23.grid_cost_sum_lower
#check NATG.K23.lift_of_divisible_sum
#check NATG.K23.nonempty_of_divisible_sum

-- Separate attainment, midpoint loss, its rate consequence and the optimal coefficient.
#check NATG.K23.hilbert_maximum
#print axioms NATG.K23.hilbert_maximum
#check NATG.K23.midpoint_loss_lt_four
#print axioms NATG.K23.midpoint_loss_lt_four
#check NATG.K23.real_divisible_sum_rate_of_loss
#print NATG.K23.sumLossCoefficients
#check NATG.K23.sum_loss_lower
#print axioms NATG.K23.sum_loss_lower
#check NATG.K23.sum_loss_bounds
#print axioms NATG.K23.sum_loss_bounds
