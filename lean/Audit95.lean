import Main95

namespace RankThree95
example :
  ∀ n : ℕ, 10000 ≤ n →
    (∀ F : Family n, Eligible F → minimum95 n ≤ weight F) ∧
    (∀ F : Family n, (Eligible F ∧ weight F = minimum95 n) ↔
      ∃ s r p : ℤ, winner n s r p ∧ row F s r p) ∧
    (∀ s r p : ℤ, winner n s r p → ∃ F : Family n, row F s r p) ∧
    (∀ s r p u v w : ℤ, winner n s r p → winner n u v w →
      ∀ F G : Family n, row F s r p → row G u v w →
      (Relabel F G ↔ (s = u ∧ r = v ∧ p = w))) := exact95

#check @RankThree95.Family
#print axioms RankThree95.Family
#check @RankThree95.Eligible
#print axioms RankThree95.Eligible
#check @RankThree95.tri
#print axioms RankThree95.tri
#check @RankThree95.covered
#print axioms RankThree95.covered
#check @RankThree95.fromGraph
#print axioms RankThree95.fromGraph
#check @RankThree95.charge
#print axioms RankThree95.charge
#check @RankThree95.doubleHigh
#print axioms RankThree95.doubleHigh
#check @RankThree95.margin
#print axioms RankThree95.margin
#check @RankThree95.lead
#print axioms RankThree95.lead
#check @RankThree95.remCost
#print axioms RankThree95.remCost
#check @RankThree95.score
#print axioms RankThree95.score
#check @RankThree95.expansion
#print axioms RankThree95.expansion
#check @RankThree95.remainder
#print axioms RankThree95.remainder
#check @RankThree95.far
#print axioms RankThree95.far
#check @RankThree95.near
#print axioms RankThree95.near
#check @RankThree95.best
#print axioms RankThree95.best
#check @RankThree95.winner
#print axioms RankThree95.winner
#check @RankThree95.classify
#print axioms RankThree95.classify
#check @RankThree95.weight
#print axioms RankThree95.weight
#check @RankThree95.Bval
#print axioms RankThree95.Bval
#check @RankThree95.minimum95
#print axioms RankThree95.minimum95
#check @RankThree95.incidence
#print axioms RankThree95.incidence
#check @RankThree95.inside
#print axioms RankThree95.inside
#check @RankThree95.cross
#print axioms RankThree95.cross
#check @RankThree95.row
#print axioms RankThree95.row
#check @RankThree95.Relabel
#print axioms RankThree95.Relabel
#check @RankThree95.Exact95
#print axioms RankThree95.Exact95
#check @RankThree95.oneSide
#print axioms RankThree95.oneSide
#check @RankThree95.highSurplus
#print axioms RankThree95.highSurplus
#check @RankThree95.rigidity
#print axioms RankThree95.rigidity
#check @RankThree95.mem_tri_iff
#print axioms RankThree95.mem_tri_iff
#check @RankThree95.mem_fromGraph_iff
#print axioms RankThree95.mem_fromGraph_iff
#check @RankThree95.eligible_empty_singleton
#print axioms RankThree95.eligible_empty_singleton
#check @RankThree95.graph_zero_obstruction
#print axioms RankThree95.graph_zero_obstruction
#check @RankThree95.Eligible.to_graph
#print axioms RankThree95.Eligible.to_graph
#check @RankThree95.covered.eligible
#print axioms RankThree95.covered.eligible
#check @RankThree95.eligible_iff_graph
#print axioms RankThree95.eligible_iff_graph
#check @RankThree95.eligible_zero_iff
#print axioms RankThree95.eligible_zero_iff
#check @RankThree95.eligible_iff_graph_all
#print axioms RankThree95.eligible_iff_graph_all
#check @RankThree95.inside.adjoin_pair
#print axioms RankThree95.inside.adjoin_pair
#check @RankThree95.inside_path
#print axioms RankThree95.inside_path
#check @RankThree95.exists_inside
#print axioms RankThree95.exists_inside
#check @RankThree95.exists_row_of_sizes
#print axioms RankThree95.exists_row_of_sizes
#check @RankThree95.winner_exists_row
#print axioms RankThree95.winner_exists_row
#check @RankThree95.IsMaxCut
#print axioms RankThree95.IsMaxCut
#check @RankThree95.exists_maxCut
#print axioms RankThree95.exists_maxCut
#check @RankThree95.cross_swap
#print axioms RankThree95.cross_swap
#check @RankThree95.IsMaxCut.symm
#print axioms RankThree95.IsMaxCut.symm
#check @RankThree95.mem_cross_iff
#print axioms RankThree95.mem_cross_iff
#check @RankThree95.cross_unique
#print axioms RankThree95.cross_unique
#check @RankThree95.card_cross
#print axioms RankThree95.card_cross
#check @RankThree95.incidence_cross
#print axioms RankThree95.incidence_cross
#check @RankThree95.incidence_split
#print axioms RankThree95.incidence_split
#check @RankThree95.IsMaxCut.move
#print axioms RankThree95.IsMaxCut.move
#check @RankThree95.IsMaxCut.cap
#print axioms RankThree95.IsMaxCut.cap
#check @RankThree95.cut_identity
#print axioms RankThree95.cut_identity
#check @RankThree95.IsMaxCut.cap_right
#print axioms RankThree95.IsMaxCut.cap_right
#check @RankThree95.IsMaxCut.defect_le
#print axioms RankThree95.IsMaxCut.defect_le
#check @RankThree95.imbalance
#print axioms RankThree95.imbalance
#check @RankThree95.cut_balance
#print axioms RankThree95.cut_balance
#check @RankThree95.singles
#print axioms RankThree95.singles
#check @RankThree95.neighbors
#print axioms RankThree95.neighbors
#check @RankThree95.uniform_incidence_sum
#print axioms RankThree95.uniform_incidence_sum
#check @RankThree95.singles_incidence_sum
#print axioms RankThree95.singles_incidence_sum
#check @RankThree95.card_neighbors
#print axioms RankThree95.card_neighbors
#check @RankThree95.pair_in_triple
#print axioms RankThree95.pair_in_triple
#check @RankThree95.pivot_pair
#print axioms RankThree95.pivot_pair
#check @RankThree95.pivot_missing
#print axioms RankThree95.pivot_missing
#check @RankThree95.IsMaxCut.pivot
#print axioms RankThree95.IsMaxCut.pivot
#check @RankThree95.weight_uniform
#print axioms RankThree95.weight_uniform
#check @RankThree95.weight_fromGraph
#print axioms RankThree95.weight_fromGraph
#check @RankThree95.cast_choose_three95
#print axioms RankThree95.cast_choose_three95
#check @RankThree95.eightE
#print axioms RankThree95.eightE
#check @RankThree95.denom95
#print axioms RankThree95.denom95
#check @RankThree95.denom95_pos
#print axioms RankThree95.denom95_pos
#check @RankThree95.weight_eightE
#print axioms RankThree95.weight_eightE
#check @RankThree95.minimum_eightE
#print axioms RankThree95.minimum_eightE
#check @RankThree95.weight_difference
#print axioms RankThree95.weight_difference
#check @RankThree95.minimum_le_weight_iff
#print axioms RankThree95.minimum_le_weight_iff
#check @RankThree95.weight_le_minimum_iff
#print axioms RankThree95.weight_le_minimum_iff
#check @RankThree95.weight_eq_minimum_iff
#print axioms RankThree95.weight_eq_minimum_iff
#check @RankThree95.neg_Bval_eq_best
#print axioms RankThree95.neg_Bval_eq_best
#check @RankThree95.eightE_competitor
#print axioms RankThree95.eightE_competitor
#check @RankThree95.weight_no_remaining
#print axioms RankThree95.weight_no_remaining
#check @RankThree95.weight_contains_empty
#print axioms RankThree95.weight_contains_empty
#check @RankThree95.minimum95_lt_half
#print axioms RankThree95.minimum95_lt_half
#check @RankThree95.eightE_template
#print axioms RankThree95.eightE_template
#check @RankThree95.weight_template
#print axioms RankThree95.weight_template
#check @RankThree95.sum_filter_swap95
#print axioms RankThree95.sum_filter_swap95
#check @RankThree95.sum_incidence_uniform
#print axioms RankThree95.sum_incidence_uniform
#check @RankThree95.sum_incidence_edges
#print axioms RankThree95.sum_incidence_edges
#check @RankThree95.induced_filter95
#print axioms RankThree95.induced_filter95
#check @RankThree95.sum_induced_edges95
#print axioms RankThree95.sum_induced_edges95
#check @RankThree95.edge_pair_count95
#print axioms RankThree95.edge_pair_count95
#check @RankThree95.sum_wedges95
#print axioms RankThree95.sum_wedges95
#check @RankThree95.sum_incidence_sq95
#print axioms RankThree95.sum_incidence_sq95
#check @RankThree95.triple_identity95
#print axioms RankThree95.triple_identity95
#check @RankThree95.oneEdgeTriples
#print axioms RankThree95.oneEdgeTriples
#check @RankThree95.oneEdge_identity
#print axioms RankThree95.oneEdge_identity
#check @RankThree95.sum_oneEdge_incidence
#print axioms RankThree95.sum_oneEdge_incidence
#check @RankThree95.cut_edge_count
#print axioms RankThree95.cut_edge_count
#check @RankThree95.sum_edge_cost95
#print axioms RankThree95.sum_edge_cost95
#check @RankThree95.missing_opp_le95
#print axioms RankThree95.missing_opp_le95
#check @RankThree95.good_ext95
#print axioms RankThree95.good_ext95
#check @RankThree95.edge_triangles_le95
#print axioms RankThree95.edge_triangles_le95
#check @RankThree95.side_triangles_le95
#print axioms RankThree95.side_triangles_le95
#check @RankThree95.internalTriangles95
#print axioms RankThree95.internalTriangles95
#check @RankThree95.cut_triangles_strong
#print axioms RankThree95.cut_triangles_strong
#check @RankThree95.cut_triangles_le
#print axioms RankThree95.cut_triangles_le
#check @RankThree95.inside.card_twice
#print axioms RankThree95.inside.card_twice
#check @RankThree95.inside.card_cross_union
#print axioms RankThree95.inside.card_cross_union
#check @RankThree95.inside.insert_mem_tri
#print axioms RankThree95.inside.insert_mem_tri
#check @RankThree95.inside.covered
#print axioms RankThree95.inside.covered
#check @RankThree95.inside.two_incident
#print axioms RankThree95.inside.two_incident
#check @RankThree95.inside.no_triangle
#print axioms RankThree95.inside.no_triangle
#check @RankThree95.inside.triangle_decomp
#print axioms RankThree95.inside.triangle_decomp
#check @RankThree95.inside.card_tri
#print axioms RankThree95.inside.card_tri
#check @RankThree95.winner_side_bounds
#print axioms RankThree95.winner_side_bounds
#check @RankThree95.row.eligible
#print axioms RankThree95.row.eligible
#check @RankThree95.inside.isolated_pair
#print axioms RankThree95.inside.isolated_pair
#check @RankThree95.inside.remove_isolated
#print axioms RankThree95.inside.remove_isolated
#check @RankThree95.inside.three_repr
#print axioms RankThree95.inside.three_repr
#check @RankThree95.map_agrees
#print axioms RankThree95.map_agrees
#check @RankThree95.extend_outside
#print axioms RankThree95.extend_outside
#check @RankThree95.liftPerm
#print axioms RankThree95.liftPerm
#check @RankThree95.inside.map_agrees_on
#print axioms RankThree95.inside.map_agrees_on
#check @RankThree95.inside.iso
#print axioms RankThree95.inside.iso
#check @RankThree95.map_cross_perm
#print axioms RankThree95.map_cross_perm
#check @RankThree95.relabel_fromGraph
#print axioms RankThree95.relabel_fromGraph
#check @RankThree95.row.relabel_same
#print axioms RankThree95.row.relabel_same
#check @RankThree95.mem_singleton_fromGraph
#print axioms RankThree95.mem_singleton_fromGraph
#check @RankThree95.row.singleton_invariant
#print axioms RankThree95.row.singleton_invariant
#check @RankThree95.winner_relabel_iff
#print axioms RankThree95.winner_relabel_iff
#check @RankThree95.pivot_error
#print axioms RankThree95.pivot_error
#check @RankThree95.cancel_vertices
#print axioms RankThree95.cancel_vertices
#check @RankThree95.IsMaxCut.defect_of_Q
#print axioms RankThree95.IsMaxCut.defect_of_Q
#check @RankThree95.IsMaxCut.balance_of_Q
#print axioms RankThree95.IsMaxCut.balance_of_Q
#check @RankThree95.chargeHigh
#print axioms RankThree95.chargeHigh
#check @RankThree95.lowPairs
#print axioms RankThree95.lowPairs
#check @RankThree95.zeroPairs
#print axioms RankThree95.zeroPairs
#check @RankThree95.highPairs
#print axioms RankThree95.highPairs
#check @RankThree95.fee
#print axioms RankThree95.fee
#check @RankThree95.weighted_incidence_sum
#print axioms RankThree95.weighted_incidence_sum
#check @RankThree95.chargeHigh_mass
#print axioms RankThree95.chargeHigh_mass
#check @RankThree95.fee_sum
#print axioms RankThree95.fee_sum
#check @RankThree95.highPairs_card
#print axioms RankThree95.highPairs_card
#check @RankThree95.highPairs_fee
#print axioms RankThree95.highPairs_fee
#check @RankThree95.paid
#print axioms RankThree95.paid
#check @RankThree95.paid_lower
#print axioms RankThree95.paid_lower
#check @RankThree95.paid_pos
#print axioms RankThree95.paid_pos
#check @RankThree95.paid_sum
#print axioms RankThree95.paid_sum
#check @RankThree95.charge_bound
#print axioms RankThree95.charge_bound
#check @RankThree95.q16
#print axioms RankThree95.q16
#check @RankThree95.q16_nonneg
#print axioms RankThree95.q16_nonneg
#check @RankThree95.q16_identity
#print axioms RankThree95.q16_identity
#check @RankThree95.q16_bound
#print axioms RankThree95.q16_bound
#check @RankThree95.competitor_q
#print axioms RankThree95.competitor_q
#check @RankThree95.internalD
#print axioms RankThree95.internalD
#check @RankThree95.internal_swap
#print axioms RankThree95.internal_swap
#check @RankThree95.internal_left
#print axioms RankThree95.internal_left
#check @RankThree95.internal_sum
#print axioms RankThree95.internal_sum
#check @RankThree95.internal_cap
#print axioms RankThree95.internal_cap
#check @RankThree95.positive_inside
#print axioms RankThree95.positive_inside
#check @RankThree95.row.attains
#print axioms RankThree95.row.attains
#check @RankThree95.zeros
#print axioms RankThree95.zeros
#check @RankThree95.zero_pair_absent
#print axioms RankThree95.zero_pair_absent
#check @RankThree95.zero_count
#print axioms RankThree95.zero_count
#check @RankThree95.degree_surplus
#print axioms RankThree95.degree_surplus
#check @RankThree95.force_inside
#print axioms RankThree95.force_inside
#check @RankThree95.exactComparison
#print axioms RankThree95.exactComparison
#check @RankThree95.cost95
#print axioms RankThree95.cost95
#check @RankThree95.cost95_identity
#print axioms RankThree95.cost95_identity
#check @RankThree95.cost95_upper
#print axioms RankThree95.cost95_upper
#check @RankThree95.cost95_le
#print axioms RankThree95.cost95_le
#check @RankThree95.cost95_lower
#print axioms RankThree95.cost95_lower
#check @RankThree95.coarse_charge95
#print axioms RankThree95.coarse_charge95
#check @RankThree95.coarse_bound95
#print axioms RankThree95.coarse_bound95
#check @RankThree95.coarse_internal
#print axioms RankThree95.coarse_internal
#check @RankThree95.high_data
#print axioms RankThree95.high_data
#check @RankThree95.low_all
#print axioms RankThree95.low_all
#check @RankThree95.recovered_graph
#print axioms RankThree95.recovered_graph
#check @RankThree95.Competition95
#print axioms RankThree95.Competition95
#check @RankThree95.exact_of_competition
#print axioms RankThree95.exact_of_competition
#check @RankThree95.oriented
#print axioms RankThree95.oriented
#check @RankThree95.competition
#print axioms RankThree95.competition
#check @RankThree95.exact95
#print axioms RankThree95.exact95
end RankThree95
