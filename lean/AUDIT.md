# Kernel axiom audit

Lean reported dependencies for 28 distinct declarations in 28 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 16.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RelHeights.abelian_half_characters` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.appE_alternating` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.appE_fixed_point_average` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.appE_galois_absorb` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.appE_sum_rpow_le` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.appE_table_ratio` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.endpoint_double_root` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.optimality_eta_eps` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm4_local_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm4_slope_division` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm6_conjugate_discr` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm6_det_factor` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm6_local_inequality` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm6_local_to_global` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm6_order_formula` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm6_trace_pairing` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_binom` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_bounds` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_ramification` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_scale` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_shift` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_single_positive` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_E_superadditive` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_c_recursion` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_distinct_exponents` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_normal_order_blocks` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_normal_order_group` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RelHeights.thm8_step4_cost` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
