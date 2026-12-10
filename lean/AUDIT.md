# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Escaping.Dip.entire_two_target_dip_of_not_normalAt` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Dip.meromorphic_three_target_dip` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Entire.dense_bounded_on_julia` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Fatou.fast_escaping_julia_target_triple` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.MeroJulia.closure_skeleton_eq_julia` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Orbit.bounded_sigma₂` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Orbit.bungee_sigma₃` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Orbit.closed_prepoles` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Orbit.escaping_pi₃` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Orbit.meromorphic_classification` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Orbit.meromorphic_forward_orbit_evasion` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.PoleChasing.meromorphic_target_triple` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Targets.meromorphic_finite_poles_target_triple` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.Targets.threeTargets_meromorphic` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.ahlfors_schwarz` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.entire_bounded_meagre` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.entire_bungee_residual` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.entire_escaping_meagre` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.entire_fast_classification` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.entire_five_set_classification` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.entire_wadge_embedding` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.explicit_punctured_metric` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.local_hurewicz_completeness` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.maximumModulusGrowth_entire` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.maximumModulusGrowth_exterior` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.meromorphic_local_wadge_complete` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.schottky_distance` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.second_level_completeness` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Escaping.third_level_completeness` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
