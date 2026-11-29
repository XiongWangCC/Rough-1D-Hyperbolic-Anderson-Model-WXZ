# Sources for the Brownian path construction

The project imports the continuous-path modification and Gaussian projective limit on the Mathlib revision fixed by WXZ. The 29 Lean files retain their upstream authorship notices and Apache 2.0 license. [License](LICENSE)

| Local directory | Upstream source | Adaptation for the WXZ Mathlib revision |
|---|---|---|
| BrownianMotion (26 modules) | [Rémy Degenne and contributors, brownian-motion at 10e82049](https://github.com/RemyDegenne/brownian-motion/tree/10e82049219340681075fc72767ff662fba465f0) | In Continuity/KolmogorovChentsov.lean the convergence argument passes the measurable function directly to the local API. |
| KolmogorovExtension4 (3 modules) | [Rémy Degenne, Peter Pfaffelhuber and contributors, kolmogorov_extension4 at 7d76e184](https://github.com/RemyDegenne/kolmogorov_extension4/tree/7d76e184c3d2138a2741baf923b57e9a01b9cf25) | KolmogorovExtension.lean imports Mathlib.Topology.MetricSpace.Polish explicitly. This revision supplies the projective-limit theorem on the pinned Mathlib. |
