# Independent audit of the working dependency table

Reviewer: /root/review_legacy. The writing agent was /root/legacy. Scope: every legacy consumer–prerequisite pair and its source disposition, separate from the manuscript topology review.

Compared the signed git objects at 5db582153375fcf4415042cef704b2625ecca6f0 to the checkout and reviewed the original 106-item working table, its ordered prerequisite lists, and the raw numbered TeX against all 212 rows. TeX SHA-256: 2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64. Original TSV SHA-256: 33ba735c6269e9839b31d9638c3773081ba018d5b65c86e7fb578d1735ad099b. No Lean implementation evidence was used.

## Five findings and independent recheck

| Edge | Finding | Verified revision |
|---|---|---|
| 60 | The working item calls for signed moments of both cutoff bands and differences at every positive order. The paper works at even order for the annular differences (1954–1968) and every positive order for the signed cutoff on [-R,R] (2257–2267). | Reclassified from used to partial. The assessment now records both quantifiers and both domains. |
| 121 | The initial consumer locator contained the alternating rectangle at 2340–2362. The claimed n! equal permutation contributions appear at 2321–2333. | Both parts of the argument are now cited. |
| 126 | The initial consumer evidence contained the grouping and recombination but missed the actual translations. | Added 3263–3269 for the ±ω change and 3272–3283 for the two half-line translations at distance 1/n. |
| 181 | The consumer is a remark, but its estimate def_fLt-bdd (1717–1720) directly feeds the fixed-cutoff proof. | The assessment preserves the editorial subject and identifies the uses at 1804–1805 and 2234–2241. |
| 182 | The explicit identification of the limits with lem_tail_Y occurs before the remark (1708–1713), while the remark invokes “the limits above” at 1724–1726. | The earlier antecedent is correctly confined to the comparison column. The consumer-use column contains the remark's own lines. |

## Evidence by edge block

| Edges | Signed evidence examined and classification check |
|---|---|
| 1–22 | Model and wave 504–554, ordered kernel 813–837, Hilbert/covariance 1082–1154, Wiener chaos/divergence/solution 1443–1532, Fourier/Laplace and cited Stirling/series results 1568–1647, and actual kernel uses 2374–2615. The external Ger12 input is distinguished from the working lattice-cell derivation. |
| 23–55 | Full necessity and identification at 2754–2821, constructed solution and verification at 2646–2751, split nonexistence/existence at 2374–2442 and 2847–2850, deterministic wave at 1278–1434, Wick expansion and sharp lower bound at 2928–3047. The necessity direction is distinguished from sufficiency in using prop_chaos. |
| 56–78 | Brownian setup and statement at 1664–1863, Che07 calculation and annular/cutoff proofs at 1923–2105 and 2257–2275, occupation functional at 2139–2226. The cited Che07 input, even-order annuli, square-only fixed-time comparison and dyadic construction have distinct dispositions. |
| 79–116 | Compact orbit space, topology, path LDP and rate at 2114–2137, continuous band functional at 2157–2179, Varadhan and the variational bound at 2184–2226, exponential killing at 2228–2251. The proposed constructive replacement for MV16 is engineering detail, while its imported space/rate and actual Varadhan application are retained. |
| 117–144 | Stopped integrability at 1879–1917, independent side result at 2289–2363, sharp coefficient and moments at 2855–2894 and 3043–3347, corollary at 766–790. The deterministic integrand for the lower rectangle and frequency shifts is distinguished from the Brownian moment identity used in the enclosing conclusions. |
| 145–155, 186–212 | Full extension paragraph 793–798 with model and rough-proof passages cited for comparison. The three extended results and BCC22 normalization are explicit, while independent smooth chaos, Riesz, and stopped-Brownian constructions are absent from the manuscript extension. |
| 156–185 | Ordered and symmetrized scaling at 2599–2607 and 3066–3074. Threshold, rough noise, and criticality at 957–1035; convolution order at 1535–1565; cutoff and initial-velocity remarks at 1708–1727 and 2823–2845. Edge 181 retains the root-reaching content of a remark; the other editorial side uses have consumer or comparison evidence. |

## Closure

Independent post-edit comparison verified in sequence that all 212 original directed pairs occur once, the original IDs and numbering are preserved, every reference parses to a nonempty interval within the signed TeX, every row has an assessment, and comparison-only dispositions have no claimed consumer-use location. Final dispositions: 97 used, 17 partial, 14 within_result, 3 via, 10 different_input, 71 engineering_only. Editorial subjects: 143 rough results/definition, 38 smooth extension, 31 side discussion.

Crosswalk SHA-256 on the certified revision: b1a1bdfef87a47e287e47419edce505b822d9b1cd7404e3f4afdd79c3bc721f7. All five reported findings were corrected and independently reread. No outstanding findings in this audit. External theorem proofs and full source-graph topology are beyond this side audit.
