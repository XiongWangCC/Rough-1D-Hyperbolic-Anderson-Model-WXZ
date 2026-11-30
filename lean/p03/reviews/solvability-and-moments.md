# Independent source-topology review of WXZ P03 slices C and D

Reviewer: review_cd. **Final source-topology verdict: PASS for all C/D nodes and all scoped coverage records as corrected.** The initial findings below retain the change history.

## Material and method

The paper snapshot is WXZ26_HAM_main.tex, SHA-256 2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64. I read the raw theorem statements 722–726, 738–764, 847–864 and the entire argument at 2367–3349, with model and prerequisite statements at 504–554, 819–845, 867–889, 1052–1232, 1291–1395, 1443–1637, 1732–1746, 1980–2008 and 2268–2287. I checked the two packet records and final-form coverage against the text, including edge usage sites, rather than inferring results from a Lean implementation. No project files were changed.

The two designated identity records are WXZ.thm_ham/1, WXZ.optimalSolvability, in ThmHam.lean and WXZ.thm_mom/1, WXZ.momentTheoremFor, in ThmMom.lean. Their manifest source ranges agree with the theorem statements. The two designated frozen files were displayed whole once; only the declaration identities were used, and no implementation modules or proof evidence were consulted. No identity was inferred from proof content.

## Initial verdict by node

Each row records the statement/proof ranges reread. PASS covers direct prerequisites, local use locators, contracts and constants. FAIL lists the requested change; consequences need rechecking after those changes. Steps from separate arms of an equivalence or two-sided bound are conjunctive obligations. No alternative proof route is needed in these slices. The BY24 argument treats only H>1/4, and the BCC22 comparison at 3328–3330 only supplies precedent.

| Slice | Node | Statement | Proof | Result |
|---|---|---|---|---|
| C | `thm_ham` | 722-726 | 2374-2443,2847-2850 | PASS |
| C | `phi` | 2375-2396 | 2375-2396 | PASS |
| C | `thm_ham#strip-lower-bound` | 2397-2409 | 2397-2436 | FAIL. Extend STATEMENT_SOURCE to 2397–2436 to locate the pointwise K bound and integrated norm inequality as well as positivity on the strip. |
| C | `thm_ham#nonexistence` | 2369-2370 | 2428-2443 | FAIL. Extend STATEMENT_SOURCE with 2440–2442 for the actual exclusion on every positive horizon. |
| C | `scalar_resolvent_bd` | 2488-2493 | 2495-2512 | PASS |
| C | `lem_wker#laplace-product` | 2514-2525 | 2514-2535 | FAIL. Extend STATEMENT_SOURCE to 2514–2535 to include the actual product formula. |
| C | `inner1` | 2553-2564 | 2537-2564 | PASS |
| C | `lem_wker#integrated-bound` | 2591-2597 | 2566-2597 | PASS |
| C | `ker_scale` | 2599-2606 | 2599-2606 | PASS |
| C | `unsym_resolvent_bd` | 2457-2462 | 2599-2614 | PASS |
| C | `lem_wker` | 2456-2469 | 2487-2616 | PASS |
| C | `ham_tail` | 2647-2658 | 2647-2659 | PASS |
| C | `ham_up` | 2636-2643 | 2659-2669 | PASS |
| C | `prop_ham_up#continuity` | 2671-2676 | 2671-2676 | PASS |
| C | `prop_ham_up#measurability` | 2676-2682 | 2676-2682 | PASS |
| C | `prop_ham_up#stationarity` | 2682-2684 | 2682-2684 | PASS |
| C | `init_pos` | 2686-2693 | 2686-2693 | PASS |
| C | `init_vel` | 2694-2707 | 2694-2707 | PASS |
| C | `conv_sum` | 2710-2728 | 2710-2728 | FAIL. Model the contraction for symmetrization of only the first n factors of an (n+1)-tensor at 2449–2454 and 2720–2722; the existing sym_bd statement only symmetrizes every position. Point the application at that step. Make explicit that the scalar chaos isometry is being used in its Hilbert-valued extension at 2723–2728. |
| C | `prop_ham_up#physical-convolution` | 2728-2742 | 2728-2742 | PASS |
| C | `prop_ham_up#mild-identity` | 2744-2750 | 2744-2750 | PASS |
| C | `prop_ham_up#construction` | 2633-2636 | 2646-2750 | PASS |
| C | `prop_ham_up` | 2632-2644 | 2646-2752 | PASS |
| C | `prop_chaos#pairing-integrability` | 2769-2783 | 2772-2783 | PASS |
| C | `prop_chaos#recursion` | 2764-2785 | 2764-2785 | FAIL. Apply Hast2 at 2765–2768 before E_H-prime: the Fourier-cutoff Schwartz test belongs to the dual test space. Both div and the cited Nua06 result are explicitly named at 2770; those edges may coexist. |
| C | `prop_chaos#iterate` | 2787-2802 | 2787-2802 | PASS |
| C | `prop_chaos#identification` | 2803-2808 | 2787-2808 | PASS |
| C | `prop_chaos#necessity` | 847-864 | 2764-2815 | PASS |
| C | `prop_chaos#uniqueness` | 2817-2820 | 2817-2820 | PASS |
| C | `prop_chaos#sufficiency` | 2754-2762 | 2754-2762 | PASS |
| C | `prop_chaos` | 847-864 | 2754-2821 | PASS |
| D | `thm_mom` | 738-764 | 2855-3098 | PASS |
| D | `prop_mom` | 2873-2887 | 3043-3098 | PASS |
| D | `ext.Hu17.wick-expansion` | external:Hu17#proposition-3.5-and-example-5.6 | external:Hu17#proposition-3.5-and-example-5.6 | PASS |
| D | `lem_prof#test` | 2929-2933 | 2929-2933 | PASS |
| D | `chaos-z` | 2932-2938 | 2932-2938 | PASS |
| D | `exp_norm` | 2938-2944 | 2938-2944 | PASS |
| D | `S_trans#picard-pairing` | 2956-2963 | 2956-2963 | PASS |
| D | `S_trans` | 2946-2956 | 2946-2963 | PASS |
| D | `holder_sup` | 2966-2973 | 2966-2973 | PASS |
| D | `lem_prof#dilation` | 2975-2984 | 2975-2984 | PASS |
| D | `lem_prof` | 2918-2926 | 2928-2995 | PASS |
| D | `dual_id` | 3012-3020 | 3012-3020 | FAIL. Record lem_prod#weighted-interpolation at 3013–3019 for the extra g²∈L² premise of physical pairing (1153–1154,1200–1208). Its Hilbert-space membership alone does not give this. |
| D | `common_C#spectral-sphere` | 3021-3028 | 3021-3028 | PASS |
| D | `common_C#positive-sphere` | 3029-3032 | 3029-3032 | PASS |
| D | `common_C` | 3000-3008 | 3011-3039 | PASS |
| D | `prop_mom#lower` | 2874-2881 | 3043-3047 | PASS |
| D | `coeff_scale` | 3067-3074 | 3067-3074 | PASS |
| D | `prop_mom#chaos-series` | 3075-3085 | 3075-3085 | PASS |
| D | `prop_mom#upper` | 2874-2881 | 3066-3093 | PASS |
| D | `joint_lim` | 2882-2886 | 3092-3094 | PASS |
| D | `freq_def` | 3113-3119 | 3103-3119 | PASS |
| D | `freq_def#transform` | 3101-3119 | 3101-3119 | PASS |
| D | `freq_def#zero` | 3120-3123 | 3120-3123 | PASS |
| D | `lem_tail#group-shift` | 3209-3231 | 3209-3231 | PASS |
| D | `lem_tail#weight` | 3233-3262 | 3233-3262 | PASS |
| D | `lem_tail#shifted-integral` | 3263-3270 | 3263-3270 | PASS |
| D | `lem_tail#remove-weight` | 3272-3284 | 3272-3284 | PASS |
| D | `lem_tail#group-sum` | 3287-3298 | 3287-3298 | PASS |
| D | `freq_int-F` | 3204-3208 | 3299-3307 | PASS |
| D | `lem_tail` | 3133-3141 | 3203-3308 | FAIL. Keep the earlier Brownian moment identity in DEPS; the hypothesis is the fixed rough H range and the specified objects and definitions. Move the declarative mention of the identity out of the premise field to avoid treating an earlier result as an assumption (3133–3141 and 3203–3208). |
| D | `gamma_id` | 3312-3327 | 3312-3327 | PASS |
| D | `lem_brown` | 3144-3151 | 3311-3347 | PASS |
| D | `claim#absolute-moments` | 3158-3174 | 3158-3174 | PASS |
| D | `claim#rate` | 3175-3185 | 3175-3185 | FAIL. QUANTIFIERS must say order n at time one, not order one, in the limit n→∞ (3175–3185). |
| D | `claim#zero` | 3057-3063 | 3186-3189 | PASS |
| D | `claim` | 3056-3064 | 3157-3193 | FAIL. Include the finite-order kernel estimate lem_wker at 3187–3189 to justify absorption of the finite exceptional prefix. A large-order limsup cannot guarantee each early coefficient is finite. The unit-order convention for n=0 is treated separately by claim#zero. |

## Coverage at source

The interval table records all 43 C and 52 D packet dispositions. Each is a direct reading of the listed source span. The two theorem and chaos-proposition statements in the introduction have appropriate statement/label/paragraph coverage. The repeated or historical material in the explicitly excluded units has no independent role in the eight root proofs.

| Slice | Lines | Initial extracted disposition | Result |
|---|---|---|---|
| C | 2367–2373 | thm_ham | PASS |
| C | 2374–2381 | phi | PASS |
| C | 2382–2396 | phi | PASS |
| C | 2397–2411 | thm_ham#strip-lower-bound | PASS |
| C | 2412–2427 | thm_ham#strip-lower-bound | PASS |
| C | 2428–2439 | thm_ham#strip-lower-bound, thm_ham#nonexistence | PASS |
| C | 2440–2445 | thm_ham#nonexistence | PASS |
| C | 2446–2455 | lem_wker, conv_sum | FAIL until the explicit partial-symmetrization step is included. |
| C | 2456–2469 | lem_wker, unsym_resolvent_bd | PASS |
| C | 2470–2485 | EXCLUDED | PASS as an extractor exclusion. FAIL in the assembled inventory until this exclusion has a distinct line-range record. |
| C | 2486–2494 | scalar_resolvent_bd | PASS |
| C | 2495–2513 | scalar_resolvent_bd | PASS |
| C | 2514–2536 | lem_wker#laplace-product | PASS |
| C | 2537–2552 | inner1 | PASS |
| C | 2553–2565 | inner1 | PASS |
| C | 2566–2578 | lem_wker#integrated-bound | PASS |
| C | 2579–2598 | lem_wker#integrated-bound | PASS |
| C | 2599–2606 | ker_scale | PASS |
| C | 2607–2613 | unsym_resolvent_bd | PASS as a proof span; the gam_low cross-reference on its final line requires a consumer-specific override. |
| C | 2614–2617 | lem_wker | PASS |
| C | 2618–2631 | prop_ham_up | PASS |
| C | 2632–2645 | prop_ham_up, ham_up | PASS |
| C | 2646–2659 | ham_tail | PASS |
| C | 2660–2670 | ham_up | PASS |
| C | 2671–2676 | prop_ham_up#continuity | PASS |
| C | 2677–2681 | prop_ham_up#measurability | PASS |
| C | 2682–2685 | prop_ham_up#measurability, prop_ham_up#stationarity | PASS |
| C | 2686–2693 | init_pos | PASS |
| C | 2694–2709 | init_vel | PASS |
| C | 2710–2722 | conv_sum | FAIL until the explicit partial-symmetrization step is included. |
| C | 2723–2728 | conv_sum | PASS |
| C | 2729–2743 | prop_ham_up#physical-convolution | PASS |
| C | 2744–2749 | prop_ham_up#mild-identity | PASS |
| C | 2750–2753 | prop_ham_up#construction, prop_ham_up | PASS |
| C | 2754–2763 | prop_chaos#sufficiency | PASS |
| C | 2764–2771 | prop_chaos#recursion | FAIL pending the corresponding node correction above. |
| C | 2772–2786 | prop_chaos#pairing-integrability, prop_chaos#recursion | PASS |
| C | 2787–2802 | prop_chaos#iterate | PASS |
| C | 2803–2809 | prop_chaos#identification | PASS |
| C | 2810–2816 | prop_chaos#necessity | PASS |
| C | 2817–2822 | prop_chaos#uniqueness, prop_chaos | PASS |
| C | 2823–2846 | EXCLUDED | PASS as an extractor exclusion. FAIL in the assembled inventory until this exclusion has a distinct line-range record. |
| C | 2847–2854 | thm_ham | PASS |
| D | 2855–2863 | thm_mom, prop_ham_up, prop_mom | PASS |
| D | 2864–2872 | tpHK, G_H, prop_mom | PASS |
| D | 2873–2881 | prop_mom, prop_mom#lower, prop_mom#upper | PASS |
| D | 2882–2888 | prop_mom, joint_lim | PASS |
| D | 2889–2895 | prop_mom#lower, prop_mom#upper, lem_brown, eq_Y-moment | PASS |
| D | 2896–2898 | lem_prof | PASS |
| D | 2899–2900 | EXCLUDED | PASS as an extractor exclusion. FAIL in the assembled inventory until this exclusion has a distinct line-range record. |
| D | 2901–2904 | Hast2, Hast, wave_grow, lem_prof | PASS |
| D | 2905–2911 | EXCLUDED | PASS as an extractor exclusion. FAIL in the assembled inventory until this exclusion has a distinct line-range record. |
| D | 2912–2917 | spec_val, spec_bot, wave_grow, holder_sup | PASS |
| D | 2918–2927 | lem_prof | PASS |
| D | 2928–2932 | lem_prof#test | PASS |
| D | 2933–2937 | chaos-z, ext.Hu17.wick-expansion | PASS |
| D | 2938–2945 | chaos-z, ext.Hu17.wick-expansion, exp_norm | PASS |
| D | 2946–2955 | S_trans | PASS |
| D | 2956–2965 | S_trans, S_trans#picard-pairing | PASS |
| D | 2966–2974 | holder_sup | PASS |
| D | 2975–2983 | lem_prof#dilation | PASS |
| D | 2984–2996 | lem_prof, holder_sup, lem_prof#dilation | PASS |
| D | 2997–3010 | common_C | PASS |
| D | 3011–3020 | dual_id | FAIL pending the corresponding node correction above. |
| D | 3021–3028 | common_C#spectral-sphere | PASS |
| D | 3029–3032 | common_C#positive-sphere | PASS |
| D | 3033–3042 | common_C | PASS |
| D | 3043–3048 | prop_mom#lower | PASS |
| D | 3049–3055 | claim, prop_mom#upper | PASS |
| D | 3056–3065 | claim | PASS |
| D | 3066–3074 | coeff_scale, prop_mom#upper | PASS |
| D | 3075–3085 | prop_mom#chaos-series | PASS |
| D | 3086–3093 | prop_mom#upper | PASS |
| D | 3094–3100 | joint_lim, prop_mom | PASS |
| D | 3101–3112 | freq_def#transform | PASS |
| D | 3113–3119 | freq_def | PASS |
| D | 3120–3124 | freq_def#zero, eq_Y-moment, def_Dn | PASS |
| D | 3125–3132 | lem_tail, lem_brown, claim, prop_exp | PASS |
| D | 3133–3143 | lem_tail | FAIL pending the corresponding node correction above. |
| D | 3144–3153 | lem_brown | PASS |
| D | 3154–3156 | lem_tail, lem_brown | PASS |
| D | 3157–3174 | claim#absolute-moments | PASS |
| D | 3175–3185 | claim#rate | FAIL pending the corresponding node correction above. |
| D | 3186–3197 | claim, claim#zero | FAIL pending the corresponding node correction above. |
| D | 3198–3202 | lem_tail, lem_brown | PASS |
| D | 3203–3208 | lem_tail, freq_int-F, freq_def#zero | PASS |
| D | 3209–3232 | lem_tail#group-shift | PASS |
| D | 3233–3262 | lem_tail#weight | PASS |
| D | 3263–3271 | lem_tail#shifted-integral | PASS |
| D | 3272–3286 | lem_tail#remove-weight | PASS |
| D | 3287–3298 | lem_tail#group-sum | PASS |
| D | 3299–3310 | freq_int-F, lem_tail | PASS |
| D | 3311–3327 | gamma_id | PASS |
| D | 3328–3332 | EXCLUDED | PASS as an extractor exclusion. FAIL in the assembled inventory until this exclusion has a distinct line-range record. |
| D | 3333–3349 | lem_brown | PASS |

## Mechanical inventory and boundary cases

In the initial assembled inventory, the scoped records comprised 224 labels/references classified as display, 171 proof-region records including TeX paragraphs, 7 headings, 7 citation records, 6 lemmas, 3 propositions, 2 theorems and 1 remark-class claim. They include the three assigned introductory statement intervals. Mechanical items outside the attached exception list pass their substantive mapping; where a generator uses a broad paragraph disposition, the resolved target or the specific consumer should be identified, as relevant. The 40 keyed correction fragments in [keyed coverage corrections](solvability-and-moments-coverage.json) give the exact revised dispositions of the narrow inventory items, including the mistaken gam_low consumer, the label for the Gaussian norm and the incorrect treatment of end-of-proof markers. Add explicit source-range EXCLUDED records for 2470–2485, 2823–2846, 2899–2900, 2905–2911 and 3328–3332.

The threshold uses the nonexistence of any *local* solution at H=−1/4 and below (2438–2442) and the positive branch on the entire time half-line (2847–2849). The joint theorem quantifies all finite real p≥2, every x and t≥0 for membership, and arbitrary joint (t,p) with t>0 and t_{p,H}→∞ for the limit. The two sides use one fixed K_H; a constant C_{H,ε} works across every time, location and real order for each ε. Reread 722–726, 738–764, 2632–2644, 2873–2887 and 3086–3094.

Confirmed local SOURCE_GAP records: prop_chaos#pairing-integrability correctly distinguishes the physical/weighted pairing premise and the Fubini issue at 2769–2783; claim#zero isolates the n≥0 statement versus n≥1 proof conclusion at 3056–3064,3186–3189. The unit chaos convention is explicit at 825. These are source-level gaps, independently of identity metadata.

## Final effective recheck

**PASS.** C: 32 nodes, 108 direct edges. D: 36 nodes, 99 direct edges. The original 67 named nodes in the two tables all pass on the effective graph, including the nine initial failures. The additional C node `conv_sum#partial-sym` also passes at 2449–2454, 2718–2722. All C/D roots have the exact manifest path, export, anchor identity, source contract/version and ABI hash. Every C/D non-anchor has all four frozen fields unset. All direct edge targets exist. There is no disjunctive alternative within these proof slices.

The final C recheck used 2397–2443, 2449–2454, 2514–2535, 2710–2728 and 2764–2785, including 1122–1130 and 1135–1154 for the cutoff tests. It verifies the exact strip and product locators, partial tensor-symmetrization application, Hilbert-valued isometry application and admissibility before fractional-multiplier pairing. The D recheck used 1153–1154, 1200–1208, 3012–3020, 3133–3141, 3158–3189 and 3203–3208. In particular the finite-order estimate covers the exceptional prefix, all sign/absolute-moment distinctions survive, and the rate uses the explicit lambda-star definition at 3177–3184 while the moment estimate uses subcritical exponential integrability at 3158–3169. These changes resolve every initial node finding. The two exposed manuscript omissions remain explicit in their ordinary step records.

**PASS, coverage.** All 95 extracted C/D interval dispositions in the table above, plus the assigned introductory theorem/chaos intervals, pass in the final inventory. This includes the corrected interval rows and the explicitly recorded historical, interpretive and independent-remark exclusions. Of the 426 final inventory records intersecting the three introductory statements or 2367–3349, 7 citation, 1 claim, 224 display, 7 heading, 6 lemma, 176 proof-region, 3 proposition, 2 theorem. The verdict applies to every item in those named groups. All 40 targeted correction fragments exactly match their final ITEM, DISPOSITION and REASON; the five previously missing EXCLUDED regions now each have their own proof.* entry. Each partial-symmetrization usage is traceable from the owning construction record, including the subsection statement and the direct consumer edge. No C/D source-topology question is unresolved.

## Post-global threshold dependency recheck

**PASS.** The effective edge from `claim#absolute-moments` to `lem_prod#finite-positive` cites the consumer at 3158–3169. Lines 1165–1171 state the common rough-regime hypothesis and the strict bounds on G_H. Lines 1237–1241 and 1246–1259 prove finiteness and positivity. With the threshold in 1735–1743 this gives a finite positive real λ_*, as required both to choose 0<λ<λ_* at 3158 and to take λ↑λ_* at 3168–3169. The separate edges to the definition and to subcritical exponential integrability retain their respective uses. The threshold check added one direct D edge.

## Final solution-binding and uniqueness recheck

**PASS for all six changes.** The four D records `S_trans`, `holder_sup`, `lem_prof` and `prop_mom#chaos-series` now bind u as a global solution on the prescribed noise. This is the field introduced at 738–741, constructed and identified at 2632–2643 and 2744–2751, and used throughout 2873–2881. The individual identities and estimates agree with 2918–2926, 2946–2955, 2966–2973, 2983–2995 and 3075–3085. Positivity of Λ(V) remains specific to the deterministic-growth bound and its application.

The edge from `prop_mom#chaos-series` to `prop_chaos#uniqueness` at 3077–3082 identifies the given field with the common chaos expansion. Lines 2817–2820 give that identification for every solution, and 2657–2658 supplies convergence of its partial sums in each finite Lᵖ.

The edge from `thm_ham` to `prop_chaos#uniqueness` records the horizon clause in the effective source contract. The positive-branch paragraph at 2847–2849 explicitly gives the unique global solution. When this solution is restricted to a positive horizon, the local-class definition at 1530–1532, restriction at 2761–2762 and pointwise uniqueness for arbitrary candidates on that horizon at 2817–2820 supply the stated local comparison. No extension of a competing local candidate to a global solution is needed.

Final effective counts are 32 C nodes with 108 direct edges and 36 D nodes with 99 direct edges, for **68 nodes and 207 direct edges**. No residual C/D issue.
