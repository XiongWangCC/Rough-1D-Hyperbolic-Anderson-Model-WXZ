# P03 manuscript proof dependency graph

GRAPH_VERSION: 4
ROOTS: def_sol, thm_ham, thm_mom, cor_mom, ext_sol, ext_sol_unique, ext_mom, ext_cor_mom
CORPUS: WXZ26_HAM_main.tex | sha256:2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64 | Lean statement and author sign-off revision 5db582153375fcf4415042cef704b2625ecca6f0
CONVENTIONS: One spatial dimension, unit initial displacement, zero weak initial velocity, fixed time-independent spatial Gaussian noise, [0,T), pointwise L² equality. Positive angular Fourier transform with 1/(2π) normalization. The joint scale diverges with real p≥2 and t>0 at fixed x. Each pair of fixed-parameter limits shares its variational witness.
STANDING_ASSUMPTIONS: model
EXTERNAL_POLICY: Cite an external result at its actual application, with its own scope and hypotheses. Use BCC22 Theorem 1.6 on the white/Riesz side. Disclose omitted bridges in NOTE.
FROZEN_ANCHORS: def_sol, thm_ham, thm_mom, cor_mom, ext_sol, ext_sol_unique, ext_mom, ext_cor_mom
FROZEN_MANIFEST: lean/p03/FROZEN_ANCHORS.json | sha256:63a81680455636af436db4e8e324f7fe05afa62ca795fffd1192bef44be985ee
WRITER: p03-writer
GLOBAL_REVIEWER: review_global
GLOBAL_REVIEW_REF: lean/p03/REVIEW.md

Each edge points from a consumer to its direct prerequisite. The Lean fields describe the initial planning state required by the source-graph schema. The signed production proofs and their kernel audit are recorded in the project acceptance ledger.

## Nodes

NODE: model
KIND: assumption
TITLE: One-dimensional Wick wave model and its normalized stationary noise
STATEMENT_SOURCE: WXZ26_HAM_main.tex#model@L504-L539
PROOF_SOURCE: WXZ26_HAM_main.tex#model@L504-L539
CONTRACT_ID: WXZ.model
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: One spatial dimension and H<1.
SOURCE_QUANTIFIERS: Given the centered, spatially homogeneous time-independent Gaussian W; for all real Schwartz tests φ,ψ and x∈ℝ.
SOURCE_CONCLUSION: E[W(φ)W(ψ)]=(2π)⁻¹∫φ̂(ξ)overline(ψ̂(ξ))|ξ|^(1−2H)dξ with positive Fourier phase. The Wick wave equation has initial displacement 1 and initial velocity 0. The Wick wave model is ∂ₜ²u=∂ₓ²u+u⋄Ẇ with this time-independent spatial noise and these initial data.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: ASSUMED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave-kernel
KIND: definition
TITLE: Wave Green function and Fourier transform
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave-kernel@L547-L554
PROOF_SOURCE: WXZ26_HAM_main.tex#wave-kernel@L547-L554
CONTRACT_ID: WXZ.wave-kernel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: One spatial dimension, Fourier phase +ixξ.
SOURCE_QUANTIFIERS: For each t>0 and each x,ξ∈ℝ.
SOURCE_CONCLUSION: G_t(x)=½ 1{|x|<t}; its transform is sin(t|ξ|)/|ξ|, extended at ξ=0 by t.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: plan
KIND: lemma
TITLE: Normalized Plancherel identity
STATEMENT_SOURCE: WXZ26_HAM_main.tex#plan@L1065-L1072
PROOF_SOURCE: WXZ26_HAM_main.tex#plan@L1065-L1072
CONTRACT_ID: WXZ.plan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Positive-phase Fourier transform, extended in L².
SOURCE_QUANTIFIERS: Every f∈L²(ℝ).
SOURCE_CONCLUSION: ‖f‖₂²=(2π)⁻¹∫|f̂(ξ)|²dξ.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: noise-space
KIND: definition
TITLE: Gaussian Hilbert completion and isonormal process
STATEMENT_SOURCE: WXZ26_HAM_main.tex#noise-space@L1083-L1111
PROOF_SOURCE: WXZ26_HAM_main.tex#noise-space@L1083-L1111
CONTRACT_ID: WXZ.noise-space
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H<1/2 and α=H−1/2; real Schwartz test functions.
SOURCE_QUANTIFIERS: For each exponent β take the completion of tests with |ξ|^β φ̂∈L². For all φ,ψ in the noise Hilbert space.
SOURCE_CONCLUSION: 𝓗=Ḣ^(1/2−H), with weighted Fourier inner product. W extends isometrically by continuity and E[W(φ)W(ψ)]=⟨φ,ψ⟩𝓗.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: model
ROUTES: -
ROUTE_FOR: -
EDGE: model | WXZ26_HAM_main.tex#noise-space@L1103-L1111 | Complete the spectral covariance of the given Gaussian family.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: Hast
KIND: definition
TITLE: Unweighted Fourier dual and its weighted norm
STATEMENT_SOURCE: WXZ26_HAM_main.tex#Hast@L1114-L1120
PROOF_SOURCE: WXZ26_HAM_main.tex#Hast@L1114-L1120
CONTRACT_ID: WXZ.Hast
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H<1/2, α=H−1/2.
SOURCE_QUANTIFIERS: For every V in the continuous dual under the unweighted Fourier pairing.
SOURCE_CONCLUSION: 𝓗*=Ḣ^α with ‖V‖²=(2π)⁻¹∫|V̂(ξ)|² |ξ|^(2H−1)dξ; this is the Cameron–Martin space.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: noise-space
ROUTES: -
ROUTE_FOR: -
EDGE: noise-space | WXZ26_HAM_main.tex#Hast@L1114-L1118 | Invert the covariance weight to identify the dual of 𝓗.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: Hast2
KIND: lemma
TITLE: Dense admissible real Schwartz potentials
STATEMENT_SOURCE: WXZ26_HAM_main.tex#Hast2@L1121-L1133
PROOF_SOURCE: WXZ26_HAM_main.tex#Hast2@L1128-L1133
CONTRACT_ID: WXZ.Hast2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H<1/2 and α=H−1/2.
SOURCE_QUANTIFIERS: For each H as above, for the test spaces of 𝓗 and 𝓗*.
SOURCE_CONCLUSION: The primal test space is all real Schwartz functions. Schwartz V of finite dual norm form a dense subspace of 𝓗*. For H>0 all Schwartz V qualify; for H≤0 their Fourier transforms obey vanishing conditions at zero.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Hast
ROUTES: -
ROUTE_FOR: -
EDGE: Hast | WXZ26_HAM_main.tex#Hast2@L1125-L1132 | Identify the dual test space with a weighted Fourier L² dense subspace via smooth cutoffs off zero.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: E_H-prime
KIND: lemma
TITLE: Fractional multiplier isometric isomorphism
STATEMENT_SOURCE: WXZ26_HAM_main.tex#E_H-prime@L1135-L1146
PROOF_SOURCE: WXZ26_HAM_main.tex#E_H-prime@L1135-L1146
CONTRACT_ID: WXZ.E_H-prime
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H<1/2, α=H−1/2.
SOURCE_QUANTIFIERS: For every V∈𝓗*.
SOURCE_CONCLUSION: The map with symbol |ξ|^(2α) carries 𝓗* isometrically onto 𝓗 with inverse symbol |ξ|^(−2α); ‖(−Δ)^α V‖𝓗²=‖V‖𝓗*².
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Hast
ROUTES: -
ROUTE_FOR: -
EDGE: Hast | WXZ26_HAM_main.tex#E_H-prime@L1135-L1145 | The source dual weight and target primal weight cancel under the multiplier.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The TeX label is E_H'.

NODE: id_lap-phi-psi
KIND: lemma
TITLE: Covariance duality and physical pairing
STATEMENT_SOURCE: WXZ26_HAM_main.tex#id_lap-phi-psi@L1147-L1154
PROOF_SOURCE: WXZ26_HAM_main.tex#id_lap-phi-psi@L1147-L1154
CONTRACT_ID: WXZ.id_lap-phi-psi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H<1/2, α=H−1/2.
SOURCE_QUANTIFIERS: For all V∈𝓗* and φ∈𝓗, with V an admissible Schwartz potential and φ∈𝓗∩L² for the physical identity.
SOURCE_CONCLUSION: ⟨(−Δ)^α V,φ⟩𝓗=(2π)⁻¹∫V̂ overline(φ̂)=⟨V,φ⟩. In the indicated subcase this equals ∫Vφ.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: E_H-prime, plan
ROUTES: -
ROUTE_FOR: -
EDGE: E_H-prime | WXZ26_HAM_main.tex#id_lap-phi-psi@L1147-L1151 | Insert the multiplier into the weighted inner product.
EDGE: plan | WXZ26_HAM_main.tex#id_lap-phi-psi@L1153-L1154 | Identify the unweighted Fourier pairing with the physical-space integral.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: G_H
KIND: definition
TITLE: Variational expression for the moment constant
STATEMENT_SOURCE: WXZ26_HAM_main.tex#G_H@L758-L761
PROOF_SOURCE: WXZ26_HAM_main.tex#G_H@L758-L761
CONTRACT_ID: WXZ.G_H
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The covariance norm is taken in the given Gaussian Hilbert space.
SOURCE_QUANTIFIERS: For each H in the relevant moment range take the supremum over g∈W¹,²(ℝ) with ‖g‖₂=1.
SOURCE_CONCLUSION: G_H=sup_g (‖g²‖𝓗−‖g′‖₂²) on that class.
CONSTANT_SCOPE: G_H depends only on H and the fixed covariance normalization; the expression requires no maximizing g.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: model
ROUTES: -
ROUTE_FOR: -
EDGE: model | WXZ26_HAM_main.tex#G_H@L758-L761 | Use the noise covariance norm in the variational functional.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: tpHK
KIND: definition
TITLE: Moment scale and its leading coefficient
STATEMENT_SOURCE: WXZ26_HAM_main.tex#tpHK@L749-L756
PROOF_SOURCE: WXZ26_HAM_main.tex#tpHK@L749-L756
CONTRACT_ID: WXZ.tpHK
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H is in the moment range, G_H as in (G_H).
SOURCE_QUANTIFIERS: For each H, finite real p≥2 and t≥0.
SOURCE_CONCLUSION: t_{p,H}=(p−1)^(1/(2H+1))t^((2H+2)/(2H+1)); K_H=(2H+1)G_H^((H+1)/(2H+1))/(2(H+1)^((2H+2)/(2H+1))).
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: G_H
ROUTES: -
ROUTE_FOR: -
EDGE: G_H | WXZ26_HAM_main.tex#tpHK@L753-L760 | The coefficient takes the indicated power of the variational supremum.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ker_w
KIND: definition
TITLE: Ordered wave kernels and their spatial symmetrization
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ker_w@L824-L836
PROOF_SOURCE: WXZ26_HAM_main.tex#ker_w@L824-L836
CONTRACT_ID: WXZ.ker_w
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Use the one-dimensional retarded wave kernel for a time t≥0 and position x.
SOURCE_QUANTIFIERS: For all n≥1, t>0, x,y₁,…,yₙ∈ℝ, with (sₙ₊₁,yₙ₊₁)=(t,x); f₀=1.
SOURCE_CONCLUSION: f_{n,t,x} is the time-simplex integral of ∏ⱼ G_(sⱼ₊₁−sⱼ)(yⱼ₊₁−yⱼ); f̃ is its symmetrization in all spatial variables.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: wave-kernel | WXZ26_HAM_main.tex#ker_w@L828-L836 | Each factor in the ordered kernel is the physical-space wave propagator.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: chaos-u
KIND: definition
TITLE: Formal chaos series for the candidate wave field
STATEMENT_SOURCE: WXZ26_HAM_main.tex#chaos-u@L819-L836
PROOF_SOURCE: WXZ26_HAM_main.tex#chaos-u@L819-L836
CONTRACT_ID: WXZ.chaos-u
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Wick mild equation for the given HAM; the displayed iteration is formal here.
SOURCE_QUANTIFIERS: At every (t,x), with I₀(1)=1.
SOURCE_CONCLUSION: The formal candidate is 1+∑_{n≥1} Iₙ(f̃_{n,t,x}); the convergence criterion is stated separately in the chaos proposition.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_w, def_sol
ROUTES: -
ROUTE_FOR: -
EDGE: ker_w | WXZ26_HAM_main.tex#chaos-u@L821-L836 | The nth coefficient is the spatial symmetrization of the ordered kernel.
EDGE: def_sol | WXZ26_HAM_main.tex#chaos-u@L819-L822 | Iterate the time-convolved mild equation in Wiener chaos to obtain the kernels of its formal expansion.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: four_ker
KIND: lemma
TITLE: Spatial Fourier transform of an ordered wave kernel
STATEMENT_SOURCE: WXZ26_HAM_main.tex#four_ker@L1568-L1577
PROOF_SOURCE: WXZ26_HAM_main.tex#four_ker@L1568-L1577
CONTRACT_ID: WXZ.four_ker
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Positive-phase Fourier transform in each spatial variable.
SOURCE_QUANTIFIERS: For each n≥1, t>0, x∈ℝ, ξ∈ℝⁿ, with sₙ₊₁=t.
SOURCE_CONCLUSION: f̂_{n,t,x}=exp(ix∑ξⱼ)∫_{simplex}∏ⱼ Ĝ_(sⱼ₊₁−sⱼ)(∑_{i≤j}ξᵢ) ds.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_w
ROUTES: -
ROUTE_FOR: -
EDGE: ker_w | WXZ26_HAM_main.tex#four_ker@L1568-L1577 | Take the spatial Fourier transform of the ordered chain of wave kernels.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: Lapa
KIND: lemma
TITLE: Laplace transform of a wave Fourier mode
STATEMENT_SOURCE: WXZ26_HAM_main.tex#Lapa@L1578-L1588
PROOF_SOURCE: WXZ26_HAM_main.tex#Lapa@L1580-L1588
CONTRACT_ID: WXZ.Lapa
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Re z>0.
SOURCE_QUANTIFIERS: For every η∈ℝ and every such complex z.
SOURCE_CONCLUSION: ∫₀∞ exp(−zr) Ĝᵣ(η)dr=1/(z²+η²).
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: wave-kernel | WXZ26_HAM_main.tex#Lapa@L1581-L1588 | Integrate the sine multiplier using its exponential representation.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: sym_bd
KIND: lemma
TITLE: Spatial symmetrization contracts tensor norms
STATEMENT_SOURCE: WXZ26_HAM_main.tex#sym_bd@L1594-L1602
PROOF_SOURCE: WXZ26_HAM_main.tex#sym_bd@L1594-L1602
CONTRACT_ID: WXZ.sym_bd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The n-fold spatial Hilbert tensor product.
SOURCE_QUANTIFIERS: For every n≥1 and f∈𝓗^⊗n.
SOURCE_CONCLUSION: ‖f̃‖≤‖f‖ because symmetrization is an orthogonal projection.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Nua06.chaos
KIND: external
TITLE: Nualart, Theorem 1.1.1 and formula (1.9)
STATEMENT_SOURCE: external:Nua06#theorem-1.1.1-and-equation-1.9
PROOF_SOURCE: external:Nua06#theorem-1.1.1-and-equation-1.9
CONTRACT_ID: WXZ.ext.Nua06.chaos
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Isonormal Gaussian process on a real Hilbert space.
SOURCE_QUANTIFIERS: For symmetric square-integrable deterministic kernels of each order and every F∈L²(σ(W)).
SOURCE_CONCLUSION: Multiple Wiener integrals of unequal orders are orthogonal, and the equal-order inner product has factor n!. Each F has a unique L² Wiener chaos expansion with Parseval identity.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: iso
KIND: lemma
TITLE: Multiple-integral isometry and orthogonality
STATEMENT_SOURCE: WXZ26_HAM_main.tex#iso@L1443-L1458
PROOF_SOURCE: WXZ26_HAM_main.tex#iso@L1443-L1458
CONTRACT_ID: WXZ.iso
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Multiple Wiener integrals of the given isonormal family on 𝓗.
SOURCE_QUANTIFIERS: For all m,n≥1 and symmetric f∈𝓗^⊙m, g∈𝓗^⊙n; arbitrary kernels are symmetrized.
SOURCE_CONCLUSION: E[I_m(f)I_n(g)] is zero for m≠n and n!⟨f,g⟩ for m=n.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.Nua06.chaos, noise-space
ROUTES: -
ROUTE_FOR: -
EDGE: ext.Nua06.chaos | WXZ26_HAM_main.tex#iso@L1443-L1458 | Use the multiple-integral normalization and Wiener-chaos orthogonality recalled here.
EDGE: noise-space | WXZ26_HAM_main.tex#iso@L1443-L1457 | Take the isonormal process and its spatial Hilbert tensor powers.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: chaos-expansion
KIND: lemma
TITLE: Unique chaos coordinates and Parseval identity
STATEMENT_SOURCE: WXZ26_HAM_main.tex#chaos-expansion@L1459-L1470
PROOF_SOURCE: WXZ26_HAM_main.tex#chaos-expansion@L1459-L1470
CONTRACT_ID: WXZ.chaos-expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F∈L²(Ω,σ(W),P).
SOURCE_QUANTIFIERS: For each such F there is exactly one sequence of symmetric kernels fₙ∈𝓗^⊙n.
SOURCE_CONCLUSION: F=EF+∑Iₙ(fₙ) in L² and E[F²]=(EF)²+∑n!‖fₙ‖².
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.Nua06.chaos, iso
ROUTES: -
ROUTE_FOR: -
EDGE: ext.Nua06.chaos | WXZ26_HAM_main.tex#chaos-expansion@L1459-L1470 | Apply the cited Wiener-chaos decomposition and isometry.
EDGE: iso | WXZ26_HAM_main.tex#chaos-expansion@L1465-L1469 | Sum the squared norms of mutually orthogonal chaos components.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.NP12.hypercontractivity
KIND: external
TITLE: Nourdin and Peccati, Corollary 2.8.14
STATEMENT_SOURCE: external:NP12#corollary-2.8.14
PROOF_SOURCE: external:NP12#corollary-2.8.14
CONTRACT_ID: WXZ.ext.NP12.hypercontractivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A random variable lies in homogeneous Gaussian chaos of order n.
SOURCE_QUANTIFIERS: For each n and each finite real p≥2.
SOURCE_CONCLUSION: Its Lᵖ norm is at most (p−1)^(n/2) times its L² norm.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: chaos_hyp
KIND: lemma
TITLE: Hypercontractive estimate with the kernel norm
STATEMENT_SOURCE: WXZ26_HAM_main.tex#chaos_hyp@L1471-L1478
PROOF_SOURCE: WXZ26_HAM_main.tex#chaos_hyp@L1471-L1478
CONTRACT_ID: WXZ.chaos_hyp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A symmetric f∈𝓗^⊙n.
SOURCE_QUANTIFIERS: For every such kernel and every finite real p≥2.
SOURCE_CONCLUSION: ‖Iₙ(f)‖p≤(p−1)^(n/2)√(n!)‖f‖𝓗^⊗n.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.NP12.hypercontractivity, iso
ROUTES: -
ROUTE_FOR: -
EDGE: ext.NP12.hypercontractivity | WXZ26_HAM_main.tex#chaos_hyp@L1471-L1476 | Apply the cited hypercontractivity inequality on the nth chaos.
EDGE: iso | WXZ26_HAM_main.tex#chaos_hyp@L1475-L1477 | Evaluate the L² norm by the n! isometry.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Nua06.divergence
KIND: external
TITLE: Nualart, Definition 1.3.1 and Proposition 1.3.7
STATEMENT_SOURCE: external:Nua06#definition-1.3.1-and-proposition-1.3.7
PROOF_SOURCE: external:Nua06#definition-1.3.1-and-proposition-1.3.7
CONTRACT_ID: WXZ.ext.Nua06.divergence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: An isonormal Gaussian process and v∈L²(Ω;𝓗) with kernels vₙ∈𝓗^⊙n⊗𝓗.
SOURCE_QUANTIFIERS: For every such v.
SOURCE_CONCLUSION: The divergence is the densely defined closed adjoint of the Malliavin derivative. Its domain is characterized by L² convergence of the series of all-variable symmetrizations in orders n+1, and the sum is δ(v).
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: div
KIND: lemma
TITLE: Skorokhod divergence domain and symmetrized series
STATEMENT_SOURCE: WXZ26_HAM_main.tex#div@L1480-L1493
PROOF_SOURCE: WXZ26_HAM_main.tex#div@L1480-L1493
CONTRACT_ID: WXZ.div
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: An isonormal process and v=∑Iₙ(vₙ)∈L²(Ω;𝓗) with vₙ∈𝓗^⊙n⊗𝓗.
SOURCE_QUANTIFIERS: For every such v, symmetrize its coefficients in all n+1 variables.
SOURCE_CONCLUSION: δ is the densely defined closed adjoint of D. v∈Dom δ iff ∑Iₙ₊₁(ṽₙ) converges in L²(Ω), in which case this series equals δ(v).
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.Nua06.divergence
ROUTES: -
ROUTE_FOR: -
EDGE: ext.Nua06.divergence | WXZ26_HAM_main.tex#div@L1480-L1493 | The cited characterization supplies the domain, closedness, and expansion.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_sol
KIND: definition
TITLE: Skorokhod random-field solution and pointwise uniqueness
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_sol@L1495-L1533
PROOF_SOURCE: WXZ26_HAM_main.tex#def_sol@L1495-L1533
CONTRACT_ID: WXZ.def_sol
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Given the one-dimensional model with fixed time-independent centered Gaussian noise of covariance (cov), and a candidate random field. The prescribed displacement and tested velocity are conditions imposed on the field in the definition.
SOURCE_QUANTIFIERS: On [0,T) with 0<T≤∞, for each compact time subinterval: every x, every t>0 in the interval, every real Schwartz φ, and every y for the physical time integral.
SOURCE_CONCLUSION: A jointly measurable σ(W)-measurable random field, locally L²-bounded on finite space–time rectangles, satisfies u(0,x)=1 and pointwise L² initial continuity; the spatial pairing ∫φ(u(t,·)−1) is Bochner-L² and its norm divided by t tends to zero at 0. First form Ψ_{t,x}(y)=∫₀ᵗG_(t−s)(x−y)u(s,y)ds in Bochner L²; its Fourier representative lies in L²(Ω;𝓗)∩Dom δ and u(t,x)=1+δ(Ψ_{t,x}) in L². Uniqueness means pointwise equality in L² within this class.
CONSTANT_SCOPE: Local bounds may depend on the rectangle. All solution conditions use the given noise and positive horizon.
FROZEN_FILE: lean/p03/anchors/DefSol.lean
FROZEN_DECL: WXZ.IsSkorokhodSolutionOn
FROZEN_ANCHOR_ID: def_sol
FROZEN_ABI_SHA256: 199eed2d432f1a60078a0274a31eb5a7ba23c3d54d2ca9720d2ae8a4ca3bf231
DEPS: model, wave-kernel, div
ROUTES: -
ROUTE_FOR: -
EDGE: model | WXZ26_HAM_main.tex#def_sol@L1495-L1506 | Specify the solution predicate on the stated Wick model and initial data.
EDGE: wave-kernel | WXZ26_HAM_main.tex#def_sol@L1515-L1521 | Convolve with the one-dimensional retarded wave propagator.
EDGE: div | WXZ26_HAM_main.tex#def_sol@L1522-L1528 | The physical time integral must have its representative in the domain of spatial divergence.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: g_sup
KIND: lemma
TITLE: One-dimensional Sobolev sup bound
STATEMENT_SOURCE: WXZ26_HAM_main.tex#g_sup@L1184-L1190
PROOF_SOURCE: WXZ26_HAM_main.tex#g_sup@L1191-L1199
CONTRACT_ID: WXZ.g_sup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real g∈W¹,²(ℝ).
SOURCE_QUANTIFIERS: For every such g, using its continuous representative.
SOURCE_CONCLUSION: ‖g‖∞≤√2‖g‖₂^(1/2)‖g′‖₂^(1/2), by integration of (g²)′ and density.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_prod#weighted-interpolation
KIND: step
TITLE: Square regularity and weighted Fourier interpolation
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_prod-weighted-interpolation@L1167-L1170
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_prod-weighted-interpolation@L1200-L1232
CONTRACT_ID: WXZ.lem_prod#weighted-interpolation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4<H<1/2, s=1/2−H∈(0,3/4), real g∈W¹,²(ℝ).
SOURCE_QUANTIFIERS: For every such g.
SOURCE_CONCLUSION: g²∈W¹,²∩𝓗 and ‖g²‖𝓗≤C_H‖g‖₂^(1+H)‖g′‖₂^(1−H) by interpolation of g² and its derivative.
CONSTANT_SCOPE: C_H depends only on H, uniformly in g.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: g_sup, plan, noise-space
ROUTES: -
ROUTE_FOR: -
EDGE: g_sup | WXZ26_HAM_main.tex#lem_prod-weighted-interpolation@L1200-L1208 | Bound both square and derivative in L² using the sup norm of g.
EDGE: plan | WXZ26_HAM_main.tex#lem_prod-weighted-interpolation@L1209-L1223 | Identify the Fourier endpoints after Hölder interpolation.
EDGE: noise-space | WXZ26_HAM_main.tex#lem_prod-weighted-interpolation@L1211-L1216 | Use the weighted spectral formula for the interpolated noise norm.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: g-scale
KIND: lemma
TITLE: Dilation of normalized Sobolev profiles
STATEMENT_SOURCE: WXZ26_HAM_main.tex#g-scale@L1246-L1256
PROOF_SOURCE: WXZ26_HAM_main.tex#g-scale@L1247-L1256
CONTRACT_ID: WXZ.g-scale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4<H<1/2. Real g∈W¹,²(ℝ) of unit L² norm.
SOURCE_QUANTIFIERS: For each such g and every λ>0 set g_λ(x)=√λ g(λx).
SOURCE_CONCLUSION: ‖g_λ‖₂=1, ‖g_λ²‖𝓗=λ^(1−H)‖g²‖𝓗, and ‖g′_λ‖₂²=λ²‖g′‖₂².
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: noise-space, lem_prod#weighted-interpolation
ROUTES: -
ROUTE_FOR: -
EDGE: noise-space | WXZ26_HAM_main.tex#g-scale@L1247-L1255 | The weighted Fourier norm gives the dilation exponent of the square.
EDGE: lem_prod#weighted-interpolation | WXZ26_HAM_main.tex#g-scale@L1247-L1255 | Apply square membership for every H¹ profile before comparing the scaled covariance norm.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_prod#finite-positive
KIND: step
TITLE: Strict positivity and finiteness of the variational supremum
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_prod-finite-positive@L1171-L1171
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_prod-finite-positive@L1237-L1259
CONTRACT_ID: WXZ.lem_prod#finite-positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4<H<1/2.
SOURCE_QUANTIFIERS: For each such H.
SOURCE_CONCLUSION: 0<G_H<∞. A coercive one-variable bound gives finiteness, and small dilations of any unit profile give a positive variational value.
CONSTANT_SCOPE: G_H depends only on H; small λ may depend on g and H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: G_H, lem_prod#weighted-interpolation, g-scale
ROUTES: -
ROUTE_FOR: -
EDGE: G_H | WXZ26_HAM_main.tex#lem_prod-finite-positive@L1237-L1241 | Bound the supremum on unit profiles then test by a scaled profile.
EDGE: lem_prod#weighted-interpolation | WXZ26_HAM_main.tex#lem_prod-finite-positive@L1237-L1241 | Reduce the upper bound to sup_{z≥0}(C_H z^(1−H)−z²).
EDGE: g-scale | WXZ26_HAM_main.tex#lem_prod-finite-positive@L1251-L1259 | Small dilations yield a strictly positive trial value since 1−H<2.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: M_exp
KIND: lemma
TITLE: Exact scaling of the penalized variational supremum
STATEMENT_SOURCE: WXZ26_HAM_main.tex#M_exp@L1171-L1177
PROOF_SOURCE: WXZ26_HAM_main.tex#M_exp@L1260-L1269
CONTRACT_ID: WXZ.M_exp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4<H<1/2.
SOURCE_QUANTIFIERS: For each H and every κ>0, take the supremum over all unit g∈W¹,²(ℝ).
SOURCE_CONCLUSION: sup_g (κ‖g²‖𝓗−‖g′‖₂²)=κ^(2/(1+H))G_H.
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: g-scale, G_H
ROUTES: -
ROUTE_FOR: -
EDGE: g-scale | WXZ26_HAM_main.tex#M_exp@L1260-L1268 | Choose λ=κ^(1/(1+H)) and use the bijection on unit profiles.
EDGE: G_H | WXZ26_HAM_main.tex#M_exp@L1263-L1268 | Identify the unit-coefficient penalized supremum G_H after spatial scaling.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_prod
KIND: lemma
TITLE: Product estimate and variational constant properties
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_prod@L1165-L1181
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_prod@L1183-L1273
CONTRACT_ID: WXZ.lem_prod
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4<H<1/2. G_H is defined by (G_H).
SOURCE_QUANTIFIERS: For all g∈W¹,²(ℝ), then for the fixed G_H and for every κ>0.
SOURCE_CONCLUSION: g²∈𝓗 and ‖g²‖𝓗≤C_H‖g‖₂^(1+H)‖g′‖₂^(1−H); 0<G_H<∞ and the κ-weighted supremum equals κ^(2/(1+H))G_H.
CONSTANT_SCOPE: C_H is uniform in g; the same G_H occurs for every κ.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_prod#weighted-interpolation, lem_prod#finite-positive, M_exp
ROUTES: -
ROUTE_FOR: -
EDGE: lem_prod#weighted-interpolation | WXZ26_HAM_main.tex#lem_prod@L1223-L1232 | Prove the square estimate for all Sobolev functions.
EDGE: lem_prod#finite-positive | WXZ26_HAM_main.tex#lem_prod@L1237-L1259 | Establish both bounds on the same variational supremum.
EDGE: M_exp | WXZ26_HAM_main.tex#lem_prod@L1260-L1269 | Obtain its exact κ-scaling.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Tes14.selfadjoint
KIND: external
TITLE: Teschl, Theorem 6.4, bounded perturbation
STATEMENT_SOURCE: external:Tes14#theorem-6.4
PROOF_SOURCE: external:Tes14#theorem-6.4
CONTRACT_ID: WXZ.ext.Tes14.selfadjoint
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A self-adjoint operator and a bounded symmetric perturbation.
SOURCE_QUANTIFIERS: For such perturbations on the domain of the unperturbed operator.
SOURCE_CONCLUSION: The perturbed operator is self-adjoint on that domain.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Tes14.minmax
KIND: external
TITLE: Teschl, Theorem 4.12 at n=1
STATEMENT_SOURCE: external:Tes14#theorem-4.12-n-1
PROOF_SOURCE: external:Tes14#theorem-4.12-n-1
CONTRACT_ID: WXZ.ext.Tes14.minmax
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A semibounded self-adjoint operator.
SOURCE_QUANTIFIERS: Over normalized vectors in its domain.
SOURCE_CONCLUSION: The bottom of its spectrum is the infimum of the Rayleigh quotient.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Tes14.essential-spectrum
KIND: external
TITLE: Teschl, Theorem 10.2, essential spectrum
STATEMENT_SOURCE: external:Tes14#theorem-10.2
PROOF_SOURCE: external:Tes14#theorem-10.2
CONTRACT_ID: WXZ.ext.Tes14.essential-spectrum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional free Schrödinger operator perturbed by a real Schwartz potential (the case invoked).
SOURCE_QUANTIFIERS: For every such potential.
SOURCE_CONCLUSION: The essential spectrum is [0,∞).
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Tes14.ground-state
KIND: external
TITLE: Teschl, Theorem 10.13, positive ground state
STATEMENT_SOURCE: external:Tes14#theorem-10.13
PROOF_SOURCE: external:Tes14#theorem-10.13
CONTRACT_ID: WXZ.ext.Tes14.ground-state
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional real Schrödinger operator in the discrete-ground-state case invoked here.
SOURCE_QUANTIFIERS: For a discrete eigenvalue at the bottom of the spectrum.
SOURCE_CONCLUSION: There exists a strictly positive ground-state eigenfunction.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Sim82.decay
KIND: external
TITLE: Simon, Theorem C.3.4, exponential decay
STATEMENT_SOURCE: external:Sim82#theorem-C.3.4-p498
PROOF_SOURCE: external:Sim82#theorem-C.3.4-p498
CONTRACT_ID: WXZ.ext.Sim82.decay
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A real rapidly decaying bounded potential for −½d²/dx² and the discrete eigenvalue below the essential spectrum used here.
SOURCE_QUANTIFIERS: For an eigenfunction at that eigenvalue.
SOURCE_CONCLUSION: The eigenfunction decays exponentially at infinity.
CONSTANT_SCOPE: The decay rate may depend on the potential and eigenvalue.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: spec_val
KIND: definition
TITLE: Potential variational spectral value
STATEMENT_SOURCE: WXZ26_HAM_main.tex#spec_val@L1282-L1298
PROOF_SOURCE: WXZ26_HAM_main.tex#spec_val@L1294-L1298
CONTRACT_ID: WXZ.spec_val
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V is a real Schwartz potential.
SOURCE_QUANTIFIERS: For each V take the supremum over g∈W¹,²(ℝ), ‖g‖₂=1.
SOURCE_CONCLUSION: Λ(V)=sup_g(∫Vg²−‖g′‖₂²).
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: spec_bot
KIND: lemma
TITLE: Bottom of the Schrödinger spectrum
STATEMENT_SOURCE: WXZ26_HAM_main.tex#spec_bot@L1282-L1311
PROOF_SOURCE: WXZ26_HAM_main.tex#spec_bot@L1292-L1319
CONTRACT_ID: WXZ.spec_bot
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real V∈𝒮(ℝ), L_V=−d²/dx²−V on W²,²(ℝ).
SOURCE_QUANTIFIERS: For each such V, infimize the Rayleigh quotient on the unit operator-domain sphere.
SOURCE_CONCLUSION: L_V is self-adjoint and inf σ(L_V)=inf_g ⟨L_Vg,g⟩=−Λ(V), with the equivalent W¹,² variational domain.
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.Tes14.selfadjoint, ext.Tes14.minmax, spec_val
ROUTES: -
ROUTE_FOR: -
EDGE: ext.Tes14.selfadjoint | WXZ26_HAM_main.tex#spec_bot@L1292-L1293 | Apply bounded perturbation to multiplication by −V.
EDGE: ext.Tes14.minmax | WXZ26_HAM_main.tex#spec_bot@L1301-L1311 | Use the n=1 spectral variational principle.
EDGE: spec_val | WXZ26_HAM_main.tex#spec_bot@L1312-L1319 | Integrate by parts and pass by density from W²,² to the form domain used for Λ(V).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_pot
KIND: definition
TITLE: Classical wave problem with potential and constant initial data
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_pot@L1322-L1333
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_pot@L1322-L1333
CONTRACT_ID: WXZ.wave_pot
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V is real Schwartz on ℝ.
SOURCE_QUANTIFIERS: For each (t,x)∈ℝ₊×ℝ, with data at every x.
SOURCE_CONCLUSION: w_tt=w_xx+Vw, w(0,x)=1, w_t(0,x)=0. The spatial operator acts as a differential expression since the constant initial function lies outside L².
CONSTANT_SCOPE: No auxiliary constant or witness.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_ser#picard-bound
KIND: step
TITLE: Uniform factorial majorant for deterministic Picard terms
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_ser-picard-bound@L1345-L1355
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_ser-picard-bound@L1345-L1355
CONTRACT_ID: WXZ.wave_ser#picard-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V real Schwartz and the n-fold wave Picard iterates of unit data.
SOURCE_QUANTIFIERS: For every n≥1, t≥0 and x∈ℝ.
SOURCE_CONCLUSION: The absolute value of the nth term is ≤‖V‖∞ⁿ t^(2n)/(2n)! by time convolution with (t−s).
CONSTANT_SCOPE: Bound uniform in x and on bounded time strips.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_w, wave-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: ker_w | WXZ26_HAM_main.tex#wave_ser-picard-bound@L1344-L1348 | Use the iterated kernels and bound each V by its sup norm.
EDGE: wave-kernel | WXZ26_HAM_main.tex#wave_ser-picard-bound@L1345-L1352 | Use G≥0 and mass t to induct by one time convolution.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_ser
KIND: lemma
TITLE: Uniformly convergent deterministic wave Picard representation
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_ser@L1336-L1363
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_ser@L1336-L1363
CONTRACT_ID: WXZ.wave_ser
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real V∈𝒮(ℝ); unit displacement and zero initial velocity.
SOURCE_QUANTIFIERS: For every t≥0 and x∈ℝ and each finite strip [0,T]×ℝ.
SOURCE_CONCLUSION: The unique strip-bounded mild solution is w_V=1+∑∫f_{n,t,x}∏V. Its series converges uniformly on finite strips, and sup_x |w_V(t,x)|≤cosh(t√‖V‖∞).
CONSTANT_SCOPE: Exact majorant for each V, independent of x.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave_pot, ker_w, wave_ser#picard-bound
ROUTES: -
ROUTE_FOR: -
EDGE: wave_pot | WXZ26_HAM_main.tex#wave_ser@L1331-L1344 | Iterate the initial-value problem in its mild form.
EDGE: ker_w | WXZ26_HAM_main.tex#wave_ser@L1336-L1344 | Identify the Picard coefficients with the ordered wave kernels.
EDGE: wave_ser#picard-bound | WXZ26_HAM_main.tex#wave_ser@L1345-L1362 | Sum the uniform factorial majorant on each strip and iterate for uniqueness.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_grow#strip-derivatives
KIND: step
TITLE: Classical regularity and second derivative bounds on strips
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_grow-strip-derivatives@L1364-L1367
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_grow-strip-derivatives@L1364-L1367
CONTRACT_ID: WXZ.wave_grow#strip-derivatives
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real Schwartz V and the mild wave solution of the unit initial data.
SOURCE_QUANTIFIERS: On every finite time strip, for all derivatives up to total order two.
SOURCE_CONCLUSION: w_V is classical, with these derivatives bounded uniformly on the strip.
CONSTANT_SCOPE: Bounds may depend on V and the strip horizon.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave_ser
ROUTES: -
ROUTE_FOR: -
EDGE: wave_ser | WXZ26_HAM_main.tex#wave_grow-strip-derivatives@L1364-L1367 | Differentiate the bounded mild solution using the bounded derivatives of V.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_grow#ground-state
KIND: step
TITLE: Positive normalized Schrödinger ground state
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_grow-ground-state@L1379-L1389
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_grow-ground-state@L1379-L1389
CONTRACT_ID: WXZ.wave_grow#ground-state
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real V∈𝒮(ℝ), Λ(V)>0.
SOURCE_QUANTIFIERS: For each such V there exists ψ∈W²,²(ℝ), strictly positive and normalized in L².
SOURCE_CONCLUSION: −Λ(V) is a discrete lowest eigenvalue and −L_Vψ=Λ(V)ψ.
CONSTANT_SCOPE: ψ depends on V; ‖ψ‖₂=1.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: spec_bot, ext.Tes14.essential-spectrum, ext.Tes14.ground-state
ROUTES: -
ROUTE_FOR: -
EDGE: spec_bot | WXZ26_HAM_main.tex#wave_grow-ground-state@L1381-L1382 | The spectral bottom is −Λ(V)<0.
EDGE: ext.Tes14.essential-spectrum | WXZ26_HAM_main.tex#wave_grow-ground-state@L1379-L1382 | The threshold 0 separates the spectral bottom from the essential spectrum.
EDGE: ext.Tes14.ground-state | WXZ26_HAM_main.tex#wave_grow-ground-state@L1383-L1388 | Choose a strictly positive normalized eigenfunction at this bottom.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_grow#ground-state-decay
KIND: step
TITLE: Integrable ground state and two spatial derivatives
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_grow-ground-state-decay@L1393-L1403
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_grow-ground-state-decay@L1393-L1403
CONTRACT_ID: WXZ.wave_grow#ground-state-decay
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real Schwartz V with Λ(V)>0 and its normalized ground state ψ.
SOURCE_QUANTIFIERS: For each such V and ψ, at both spatial infinities.
SOURCE_CONCLUSION: ψ is smooth; ψ, ψ′, ψ″ decay exponentially and lie in L¹.
CONSTANT_SCOPE: Constants depend on V and ψ.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave_grow#ground-state, ext.Sim82.decay
ROUTES: -
ROUTE_FOR: -
EDGE: wave_grow#ground-state | WXZ26_HAM_main.tex#wave_grow-ground-state-decay@L1394-L1401 | Use the eigen-equation for ψ″ and its eigenvalue for L_V/2.
EDGE: ext.Sim82.decay | WXZ26_HAM_main.tex#wave_grow-ground-state-decay@L1393-L1399 | Apply Simon’s decay theorem to L_V/2 at eigenvalue −Λ(V)/2.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_grow#tested-ode
KIND: step
TITLE: Ground-state testing reduces the wave to a scalar ODE
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_grow-tested-ode@L1405-L1428
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_grow-tested-ode@L1405-L1428
CONTRACT_ID: WXZ.wave_grow#tested-ode
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Real Schwartz V, Λ(V)>0 and its positive normalized ground state.
SOURCE_QUANTIFIERS: For every t≥0 set F(t)=∫ψ(x)w_V(t,x)dx.
SOURCE_CONCLUSION: F″=Λ(V)F, F(0)=‖ψ‖₁, F′(0)=0 and hence F(t)=‖ψ‖₁ cosh(t√Λ(V)).
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave_grow#strip-derivatives, wave_grow#ground-state-decay, wave_grow#ground-state, wave_pot
ROUTES: -
ROUTE_FOR: -
EDGE: wave_grow#strip-derivatives | WXZ26_HAM_main.tex#wave_grow-tested-ode@L1411-L1415 | Bounds permit differentiating under the integral and transfer of the spatial operator.
EDGE: wave_grow#ground-state-decay | WXZ26_HAM_main.tex#wave_grow-tested-ode@L1411-L1415 | Integrable derivatives and boundary decay justify both integrations by parts.
EDGE: wave_grow#ground-state | WXZ26_HAM_main.tex#wave_grow-tested-ode@L1417-L1425 | Insert the eigen-equation and positivity of ψ.
EDGE: wave_pot | WXZ26_HAM_main.tex#wave_grow-tested-ode@L1417-L1425 | Substitute the wave PDE and its initial displacement and velocity.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: wave_grow
KIND: lemma
TITLE: Spatial supremum lower bound for the wave
STATEMENT_SOURCE: WXZ26_HAM_main.tex#wave_grow@L1369-L1376
PROOF_SOURCE: WXZ26_HAM_main.tex#wave_grow@L1378-L1435
CONTRACT_ID: WXZ.wave_grow
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V∈𝒮(ℝ) is real and Λ(V)>0.
SOURCE_QUANTIFIERS: For each such V and every t≥0.
SOURCE_CONCLUSION: sup_x |w_V(t,x)|≥cosh(t√Λ(V)).
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave_grow#tested-ode
ROUTES: -
ROUTE_FOR: -
EDGE: wave_grow#tested-ode | WXZ26_HAM_main.tex#wave_grow@L1426-L1434 | Bound the explicit ground-state average by its positive mass times the supremum.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Ger12.series
KIND: external
TITLE: Gerhold, Theorem 1, factorial power series asymptotic
STATEMENT_SOURCE: external:Ger12#theorem-1
PROOF_SOURCE: external:Ger12#theorem-1
CONTRACT_ID: WXZ.ext.Ger12.series
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Specialization of the Hadamard–Mittag-Leffler asymptotic with positive real exponent a.
SOURCE_QUANTIFIERS: For fixed a>0 as x→+∞.
SOURCE_CONCLUSION: ∑_{n≥0}xⁿ/(n!)ᵃ is asymptotic to (2π)^((1−a)/2) a^(−1/2) x^((1−a)/(2a))exp(a x^(1/a)).
CONSTANT_SCOPE: The asymptotic is for each fixed a.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: stir
KIND: lemma
TITLE: Stirling comparison for Γ(an+1)
STATEMENT_SOURCE: WXZ26_HAM_main.tex#stir@L1612-L1619
PROOF_SOURCE: WXZ26_HAM_main.tex#stir@L1641-L1643
CONTRACT_ID: WXZ.stir
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0.
SOURCE_QUANTIFIERS: For each fixed a as integer n→∞.
SOURCE_CONCLUSION: Γ(an+1)∼(2π)^((1−a)/2)√a (n!)ᵃ a^(an) n^((1−a)/2) by Stirling’s formula.
CONSTANT_SCOPE: a is fixed.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: gam_low
KIND: lemma
TITLE: Factorial lower bound uniform in n
STATEMENT_SOURCE: WXZ26_HAM_main.tex#gam_low@L1620-L1624
PROOF_SOURCE: WXZ26_HAM_main.tex#gam_low@L1614-L1624
CONTRACT_ID: WXZ.gam_low
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0.
SOURCE_QUANTIFIERS: For each a>0 there is c_a>0 such that for every integer n≥1.
SOURCE_CONCLUSION: Γ(an+1)≥c_aⁿ (n!)ᵃ.
CONSTANT_SCOPE: c_a depends only on a.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: stir
ROUTES: -
ROUTE_FOR: -
EDGE: stir | WXZ26_HAM_main.tex#gam_low@L1614-L1623 | Absorb the subexponential factor and finitely many initial n in the exponential base.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: series-asymp
KIND: lemma
TITLE: Sharp factorial-power series asymptotic
STATEMENT_SOURCE: WXZ26_HAM_main.tex#series-asymp@L1626-L1631
PROOF_SOURCE: WXZ26_HAM_main.tex#series-asymp@L1644-L1646
CONTRACT_ID: WXZ.series-asymp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0.
SOURCE_QUANTIFIERS: For each fixed a, as x→+∞.
SOURCE_CONCLUSION: ∑_{n≥0}xⁿ/(n!)ᵃ∼(2π)^((1−a)/2) a^(−1/2) x^((1−a)/(2a)) exp(a x^(1/a)).
CONSTANT_SCOPE: a is fixed.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.Ger12.series
ROUTES: -
ROUTE_FOR: -
EDGE: ext.Ger12.series | WXZ26_HAM_main.tex#series-asymp@L1644-L1646 | Use the cited asymptotic for the Hadamard–Mittag-Leffler series.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: series
KIND: lemma
TITLE: Global stretched-exponential bound for the factorial-power series
STATEMENT_SOURCE: WXZ26_HAM_main.tex#series@L1632-L1637
PROOF_SOURCE: WXZ26_HAM_main.tex#series@L1626-L1637
CONTRACT_ID: WXZ.series
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>0.
SOURCE_QUANTIFIERS: For each a>0 there is C_a>0 for every x≥0.
SOURCE_CONCLUSION: ∑_{n≥0}xⁿ/(n!)ᵃ≤C_a exp(C_a x^(1/a)).
CONSTANT_SCOPE: C_a depends only on a, uniform for x≥0.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: series-asymp
ROUTES: -
ROUTE_FOR: -
EDGE: series-asymp | WXZ26_HAM_main.tex#series@L1626-L1636 | Enlarge the coefficient in the exponential and bound the series on a compact initial interval.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.BCC22
KIND: external
TITLE: Balan, Chen and Chen, Theorem 1.6
STATEMENT_SOURCE: external:BCC22#theorem-1.6
PROOF_SOURCE: external:BCC22#theorem-1.6
CONTRACT_ID: WXZ.ext.BCC22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Their time-independent Wick wave equation (1.1), noise amplitude √θ, θ>0, unit displacement and zero initial velocity. Either Assumption A (absolutely continuous covariance and spectral measure, homogeneous γ of degree −α, γ=K*K for K≥0) with 0<α<d≤3, or B (white spatial noise, d≤2).
SOURCE_QUANTIFIERS: For each such model, all real p≥2, all t>0 and x∈ℝᵈ; for each fixed x take t_p=(p−1)^(1/(4−α))t→∞; for B set α=d and M=M(δ₀,1).
SOURCE_CONCLUSION: A unique BCC22 Definition 2.1 solution belongs pointwise to Lᵖ. Dividing log‖u(t,x)‖p by t_p^((4−α)/(3−α)) gives joint limit θ^(1/(3−α)) 2^(−α/(2(3−α))) (3−α)/2 [2√M/(4−α)]^((4−α)/(3−α)), M=M(γ,1). Equations (1.10)–(1.11) give fixed-parameter forms.
CONSTANT_SCOPE: The limit is common to all allowed p,t sequences and fixed x. The solution predicate and constants here are BCC22’s.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.BCC22.covariance-cases
KIND: external
TITLE: BCC22, Assumption B and Example 1.3
STATEMENT_SOURCE: external:BCC22#assumption-B-and-example-1.3
PROOF_SOURCE: external:BCC22#assumption-B-and-example-1.3
CONTRACT_ID: WXZ.ext.BCC22.covariance-cases
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Spatial white noise or Riesz covariances.
SOURCE_QUANTIFIERS: In d≤2 for δ₀, or in d dimensions for 0<α<d and γ(x)=|x|^(−α).
SOURCE_CONCLUSION: Assumption B has μ(dξ)=(2π)^(−d)dξ; Example 1.3 identifies the Riesz spectral density C_{d,α}|ξ|^(α−d) and positive square factor proportional to |x|^(−(d+α)/2).
CONSTANT_SCOPE: The Riesz constants are positive and depend only on d,α; positive scalar multiples preserve the factorization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.BCC22.variational
KIND: external
TITLE: BCC22, variational convention (1.7)
STATEMENT_SOURCE: external:BCC22#equation-1.7
PROOF_SOURCE: external:BCC22#equation-1.7
CONTRACT_ID: WXZ.ext.BCC22.variational
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Covariance is a nonnegative definite measure γ, in the setting of their asymptotic theorem.
SOURCE_QUANTIFIERS: For θ>0 take the supremum over unit W¹,²(ℝᵈ) profiles.
SOURCE_CONCLUSION: M(γ,θ)=sup_g (⟨g²*γ,g²⟩^(1/2)−θ‖∇g‖₂²/2). The theorem uses M(γ,1).
CONSTANT_SCOPE: All coefficients are fixed by the stated normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext_sol_unique#covariance-cases
KIND: application
TITLE: BCC22 hypotheses on the white and Riesz branches
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_sol_unique-covariance-cases@L793-L798
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_sol_unique-covariance-cases@L793-L798
CONTRACT_ID: WXZ.ext_sol_unique#covariance-cases
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1/2≤H<1, d=1 and the normalized spectral covariance (cov).
SOURCE_QUANTIFIERS: For each H in that interval, with θ=1.
SOURCE_CONCLUSION: At H=1/2 the noise is spatial white and satisfies BCC22 B. At 1/2<H<1 set α=2−2H∈(0,1); the normalized positive multiple of the one-dimensional Riesz covariance satisfies A.
CONSTANT_SCOPE: The positive multiple is fixed by density (2π)⁻¹|ξ|^(1−2H).
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: model, ext.BCC22.covariance-cases
ROUTES: -
ROUTE_FOR: -
EDGE: model | WXZ26_HAM_main.tex#ext_sol_unique-covariance-cases@L793-L798 | Match the paper’s H and Fourier normalization to the external model.
EDGE: ext.BCC22.covariance-cases | WXZ26_HAM_main.tex#ext_sol_unique-covariance-cases@L793-L798 | The invoked theorem has distinct white and Riesz hypotheses; its example and Assumption B identify the two cases.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Signed text invokes BCC22 at 793; its primary source supplies the identification of the applicable covariance examples. The spectral exponent is explained at 981–987. WXZ uses exp(+ixξ) at 529–532; BCC22 uses exp(−ixξ) below (1.1). Reflection ξ↦−ξ preserves the even spectral measure on both branches.

NODE: ext_sol_unique#solution-class
KIND: step
TITLE: Identify smooth-range mild solutions for the two integration orders
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_sol_unique-solution-class@L793-L793
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_sol_unique-solution-class@L793-L793
CONTRACT_ID: WXZ.ext_sol_unique#solution-class
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1/2≤H<1, given normalized Gaussian noise and positive horizon; use the matching BCC22 model.
SOURCE_QUANTIFIERS: For each H and T, for existence in the WXZ class and uniqueness against every solution in that class, pointwise in (t,x).
SOURCE_CONCLUSION: The BCC22 solution supplies a jointly measurable local-L² version, the tested initial conditions and the time-first physical convolution in Dom δ of Definition (def_sol); uniqueness transfers to every WXZ solution on its horizon.
CONSTANT_SCOPE: Same noise, same field at each fixed point in L²; no interchange of quantifiers or global event of equality.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext_sol_unique#covariance-cases, ext.BCC22, def_sol
ROUTES: -
ROUTE_FOR: -
EDGE: ext_sol_unique#covariance-cases | WXZ26_HAM_main.tex#ext_sol_unique-solution-class@L793-L793 | Discharge the external theorem’s white or Riesz covariance premise.
EDGE: ext.BCC22 | WXZ26_HAM_main.tex#ext_sol_unique-solution-class@L793-L793 | Use existence and uniqueness in BCC22’s own Definition 2.1 class, including all finite real moments.
EDGE: def_sol | WXZ26_HAM_main.tex#ext_sol_unique-solution-class@L793-L793 | Use the solution class whose solvability is claimed to extend.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Line 793 asserts this transfer. BCC22 Definition 2.1 takes divergence at each time before integrating in time. The manuscript’s unnumbered extension does not spell out the transfer to the time-first Bochner/Fourier divergence, measurable local version, tested velocity, and uniqueness among all WXZ solutions on [0,T). BCC22 Theorem 1.6 gives uniqueness in its own class. This includes identifying the BCC22 §2.1 Hilbert completion of compactly supported smooth tests with the WXZ weighted Fourier realization on real tests, under the reflected frequency convention.

NODE: ext_sol_unique
KIND: theorem
TITLE: Sharp solvability criterion for all H<1
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_sol_unique@L793-L793
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_sol_unique@L793-L793
CONTRACT_ID: WXZ.ext_sol_unique
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Given the one-dimensional, time-independent centered Gaussian noise with covariance (cov) and unit displacement and zero tested velocity. H<1.
SOURCE_QUANTIFIERS: For each H<1 and each 0<T≤∞ on the given noise.
SOURCE_CONCLUSION: There exists a unique Skorokhod random-field solution on [0,T) iff H>−1/4, with uniqueness in the pointwise L² sense of (def_sol).
CONSTANT_SCOPE: Positive horizon may be arbitrary; the threshold is independent of the horizon and spatial point.
FROZEN_FILE: lean/p03/anchors/ExtSolUnique.lean
FROZEN_DECL: WXZ.uniqueSolutionOn_iff_lt_one
FROZEN_ANCHOR_ID: ext_sol_unique
FROZEN_ABI_SHA256: 6f4ccac1da0c7e1adac6ad9debe9eb3b4208bcb4d84f5c6d8e60335ecd095af9
DEPS: thm_ham, ext_sol_unique#solution-class
ROUTES: -
ROUTE_FOR: -
EDGE: thm_ham | WXZ26_HAM_main.tex#ext_sol_unique@L793-L793 | Use the rough theorem for H<1/2, including all cases H≤−1/4.
EDGE: ext_sol_unique#solution-class | WXZ26_HAM_main.tex#ext_sol_unique@L793-L793 | Supply existence and uniqueness in the same class for 1/2≤H<1.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext_mom#normalization
KIND: step
TITLE: Normalize the external scale and variational constant
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_mom-normalization@L793-L797
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_mom-normalization@L793-L797
CONTRACT_ID: WXZ.ext_mom#normalization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1/2≤H<1, α=2−2H, external intensity θ=1 and the paper’s normalized spectral covariance.
SOURCE_QUANTIFIERS: For each such H, and all t>0, p≥2 when matching time scales.
SOURCE_CONCLUSION: M(γ,1)=2^((1−H)/(1+H))G_H; t_p^((4−α)/(3−α))=t_{p,H}, and the prefactor in BCC22 (1.9) becomes K_H.
CONSTANT_SCOPE: The conversion is exact, using the same fixed variational supremum and Fourier normalization.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: tpHK, ext.BCC22, ext_mom#profile-scaling
ROUTES: -
ROUTE_FOR: -
EDGE: tpHK | WXZ26_HAM_main.tex#ext_mom-normalization@L793-L797 | Identify the claimed coefficient and scale with the paper’s notation.
EDGE: ext.BCC22 | WXZ26_HAM_main.tex#ext_mom-normalization@L793-L797 | Substitute the converted variational quantity and exponent into the external limit.
EDGE: ext_mom#profile-scaling | WXZ26_HAM_main.tex#ext_mom-normalization@L793-L797 | Replace the external variational value by the stated multiple of G_H before substituting into the moment-rate formula.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lines 985–987 also display the scale identity. This is the paper’s explicit scaling assertion.

NODE: ext_mom#smooth
KIND: application
TITLE: Transfer the joint limit on the white and smoother interval
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_mom-smooth@L793-L797
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_mom-smooth@L793-L797
CONTRACT_ID: WXZ.ext_mom#smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1/2≤H<1, u is a solution to the normalized Wick wave equation in the WXZ class.
SOURCE_QUANTIFIERS: For a global solution on [0,∞), for each such H and field, then all finite real p≥2, (t,x) and, for the limit, each fixed x.
SOURCE_CONCLUSION: u(t,x) belongs to Lᵖ for all finite real p≥2, t≥0, x∈ℝ. For every fixed x, log‖u(t,x)‖p / t_{p,H} tends to K_H jointly as t_{p,H}→∞ through p≥2, t>0.
CONSTANT_SCOPE: For each fixed H, G_H is the single positive finite supremum defined in (G_H); K_H is (tpHK) evaluated at that same G_H. Both specializations share the variational witness, independently of p,t,x.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.BCC22, ext_sol_unique#covariance-cases, ext_sol_unique#solution-class, ext_mom#normalization, def_sol
ROUTES: -
ROUTE_FOR: -
EDGE: ext.BCC22 | WXZ26_HAM_main.tex#ext_mom-smooth@L793-L797 | Use both Lᵖ membership and the external joint asymptotics on its stated branches.
EDGE: ext_sol_unique#covariance-cases | WXZ26_HAM_main.tex#ext_mom-smooth@L793-L797 | Check external covariance hypotheses and unit noise strength.
EDGE: ext_sol_unique#solution-class | WXZ26_HAM_main.tex#ext_mom-smooth@L793-L797 | Identify the field in the WXZ proposition with the field of the external theorem.
EDGE: ext_mom#normalization | WXZ26_HAM_main.tex#ext_mom-smooth@L793-L797 | Transfer the scale and numerical constant without changing the variational witness.
EDGE: def_sol | WXZ26_HAM_main.tex#ext_mom-smooth@L793-L793 | At t=0 the prescribed u(0,x)=1 gives every finite moment. BCC22 supplies the corresponding conclusion for positive times.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext_mom
KIND: theorem
TITLE: Joint moment asymptotics over the extended H range
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_mom@L793-L797
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_mom@L793-L797
CONTRACT_ID: WXZ.ext_mom
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Given the one-dimensional, time-independent centered Gaussian noise with covariance (cov) and unit displacement and zero tested velocity. −1/4<H<1, u a solution to (ham).
SOURCE_QUANTIFIERS: For a global solution on [0,∞), for each H and such u, for all finite real p≥2 and (t,x)∈ℝ₊×ℝ; at each fixed x take the joint limit along p≥2,t>0 with t_{p,H}→∞.
SOURCE_CONCLUSION: u(t,x) belongs to Lᵖ for all finite real p≥2, t≥0, x∈ℝ. For every fixed x, log‖u(t,x)‖p / t_{p,H} tends to K_H jointly as t_{p,H}→∞ through p≥2, t>0.
CONSTANT_SCOPE: For each fixed H, G_H is the single positive finite supremum defined in (G_H); K_H is (tpHK) evaluated at that same G_H. Both specializations share the variational witness, independently of p,t,x.
FROZEN_FILE: lean/p03/anchors/ExtMom.lean
FROZEN_DECL: WXZ.solution_exact_moments_lt_one
FROZEN_ANCHOR_ID: ext_mom
FROZEN_ABI_SHA256: 11a29574fd04aca967de2f389a1dd4c34089e0f566756242973e8658c973ff0d
DEPS: thm_mom, ext_mom#smooth
ROUTES: -
ROUTE_FOR: -
EDGE: thm_mom | WXZ26_HAM_main.tex#ext_mom@L793-L793 | Apply the rough moment theorem when H<1/2.
EDGE: ext_mom#smooth | WXZ26_HAM_main.tex#ext_mom@L793-L797 | Supply the same theorem with converted constant throughout 1/2≤H<1.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: cor_mom
KIND: theorem
TITLE: Large-time and high-moment specializations with one coefficient
STATEMENT_SOURCE: WXZ26_HAM_main.tex#cor_mom@L769-L790
PROOF_SOURCE: WXZ26_HAM_main.tex#cor_mom@L766-L790
CONTRACT_ID: WXZ.cor_mom
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Given the one-dimensional, time-independent centered Gaussian noise with covariance (cov) and unit displacement and zero tested velocity. −1/4<H<1/2 and u the solution.
SOURCE_QUANTIFIERS: For a global solution on [0,∞), fix H in the rough range and x∈ℝ. For every fixed finite real p≥2 take t→∞, and for every fixed t>0 take real p→∞.
SOURCE_CONCLUSION: For all fixed real p≥2 the limit as t→∞ of log‖u(t,x)‖p / t^((2H+2)/(2H+1)) is K_H(p−1)^(1/(2H+1)); for all fixed t>0 the limit as real p→∞ of log‖u(t,x)‖p / (p−1)^(1/(2H+1)) is K_H t^((2H+2)/(2H+1)).
CONSTANT_SCOPE: For each fixed H, G_H is the single positive finite supremum defined in (G_H); K_H is (tpHK) evaluated at that same G_H. Both specializations share the variational witness, independently of p,t,x.
FROZEN_FILE: lean/p03/anchors/CorMom.lean
FROZEN_DECL: WXZ.solution_moment_corollary
FROZEN_ANCHOR_ID: cor_mom
FROZEN_ABI_SHA256: 09542c73b0eefcfbf692f459e075ade262c2a209212e8d57d5c88ba3332bab60
DEPS: thm_mom, tpHK
ROUTES: -
ROUTE_FOR: -
EDGE: thm_mom | WXZ26_HAM_main.tex#cor_mom@L766-L787 | Take either fixed-parameter path through the joint limit and keep its one variational witness.
EDGE: tpHK | WXZ26_HAM_main.tex#cor_mom@L772-L787 | Factor out the fixed (p−1) or time power in the moment scale.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext_cor_mom
KIND: theorem
TITLE: Large-time and high-moment specializations for −1/4<H<1
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_cor_mom@L793-L797
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_cor_mom@L793-L797
CONTRACT_ID: WXZ.ext_cor_mom
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Given the one-dimensional, time-independent centered Gaussian noise with covariance (cov) and unit displacement and zero tested velocity. −1/4<H<1 and u the solution.
SOURCE_QUANTIFIERS: For a global solution on [0,∞), for each H, every fixed x, every fixed finite real p≥2 in the large-time limit and every fixed t>0 in the high-moment limit.
SOURCE_CONCLUSION: For all fixed real p≥2 the limit as t→∞ of log‖u(t,x)‖p / t^((2H+2)/(2H+1)) is K_H(p−1)^(1/(2H+1)); for all fixed t>0 the limit as real p→∞ of log‖u(t,x)‖p / (p−1)^(1/(2H+1)) is K_H t^((2H+2)/(2H+1)).
CONSTANT_SCOPE: For each fixed H, G_H is the single positive finite supremum defined in (G_H); K_H is (tpHK) evaluated at that same G_H. Both specializations share the variational witness, independently of p,t,x.
FROZEN_FILE: lean/p03/anchors/ExtCorMom.lean
FROZEN_DECL: WXZ.solution_moment_corollary_lt_one
FROZEN_ANCHOR_ID: ext_cor_mom
FROZEN_ABI_SHA256: 39d91d256d9faf200199de0e71c850c1fd2b8d03c68fa173fe5d82af132ef940
DEPS: cor_mom, ext_mom#smooth, tpHK
ROUTES: -
ROUTE_FOR: -
EDGE: cor_mom | WXZ26_HAM_main.tex#ext_cor_mom@L793-L793 | Retain the two rough-range conclusions identified explicitly in the extension paragraph.
EDGE: ext_mom#smooth | WXZ26_HAM_main.tex#ext_cor_mom@L793-L797 | On 1/2≤H<1 specialize the converted joint moment limit along the two fixed-parameter paths.
EDGE: tpHK | WXZ26_HAM_main.tex#ext_cor_mom@L793-L797 | Divide out the free power and retain the fixed power with the same K_H.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_a
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext_mom#profile-scaling
KIND: application
TITLE: Match the covariance pairing and dilate the unit Sobolev profiles
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_mom-profile-scaling@L793-L797
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_mom-profile-scaling@L793-L797
CONTRACT_ID: WXZ.ext_mom#profile-scaling
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: One dimension, unit noise intensity, 1/2≤H<1, normalized spectral measure (2π)⁻¹|ξ|^(1−2H)dξ and unit Sobolev profiles.
SOURCE_QUANTIFIERS: For each H on the white or Riesz branch, compare the two suprema over the full normalized profile class.
SOURCE_CONCLUSION: The external interaction term is the spectral covariance norm of g². Spatial dilation converts the kinetic penalty 1/2 to 1 and yields the factor 2^((1−H)/(1+H)) in the variational values. The common constant G_H is positive and finite on both smooth branches after the external variational value is transferred.
CONSTANT_SCOPE: The scale factor depends only on H and is independent of the profile and moment parameters.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: model, ext.BCC22.variational, ext_sol_unique#covariance-cases, G_H
ROUTES: -
ROUTE_FOR: -
EDGE: model | WXZ26_HAM_main.tex#ext_mom-profile-scaling@L793-L797 | Use the manuscript covariance convention for the Fourier form of the external quadratic pairing.
EDGE: ext.BCC22.variational | WXZ26_HAM_main.tex#ext_mom-profile-scaling@L793-L797 | Use the physical interaction and the coefficient 1/2 on the kinetic energy in equation (1.7).
EDGE: ext_sol_unique#covariance-cases | WXZ26_HAM_main.tex#ext_mom-profile-scaling@L793-L797 | Apply the equality of physical and spectral quadratic forms on the white and Riesz branches.
EDGE: G_H | WXZ26_HAM_main.tex#ext_mom-profile-scaling@L793-L797 | Dilation runs through the same unit Sobolev sphere as the WXZ variational supremum.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: p03-writer
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The manuscript states the scaled variational identity and gives its value. It leaves the identification of the physical quadratic form for all unit profiles and the dilation calculation on the smooth interval implicit. Transferring 0<G_H<∞ also requires 0<M(γ,1)<∞. BCC22 gives the one-dimensional white value immediately after (1.7) and relates the Riesz value to ρ by (2.8) and (2.10). WXZ does not give the smooth-range nondegeneracy argument here.

NODE: ext_sol
KIND: theorem
TITLE: Existence on each positive time horizon throughout H<1
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ext_sol@L793-L793
PROOF_SOURCE: WXZ26_HAM_main.tex#ext_sol@L793-L793
CONTRACT_ID: WXZ.ext_sol
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: One spatial dimension, the given Gaussian model and initial data, H<1.
SOURCE_QUANTIFIERS: For every H<1, the prescribed noise and each positive finite or infinite horizon T, quantify over possible WXZ solution fields.
SOURCE_CONCLUSION: A solution on [0,T) exists if and only if H>−1/4.
CONSTANT_SCOPE: No free numerical constant.
FROZEN_FILE: lean/p03/anchors/ExtSol.lean
FROZEN_DECL: WXZ.solutionOn_iff_lt_one
FROZEN_ANCHOR_ID: ext_sol
FROZEN_ABI_SHA256: 418a55fdb4f3419975106bc67fe3509bb9fbcfdb64d96d19de6a9034b471bcc8
DEPS: thm_ham, ext_sol_unique#solution-class, thm_ham#nonexistence
ROUTES: -
ROUTE_FOR: -
EDGE: thm_ham | WXZ26_HAM_main.tex#ext_sol@L793-L793 | Restrict the constructed rough global solution to the requested horizon for −1/4<H<1/2.
EDGE: ext_sol_unique#solution-class | WXZ26_HAM_main.tex#ext_sol@L793-L793 | For white noise or Riesz covariance use the transferred smooth solution on the chosen horizon.
EDGE: thm_ham#nonexistence | WXZ26_HAM_main.tex#ext_sol@L793-L793 | At H≤−1/4 the negative part excludes every candidate on every positive horizon, giving necessity for plain existence.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: p03-writer
REVIEWER: review_a
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The plain nonexistence direction excludes any candidate below the threshold. The companion unique-existence root also quantifies the equivalence relation on solutions.

NODE: ext.Che07.exponential-occupation
KIND: external
TITLE: Brownian specialization of Chen's exponential-clock moment calculation
STATEMENT_SOURCE: external:Che07#pp-609-610
PROOF_SOURCE: external:Che07#pp-609-610
CONTRACT_ID: WXZ.ext.Che07.exponential-occupation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: One standard Brownian motion has exponent ψ(ξ)=ξ²/2 and an independent mean-one exponential time τ.
SOURCE_QUANTIFIERS: For each n≥1 and ξ₁,…,ξₙ∈ℝ.
SOURCE_CONCLUSION: The exponential-clock product moment of the n occupation Fourier transforms is the sum over permutations σ of ∏ₖ (1+ψ(∑ⱼ≤ₖ ξσ(j)))⁻¹.
CONSTANT_SCOPE: The rate of τ and the factor 1/2 in ψ are fixed. The source invokes this calculation at 1935–1944.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.MV16.compactification
KIND: external
TITLE: Compact metric space of unlabeled translation orbits of subprobabilities
STATEMENT_SOURCE: external:MV16#eqs-16-17-thm-3.2
PROOF_SOURCE: external:MV16#eqs-16-17-thm-3.2
CONTRACT_ID: WXZ.ext.MV16.compactification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Finite nonnegative Borel measures on ℝ are identified up to spatial translation.
SOURCE_QUANTIFIERS: For finite or countably infinite multisets of nonzero orbits, including the empty configuration, having total mass ≤1.
SOURCE_CONCLUSION: The configurations form the compactification X̃ in the metric of (17). Multiplicities are allowed and the order is immaterial.
CONSTANT_SCOPE: Total mass is at most one. The paper imports the space and metric at 2114–2127.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.MV16.occupation-ldp
KIND: external
TITLE: Large deviations for normalized Brownian occupation orbits
STATEMENT_SOURCE: external:MV16#thm-4.1
PROOF_SOURCE: external:MV16#thm-4.1
CONTRACT_ID: WXZ.ext.MV16.occupation-ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Use standard Brownian motion and the compactified space of translation orbits of subprobability measures.
SOURCE_QUANTIFIERS: As t→∞, for the law of the one-orbit configuration [t⁻¹Lₜ(x)dx].
SOURCE_CONCLUSION: The occupation laws satisfy an LDP at speed t. For ηⱼ(dx)=gⱼ²dx with each gⱼ∈W¹,² the rate Ĩ is (1/2)∑ⱼ∥gⱼ′∥₂², allowing +∞. Other configurations have infinite rate.
CONSTANT_SCOPE: The coefficient 1/2 is fixed by standard Brownian normalization. The source gives the imported statement at 2129–2137.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.MV16.interaction-continuity
KIND: external
TITLE: Continuous extension of pair interactions to compactified configurations
STATEMENT_SOURCE: external:MV16#sec-2.2-cor-3.3
PROOF_SOURCE: external:MV16#sec-2.2-cor-3.3
CONTRACT_ID: WXZ.ext.MV16.interaction-continuity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The pair test function is continuous, invariant under simultaneous translations, and vanishes as the pair separates.
SOURCE_QUANTIFIERS: For each such test function in the class F₂ and for every orbit configuration in X̃.
SOURCE_CONCLUSION: Its interaction on one orbit extends continuously as the sum of the within-orbit interactions. Repeated orbits contribute with multiplicity.
CONSTANT_SCOPE: The result concerns the compactification topology. The paper invokes the test class and extension at 2157–2165.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.DZ10.varadhan
KIND: external
TITLE: Varadhan's integral lemma for bounded continuous functionals
STATEMENT_SOURCE: external:DZ10#thm-4.3.1
PROOF_SOURCE: external:DZ10#thm-4.3.1
CONTRACT_ID: WXZ.ext.DZ10.varadhan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The laws satisfy a large deviation principle with rate I on the underlying space, and the functional Φ is bounded and continuous in this application.
SOURCE_QUANTIFIERS: For the large-time speed t of the occupation laws.
SOURCE_CONCLUSION: The limit of t⁻¹log E exp(tΦ) equals sup(Φ−I).
CONSTANT_SCOPE: The cited source is applied at 2184–2195 for each fixed cutoff and Laplace parameter.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_fLt
KIND: definition
TITLE: Local time and the Fourier occupation formula
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_fLt@L1664-L1680
PROOF_SOURCE: WXZ26_HAM_main.tex#def_fLt@L1664-L1680
CONTRACT_ID: WXZ.def_fLt
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B is standard one-dimensional Brownian motion started at zero, with local time L.
SOURCE_QUANTIFIERS: For t≥0 and ξ∈ℝ.
SOURCE_CONCLUSION: Lₜ is the occupation density. With the positive-exponent Fourier convention, L̂ₜ(ξ)=∫ℝLₜ(x)e^(iξx)dx=∫₀ᵗe^(iξBₛ)ds.
CONSTANT_SCOPE: The Brownian generator is (1/2)Δ. No additional scalar occurs.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper introduces standard Brownian local time by its formal Dirac expression and states its occupation-density identity here.

NODE: def_fLt-bdd
KIND: step
TITLE: Deterministic bound on the local-time transform
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_fLt-bdd@L1715-L1723
PROOF_SOURCE: WXZ26_HAM_main.tex#def_fLt-bdd@L1717-L1721
CONTRACT_ID: WXZ.def_fLt-bdd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L is Brownian local time with its occupation Fourier transform.
SOURCE_QUANTIFIERS: For every t≥0 and ξ∈ℝ.
SOURCE_CONCLUSION: |L̂ₜ(ξ)|≤t.
CONSTANT_SCOPE: The constant is one.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_fLt
ROUTES: -
ROUTE_FOR: -
EDGE: def_fLt | WXZ26_HAM_main.tex#def_fLt-bdd@L1717-L1721 | Each exponential in the time integral has modulus one.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_YR
KIND: definition
TITLE: Real truncated two-path interaction and independent exponential evaluation
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_YR@L1684-L1695
PROOF_SOURCE: WXZ26_HAM_main.tex#def_YR@L1711-L1723
CONTRACT_ID: WXZ.def_YR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other. Fix −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For R>0 and s,t≥0.
SOURCE_CONCLUSION: Y_R(s,t) integrates L̂ₛ(ξ) times the complex conjugate of L̂′ₜ(ξ) against the cutoff spectral measure. Write bold Y_R=Y_R(τ,τ′). The variable is real, |Y_R(s,t)|≤C_H R^(2−2H)st, and bold Y_R has moments of all orders. The band measure is 𝟙_{|ξ|≤R}|ξ|^(1−2H)dξ/(2π).
CONSTANT_SCOPE: C_H depends only on H. The spectral prefactor is 1/(2π).
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_fLt, def_fLt-bdd
ROUTES: -
ROUTE_FOR: -
EDGE: def_fLt | WXZ26_HAM_main.tex#def_YR@L1711-L1713 | The transforms of the real occupation densities have conjugate symmetry on the symmetric band.
EDGE: def_fLt-bdd | WXZ26_HAM_main.tex#def_YR@L1717-L1723 | The deterministic time bounds on the two Fourier factors give finite cutoff moments after exponential killing.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_XR
KIND: definition
TITLE: Real nonnegative cutoff energies for one Brownian path and its independent copy
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_XR@L1792-L1812
PROOF_SOURCE: WXZ26_HAM_main.tex#def_XR@L1792-L1812
CONTRACT_ID: WXZ.def_XR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other. Fix −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For R>0 and s,t≥0.
SOURCE_CONCLUSION: X_R(s) and X′_R(t) integrate |L̂ₛ|² and |L̂′ₜ|² against the cutoff spectral measure. Bold X_R=X_R(τ), bold X′_R=X′_R(τ′) are independent copies and all these energies are finite. The band measure is 𝟙_{|ξ|≤R}|ξ|^(1−2H)dξ/(2π).
CONSTANT_SCOPE: R is fixed only when a later limit in time is taken. The spectral prefactor is 1/(2π).
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_fLt-bdd
ROUTES: -
ROUTE_FOR: -
EDGE: def_fLt-bdd | WXZ26_HAM_main.tex#def_XR@L1804-L1805 | The bound by the observation time makes the two deterministic-band integrals finite.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ineq_YXR
KIND: step
TITLE: Cutoff comparison with the arithmetic mean of two one-path energies
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ineq_YXR@L1781-L1791
PROOF_SOURCE: WXZ26_HAM_main.tex#ineq_YXR@L1781-L1805
CONTRACT_ID: WXZ.ineq_YXR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other. Fix −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For R>0 and s,t≥0.
SOURCE_CONCLUSION: √|Y_R(s,t)|≤(X_R(s)X′_R(t))^(1/4)≤(√X_R(s)+√X′_R(t))/2.
CONSTANT_SCOPE: The inequalities are pathwise with exact comparison constants.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_YR, def_XR
ROUTES: -
ROUTE_FOR: -
EDGE: def_YR | WXZ26_HAM_main.tex#ineq_YXR@L1781-L1791 | Use its truncated cross integral as the Fourier inner product in Cauchy–Schwarz.
EDGE: def_XR | WXZ26_HAM_main.tex#ineq_YXR@L1786-L1805 | The squared cutoff Fourier norms in that estimate are precisely the two finite one-path energies.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ieq_exp
KIND: definition
TITLE: Subcritical exponential threshold in terms of the variational constant
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ieq_exp@L1733-L1740
PROOF_SOURCE: WXZ26_HAM_main.tex#ieq_exp@L1733-L1740
CONTRACT_ID: WXZ.ieq_exp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. G_H is the variational constant in (G_H).
SOURCE_QUANTIFIERS: For each such H.
SOURCE_CONCLUSION: Set λ_* = 2^((1+H)/2) G_H^(−(1+H)/2).
CONSTANT_SCOPE: The threshold depends only on H, with the common normalized G_H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: G_H
ROUTES: -
ROUTE_FOR: -
EDGE: G_H | WXZ26_HAM_main.tex#ieq_exp@L1733-L1739 | Use the paper’s actual variational constant to define the threshold.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y#occupation-transform
KIND: application
TITLE: Permutation resolvents for exponential-time occupation products
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-occupation-transform@L1935-L1944
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-occupation-transform@L1935-L1944
CONTRACT_ID: WXZ.lem_tail_Y#occupation-transform
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Use one standard Brownian motion with exponent ξ²/2 and an independent unit-rate killing time.
SOURCE_QUANTIFIERS: For every integer n≥1 and all ξ₁,…,ξₙ∈ℝ.
SOURCE_CONCLUSION: E∏ⱼ L̂τ(ξⱼ)=∑σ ∏ₖ 2/(2+|∑ⱼ≤ₖ ξσ(j)|²).
CONSTANT_SCOPE: No H dependence or frequency cutoff is required.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.Che07.exponential-occupation, def_fLt
ROUTES: -
ROUTE_FOR: -
EDGE: ext.Che07.exponential-occupation | WXZ26_HAM_main.tex#lem_tail_Y-occupation-transform@L1935-L1944 | Insert the Brownian characteristic exponent ξ²/2 into the cited exponential-time calculation.
EDGE: def_fLt | WXZ26_HAM_main.tex#lem_tail_Y-occupation-transform@L1935-L1944 | The Fourier factors in Chen's calculation are the local-time time integrals defined in (def_fLt).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ieq_Y-YR-n
KIND: step
TITLE: Even annular moments as a squared permutation sum and a single-order bound
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ieq_Y-YR-n@L1954-L1978
PROOF_SOURCE: WXZ26_HAM_main.tex#ieq_Y-YR-n@L1923-L1978
CONTRACT_ID: WXZ.ieq_Y-YR-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For S>R≥1 and each positive even n.
SOURCE_CONCLUSION: The n-th absolute moment of bold Y_S−bold Y_R equals the (2π)^(−n) weighted integral over the annular product of the squared permutation resolvent sum in (ieq_Y-YR-n). It is at most (2π)^(−n)(n!)² times the corresponding ordered squared-resolvent integral on D_n(R).
CONSTANT_SCOPE: The weights are ∏|ξⱼ|^(1−2H); the bound is independent of S.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_YR, lem_tail_Y#occupation-transform
ROUTES: -
ROUTE_FOR: -
EDGE: def_YR | WXZ26_HAM_main.tex#ieq_Y-YR-n@L1924-L1933 | Subtract the two real symmetric-band interactions to obtain the annulus integral. Realness permits replacing an even power by its absolute power.
EDGE: lem_tail_Y#occupation-transform | WXZ26_HAM_main.tex#ieq_Y-YR-n@L1954-L1978 | Independence squares the product moment, then Cauchy–Schwarz and permutation symmetry remove the permutation sum.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_A-n
KIND: step
TITLE: Adjacent-increment monomial expansion and its exponent set
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_A-n@L1980-L2001
PROOF_SOURCE: WXZ26_HAM_main.tex#def_A-n@L1980-L2001
CONTRACT_ID: WXZ.def_A-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: In the source regime −1/4 < H < 1/2 set a=1−2H>0. Write a=1−2H>0 and η₀=0.
SOURCE_QUANTIFIERS: For n≥1 and η∈ℝⁿ.
SOURCE_CONCLUSION: After |ηₖ−ηₖ₋₁|ᵃ≤C_H(|ηₖ|ᵃ+|ηₖ₋₁|ᵃ), expanding bounds the product by C_Hⁿ times a sum of monomials with exponent vectors in A_n={α∈{0,a,2a}ⁿ : ∑αₖ=na}.
CONSTANT_SCOPE: C_H depends only on H. There are at most 2ⁿ product choices before collection and |A_n|≤3ⁿ.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: This shared deterministic manipulation is also explicitly reused at 2566–2577 without a Brownian-moment premise.

NODE: ieq_Y-YR
KIND: step
TITLE: Reduction of high-frequency moments to products of scalar resolvent weights
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ieq_Y-YR@L1980-L2008
PROOF_SOURCE: WXZ26_HAM_main.tex#ieq_Y-YR@L1980-L2008
CONTRACT_ID: WXZ.ieq_Y-YR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For S>R≥1 and positive even n.
SOURCE_CONCLUSION: E|bold Y_S−bold Y_R|ⁿ≤C_Hⁿ(n!)²∑_{α∈A_n}J_α(R), where J integrates ∏q_αₖ(ηₖ) on all adjacent differences ≥R and q_b(x)=|x|ᵇ(2/(2+x²))².
CONSTANT_SCOPE: C_H depends only on H, uniformly in S,R,n.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ieq_Y-YR-n, def_A-n
ROUTES: -
ROUTE_FOR: -
EDGE: ieq_Y-YR-n | WXZ26_HAM_main.tex#ieq_Y-YR@L1980-L1995 | Change the ordered single-permutation integral to partial-sum coordinates η with unit Jacobian.
EDGE: def_A-n | WXZ26_HAM_main.tex#ieq_Y-YR@L1987-L2008 | Expand the powers of adjacent differences and assign the resulting exponents to the resolvent coordinates.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y#pair-resolvent
KIND: step
TITLE: Two-variable high-frequency resolvent tail
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-pair-resolvent@L2011-L2033
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-pair-resolvent@L2011-L2033
CONTRACT_ID: WXZ.lem_tail_Y#pair-resolvent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Let a=1−2H and q_b(x)=|x|ᵇ(2/(2+x²))².
SOURCE_QUANTIFIERS: For R≥1 and α,β∈{0,a,2a}.
SOURCE_CONCLUSION: ∫q_α≤C_H and ∫_{|x|≥R/2}q_α≤C_HR^(α−3). Hence ∫_{|x−y|≥R}q_α(x)q_β(y)dxdy≤C_HR^(α+β−3).
CONSTANT_SCOPE: C_H depends only on H and 2a<3 makes every scalar weight integrable.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y#paired-integral
KIND: step
TITLE: Retaining disjoint high-frequency pairs bounds each monomial integral
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-paired-integral@L2035-L2046
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-paired-integral@L2035-L2046
CONTRACT_ID: WXZ.lem_tail_Y#paired-integral
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. The integral J_α has the adjacent-difference domain and product weights of (ieq_Y-YR).
SOURCE_QUANTIFIERS: For every R≥1, positive even n, and α∈A_n.
SOURCE_CONCLUSION: J_α(R)≤C_Hⁿ R^(∑αₖ−3n/2)=C_Hⁿ R^(−(2H+1/2)n).
CONSTANT_SCOPE: Only H enters C_H. Exactly n/2 disjoint pair constraints are used.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail_Y#pair-resolvent, def_A-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail_Y#pair-resolvent | WXZ26_HAM_main.tex#lem_tail_Y-paired-integral@L2035-L2045 | Drop the other constraints, factor over n/2 independent integration pairs, and bound each remaining pair.
EDGE: def_A-n | WXZ26_HAM_main.tex#lem_tail_Y-paired-integral@L2039-L2045 | Use ∑αₖ=n(1−2H) in the total retained-pair exponent.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: This is the display with the literal TeX label ieq_J>0.

NODE: lem_tail_Y#cutoff-difference
KIND: step
TITLE: Uniform even moments of differences between two cutoffs
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-cutoff-difference@L2049-L2055
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-cutoff-difference@L2049-L2055
CONTRACT_ID: WXZ.lem_tail_Y#cutoff-difference
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For every S>R≥1 and each positive even n.
SOURCE_CONCLUSION: E|bold Y_S−bold Y_R|ⁿ≤C_Hⁿ(n!)²R^(−(2H+1/2)n).
CONSTANT_SCOPE: C_H depends only on H, uniformly over the upper cutoff S.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ieq_Y-YR, lem_tail_Y#paired-integral, def_A-n
ROUTES: -
ROUTE_FOR: -
EDGE: ieq_Y-YR | WXZ26_HAM_main.tex#lem_tail_Y-cutoff-difference@L2049-L2054 | Use the annular moment bound by the sum of J_α.
EDGE: lem_tail_Y#paired-integral | WXZ26_HAM_main.tex#lem_tail_Y-cutoff-difference@L2049-L2054 | Insert the same power of R for every J_α.
EDGE: def_A-n | WXZ26_HAM_main.tex#lem_tail_Y-cutoff-difference@L2049-L2053 | The size bound ∣A_n∣≤3ⁿ is absorbed in C_Hⁿ.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y#killed-limit
KIND: step
TITLE: Construction of the exponential-clock two-path L² limit
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-killed-limit@L2057-L2058
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-killed-limit@L2057-L2058
CONTRACT_ID: WXZ.lem_tail_Y#killed-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: As R→∞ over R≥1.
SOURCE_CONCLUSION: The family bold Y_R is Cauchy in L² and has a unique L² limit, denoted bold Y.
CONSTANT_SCOPE: The n=2 exponent is 4H+1>0.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail_Y#cutoff-difference
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail_Y#cutoff-difference | WXZ26_HAM_main.tex#lem_tail_Y-killed-limit@L2057-L2058 | Take n=2 and let the lower cutoff grow, uniformly in the upper cutoff.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ieq_tail_Y
KIND: step
TITLE: Uniform even moments of the error from the killed limit
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ieq_tail_Y@L1825-L1830
PROOF_SOURCE: WXZ26_HAM_main.tex#ieq_tail_Y@L2057-L2061
CONTRACT_ID: WXZ.ieq_tail_Y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: There exists C>0 depending only on H such that for all positive even n and all R≥1.
SOURCE_CONCLUSION: E|bold Y−bold Y_R|ⁿ≤Cⁿ(n!)² R^(−(2H+1/2)n).
CONSTANT_SCOPE: C is independent of n,R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail_Y#killed-limit, lem_tail_Y#cutoff-difference
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail_Y#killed-limit | WXZ26_HAM_main.tex#ieq_tail_Y@L2057-L2061 | Take an almost surely convergent subsequence of the L²-convergent upper cutoffs.
EDGE: lem_tail_Y#cutoff-difference | WXZ26_HAM_main.tex#ieq_tail_Y@L2059-L2061 | Apply Fatou’s lemma to the upper-cutoff-uniform even-moment estimate.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y#fixed-time-limit
KIND: step
TITLE: Transfer of the killed second-moment bound to deterministic times
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-fixed-time-limit@L2063-L2083
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-fixed-time-limit@L2063-L2083
CONTRACT_ID: WXZ.lem_tail_Y#fixed-time-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For all s,t≥0 and S>R≥1.
SOURCE_CONCLUSION: M_{R,S}(s,t)=E|Y_S(s,t)−Y_R(s,t)|²≤C_H e^(s+t)R^(−(4H+1)); hence Y_R(s,t) has an L² limit Y(s,t), locally uniformly in (s,t).
CONSTANT_SCOPE: C_H is independent of both times and cutoffs. The exponential factor comes from the two killing clocks.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_YR, lem_tail_Y#cutoff-difference
ROUTES: -
ROUTE_FOR: -
EDGE: def_YR | WXZ26_HAM_main.tex#lem_tail_Y-fixed-time-limit@L2063-L2078 | Expand the Fourier-band difference at deterministic times. The Gaussian characteristic function gives a nonnegative integrand and coordinatewise monotonicity. Condition on the two independent clocks.
EDGE: lem_tail_Y#cutoff-difference | WXZ26_HAM_main.tex#lem_tail_Y-fixed-time-limit@L2073-L2082 | The killed n=2 estimate bounds the integral from above, while monotonicity bounds it below by e^(−s−t)M_{R,S}(s,t).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y#joint-version
KIND: step
TITLE: Joint measurability and identification at the random clocks
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-joint-version@L2082-L2090
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y-joint-version@L2082-L2090
CONTRACT_ID: WXZ.lem_tail_Y#joint-version
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: There is a jointly measurable version for all fixed (s,t)∈[0,∞)².
SOURCE_CONCLUSION: A dyadic cutoff limit gives a jointly measurable version of the pointwise L² limits. At the independent clocks it satisfies Y(τ,τ′)=bold Y almost surely.
CONSTANT_SCOPE: The version is chosen jointly; the identification holds almost surely at the two independent times.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail_Y#fixed-time-limit, lem_tail_Y#killed-limit
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail_Y#fixed-time-limit | WXZ26_HAM_main.tex#lem_tail_Y-joint-version@L2082-L2088 | Summable L¹ norms of successive dyadic increments at each fixed time pair give the version. Conditioning transfers the fixed-time convergence to convergence in probability at the clocks.
EDGE: lem_tail_Y#killed-limit | WXZ26_HAM_main.tex#lem_tail_Y-joint-version@L2087-L2090 | Uniqueness of limits in probability identifies the random-time limit with the original L² limit.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: exp33
KIND: step
TITLE: Uniform exponential control of the removed Fourier tail
STATEMENT_SOURCE: WXZ26_HAM_main.tex#exp33@L1831-L1838
PROOF_SOURCE: WXZ26_HAM_main.tex#exp33@L2092-L2104
CONTRACT_ID: WXZ.exp33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: There exist C₁,C₂>0 depending only on H such that for all R≥1.
SOURCE_CONCLUSION: E exp(C₁R^(H+1/4)√|bold Y−bold Y_R|)≤C₂.
CONSTANT_SCOPE: Both constants are uniform in R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ieq_tail_Y
ROUTES: -
ROUTE_FOR: -
EDGE: ieq_tail_Y | WXZ26_HAM_main.tex#exp33@L2092-L2103 | For Z_R=R^(H+1/4)√∣bold Y−bold Y_R∣ use the 2k-th error bound and Cauchy–Schwarz to bound E Z_R^(2k) by C_Hᵏ(2k)!, then sum the cosh series.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail_Y
KIND: lemma
TITLE: Existence, measurable identification, and high-frequency control of the two-path interactions
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y@L1820-L1843
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail_Y@L1923-L2105
CONTRACT_ID: WXZ.lem_tail_Y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For every s,t≥0 the L² limits exist. There is a jointly measurable version. There is C=C(H)>0 for every positive even n and R≥1, and C₁,C₂>0 depending only on H for every R≥1.
SOURCE_CONCLUSION: The fixed-time and killed L² limits obey bold Y=Y(τ,τ′) almost surely for that version, E|bold Y−bold Y_R|ⁿ≤Cⁿ(n!)²R^(−(2H+1/2)n), and E exp(C₁ R^(H+1/4)√|bold Y−bold Y_R|)≤C₂.
CONSTANT_SCOPE: All three positive constants depend only on H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ieq_tail_Y, lem_tail_Y#joint-version, exp33
ROUTES: -
ROUTE_FOR: -
EDGE: ieq_tail_Y | WXZ26_HAM_main.tex#lem_tail_Y@L2057-L2061 | Pass from two finite cutoffs to the killed L² limit and its even-moment error bound.
EDGE: lem_tail_Y#joint-version | WXZ26_HAM_main.tex#lem_tail_Y@L2082-L2090 | Obtain one measurable version of the fixed-time limits and identify evaluation at both independent clocks.
EDGE: exp33 | WXZ26_HAM_main.tex#lem_tail_Y@L2092-L2104 | Sum the even moments of the scaled square-root error to obtain the exponential bound.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_Y
KIND: definition
TITLE: Full-frequency interactions defined by L² limits
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_Y@L1696-L1713
PROOF_SOURCE: WXZ26_HAM_main.tex#def_Y@L1708-L1713
CONTRACT_ID: WXZ.def_Y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For each s,t≥0 and also for the two independent exponential clocks.
SOURCE_CONCLUSION: Y(s,t)=lim_R Y_R(s,t) and bold Y=lim_R bold Y_R in L². These variables are real, and for a jointly measurable version bold Y=Y(τ,τ′) almost surely.
CONSTANT_SCOPE: The definition uses the cutoff limit even in the range H≤0.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail_Y, def_YR
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail_Y | WXZ26_HAM_main.tex#def_Y@L1708-L1710 | The cited lemma establishes both limits and the jointly measurable identification.
EDGE: def_YR | WXZ26_HAM_main.tex#def_Y@L1711-L1713 | Conjugate symmetry makes each cutoff real and its L² limit real.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_band#cutoff-kernel
KIND: step
TITLE: Continuous positive-definite cutoff interaction kernel vanishing at infinity
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_band-cutoff-kernel@L2139-L2148
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_band-cutoff-kernel@L2139-L2148
CONTRACT_ID: WXZ.lem_band#cutoff-kernel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For every finite R>0 and every x∈ℝ.
SOURCE_CONCLUSION: K_R(x)=(2π)⁻¹∫₋ᴿᴿ e^(iξx)|ξ|^(1−2H)dξ is real, positive definite, continuous and vanishes at infinity.
CONSTANT_SCOPE: The cutoff is fixed; positivity is positive definiteness. No pointwise sign is asserted.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source uses the even, nonnegative integrable density and the Riemann–Lebesgue lemma.

NODE: lem_band#orbit-functional
KIND: application
TITLE: Extension, nonnegativity and bounded continuity of the square-root interaction
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_band-orbit-functional@L2149-L2172
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_band-orbit-functional@L2157-L2172
CONTRACT_ID: WXZ.lem_band#orbit-functional
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. For each finite cutoff use the compactification of translation orbits of subprobability measures.
SOURCE_QUANTIFIERS: For every fixed R>0 and every multiset ζ={[ηⱼ]} in the compactification.
SOURCE_CONCLUSION: F_R(ζ) is the nonnegative square root of ∑ⱼ∫K_R(x−y)dηⱼ(x)dηⱼ(y). It is bounded and continuous with 0≤F_R²≤∥K_R∥∞.
CONSTANT_SCOPE: Uniform in ζ for fixed R. The statement gives no bound uniform over R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_band#cutoff-kernel, ext.MV16.interaction-continuity, ext.MV16.compactification
ROUTES: -
ROUTE_FOR: -
EDGE: lem_band#cutoff-kernel | WXZ26_HAM_main.tex#lem_band-orbit-functional@L2157-L2170 | K_R(x−y) lies in the required two-variable test class. Its positive definiteness gives nonnegativity of the within-orbit interactions.
EDGE: ext.MV16.interaction-continuity | WXZ26_HAM_main.tex#lem_band-orbit-functional@L2157-L2165 | Apply Corollary 3.3 to extend the interaction continuously by summing within each orbit.
EDGE: ext.MV16.compactification | WXZ26_HAM_main.tex#lem_band-orbit-functional@L2162-L2171 | Use the configuration mass constraint ∑ηⱼ(ℝ)≤1 and the compactified orbit carrier to bound the sum of squares.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: FRXR
KIND: step
TITLE: Identification at a single normalized occupation orbit
STATEMENT_SOURCE: WXZ26_HAM_main.tex#FRXR@L2173-L2180
PROOF_SOURCE: WXZ26_HAM_main.tex#FRXR@L2173-L2180
CONTRACT_ID: WXZ.FRXR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Let L be the local time of one standard Brownian path.
SOURCE_QUANTIFIERS: For every t>0 and R>0.
SOURCE_CONCLUSION: F_R({[t⁻¹Lₜ(x)dx]})=t⁻¹√X_R(t), with frequency integral (2πt²)⁻¹∫₋ᴿᴿ |ξ|^(1−2H)|L̂ₜ(ξ)|²dξ under the root.
CONSTANT_SCOPE: The normalization is t⁻¹ for the occupation measure and (2π)⁻¹ on Fourier space.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_band#orbit-functional, lem_band#cutoff-kernel, def_XR
ROUTES: -
ROUTE_FOR: -
EDGE: lem_band#orbit-functional | WXZ26_HAM_main.tex#FRXR@L2173-L2179 | Evaluate the within-orbit formula at the singleton occupation configuration.
EDGE: lem_band#cutoff-kernel | WXZ26_HAM_main.tex#FRXR@L2173-L2179 | Fourier representation of K_R converts the occupation pair interaction to a band integral.
EDGE: def_XR | WXZ26_HAM_main.tex#FRXR@L2175-L2179 | Recognize the remaining single-path spectral integral as X_R(t).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ieq_ldp
KIND: application
TITLE: Fixed-band log-Laplace limit from Varadhan's integral lemma
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ieq_ldp@L2184-L2195
PROOF_SOURCE: WXZ26_HAM_main.tex#ieq_ldp@L2184-L2195
CONTRACT_ID: WXZ.ieq_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Standard Brownian motion is observed through its normalized occupation orbit.
SOURCE_QUANTIFIERS: For each R>0 and λ>0, as t→∞.
SOURCE_CONCLUSION: lim t⁻¹log E exp(λ√X_R(t))=sup_{ζ∈X̃}{λF_R(ζ)−Ĩ(ζ)}.
CONSTANT_SCOPE: The equality is for fixed R and λ at speed t.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext.MV16.occupation-ldp, lem_band#orbit-functional, FRXR, ext.DZ10.varadhan
ROUTES: -
ROUTE_FOR: -
EDGE: ext.MV16.occupation-ldp | WXZ26_HAM_main.tex#ieq_ldp@L2184-L2187 | Use the LDP for the law of the normalized occupation orbit with the specified rate and speed.
EDGE: lem_band#orbit-functional | WXZ26_HAM_main.tex#ieq_ldp@L2184-L2194 | The interaction test λF_R is bounded and continuous, discharging the hypotheses of the integral lemma.
EDGE: FRXR | WXZ26_HAM_main.tex#ieq_ldp@L2185-L2191 | Convert tλF_R of the random occupation configuration into λ√X_R(t).
EDGE: ext.DZ10.varadhan | WXZ26_HAM_main.tex#ieq_ldp@L2184-L2195 | Apply Theorem 4.3.1 to the occupied orbit law with this bounded continuous test.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_band#finite-rate-profiles
KIND: step
TITLE: Summation of the variational inequality over finite-rate profiles
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2197-L2215
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2197-L2215
CONTRACT_ID: WXZ.lem_band#finite-rate-profiles
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Fix ζ={[gⱼ² dx]} in X̃ with finite rate.
SOURCE_QUANTIFIERS: For every λ>0 and R>0 and each component j.
SOURCE_CONCLUSION: Normalize each nonzero gⱼ, obtaining 2λ∥gⱼ²∥_ℋ≤∥gⱼ′∥₂²+G_H(2λ)∥gⱼ∥₂². The series ∑ⱼ∥gⱼ²∥_ℋ is finite and F_R(ζ)≤∑ⱼ∥gⱼ²∥_ℋ.
CONSTANT_SCOPE: The ℋ norm uses (2π)⁻¹ and the full |ξ|^(1−2H) weight. The bounds include countably many components.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: M_exp, ext.MV16.occupation-ldp, ext.MV16.compactification, lem_band#orbit-functional, lem_band#cutoff-kernel, noise-space, lem_prod#finite-positive
ROUTES: -
ROUTE_FOR: -
EDGE: M_exp | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2197-L2204 | Apply the normalized variational inequality at parameter 2λ to each rescaled profile.
EDGE: ext.MV16.occupation-ldp | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2197-L2207 | Finite rate supplies Sobolev densities and summability of their squared derivative norms.
EDGE: ext.MV16.compactification | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2205-L2207 | The mass constraint supplies ∑∥gⱼ∥₂²≤1 for the summation.
EDGE: lem_band#orbit-functional | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2207-L2215 | Use the within-orbit interaction sum defining F_R².
EDGE: lem_band#cutoff-kernel | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2207-L2214 | The kernel Fourier representation expresses each interaction as the cutoff spectral norm square.
EDGE: noise-space | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2207-L2215 | Enlarge each band integral to the normalized full Fourier norm of gⱼ².
EDGE: lem_prod#finite-positive | WXZ26_HAM_main.tex#lem_band-finite-rate-profiles@L2203-L2207 | Finiteness of G_H and its scaling at 2λ give a finite coefficient for the summable profile masses.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: band_lap
KIND: step
TITLE: Uniform-in-cutoff upper bound on the fixed-band log-Laplace rate
STATEMENT_SOURCE: WXZ26_HAM_main.tex#band_lap@L1845-L1853
PROOF_SOURCE: WXZ26_HAM_main.tex#band_lap@L2197-L2226
CONTRACT_ID: WXZ.band_lap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Use the variational constant G_H of (G_H).
SOURCE_QUANTIFIERS: For every R>0 and λ>0.
SOURCE_CONCLUSION: limsup_{t→∞}t⁻¹ log E exp(λ√X_R(t))≤2^((1−H)/(1+H)) λ^(2/(1+H)) G_H.
CONSTANT_SCOPE: The right-hand side is independent of R; the limit in t is taken at each fixed R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_band#finite-rate-profiles, ext.MV16.occupation-ldp, M_exp, ieq_ldp, lem_prod#finite-positive
ROUTES: -
ROUTE_FOR: -
EDGE: lem_band#finite-rate-profiles | WXZ26_HAM_main.tex#band_lap@L2216-L2222 | Bound the interaction by the sum of profile norms and apply the component inequalities with total mass at most one.
EDGE: ext.MV16.occupation-ldp | WXZ26_HAM_main.tex#band_lap@L2216-L2221 | Subtract half the sum of the squared gradient norms, exactly the finite-configuration rate.
EDGE: M_exp | WXZ26_HAM_main.tex#band_lap@L2221-L2225 | Evaluate (1/2)G_H(2λ) by the variational scaling identity.
EDGE: ieq_ldp | WXZ26_HAM_main.tex#band_lap@L2226-L2226 | Bound the supremum in the fixed-band log-Laplace identity.
EDGE: lem_prod#finite-positive | WXZ26_HAM_main.tex#band_lap@L2221-L2223 | Positivity of the scaled G_H(2λ) preserves the inequality when total profile mass is replaced by its upper bound one.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: integral_v8
KIND: step
TITLE: Mixing the finite-time occupation moment with the killing density
STATEMENT_SOURCE: WXZ26_HAM_main.tex#integral_v8@L2228-L2233
PROOF_SOURCE: WXZ26_HAM_main.tex#integral_v8@L2228-L2241
CONTRACT_ID: WXZ.integral_v8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Use the independent rate-one exponential clock τ.
SOURCE_QUANTIFIERS: For every R>0 and λ>0.
SOURCE_CONCLUSION: E exp(λ√bold X_R)=∫₀^∞ e^(−t)E exp(λ√X_R(t))dt; the integral is finite on every bounded time interval by X_R(t)≤C_HR^(2−2H)t².
CONSTANT_SCOPE: C_H depends only on H. Local integrability is asserted for fixed λ,R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_XR, def_fLt-bdd
ROUTES: -
ROUTE_FOR: -
EDGE: def_XR | WXZ26_HAM_main.tex#integral_v8@L2228-L2232 | Condition the single-path killed energy on the independent clock.
EDGE: def_fLt-bdd | WXZ26_HAM_main.tex#integral_v8@L2234-L2241 | Bound the local-time transform by t and integrate over the finite frequency band.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: band_kill
KIND: step
TITLE: Exponential integrability at the killing time below half the threshold
STATEMENT_SOURCE: WXZ26_HAM_main.tex#band_kill@L1854-L1862
PROOF_SOURCE: WXZ26_HAM_main.tex#band_kill@L2228-L2251
CONTRACT_ID: WXZ.band_kill
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Use the same G_H and independent rate-one exponential clock.
SOURCE_QUANTIFIERS: For every fixed R>0 and 0<λ<λ_*/2.
SOURCE_CONCLUSION: E exp(λ√bold X_R)<∞.
CONSTANT_SCOPE: No cutoff-uniform expectation bound is claimed. A positive long-time decay margin may depend on H and λ, and the onset may depend on R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: integral_v8, band_lap, ieq_exp
ROUTES: -
ROUTE_FOR: -
EDGE: integral_v8 | WXZ26_HAM_main.tex#band_kill@L2240-L2251 | Use the unit exponential mixture and its bounded-time integrability.
EDGE: band_lap | WXZ26_HAM_main.tex#band_kill@L2242-L2250 | Its limsup upper bound is strictly below one, so the integrand has an integrable exponential upper envelope at large times.
EDGE: ieq_exp | WXZ26_HAM_main.tex#band_kill@L2242-L2246 | Evaluate the log-Laplace coefficient as (2λ/λ_*)^(2/(1+H)) by the threshold definition.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_band
KIND: lemma
TITLE: Fixed-band Laplace growth bound and exponential-clock integrability
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_band@L1845-L1863
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_band@L2113-L2252
CONTRACT_ID: WXZ.lem_band
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. G_H is as in (G_H), X_R and bold X_R as in the cutoff definition, and λ_* as in (ieq_exp).
SOURCE_QUANTIFIERS: For every R>0 and every λ>0 the rate bound holds; for each such R and 0<λ<λ_*/2 the killed exponential moment is finite.
SOURCE_CONCLUSION: The fixed-time rate limsup is bounded by 2^((1−H)/(1+H)) λ^(2/(1+H)) G_H, and E exp(λ√bold X_R)<∞ below λ_*/2.
CONSTANT_SCOPE: The first bound is uniform in R after the pointwise time limsup. The killed moment is asserted finite separately for each R.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: band_lap, band_kill
ROUTES: -
ROUTE_FOR: -
EDGE: band_lap | WXZ26_HAM_main.tex#lem_band@L2226-L2226 | Conclude the first bound from the compactified variational comparison.
EDGE: band_kill | WXZ26_HAM_main.tex#lem_band@L2251-L2251 | Conclude the second bound from the independent clock integral.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_exp#holder
KIND: step
TITLE: Hölder separation of bounded band and two-path cutoff error
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_exp-holder@L1881-L1907
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_exp-holder@L1881-L1907
CONTRACT_ID: WXZ.prop_exp#holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other. Fix 0<λ<λ_*.
SOURCE_QUANTIFIERS: Take p>1 so pλ<λ_* and p′=p/(p−1). For every R>0.
SOURCE_CONCLUSION: E exp(λ√|bold Y|)≤[E exp(pλ√bold X_R/2)]^(2/p) [E exp(p′λ√|bold Y−bold Y_R|)]^(1/p′).
CONSTANT_SCOPE: The factor 1/2 and exponent 2/p arise from comparison with two independent copies. p can depend on λ and H, before R is chosen.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ineq_YXR, def_XR, def_Y
ROUTES: -
ROUTE_FOR: -
EDGE: ineq_YXR | WXZ26_HAM_main.tex#prop_exp-holder@L1886-L1894 | After separating the cutoff error, compare the absolute cross interaction with the two one-path square-root energies.
EDGE: def_XR | WXZ26_HAM_main.tex#prop_exp-holder@L1895-L1906 | Independence of the two single-path energies at their independent clocks makes the first factor a power of one expectation.
EDGE: def_Y | WXZ26_HAM_main.tex#prop_exp-holder@L1886-L1893 | Decompose the real full-frequency interaction into its cutoff part and the residual at the independent clocks.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_exp
KIND: proposition
TITLE: Subcritical exponential integrability of the full two-path interaction
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_exp@L1732-L1746
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_exp@L1879-L1918
CONTRACT_ID: WXZ.prop_exp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Use G_H of (G_H) and the full-frequency killed interaction bold Y of (def_Y).
SOURCE_QUANTIFIERS: For every 0<λ<λ_*=(2/G_H)^((1+H)/2).
SOURCE_CONCLUSION: E exp(λ√|bold Y|)<∞.
CONSTANT_SCOPE: λ_* depends only on H via the source-normalized G_H; the statement concerns only the strict subcritical interval.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_exp#holder, lem_band, lem_tail_Y, ieq_exp
ROUTES: -
ROUTE_FOR: -
EDGE: prop_exp#holder | WXZ26_HAM_main.tex#prop_exp@L1881-L1907 | Pick p>1 with pλ<λ_* and split the expectation into the fixed-cutoff and high-frequency factors.
EDGE: lem_band | WXZ26_HAM_main.tex#prop_exp@L1908-L1908 | Apply the killed bound at pλ/2<λ_*/2 to the initial factor, for every fixed cutoff.
EDGE: lem_tail_Y | WXZ26_HAM_main.tex#prop_exp@L1908-L1917 | Choose R≥1 so p′λ≤C₁R^(H+1/4) and use the lemma’s cutoff-uniform exponential estimate on the remaining factor.
EDGE: ieq_exp | WXZ26_HAM_main.tex#prop_exp@L1881-L1885 | The strict interval relative to this threshold allows the Hölder parameter choice.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def_Dn
KIND: definition
TITLE: The zero-frequency n-fold weighted permutation resolvent integral F_n
STATEMENT_SOURCE: WXZ26_HAM_main.tex#def_Dn@L2276-L2287
PROOF_SOURCE: WXZ26_HAM_main.tex#def_Dn@L2276-L2287
CONTRACT_ID: WXZ.def_Dn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For every integer n≥1.
SOURCE_CONCLUSION: F_n=∫_{ℝⁿ} ∏ⱼ|ξⱼ|^(1−2H)[∑σ∏ₖ(1+|∑ℓ≤ₖξσ(ℓ)|²)⁻¹]²dξ.
CONSTANT_SCOPE: There is no 2π factor in this definition. The resolvent denominator has constant one.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq_Y-moment#cutoff
KIND: step
TITLE: Signed moments of the killed cutoff on the entire frequency cube
STATEMENT_SOURCE: WXZ26_HAM_main.tex#eq_Y-moment-cutoff@L2257-L2267
PROOF_SOURCE: WXZ26_HAM_main.tex#eq_Y-moment-cutoff@L2257-L2267
CONTRACT_ID: WXZ.eq_Y-moment#cutoff
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For all integers n≥1 and R>0.
SOURCE_CONCLUSION: E[bold Y_Rⁿ]=(2π)^(−n)∫_{[−R,R]ⁿ}∏ⱼ|ξⱼ|^(1−2H)[∑σ∏ₖ2/(2+|∑ℓ≤ₖξσ(ℓ)|²)]² dξ. This is a signed power for odd n.
CONSTANT_SCOPE: The square on the Fourier side is nonnegative for each n.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_YR, lem_tail_Y#occupation-transform
ROUTES: -
ROUTE_FOR: -
EDGE: def_YR | WXZ26_HAM_main.tex#eq_Y-moment-cutoff@L2257-L2266 | Expand the signed power of the full-band cutoff interaction over the cube.
EDGE: lem_tail_Y#occupation-transform | WXZ26_HAM_main.tex#eq_Y-moment-cutoff@L2257-L2267 | Apply the all-order killed occupation transform to both independent paths over the entire cube. Independence gives the square at odd as well as even orders.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper refers back to the calculation of ieq_Y-YR-n. Its annular inequality is stated only for even orders.

NODE: eq_Y-moment
KIND: step
TITLE: Exact full-frequency signed Brownian moment in terms of F_n
STATEMENT_SOURCE: WXZ26_HAM_main.tex#eq_Y-moment@L2255-L2287
PROOF_SOURCE: WXZ26_HAM_main.tex#eq_Y-moment@L2257-L2287
CONTRACT_ID: WXZ.eq_Y-moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2. Two independent standard Brownian motions on ℝ start at zero. Their mean-one exponential clocks τ,τ′ are independent of both motions and of each other.
SOURCE_QUANTIFIERS: For every positive integer n.
SOURCE_CONCLUSION: E[bold Yⁿ]=lim_{R→∞}E[bold Y_Rⁿ]=(2^(1−H)/(2π))ⁿF_n.
CONSTANT_SCOPE: The prefactor belongs outside F_n, and the change of variables is ξⱼ=√2 ηⱼ. All positive integers are covered, including odd orders.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail_Y, eq_Y-moment#cutoff, def_Dn
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail_Y | WXZ26_HAM_main.tex#eq_Y-moment@L2268-L2273 | Its even error moments imply Lⁿ convergence for any fixed integer n by taking an even order at least n, yielding convergence of signed moments.
EDGE: eq_Y-moment#cutoff | WXZ26_HAM_main.tex#eq_Y-moment@L2269-L2274 | Take monotone convergence of the nonnegative Fourier integrands over expanding cubes, then rescale each frequency.
EDGE: def_Dn | WXZ26_HAM_main.tex#eq_Y-moment@L2274-L2286 | The rescaled, unit-resolvent permutation integral is exactly F_n.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_b
REVIEWER: review_b
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm_ham
KIND: theorem
TITLE: Optimal solvability for rough spatial noise
STATEMENT_SOURCE: WXZ26_HAM_main.tex#thm_ham@L722-L726
PROOF_SOURCE: WXZ26_HAM_main.tex#thm_ham@L2374-L2443
CONTRACT_ID: WXZ.thm_ham
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional model with the given time-independent centered Gaussian noise of spectral measure (2π)⁻¹|ξ|^{1−2H}dξ, unit displacement and zero spatially tested velocity. H < 1/2.
SOURCE_QUANTIFIERS: For each H < 1/2 and the given noise, use the global class and each positive horizon [0,T) with equality in L² at each fixed point.
SOURCE_CONCLUSION: The model admits a unique Skorokhod random-field solution if and only if H > −1/4. Above the threshold the solution is global; at or below it there is no solution on any positive time interval.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: lean/p03/anchors/ThmHam.lean
FROZEN_DECL: WXZ.optimalSolvability
FROZEN_ANCHOR_ID: thm_ham
FROZEN_ABI_SHA256: 020c395b0a7639ced5d44f9596421552c3beadc7957ecf5c3708387ed4ece320
DEPS: thm_ham#nonexistence, prop_ham_up, def_sol, prop_chaos#uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: thm_ham#nonexistence | WXZ26_HAM_main.tex#thm_ham@L2440-L2442 | The divergent second chaos excludes even local solutions at and below the endpoint.
EDGE: prop_ham_up | WXZ26_HAM_main.tex#thm_ham@L2847-L2849 | In the open upper range apply global existence and uniqueness.
EDGE: def_sol | WXZ26_HAM_main.tex#thm_ham@L2847-L2849 | The positive conclusion explicitly uses this solution class and uniqueness convention.
EDGE: prop_chaos#uniqueness | WXZ26_HAM_main.tex#thm_ham@L2847-L2849 | Restriction of the global field gives existence on the horizon; the local chaos identification at 2817–2820 gives equality with every candidate there.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The positive case is proved separately at WXZ26_HAM_main.tex#thm_ham@L2847-L2850. For the local-horizon reading, restricting the positive-branch construction uses the uniqueness statement on [0,T) at 2817–2820.

NODE: phi
KIND: step
TITLE: Fourier formula for the symmetrized second chaos
STATEMENT_SOURCE: WXZ26_HAM_main.tex#phi@L2375-L2396
PROOF_SOURCE: WXZ26_HAM_main.tex#phi@L2375-L2396
CONTRACT_ID: WXZ.phi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Second ordered wave kernel and its full symmetrization.
SOURCE_QUANTIFIERS: For every t > 0 and x ∈ ℝ. For a,b ∈ ℝ, use continuous values at zero.
SOURCE_CONCLUSION: The spatial phase has unit modulus; at x=0 the symmetrized transform is [K_t(ξ₁,ξ₁+ξ₂)+K_t(ξ₂,ξ₁+ξ₂)]/2, where K_t(a,b)=∫₀ᵗ sin((t−s)b)(1−cos(as))/(ba²) ds.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_w, four_ker, wave-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: ker_w | WXZ26_HAM_main.tex#phi@L2375-L2376 | Fix the second ordered kernel and symmetrize its two spatial variables.
EDGE: four_ker | WXZ26_HAM_main.tex#phi@L2377-L2385 | Remove the translation phase and integrate the first time parameter of the Fourier formula.
EDGE: wave-kernel | WXZ26_HAM_main.tex#phi@L2382-L2388 | Integrating sin(ra)/a gives the factor (1−cos(as))/a².
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm_ham#strip-lower-bound
KIND: step
TITLE: Positive-frequency strip lower bound for second chaos
STATEMENT_SOURCE: WXZ26_HAM_main.tex#thm_ham-strip-lower-bound@L2397-L2436
PROOF_SOURCE: WXZ26_HAM_main.tex#thm_ham-strip-lower-bound@L2397-L2436
CONTRACT_ID: WXZ.thm_ham#strip-lower-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H < 1/2. Fix t>0 and use D_t={a≥4/t,1/(2t)≤b≤1/t}.
SOURCE_QUANTIFIERS: For all (a,b) ∈ D_t and x ∈ ℝ.
SOURCE_CONCLUSION: The summands of the symmetrized transform have the same sign on D_t, K_t(a,b)≥t²/(4πa²), and the squared second-chaos norm dominates C_{t,H}∫_{4/t}^∞a^{−2−4H}da.
CONSTANT_SCOPE: C_{t,H}>0 may depend on the fixed t and H, and is independent of x.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: phi, model
ROUTES: -
ROUTE_FOR: -
EDGE: phi | WXZ26_HAM_main.tex#thm_ham-strip-lower-bound@L2397-L2418 | Substitute the two-term formula, discard its nonnegative partner and restrict the time integral.
EDGE: model | WXZ26_HAM_main.tex#thm_ham-strip-lower-bound@L2397-L2405 | Apply the tensor spectral norm with prefactor 1/[4(2π)²] after the determinant-one frequency change.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm_ham#nonexistence
KIND: step
TITLE: Failure of solvability on every positive time horizon
STATEMENT_SOURCE: WXZ26_HAM_main.tex#thm_ham-nonexistence@L2440-L2442
PROOF_SOURCE: WXZ26_HAM_main.tex#thm_ham-nonexistence@L2428-L2443
CONTRACT_ID: WXZ.thm_ham#nonexistence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional model with the given time-independent centered Gaussian noise of spectral measure (2π)⁻¹|ξ|^{1−2H}dξ, unit displacement and zero spatially tested velocity. H ≤ −1/4.
SOURCE_QUANTIFIERS: For every T ∈ (0,∞] and every 0 < t < T, x ∈ ℝ.
SOURCE_CONCLUSION: The squared second-chaos norm is infinite at every positive point. Therefore no square-integrable Skorokhod solution exists on [0,T) × ℝ.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm_ham#strip-lower-bound, prop_chaos#necessity
ROUTES: -
ROUTE_FOR: -
EDGE: thm_ham#strip-lower-bound | WXZ26_HAM_main.tex#thm_ham-nonexistence@L2428-L2438 | The exponent −2−4H is at least −1, including logarithmic divergence at equality.
EDGE: prop_chaos#necessity | WXZ26_HAM_main.tex#thm_ham-nonexistence@L2440-L2442 | Any solution would have a finite weighted squared-norm sum at all points of its positive horizon.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: scalar_resolvent_bd
KIND: step
TITLE: Scalar complex wave resolvent estimate
STATEMENT_SOURCE: WXZ26_HAM_main.tex#scalar_resolvent_bd@L2488-L2493
PROOF_SOURCE: WXZ26_HAM_main.tex#scalar_resolvent_bd@L2495-L2512
CONTRACT_ID: WXZ.scalar_resolvent_bd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 ≤ α < 3.
SOURCE_QUANTIFIERS: For each α there exists C_α>0 such that for all ω ∈ ℝ.
SOURCE_CONCLUSION: The integral of |η|^α/|(1−iω)²+η²|² over ℝ is at most C_α(1+ω²)^{(α−2)/2}.
CONSTANT_SCOPE: C_α depends only on α.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The factorization, reflection and the change u=η−ω reduce the estimate to an integrable tail since (α−2)₊<1.

NODE: lem_wker#laplace-product
KIND: step
TITLE: Terminal-time Laplace transform of the ordered wave kernel
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_wker-laplace-product@L2514-L2535
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_wker-laplace-product@L2514-L2535
CONTRACT_ID: WXZ.lem_wker#laplace-product
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The ordered Fourier kernel g at x=0, η_j=ξ₁+⋯+ξ_j and z=1−iω.
SOURCE_QUANTIFIERS: For each integer n≥1, frequency tuple ξ ∈ ℝⁿ and ω ∈ ℝ.
SOURCE_CONCLUSION: Its Laplace transform in t is z⁻¹ times ∏_{j=1}ⁿ(z²+η_j²)⁻¹.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: four_ker, Lapa
ROUTES: -
ROUTE_FOR: -
EDGE: four_ker | WXZ26_HAM_main.tex#lem_wker-laplace-product@L2514-L2529 | The ordered simplex representation and unit-modulus phase allow independent time increments.
EDGE: Lapa | WXZ26_HAM_main.tex#lem_wker-laplace-product@L2530-L2535 | Integrate each wave factor against e^{-zr_j} and retain the initial free increment z⁻¹.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: inner1
KIND: step
TITLE: Time Plancherel and the tensor spectral norm
STATEMENT_SOURCE: WXZ26_HAM_main.tex#inner1@L2553-L2564
PROOF_SOURCE: WXZ26_HAM_main.tex#inner1@L2537-L2564
CONTRACT_ID: WXZ.inner1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The ordered n-th kernel, cumulative frequencies η_j and η₀=0; a=1−2H in (0,3/2).
SOURCE_QUANTIFIERS: For each n≥1.
SOURCE_CONCLUSION: ∫₀^∞e^{-2t}‖f_{n,t,0}‖²dt equals (2π)^{−(n+1)}∫dω/(1+ω²) ∫∏|η_j−η_{j−1}|^a/|(1−iω)²+η_j²|² dη.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_wker#laplace-product, wave-kernel, plan, model
ROUTES: -
ROUTE_FOR: -
EDGE: lem_wker#laplace-product | WXZ26_HAM_main.tex#inner1@L2544-L2552 | For fixed ξ the Fourier transform of the zero-extended e^{-t}g is the computed product.
EDGE: wave-kernel | WXZ26_HAM_main.tex#inner1@L2537-L2545 | The bound ∣Ĝ_r∣≤r gives t^{2n}/(2n)! and hence the one-dimensional L² premise for Plancherel.
EDGE: plan | WXZ26_HAM_main.tex#inner1@L2544-L2552 | Use time Plancherel with factor (2π)⁻¹.
EDGE: model | WXZ26_HAM_main.tex#inner1@L2553-L2563 | Integrate with the n-fold spectral weight (2π)⁻ⁿ∏∣ξ_j∣^a, and use Tonelli and the cumulative-coordinate Jacobian.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_wker#integrated-bound
KIND: step
TITLE: Monomial expansion and integrated tensor resolvent bound
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_wker-integrated-bound@L2591-L2597
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_wker-integrated-bound@L2566-L2597
CONTRACT_ID: WXZ.lem_wker#integrated-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Put a=1−2H.
SOURCE_QUANTIFIERS: There exists C_H>0 such that for every n≥1.
SOURCE_CONCLUSION: The integral ∫₀^∞e^{-2t}‖f_{n,t,0}‖²dt is at most C_Hⁿ. The frequency integrand before integration against dω/(1+ω²) is bounded by C_Hⁿ(1+ω²)^{−(1+2H)n/2}.
CONSTANT_SCOPE: C_H depends only on H. Count at most 2ⁿ monomials and absorb their number into C_Hⁿ.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: inner1, def_A-n, scalar_resolvent_bd
ROUTES: -
ROUTE_FOR: -
EDGE: inner1 | WXZ26_HAM_main.tex#lem_wker-integrated-bound@L2591-L2596 | Apply the separated spatial estimates to the inner integral of the spectral identity, then integrate ω.
EDGE: def_A-n | WXZ26_HAM_main.tex#lem_wker-integrated-bound@L2566-L2577 | Use the adjacent-weight expansion: each exponent is 0,a,2a, their sum is na and 2a<3.
EDGE: scalar_resolvent_bd | WXZ26_HAM_main.tex#lem_wker-integrated-bound@L2579-L2587 | Apply the scalar estimate to all n factors and sum their powers of 1+ω².
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ker_scale
KIND: step
TITLE: Exact Fourier and tensor norm scaling of ordered kernels
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ker_scale@L2599-L2606
PROOF_SOURCE: WXZ26_HAM_main.tex#ker_scale@L2599-L2606
CONTRACT_ID: WXZ.ker_scale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Use the ordered kernel with the given spectral density.
SOURCE_QUANTIFIERS: For all n≥1, t>0, x∈ℝ and frequency vectors ξ.
SOURCE_CONCLUSION: g_{n,t,x}(ξ)=exp(ixΣξ_j)t^{2n}g_{n,1,0}(tξ); consequently ‖f_{n,t,x}‖²=t^{(2H+2)n}‖f_{n,1,0}‖².
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: four_ker, model
ROUTES: -
ROUTE_FOR: -
EDGE: four_ker | WXZ26_HAM_main.tex#ker_scale@L2599-L2603 | Rescale the ordered time variables in the Fourier representation.
EDGE: model | WXZ26_HAM_main.tex#ker_scale@L2604-L2606 | The squared phase disappears and each frequency-weighted change of variables contributes t^{−(2−2H)}.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: unsym_resolvent_bd
KIND: step
TITLE: Gamma bound for ordered chaos kernels
STATEMENT_SOURCE: WXZ26_HAM_main.tex#unsym_resolvent_bd@L2457-L2462
PROOF_SOURCE: WXZ26_HAM_main.tex#unsym_resolvent_bd@L2599-L2614
CONTRACT_ID: WXZ.unsym_resolvent_bd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: There exists C_H>0 such that for every integer n≥1 and all t≥0, x∈ℝ.
SOURCE_CONCLUSION: ‖f_{n,t,x}‖² ≤ C_Hⁿ t^{(2H+2)n}/Γ((2H+2)n+1).
CONSTANT_SCOPE: C_H depends only on H, uniformly in n,t,x.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_wker#integrated-bound, ker_scale, ker_w
ROUTES: -
ROUTE_FOR: -
EDGE: lem_wker#integrated-bound | WXZ26_HAM_main.tex#unsym_resolvent_bd@L2607-L2612 | The integrated bound controls the exact Gamma integral of the time power.
EDGE: ker_scale | WXZ26_HAM_main.tex#unsym_resolvent_bd@L2604-L2613 | Insert the exact t-scaling before computing the Gamma integral and restore general x,t afterwards.
EDGE: ker_w | WXZ26_HAM_main.tex#unsym_resolvent_bd@L2612-L2613 | The ordered time simplex is empty at zero for n≥1, settling the boundary.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_wker
KIND: lemma
TITLE: Gamma and factorial bounds for the ordered and symmetrized kernels
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_wker@L2456-L2469
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_wker@L2487-L2616
CONTRACT_ID: WXZ.lem_wker
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: There exists C_H>0 such that for every n≥1 and all (t,x) ∈ [0,∞)×ℝ.
SOURCE_CONCLUSION: ‖f_{n,t,x}‖² ≤ C_Hⁿ t^{(2H+2)n}/Γ((2H+2)n+1), and ‖f̃_{n,t,x}‖² ≤ ‖f_{n,t,x}‖² ≤ C_Hⁿ t^{(2H+2)n}/(n!)^{2H+2}.
CONSTANT_SCOPE: One positive H-dependent constant may be enlarged to cover both inequalities, uniformly in n,t,x.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: unsym_resolvent_bd, gam_low, sym_bd
ROUTES: -
ROUTE_FOR: -
EDGE: unsym_resolvent_bd | WXZ26_HAM_main.tex#lem_wker@L2612-L2615 | Use the Gamma estimate on the ordered tensor.
EDGE: gam_low | WXZ26_HAM_main.tex#lem_wker@L2613-L2615 | Replace Γ((2H+2)n+1) by the factorial lower bound with a=2H+2.
EDGE: sym_bd | WXZ26_HAM_main.tex#lem_wker@L2614-L2615 | Full symmetrization contracts the Hilbert tensor norm.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ham_tail
KIND: step
TITLE: Uniform chaos tails on finite time strips
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ham_tail@L2647-L2658
PROOF_SOURCE: WXZ26_HAM_main.tex#ham_tail@L2647-L2659
CONTRACT_ID: WXZ.ham_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Write u^[N]=Σ_{n=0}^N I_n(f̃_{n,t,x}).
SOURCE_QUANTIFIERS: For every real 2≤p<∞, every t≥0, x∈ℝ and integers M>N≥0; convergence is uniform in (t,x) on each [0,T]×ℝ, T<∞, for each p.
SOURCE_CONCLUSION: The Lᵖ tail is bounded by Σ_{n=N+1}^M[C_H√(p−1)t^{H+1}]ⁿ/(n!)^{H+1/2}. The truncations converge to a common limit u and the weighted squared-norm series is finite at each point.
CONSTANT_SCOPE: C_H depends only on H. Strip convergence is for fixed p,T.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: chaos-u, chaos_hyp, lem_wker, iso
ROUTES: -
ROUTE_FOR: -
EDGE: chaos-u | WXZ26_HAM_main.tex#ham_tail@L2647-L2648 | Use the specified partial sums, including I₀(1)=1.
EDGE: chaos_hyp | WXZ26_HAM_main.tex#ham_tail@L2648-L2653 | Control each chaos by (p−1)^{n/2}√(n!) times its tensor norm.
EDGE: lem_wker | WXZ26_HAM_main.tex#ham_tail@L2648-L2655 | Insert the factorial estimate on the fully symmetrized kernels.
EDGE: iso | WXZ26_HAM_main.tex#ham_tail@L2657-L2659 | At p=2 orthogonality identifies squared sums with the truncated second moments.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ham_up
KIND: step
TITLE: Uniform-in-space exponential moment bound
STATEMENT_SOURCE: WXZ26_HAM_main.tex#ham_up@L2636-L2643
PROOF_SOURCE: WXZ26_HAM_main.tex#ham_up@L2659-L2669
CONTRACT_ID: WXZ.ham_up
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Here u is the limit of the chaos truncations.
SOURCE_QUANTIFIERS: There exists C_H∈(0,∞) such that for every real 2≤p<∞, t≥0 and x∈ℝ.
SOURCE_CONCLUSION: ‖u(t,x)‖_p ≤ C_H exp{C_H(p−1)^{1/(2H+1)} t^{(2H+2)/(2H+1)}}. In particular the field has bounded L² norm on each finite time strip.
CONSTANT_SCOPE: C_H depends only on H and is uniform in p,t,x.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ham_tail, series
ROUTES: -
ROUTE_FOR: -
EDGE: ham_tail | WXZ26_HAM_main.tex#ham_up@L2659-L2664 | Take N=0, let M go to infinity, and add back u^[0]=1.
EDGE: series | WXZ26_HAM_main.tex#ham_up@L2659-L2666 | Use the exponential majorant for the factorial series with a=H+1/2>0.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up#continuity
KIND: step
TITLE: Joint continuity in mean square
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-continuity@L2671-L2676
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-continuity@L2671-L2676
CONTRACT_ID: WXZ.prop_ham_up#continuity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Here u is the limit of the chaos truncations.
SOURCE_QUANTIFIERS: For every (t,x) ∈ [0,∞)×ℝ; the single-chaos t↓0 bounds are uniform in x.
SOURCE_CONCLUSION: Each ordered kernel is jointly continuous in the weighted tensor space, and u is jointly L²(Ω)-continuous.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_scale, lem_wker, iso, ham_tail
ROUTES: -
ROUTE_FOR: -
EDGE: ker_scale | WXZ26_HAM_main.tex#prop_ham_up-continuity@L2671-L2674 | Use strong continuity of dilations and phase multiplication in weighted Fourier L² for t>0.
EDGE: lem_wker | WXZ26_HAM_main.tex#prop_ham_up-continuity@L2673-L2675 | The factorial estimate gives continuity at t=0 uniformly in x.
EDGE: iso | WXZ26_HAM_main.tex#prop_ham_up-continuity@L2674-L2676 | Transfer tensor continuity to each finite-chaos sum.
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_ham_up-continuity@L2674-L2676 | Uniform convergence on every time strip transfers continuity to u.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up#measurability
KIND: step
TITLE: Jointly measurable noise-measurable version
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-measurability@L2676-L2682
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-measurability@L2676-L2682
CONTRACT_ID: WXZ.prop_ham_up#measurability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Here u is the limit of the chaos truncations.
SOURCE_QUANTIFIERS: There exists a single jointly measurable version with σ(W)-measurable values, agreeing almost surely at each fixed (t,x).
SOURCE_CONCLUSION: Choose grid approximants on [0,m]×[−m,m] with uniform L² error at most 2^{−m}; their pointwise limit, set equal to zero where it fails to exist, supplies this version.
CONSTANT_SCOPE: The almost-sure equality is per deterministic point.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_ham_up#continuity, ham_tail
ROUTES: -
ROUTE_FOR: -
EDGE: prop_ham_up#continuity | WXZ26_HAM_main.tex#prop_ham_up-measurability@L2676-L2679 | Compact-rectangle continuity provides the specified uniform grid approximations.
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_ham_up-measurability@L2677-L2682 | The limit of Wiener chaos variables at each grid point has a σ(W)-measurable representative.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up#stationarity
KIND: step
TITLE: Spatial stationarity of the chaos solution
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-stationarity@L2682-L2684
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-stationarity@L2682-L2684
CONTRACT_ID: WXZ.prop_ham_up#stationarity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. All times use the same given spatial noise.
SOURCE_QUANTIFIERS: For each spatial translation and every finite collection of evaluation points.
SOURCE_CONCLUSION: Simultaneous spatial translation leaves the law of the field invariant.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: model, ker_w, ham_tail
ROUTES: -
ROUTE_FOR: -
EDGE: model | WXZ26_HAM_main.tex#prop_ham_up-stationarity@L2682-L2684 | The noise law is invariant under spatial translations.
EDGE: ker_w | WXZ26_HAM_main.tex#prop_ham_up-stationarity@L2682-L2684 | The spatial wave differences give translation covariance of the kernels.
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_ham_up-stationarity@L2682-L2684 | Pass the translation law of the finite chaos sums to their common limit.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: init_pos
KIND: step
TITLE: Initial displacement and bounds for the higher chaoses
STATEMENT_SOURCE: WXZ26_HAM_main.tex#init_pos@L2686-L2693
PROOF_SOURCE: WXZ26_HAM_main.tex#init_pos@L2686-L2693
CONTRACT_ID: WXZ.init_pos
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Here u is the constructed field.
SOURCE_QUANTIFIERS: For every x, u(0,x)=1; the bounds hold uniformly in x for 0<t≤1.
SOURCE_CONCLUSION: sup_x‖u(t,x)−1‖₂ ≤ C_Ht^{H+1}, and the contribution of orders n≥2 has L² norm bounded by C_Ht^{2H+2}.
CONSTANT_SCOPE: C_H depends only on H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ham_tail
ROUTES: -
ROUTE_FOR: -
EDGE: ham_tail | WXZ26_HAM_main.tex#init_pos@L2686-L2693 | At zero only the zeroth chaos survives. Use p=2 and the sums starting at orders one and two.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: init_vel
KIND: step
TITLE: Bochner pairing and vanishing tested initial velocity
STATEMENT_SOURCE: WXZ26_HAM_main.tex#init_vel@L2694-L2707
PROOF_SOURCE: WXZ26_HAM_main.tex#init_vel@L2694-L2707
CONTRACT_ID: WXZ.init_vel
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Here u is the constructed field.
SOURCE_QUANTIFIERS: For every Schwartz φ and each t>0 the spatial pairing exists. For 0<t≤1 the difference quotient obeys the stated estimate.
SOURCE_CONCLUSION: ‖t⁻¹∫φ(x)(u(t,x)−1)dx‖₂ ≤ (t/2)‖φ‖_ℋ + C_H t^{2H+1}‖φ‖_{L¹} → 0. The integral is an L²(Ω)-valued Bochner integral.
CONSTANT_SCOPE: C_H only depends on H and the test function is fixed before sending t↓0.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_ham_up#continuity, ham_up, four_ker, iso, init_pos
ROUTES: -
ROUTE_FOR: -
EDGE: prop_ham_up#continuity | WXZ26_HAM_main.tex#init_vel@L2694-L2696 | The paired random variable is strongly measurable in the space variable.
EDGE: ham_up | WXZ26_HAM_main.tex#init_vel@L2694-L2696 | The uniform L² moment bound provides the integrable spatial majorant.
EDGE: four_ker | WXZ26_HAM_main.tex#init_vel@L2696-L2699 | The first-chaos pairing has multiplier φ̂(ξ)(1−cos(tξ))/ξ².
EDGE: iso | WXZ26_HAM_main.tex#init_vel@L2699-L2701 | Its L² norm is at most t²‖φ‖_ℋ/2.
EDGE: init_pos | WXZ26_HAM_main.tex#init_vel@L2701-L2706 | Integrate the higher-chaos bound against ∣φ∣ and divide by t.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: conv_sum
KIND: step
TITLE: Partial symmetrization and convergence of the convolution in the noise space
STATEMENT_SOURCE: WXZ26_HAM_main.tex#conv_sum@L2710-L2728
PROOF_SOURCE: WXZ26_HAM_main.tex#conv_sum@L2710-L2728
CONTRACT_ID: WXZ.conv_sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Fix the ordered truncations and their limit.
SOURCE_QUANTIFIERS: For every t > 0 and x ∈ ℝ. For each y∈ℝ the time integrals exist; for each n≥0 the final spatial variable remains reserved.
SOURCE_CONCLUSION: For the truncated physical convolution the n-th integrand kernel k_n is f_{n+1,t,x} symmetrized in its first n variables. The series Σ n!‖k_n‖² ≤ Σ n![C_Ht^{2H+2}]^{n+1}/((n+1)!)^{2H+2} converges, so the truncations converge to V_{t,x} in L²(Ω;ℋ).
CONSTANT_SCOPE: C_H only depends on H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_ham_up#continuity, wave-kernel, ker_w, conv_sum#partial-sym, lem_wker, iso
ROUTES: -
ROUTE_FOR: -
EDGE: prop_ham_up#continuity | WXZ26_HAM_main.tex#conv_sum@L2716-L2718 | L² continuity of the fields makes their pointwise-in-y time convolutions Bochner integrable.
EDGE: wave-kernel | WXZ26_HAM_main.tex#conv_sum@L2716-L2718 | The wave kernel is a bounded measurable function of the integration variables.
EDGE: ker_w | WXZ26_HAM_main.tex#conv_sum@L2718-L2721 | Time integration against the last kernel appends one wave factor to the ordered simplex.
EDGE: conv_sum#partial-sym | WXZ26_HAM_main.tex#conv_sum@L2720-L2722 | Apply the contraction with the final variable reserved in the Skorokhod integral.
EDGE: lem_wker | WXZ26_HAM_main.tex#conv_sum@L2721-L2727 | The ordered (n+1)-kernel bound controls these partially symmetrized tensors.
EDGE: iso | WXZ26_HAM_main.tex#conv_sum@L2723-L2728 | Apply the scalar chaos isometry in Hilbert coordinates and sum the orthogonal squared norms to obtain convergence in L²(Ω;ℋ).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up#physical-convolution
KIND: step
TITLE: Identification of the physical convolution with its noise-space limit
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-physical-convolution@L2728-L2742
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-physical-convolution@L2728-L2742
CONTRACT_ID: WXZ.prop_ham_up#physical-convolution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Let Ψ be the time convolution of u in physical space.
SOURCE_QUANTIFIERS: For every t > 0 and x ∈ ℝ. On every bounded frequency interval I.
SOURCE_CONCLUSION: The same truncations converge to Ψ in L²(Ω;L¹(ℝ)) and to V in L²(Ω;ℋ). Local Fourier convergence identifies the representatives, so the physical Ψ represents V.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: conv_sum, ham_tail, wave-kernel, model
ROUTES: -
ROUTE_FOR: -
EDGE: conv_sum | WXZ26_HAM_main.tex#prop_ham_up-physical-convolution@L2728-L2729 | Use the limit V in the Hilbert space and the pointwise-in-y physical Bochner convolution.
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_ham_up-physical-convolution@L2729-L2735 | The difference in L²(Ω;L¹) is bounded by t²/2 times the uniform convergence error on the strip.
EDGE: wave-kernel | WXZ26_HAM_main.tex#prop_ham_up-physical-convolution@L2729-L2733 | The mass ∫G_{t−s}dy=t−s yields t²/2.
EDGE: model | WXZ26_HAM_main.tex#prop_ham_up-physical-convolution@L2736-L2742 | The Fourier representative is checked on bounded intervals in the same locally finite spectral measure.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up#mild-identity
KIND: step
TITLE: Closedness of the divergence gives the mild equation
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-mild-identity@L2744-L2750
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-mild-identity@L2744-L2750
CONTRACT_ID: WXZ.prop_ham_up#mild-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: −1/4 < H < 1/2. Let Ψ_{t,x} be the physical time convolution.
SOURCE_QUANTIFIERS: For every t > 0 and x ∈ ℝ.
SOURCE_CONCLUSION: Ψ_{t,x} ∈ Dom δ and δ(Ψ_{t,x})=u(t,x)−1 in L²(Ω).
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: conv_sum, div, ham_tail, prop_ham_up#physical-convolution
ROUTES: -
ROUTE_FOR: -
EDGE: conv_sum | WXZ26_HAM_main.tex#prop_ham_up-mild-identity@L2744-L2746 | Full symmetrization of the partial kernel is f̃_{n+1,t,x}.
EDGE: div | WXZ26_HAM_main.tex#prop_ham_up-mild-identity@L2744-L2749 | The divergence formula identifies δ(Ψ^[N]) and closedness gives the domain and identity in the limit.
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_ham_up-mild-identity@L2746-L2748 | The truncated divergences u^[N+1]−1 converge to u−1 in L².
EDGE: prop_ham_up#physical-convolution | WXZ26_HAM_main.tex#prop_ham_up-mild-identity@L2747-L2749 | The input sequence converges to the physical integrand in the domain operator’s underlying L²(Ω;ℋ) space.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up#construction
KIND: step
TITLE: Verification of the global solution requirements
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-construction@L2633-L2636
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up-construction@L2646-L2750
CONTRACT_ID: WXZ.prop_ham_up#construction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional model with the given time-independent centered Gaussian noise of spectral measure (2π)⁻¹|ξ|^{1−2H}dξ, unit displacement and zero spatially tested velocity. −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For each admissible H the constructed version is a solution at all (t,x) ∈ [0,∞)×ℝ.
SOURCE_CONCLUSION: A jointly measurable σ(W)-measurable field is locally L² bounded, satisfies the displacement and tested-velocity conditions, and solves the time-integrated divergence equation at every positive time.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_sol, prop_ham_up#measurability, ham_up, init_pos, init_vel, prop_ham_up#mild-identity
ROUTES: -
ROUTE_FOR: -
EDGE: def_sol | WXZ26_HAM_main.tex#prop_ham_up-construction@L2686-L2687 | Use the specific solution class, including its tested trace and local bounds; conditions (ii)–(iii) are closed at 2748–2750.
EDGE: prop_ham_up#measurability | WXZ26_HAM_main.tex#prop_ham_up-construction@L2680-L2686 | Choose the required jointly measurable noise-measurable version.
EDGE: ham_up | WXZ26_HAM_main.tex#prop_ham_up-construction@L2667-L2669 | Bounds on each finite strip imply the required rectangle bounds.
EDGE: init_pos | WXZ26_HAM_main.tex#prop_ham_up-construction@L2686-L2693 | Verify the prescribed initial value and strong displacement convergence at each point.
EDGE: init_vel | WXZ26_HAM_main.tex#prop_ham_up-construction@L2701-L2707 | The required velocity vanishes after testing every Schwartz function.
EDGE: prop_ham_up#mild-identity | WXZ26_HAM_main.tex#prop_ham_up-construction@L2747-L2750 | Close the divergence domain and the L² mild identity for the time-first convolution.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_ham_up
KIND: proposition
TITLE: Global existence, pointwise uniqueness, and real moment bound
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_ham_up@L2632-L2644
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_ham_up@L2646-L2752
CONTRACT_ID: WXZ.prop_ham_up
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional model with the given time-independent centered Gaussian noise of spectral measure (2π)⁻¹|ξ|^{1−2H}dξ, unit displacement and zero spatially tested velocity. −1/4 < H < 1/2.
SOURCE_QUANTIFIERS: For each such H: summability at every point and a unique global solution; there exists C_H∈(0,∞) such that for every real 2≤p<∞ and every t≥0, x∈ℝ.
SOURCE_CONCLUSION: The full symmetrized-kernel sum is finite at every point. The global random-field solution u is unique and satisfies ‖u(t,x)‖_p ≤ C_H exp{C_H(p−1)^{1/(2H+1)}t^{(2H+2)/(2H+1)}}.
CONSTANT_SCOPE: C_H depends only on H and is uniform in p,t,x. Uniqueness means L² equality at each fixed point.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ham_tail, ham_up, prop_ham_up#construction, prop_chaos#uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_ham_up@L2657-L2659 | L² convergence and orthogonality give the summability conclusion.
EDGE: ham_up | WXZ26_HAM_main.tex#prop_ham_up@L2667-L2669 | This estimates the Lᵖ norm of the common limit.
EDGE: prop_ham_up#construction | WXZ26_HAM_main.tex#prop_ham_up@L2748-L2750 | The direct construction verifies all three solution conditions.
EDGE: prop_chaos#uniqueness | WXZ26_HAM_main.tex#prop_ham_up@L2750-L2751 | Use uniqueness from explicit coefficient identification at each point, with T=∞.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos#pairing-integrability
KIND: step
TITLE: Physical covariance pairing and interchange for a local random field
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-pairing-integrability@L2769-L2783
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-pairing-integrability@L2772-L2783
CONTRACT_ID: WXZ.prop_chaos#pairing-integrability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix H < 1/2 and T ∈ (0,∞], and let u be a solution on [0,T) × ℝ in the sense of def_sol. Take a real Schwartz potential V with smooth Fourier support compactly contained in ℝ excluding zero, and h=(−Δ)^{H−1/2}V.
SOURCE_QUANTIFIERS: For every 0<t<T, x∈ℝ and n≥1, including unbounded global time horizon T=∞.
SOURCE_CONCLUSION: For the physical time convolution Ψ, pairing its noise-space element with h agrees with the physical integral against V in L²(Ω); the expectation pairing with I_{n−1}(h^{⊗(n−1)}) can pass through the wave space-time integral.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_sol, id_lap-phi-psi, wave-kernel
ROUTES: -
ROUTE_FOR: -
EDGE: def_sol | WXZ26_HAM_main.tex#prop_chaos-pairing-integrability@L2764-L2773 | The local rectangle L² bound, physical time convolution and its noise-space representative are the available hypotheses for an arbitrary local solution.
EDGE: id_lap-phi-psi | WXZ26_HAM_main.tex#prop_chaos-pairing-integrability@L2772-L2774 | For the physical integral the stated duality uses an input in ℋ∩L²(ℝ).
EDGE: wave-kernel | WXZ26_HAM_main.tex#prop_chaos-pairing-integrability@L2777-L2783 | The physical integrand uses G_{t−s}(x−y), supported on the finite backward cone.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Lines 2772–2783 invoke the physical pairing and exchange with expectation for an arbitrary local solution. Lines 1153–1154 state the physical duality only on ℋ∩L²(ℝ). The proof does not show the convolution has the requisite spatial L² integrability or give the Fubini majorant. The local rectangle bound and finite cone support occur in the source as available data.

NODE: prop_chaos#recursion
KIND: step
TITLE: Test-tensor recursion for the coefficients of any solution
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-recursion@L2764-L2785
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-recursion@L2764-L2785
CONTRACT_ID: WXZ.prop_chaos#recursion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix H < 1/2 and T ∈ (0,∞], and let u be a solution on [0,T) × ℝ in the sense of def_sol. For real Schwartz V with smooth compact Fourier support away from zero, put h=(−Δ)^{H−1/2}V and U_n=E[u I_n(h^{⊗n})]/n!.
SOURCE_QUANTIFIERS: For every admissible V, n≥1 and 0<t<T, x∈ℝ.
SOURCE_CONCLUSION: h∈ℋ, U₀=1, and U_n(t,x)=∫₀ᵗ∫G_{t−s}(x−y)V(y)U_{n−1}(s,y)dy ds.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def_sol, E_H-prime, chaos-expansion, div, ext.Nua06.divergence, iso, prop_chaos#pairing-integrability, Hast2
ROUTES: -
ROUTE_FOR: -
EDGE: def_sol | WXZ26_HAM_main.tex#prop_chaos-recursion@L2764-L2770 | Use σ(W)-measurable L² values, the mild identity to get mean one, and Ψ∈Dom δ.
EDGE: E_H-prime | WXZ26_HAM_main.tex#prop_chaos-recursion@L2765-L2768 | The test potential satisfies the Cameron–Martin norm condition, so h belongs to ℋ.
EDGE: chaos-expansion | WXZ26_HAM_main.tex#prop_chaos-recursion@L2764-L2767 | Expand each L², σ(W)-measurable solution value into stochastic chaoses.
EDGE: div | WXZ26_HAM_main.tex#prop_chaos-recursion@L2769-L2771 | The divergence shifts the integrand chaos up one order and symmetrizes its final variable.
EDGE: ext.Nua06.divergence | WXZ26_HAM_main.tex#prop_chaos-recursion@L2769-L2771 | The proof explicitly invokes Proposition 1.3.7 of Nualart for this divergence formula.
EDGE: iso | WXZ26_HAM_main.tex#prop_chaos-recursion@L2771-L2779 | Pairing with h^{⊗n} gives the normalized projection and the factor 1/(n−1)!.
EDGE: prop_chaos#pairing-integrability | WXZ26_HAM_main.tex#prop_chaos-recursion@L2772-L2783 | Replace the noise-space pairing by the physical integral and interchange it with the expectation projection.
EDGE: Hast2 | WXZ26_HAM_main.tex#prop_chaos-recursion@L2765-L2768 | Smooth Fourier tests supported away from zero meet the weighted dual-space condition before applying the fractional multiplier.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos#iterate
KIND: step
TITLE: Iteration of the test-tensor recursion
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-iterate@L2787-L2802
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-iterate@L2787-L2802
CONTRACT_ID: WXZ.prop_chaos#iterate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix H < 1/2 and T ∈ (0,∞], and let u be a solution on [0,T) × ℝ in the sense of def_sol. For admissible V and h as in the recursion, let a_{n;t,x} be the n-th chaos kernel of u.
SOURCE_QUANTIFIERS: For each n≥1, 0<t<T and x∈ℝ, and for every such V.
SOURCE_CONCLUSION: ⟨a_{n;t,x},h^{⊗n}⟩=∫ f_{n,t,x}(y)∏V(y_j)dy=∫ f̃_{n,t,x}(y)∏V(y_j)dy.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: iso, prop_chaos#recursion, ker_w
ROUTES: -
ROUTE_FOR: -
EDGE: iso | WXZ26_HAM_main.tex#prop_chaos-iterate@L2787-L2789 | Identify U_n with the normalized Hilbert tensor pairing.
EDGE: prop_chaos#recursion | WXZ26_HAM_main.tex#prop_chaos-iterate@L2789-L2797 | Iterate from U₀=1 through the ordered time simplex.
EDGE: ker_w | WXZ26_HAM_main.tex#prop_chaos-iterate@L2793-L2802 | Identify the nested wave product with the ordered kernel and average permutations against the symmetric test tensor.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos#identification
KIND: step
TITLE: Identification of all symmetric chaos coefficients
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-identification@L2803-L2808
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-identification@L2787-L2808
CONTRACT_ID: WXZ.prop_chaos#identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix H < 1/2 and T ∈ (0,∞], and let u be a solution on [0,T) × ℝ in the sense of def_sol. The n-th coefficient a_{n;t,x} is obtained from the Wiener expansion of u.
SOURCE_QUANTIFIERS: For every n≥1, 0<t<T and x∈ℝ.
SOURCE_CONCLUSION: The function f̃_{n,t,x} represents a_{n;t,x} in the symmetric Hilbert tensor space, even though membership of f̃ is not assumed beforehand.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_chaos#iterate, id_lap-phi-psi, model
ROUTES: -
ROUTE_FOR: -
EDGE: prop_chaos#iterate | WXZ26_HAM_main.tex#prop_chaos-identification@L2800-L2806 | Polarize the equal diagonal real test-tensor pairings and complexify to all products of tests away from coordinate zero.
EDGE: id_lap-phi-psi | WXZ26_HAM_main.tex#prop_chaos-identification@L2803-L2807 | Use Fourier duality on those test functions to identify the Fourier representatives almost everywhere off the coordinate hyperplanes.
EDGE: model | WXZ26_HAM_main.tex#prop_chaos-identification@L2805-L2808 | The coordinate-zero hyperplanes have null product spectral measure, giving equality of the tensor-space representatives.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos#necessity
KIND: step
TITLE: Any local solution forces chaos summability and the second-moment identity
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-necessity@L847-L864
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-necessity@L2764-L2815
CONTRACT_ID: WXZ.prop_chaos#necessity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix H < 1/2 and T ∈ (0,∞], and let u be a solution on [0,T) × ℝ in the sense of def_sol.
SOURCE_QUANTIFIERS: For every fixed (t,x) ∈ [0,T)×ℝ.
SOURCE_CONCLUSION: The sum Σ_{n≥1}n!‖f̃_{n,t,x}‖² equals E|u(t,x)|²−1 and is finite. At time zero u(0,x)=1 and the positive-order kernels vanish.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_chaos#identification, prop_chaos#recursion, chaos-expansion, iso, ker_w, def_sol
ROUTES: -
ROUTE_FOR: -
EDGE: prop_chaos#identification | WXZ26_HAM_main.tex#prop_chaos-necessity@L2810-L2813 | Replace every true solution coefficient by its identified symmetric kernel.
EDGE: prop_chaos#recursion | WXZ26_HAM_main.tex#prop_chaos-necessity@L2810-L2813 | The zero-chaos mean is one, accounting for the subtracted constant.
EDGE: chaos-expansion | WXZ26_HAM_main.tex#prop_chaos-necessity@L2810-L2813 | Completeness of the chaos expansion supplies the second-moment series.
EDGE: iso | WXZ26_HAM_main.tex#prop_chaos-necessity@L2810-L2813 | Orthogonality yields the factor n! on each squared norm.
EDGE: ker_w | WXZ26_HAM_main.tex#prop_chaos-necessity@L2814-L2815 | At zero the positive-order ordered time simplexes are empty.
EDGE: def_sol | WXZ26_HAM_main.tex#prop_chaos-necessity@L2814-L2815 | The initial value fixes u(0,x)=1 at every point.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos#uniqueness
KIND: step
TITLE: Pointwise uniqueness by the common chaos expansion
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2820
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2820
CONTRACT_ID: WXZ.prop_chaos#uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix H < 1/2 and T ∈ (0,∞], and let u be a solution on [0,T) × ℝ in the sense of def_sol.
SOURCE_QUANTIFIERS: For any two solutions on the same positive horizon, at every fixed (t,x) ∈ [0,T)×ℝ.
SOURCE_CONCLUSION: Every solution has the expansion 1+Σ_{n≥1}I_n(f̃_{n,t,x}) converging in L². Every pair of solutions agrees in L² at each fixed evaluation point.
CONSTANT_SCOPE: The comparison is pointwise in L² on the given noise space.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_chaos#identification, prop_chaos#recursion, chaos-expansion, iso, chaos-u, def_sol
ROUTES: -
ROUTE_FOR: -
EDGE: prop_chaos#identification | WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2819 | The symmetric coefficients for every solution coincide at each t>0.
EDGE: prop_chaos#recursion | WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2819 | Every zero-chaos coefficient is one.
EDGE: chaos-expansion | WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2820 | Represent each random variable by its complete expansion.
EDGE: iso | WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2820 | The identified series converges in L² and equal coefficients give zero L² difference.
EDGE: chaos-u | WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2817-L2819 | The resulting expansion is the stated series with zeroth term one.
EDGE: def_sol | WXZ26_HAM_main.tex#prop_chaos-uniqueness@L2819-L2820 | The prescribed time-zero value settles the boundary in the pointwise uniqueness statement.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos#sufficiency
KIND: step
TITLE: Sufficiency on a prescribed horizon via the global construction
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos-sufficiency@L2754-L2762
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos-sufficiency@L2754-L2762
CONTRACT_ID: WXZ.prop_chaos#sufficiency
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H < 1/2. Assume Σ_{n≥1}n!‖f̃_{n,t,x}‖²<∞ at every point of [0,T)×ℝ.
SOURCE_QUANTIFIERS: For each T ∈ (0,∞], choose any 0<t<T and x=0; obtain a solution on the entire prescribed interval.
SOURCE_CONCLUSION: Finiteness of the n=2 term forces H>−1/4. Restricting the global solution for this H to [0,T) gives a solution there.
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm_ham#strip-lower-bound, prop_ham_up#construction, def_sol
ROUTES: -
ROUTE_FOR: -
EDGE: thm_ham#strip-lower-bound | WXZ26_HAM_main.tex#prop_chaos-sufficiency@L2757-L2760 | The norm of the second kernel bounds ∫_{4/t}^∞a^{−2−4H}da from below, so summability forces the strict threshold.
EDGE: prop_ham_up#construction | WXZ26_HAM_main.tex#prop_chaos-sufficiency@L2760-L2762 | The strict lower threshold and the given H<1/2 license the global construction, whose restriction supplies existence on this T.
EDGE: def_sol | WXZ26_HAM_main.tex#prop_chaos-sufficiency@L2761-L2762 | The defining requirements restrict to each compact subinterval of the positive horizon.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_chaos
KIND: proposition
TITLE: Local chaos criterion, expansion and uniqueness
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_chaos@L847-L864
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_chaos@L2754-L2821
CONTRACT_ID: WXZ.prop_chaos
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: The one-dimensional model with the given time-independent centered Gaussian noise of spectral measure (2π)⁻¹|ξ|^{1−2H}dξ, unit displacement and zero spatially tested velocity. H < 1/2.
SOURCE_QUANTIFIERS: For every T ∈ (0,∞], existence on [0,T)×ℝ is equivalent to a weighted squared-norm sum finite for every (t,x) in that strip; the expansion and identity hold per point.
SOURCE_CONCLUSION: Existence is equivalent to Σ_{n≥1}n!‖f̃_{n,t,x}‖²<∞ throughout the strip. In that case the unique solution equals 1+Σ I_n(f̃_{n,t,x}) in L² at each point and E|u(t,x)|²=1+Σ_{n≥1}n!‖f̃_{n,t,x}‖².
CONSTANT_SCOPE: No free constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_chaos#sufficiency, prop_chaos#necessity, prop_chaos#uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: prop_chaos#sufficiency | WXZ26_HAM_main.tex#prop_chaos@L2755-L2762 | Finite coefficients at every point imply existence on the prescribed positive horizon.
EDGE: prop_chaos#necessity | WXZ26_HAM_main.tex#prop_chaos@L2810-L2815 | Every solution supplies coefficient summability and the exact second moment, including at time zero.
EDGE: prop_chaos#uniqueness | WXZ26_HAM_main.tex#prop_chaos@L2817-L2820 | The identified expansion fixes every solution at each point of the strip.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_c
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: conv_sum#partial-sym
KIND: step
TITLE: Contraction under symmetrization with a reserved noise variable
STATEMENT_SOURCE: WXZ26_HAM_main.tex#conv_sum-partial-sym@L2449-L2454
PROOF_SOURCE: WXZ26_HAM_main.tex#conv_sum-partial-sym@L2449-L2454
CONTRACT_ID: WXZ.conv_sum#partial-sym
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A tensor in a Hilbert tensor power, with the final variable reserved for the divergence.
SOURCE_QUANTIFIERS: At each order, average the permutations of the first n of the n+1 factors.
SOURCE_CONCLUSION: Partial symmetrization has norm at most one and bounds the norm of the convolution tensor by the ordered kernel norm.
CONSTANT_SCOPE: The operator norm bound one is independent of order and kernel.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: p03-writer
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm_mom
KIND: theorem
TITLE: Joint rough-regime moment asymptotics
STATEMENT_SOURCE: WXZ26_HAM_main.tex#thm_mom@L738-L764
PROOF_SOURCE: WXZ26_HAM_main.tex#thm_mom@L2855-L3098
CONTRACT_ID: WXZ.thm_mom
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Let u be the solution of (ham) driven by the given noise.
SOURCE_QUANTIFIERS: For a global solution on [0,∞), for each such H and solution, all real 2 ≤ p < ∞ and all (t,x) ∈ [0,∞) × ℝ for membership. For each fixed x, jointly in t > 0 and finite real p ≥ 2 subject only to t_{p,H} → ∞.
SOURCE_CONCLUSION: u(t,x) ∈ Lᵖ(Ω), and log ‖u(t,x)‖ₚ / t_{p,H} → K_H. Here t_{p,H}=(p−1)^{1/(2H+1)}t^{(2H+2)/(2H+1)}, G_H=sup_{g∈W^{1,2}(ℝ), ‖g‖₂=1}(‖g²‖_ℋ−‖g′‖₂²), and K_H=(2H+1)G_H^{(H+1)/(2H+1)}/[2(H+1)^{(2H+2)/(2H+1)}].
CONSTANT_SCOPE: G_H and K_H are fixed by H and the given covariance normalization. The same K_H applies at every x and along every joint path; there is no choice of maximizer or path-dependent constant.
FROZEN_FILE: lean/p03/anchors/ThmMom.lean
FROZEN_DECL: WXZ.momentTheoremFor
FROZEN_ANCHOR_ID: thm_mom
FROZEN_ABI_SHA256: d19fd86e30f9d4fa43dbbace74409bc68db9f4d6c8caa18431a51fff41275dc8
DEPS: prop_ham_up, prop_mom, tpHK
ROUTES: -
ROUTE_FOR: -
EDGE: prop_ham_up | WXZ26_HAM_main.tex#thm_mom@L2857-L2863 | The existing global solution bound supplies finite Lᵖ norms at all stated orders and the scale used here.
EDGE: prop_mom | WXZ26_HAM_main.tex#thm_mom@L2862-L2871 | The proposition below supplies the sharp two-sided bound and joint limit for that solution.
EDGE: tpHK | WXZ26_HAM_main.tex#thm_mom@L2863-L2869 | Identifies the fixed variational coefficient and moment scale of the theorem with those in the sharp estimates.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_mom
KIND: proposition
TITLE: Uniform sharp moment bounds and joint limit
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_mom@L2873-L2887
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_mom@L3043-L3098
CONTRACT_ID: WXZ.prop_mom
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Let u solve (ham).
SOURCE_QUANTIFIERS: For every ε > 0 there exists C_{H,ε} ≥ 1 such that for all t ≥ 0, x ∈ ℝ and finite real p ≥ 2 both bounds hold. For each x the limit is joint in (p,t) as t_{p,H} tends to infinity.
SOURCE_CONCLUSION: ½ exp(K_H t_{p,H}) ≤ ‖u(t,x)‖ₚ ≤ C_{H,ε} exp((K_H+ε)t_{p,H}); the normalized logarithm tends to K_H.
CONSTANT_SCOPE: C_{H,ε} depends only on H and ε; ½ is universal and K_H is the same fixed coefficient on both sides.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_mom#lower, prop_mom#upper, joint_lim
ROUTES: -
ROUTE_FOR: -
EDGE: prop_mom#lower | WXZ26_HAM_main.tex#prop_mom@L3043-L3046 | Supremizing the profile inequality gives the lower bound including the initial time.
EDGE: prop_mom#upper | WXZ26_HAM_main.tex#prop_mom@L3086-L3093 | The sharp series estimate gives the upper bound uniformly in all parameters and at t=0.
EDGE: joint_lim | WXZ26_HAM_main.tex#prop_mom@L3092-L3094 | The two bounds give the stated consequence after logarithmic normalization.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext.Hu17.wick-expansion
KIND: external
TITLE: Hu's Gaussian Wick-exponential chaos expansion
STATEMENT_SOURCE: external:Hu17#proposition-3.5-and-example-5.6
PROOF_SOURCE: external:Hu17#proposition-3.5-and-example-5.6
CONTRACT_ID: WXZ.ext.Hu17.wick-expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: W is an isonormal Gaussian family over a real Hilbert space and h belongs to that space.
SOURCE_QUANTIFIERS: For every such h.
SOURCE_CONCLUSION: exp(W(h)−‖h‖²/2)=Σ_{n≥0} I_n(h^{⊗n})/n! with convergence in L²(Ω).
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Hu, Analysis on Gaussian Spaces (2017), Proposition 3.5 and Example 5.6, cited at 2938.

NODE: lem_prof#test
KIND: step
TITLE: The Cameron–Martin representative and its Gaussian test
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_prof-test@L2929-L2933
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_prof-test@L2929-L2933
CONTRACT_ID: WXZ.lem_prof#test
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space.
SOURCE_QUANTIFIERS: For each V set α=H−½, h_V=(−Δ)^α V and Z=exp(W(h_V)−‖h_V‖²/2).
SOURCE_CONCLUSION: h_V∈ℋ represents the pairing against V, and ‖h_V‖_ℋ=‖V‖_{ℋ*}. This defines the Gaussian test Z in the given noise.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: id_lap-phi-psi, E_H-prime, model
ROUTES: -
ROUTE_FOR: -
EDGE: id_lap-phi-psi | WXZ26_HAM_main.tex#lem_prof-test@L2929-L2931 | The multiplier h_V realizes covariance duality against V.
EDGE: E_H-prime | WXZ26_HAM_main.tex#lem_prof-test@L2930-L2932 | The covariance isometry identifies the variance parameter with the squared dual norm of V.
EDGE: model | WXZ26_HAM_main.tex#lem_prof-test@L2931-L2933 | Evaluate the given isonormal W on the representative.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: chaos-z
KIND: application
TITLE: Chaos series of the Cameron–Martin test
STATEMENT_SOURCE: WXZ26_HAM_main.tex#chaos-z@L2932-L2938
PROOF_SOURCE: WXZ26_HAM_main.tex#chaos-z@L2932-L2938
CONTRACT_ID: WXZ.chaos-z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space.
SOURCE_QUANTIFIERS: For the fixed V, take its representing vector h_V and associated Z.
SOURCE_CONCLUSION: Z=Σ_{n≥0} I_n(h_V^{⊗n})/n! in L²(Ω), including the unit zeroth term.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_prof#test, ext.Hu17.wick-expansion
ROUTES: -
ROUTE_FOR: -
EDGE: lem_prof#test | WXZ26_HAM_main.tex#chaos-z@L2932-L2935 | Substitute the Cameron–Martin vector and its centered exponential.
EDGE: ext.Hu17.wick-expansion | WXZ26_HAM_main.tex#chaos-z@L2933-L2938 | Apply the cited Gaussian exponential chaos expansion.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: exp_norm
KIND: step
TITLE: Exact conjugate-order norm of the Gaussian test
STATEMENT_SOURCE: WXZ26_HAM_main.tex#exp_norm@L2938-L2944
PROOF_SOURCE: WXZ26_HAM_main.tex#exp_norm@L2938-L2944
CONTRACT_ID: WXZ.exp_norm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space.
SOURCE_QUANTIFIERS: For every finite real p≥2 put p′=p/(p−1).
SOURCE_CONCLUSION: ‖Z‖_{p′}=exp((p′−1)‖h_V‖_ℋ²/2)=exp(‖V‖²_{ℋ*}/[2(p−1)]).
CONSTANT_SCOPE: Exact identity; no extra multiplicative cost.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_prof#test
ROUTES: -
ROUTE_FOR: -
EDGE: lem_prof#test | WXZ26_HAM_main.tex#exp_norm@L2938-L2943 | Apply the Gaussian moment formula to the centered exponential with variance ‖h_V‖² and rewrite by its isometry.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: S_trans#picard-pairing
KIND: step
TITLE: Ordered tensor pairing is the deterministic Picard term
STATEMENT_SOURCE: WXZ26_HAM_main.tex#S_trans-picard-pairing@L2956-L2963
PROOF_SOURCE: WXZ26_HAM_main.tex#S_trans-picard-pairing@L2956-L2963
CONTRACT_ID: WXZ.S_trans#picard-pairing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space.
SOURCE_QUANTIFIERS: For every n≥1, t>0 and x∈ℝ.
SOURCE_CONCLUSION: ⟨f_{n,t,x},h_V^{⊗n}⟩_{ℋ^{⊗n}}=∫_{ℝⁿ} f_{n,t,x}(y)∏_j V(y_j)dy, the n-th deterministic Picard coefficient.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_w, lem_wker, id_lap-phi-psi, plan, wave_ser
ROUTES: -
ROUTE_FOR: -
EDGE: ker_w | WXZ26_HAM_main.tex#S_trans-picard-pairing@L2956-L2958 | The ordered kernel is bounded and supported in [x−t,x+t]^n, so it is also in ordinary L².
EDGE: lem_wker | WXZ26_HAM_main.tex#S_trans-picard-pairing@L2956-L2961 | The ordered kernel used in the Hilbert pairing lies in ℋ^{⊗n} throughout the stated rough range.
EDGE: id_lap-phi-psi | WXZ26_HAM_main.tex#S_trans-picard-pairing@L2958-L2962 | In each variable, the representing multiplier replaces the Hilbert pairing by unweighted Fourier duality.
EDGE: plan | WXZ26_HAM_main.tex#S_trans-picard-pairing@L2958-L2962 | Apply Plancherel in each coordinate to obtain the spatial integral.
EDGE: wave_ser | WXZ26_HAM_main.tex#S_trans-picard-pairing@L2960-L2963 | Identify that spatial integral as the n-th deterministic wave coefficient.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: S_trans
KIND: step
TITLE: The Wick-tested solution equals the deterministic wave
STATEMENT_SOURCE: WXZ26_HAM_main.tex#S_trans@L2946-L2956
PROOF_SOURCE: WXZ26_HAM_main.tex#S_trans@L2946-L2963
CONTRACT_ID: WXZ.S_trans
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space. Let u be a global solution on the prescribed Gaussian noise.
SOURCE_QUANTIFIERS: For all t>0 and x∈ℝ.
SOURCE_CONCLUSION: E[u(t,x) Z]=Σ_{n≥0}⟨f_{n,t,x},h_V^{⊗n}⟩=w_V(t,x), including the zeroth term 1.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_chaos, chaos-u, chaos-z, iso, S_trans#picard-pairing, wave_ser
ROUTES: -
ROUTE_FOR: -
EDGE: prop_chaos | WXZ26_HAM_main.tex#S_trans@L2946-L2949 | The solution has its convergent pointwise L² chaos representation.
EDGE: chaos-u | WXZ26_HAM_main.tex#S_trans@L2946-L2954 | Use the symmetrized wave coefficients of the solution series.
EDGE: chaos-z | WXZ26_HAM_main.tex#S_trans@L2946-L2954 | Use the convergent test expansion with its 1/n! factors.
EDGE: iso | WXZ26_HAM_main.tex#S_trans@L2946-L2954 | Contract equal orders only; symmetry of h_V^{⊗n} removes kernel symmetrization.
EDGE: S_trans#picard-pairing | WXZ26_HAM_main.tex#S_trans@L2956-L2963 | Replace every positive-order contraction by the physical-space Picard coefficient.
EDGE: wave_ser | WXZ26_HAM_main.tex#S_trans@L2950-L2963 | Sum the deterministic Picard coefficients with the unit term to recover w_V.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: holder_sup
KIND: application
TITLE: Wave growth transferred to a fixed spatial moment
STATEMENT_SOURCE: WXZ26_HAM_main.tex#holder_sup@L2966-L2973
PROOF_SOURCE: WXZ26_HAM_main.tex#holder_sup@L2966-L2973
CONTRACT_ID: WXZ.holder_sup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space. Assume Λ(V)>0. Let u be a global solution on the prescribed Gaussian noise.
SOURCE_QUANTIFIERS: All finite real p ≥ 2, t > 0 and x ∈ ℝ.
SOURCE_CONCLUSION: cosh(t√Λ(V)) ≤ sup_y |w_V(t,y)| ≤ ‖u(t,x)‖ₚ exp(‖V‖²_{ℋ*}/[2(p−1)]).
CONSTANT_SCOPE: Uniform comparison in x with the displayed V-dependent cost.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: wave_grow, S_trans, exp_norm, prop_ham_up#stationarity, prop_ham_up
ROUTES: -
ROUTE_FOR: -
EDGE: wave_grow | WXZ26_HAM_main.tex#holder_sup@L2966-L2970 | Real Schwartz V with positive Λ(V) qualifies for the ground-state wave lower bound.
EDGE: S_trans | WXZ26_HAM_main.tex#holder_sup@L2966-L2972 | Use the Gaussian pairing for each spatial point before taking its supremum.
EDGE: exp_norm | WXZ26_HAM_main.tex#holder_sup@L2966-L2972 | Hölder at conjugate real orders gives precisely this exponential cost.
EDGE: prop_ham_up#stationarity | WXZ26_HAM_main.tex#holder_sup@L2966-L2972 | Replace each spatial Lᵖ norm by the norm at the specified x.
EDGE: prop_ham_up | WXZ26_HAM_main.tex#holder_sup@L2966-L2972 | Hölder applies to the constructed solution in Lᵖ for every finite real p≥2.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_prof#dilation
KIND: step
TITLE: Dilation of dual potentials and their spectral growth
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_prof-dilation@L2975-L2984
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_prof-dilation@L2975-L2984
CONTRACT_ID: WXZ.lem_prof#dilation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space. Assume Λ(V)>0.
SOURCE_QUANTIFIERS: For every λ>0 define V_λ(y)=λ²V(λy) and g_λ(y)=λ^{1/2}g(λy).
SOURCE_CONCLUSION: V_λ remains a real admissible potential with ‖V_λ‖²_{ℋ*}=λ^{2H+2}‖V‖²_{ℋ*} and Λ(V_λ)=λ²Λ(V)>0.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: Hast, spec_val, Hast2
ROUTES: -
ROUTE_FOR: -
EDGE: Hast | WXZ26_HAM_main.tex#lem_prof-dilation@L2975-L2981 | Change the Fourier variable in the dual norm to obtain the precise dilation power.
EDGE: spec_val | WXZ26_HAM_main.tex#lem_prof-dilation@L2976-L2981 | Use the bijective L²-preserving spatial dilation in the variational supremum.
EDGE: Hast2 | WXZ26_HAM_main.tex#lem_prof-dilation@L2980-L2984 | Schwartz regularity under dilation and the computed finite norm give admissibility on the dual test space.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_prof
KIND: lemma
TITLE: Moment lower bound for a fixed admissible potential
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_prof@L2918-L2926
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_prof@L2928-L2995
CONTRACT_ID: WXZ.lem_prof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 and a real Schwartz V in the finite-norm dual test space. Assume Λ(V)>0. Let u be a global solution on the prescribed Gaussian noise.
SOURCE_QUANTIFIERS: All finite real p ≥ 2, t > 0 and x ∈ ℝ.
SOURCE_CONCLUSION: log ‖u(t,x)‖ₚ ≥ t_{p,H}(√Λ(V)−‖V‖²_{ℋ*}/2)−log 2.
CONSTANT_SCOPE: The one V is fixed before t,x,p are chosen. The error log 2 is universal.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_prof#dilation, holder_sup, tpHK
ROUTES: -
ROUTE_FOR: -
EDGE: lem_prof#dilation | WXZ26_HAM_main.tex#lem_prof@L2983-L2993 | Rescale V while retaining admissibility, positive spectral growth and the calculated norm.
EDGE: holder_sup | WXZ26_HAM_main.tex#lem_prof@L2983-L2989 | Insert the rescaled potential and use cosh(r)≥eʳ/2 for r≥0.
EDGE: tpHK | WXZ26_HAM_main.tex#lem_prof@L2991-L2994 | The choice λ=[(p−1)t]^{1/(2H+1)} gives λt=t_{p,H} and matches the penalty to the growth.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: dual_id
KIND: step
TITLE: Exact dual support function on each test-potential sphere
STATEMENT_SOURCE: WXZ26_HAM_main.tex#dual_id@L3012-L3020
PROOF_SOURCE: WXZ26_HAM_main.tex#dual_id@L3012-L3020
CONTRACT_ID: WXZ.dual_id
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every κ>0 and real g∈W^{1,2}(ℝ), take the supremum over V∈ℋ̊* with ‖V‖²_{ℋ*}=κ.
SOURCE_CONCLUSION: sup_V ∫Vg²=√κ ‖g²‖_ℋ on this exact sphere.
CONSTANT_SCOPE: κ is the squared norm and is fixed before optimizing; the identity does not assert attainment in the test space.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_prod, id_lap-phi-psi, Hast2, lem_prod#weighted-interpolation
ROUTES: -
ROUTE_FOR: -
EDGE: lem_prod | WXZ26_HAM_main.tex#dual_id@L3012-L3014 | Ensures g²∈ℋ for the duality identity.
EDGE: id_lap-phi-psi | WXZ26_HAM_main.tex#dual_id@L3013-L3019 | Use covariance duality in its physical integral realization against Schwartz V.
EDGE: Hast2 | WXZ26_HAM_main.tex#dual_id@L3014-L3019 | Density of test potentials, normalized to the given positive radius, preserves the Hilbert support supremum.
EDGE: lem_prod#weighted-interpolation | WXZ26_HAM_main.tex#dual_id@L3013-L3019 | Square regularity supplies g²∈L² so that the spectral duality pairing agrees with the physical integral against V.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: common_C#spectral-sphere
KIND: step
TITLE: Spectral supremum at fixed squared dual norm
STATEMENT_SOURCE: WXZ26_HAM_main.tex#common_C-spectral-sphere@L3021-L3028
PROOF_SOURCE: WXZ26_HAM_main.tex#common_C-spectral-sphere@L3021-L3028
CONTRACT_ID: WXZ.common_C#spectral-sphere
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every κ>0, vary V over the real dual test sphere of squared radius κ.
SOURCE_CONCLUSION: sup_V Λ(V)=G_H(√κ)=κ^{1/(1+H)}G_H>0.
CONSTANT_SCOPE: κ and H fixed; no maximizing potential is required.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: spec_val, dual_id, M_exp, lem_prod
ROUTES: -
ROUTE_FOR: -
EDGE: spec_val | WXZ26_HAM_main.tex#common_C-spectral-sphere@L3021-L3026 | Interchange the suprema of the unit-vector Rayleigh functional and the fixed-norm potentials.
EDGE: dual_id | WXZ26_HAM_main.tex#common_C-spectral-sphere@L3021-L3026 | Compute the V supremum for each fixed unit g.
EDGE: M_exp | WXZ26_HAM_main.tex#common_C-spectral-sphere@L3022-L3027 | Evaluate the resulting scaled variational problem at √κ.
EDGE: lem_prod | WXZ26_HAM_main.tex#common_C-spectral-sphere@L3024-L3027 | Its positivity of G_H makes the fixed-sphere spectral supremum strictly positive.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: common_C#positive-sphere
KIND: step
TITLE: Restriction of a positive spectral supremum to positive potentials
STATEMENT_SOURCE: WXZ26_HAM_main.tex#common_C-positive-sphere@L3029-L3032
PROOF_SOURCE: WXZ26_HAM_main.tex#common_C-positive-sphere@L3029-L3032
CONTRACT_ID: WXZ.common_C#positive-sphere
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every fixed κ>0, take potentials of squared dual norm κ and strictly positive Λ(V).
SOURCE_CONCLUSION: The supremum of √Λ(V)−κ/2 on this restricted sphere is √G_H κ^{1/(2+2H)}−κ/2.
CONSTANT_SCOPE: Approach a positive supremum by admissible V with Λ(V)>0; no assertion of a maximizing V.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: common_C#spectral-sphere
ROUTES: -
ROUTE_FOR: -
EDGE: common_C#spectral-sphere | WXZ26_HAM_main.tex#common_C-positive-sphere@L3029-L3032 | Positive near-maximizers of the full-sphere spectral supremum remain after the restriction, and square root is continuous there.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: common_C
KIND: lemma
TITLE: Optimize the deterministic lower profile over all admissible potentials
STATEMENT_SOURCE: WXZ26_HAM_main.tex#common_C@L3000-L3008
PROOF_SOURCE: WXZ26_HAM_main.tex#common_C@L3011-L3039
CONTRACT_ID: WXZ.common_C
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: Supremum over all real V∈ℋ̊* with Λ(V)>0.
SOURCE_CONCLUSION: sup_V(√Λ(V)−‖V‖²_{ℋ*}/2)=K_H.
CONSTANT_SCOPE: One value fixed by H. The statement requires only a supremum over potentials.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: common_C#positive-sphere, tpHK
ROUTES: -
ROUTE_FOR: -
EDGE: common_C#positive-sphere | WXZ26_HAM_main.tex#common_C@L3029-L3037 | Optimize the fixed-sphere scalar value as κ ranges over all positive squared dual norms.
EDGE: tpHK | WXZ26_HAM_main.tex#common_C@L3033-L3038 | Evaluate at the unique scalar maximizer to obtain (1+2H)κ_*/2=K_H.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The proof gives the unique scalar squared-norm optimizer κ_*=(√G_H/(1+H))^{(2+2H)/(1+2H)}.

NODE: prop_mom#lower
KIND: step
TITLE: Sharp lower bound at positive times and the initial time
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_mom-lower@L2874-L2881
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_mom-lower@L3043-L3047
CONTRACT_ID: WXZ.prop_mom#lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Let u solve (ham).
SOURCE_QUANTIFIERS: Every t≥0, x∈ℝ and finite real p≥2.
SOURCE_CONCLUSION: ½ exp(K_H t_{p,H}) ≤ ‖u(t,x)‖ₚ.
CONSTANT_SCOPE: Universal prefactor ½; K_H depends only on H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_prof, common_C, init_pos
ROUTES: -
ROUTE_FOR: -
EDGE: lem_prof | WXZ26_HAM_main.tex#prop_mom-lower@L3043-L3045 | For t>0 take the supremum of the lower profiles on the common admissible class.
EDGE: common_C | WXZ26_HAM_main.tex#prop_mom-lower@L3044-L3045 | Identify this supremum with the fixed variational coefficient K_H.
EDGE: init_pos | WXZ26_HAM_main.tex#prop_mom-lower@L3045-L3046 | At t=0 the solution equals the constant one and the scale vanishes.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: coeff_scale
KIND: step
TITLE: Time scaling of the symmetrized wave coefficient
STATEMENT_SOURCE: WXZ26_HAM_main.tex#coeff_scale@L3067-L3074
PROOF_SOURCE: WXZ26_HAM_main.tex#coeff_scale@L3067-L3074
CONTRACT_ID: WXZ.coeff_scale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every t>0 and every integer n≥0 at x=0.
SOURCE_CONCLUSION: ‖f̃_{n,t,0}‖²_{ℋ^{⊗n}}=t^{(2H+2)n}‖f̃_{n,1,0}‖²_{ℋ^{⊗n}}.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ker_scale, ker_w
ROUTES: -
ROUTE_FOR: -
EDGE: ker_scale | WXZ26_HAM_main.tex#coeff_scale@L3068-L3073 | Dilation commutes with permutation averaging; change variables in the weighted norm just as for the ordered Fourier kernel.
EDGE: ker_w | WXZ26_HAM_main.tex#coeff_scale@L3068-L3073 | Use spatial symmetrization of the ordered wave coefficients, with the unit coefficient at order zero.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_mom#chaos-series
KIND: step
TITLE: Summation of sharp chaos bounds at every real order
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_mom-chaos-series@L3075-L3085
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_mom-chaos-series@L3075-L3085
CONTRACT_ID: WXZ.prop_mom#chaos-series
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Let u be a global solution on the prescribed Gaussian noise.
SOURCE_QUANTIFIERS: For t>0, finite real p≥2, δ>0 and a=H+½, at x=0.
SOURCE_CONCLUSION: ‖u(t,0)‖ₚ ≤ √C_{H,δ} Σ_{n≥0} (((K_H/a+δ)t_{p,H})^{an}/(n!)^a).
CONSTANT_SCOPE: C_{H,δ} is independent of n,t,p.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: tpHK, chaos_hyp, ham_tail, coeff_scale, claim, prop_chaos#uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: tpHK | WXZ26_HAM_main.tex#prop_mom-chaos-series@L3075-L3076 | Use t_{p,H}^a=√(p−1)t^{H+1}.
EDGE: chaos_hyp | WXZ26_HAM_main.tex#prop_mom-chaos-series@L3077-L3082 | Hypercontractivity supplies the (p−1)^{n/2}√n! coefficient for each chaos at every real p≥2.
EDGE: ham_tail | WXZ26_HAM_main.tex#prop_mom-chaos-series@L3077-L3082 | Pass the chaos partial-sum triangle inequality to the Lᵖ limit established for these coefficients.
EDGE: coeff_scale | WXZ26_HAM_main.tex#prop_mom-chaos-series@L3077-L3082 | Express every symmetrized coefficient at t in terms of the coefficient at time one.
EDGE: claim | WXZ26_HAM_main.tex#prop_mom-chaos-series@L3077-L3084 | Apply the sharp factorial and exponential coefficient bound, including the zeroth order.
EDGE: prop_chaos#uniqueness | WXZ26_HAM_main.tex#prop_mom-chaos-series@L3077-L3082 | Identify this given solution with the chaos expansion whose kernel norms enter the upper bound.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop_mom#upper
KIND: step
TITLE: Uniform upper bound from the sharp series asymptotic
STATEMENT_SOURCE: WXZ26_HAM_main.tex#prop_mom-upper@L2874-L2881
PROOF_SOURCE: WXZ26_HAM_main.tex#prop_mom-upper@L3066-L3093
CONTRACT_ID: WXZ.prop_mom#upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Let u solve (ham).
SOURCE_QUANTIFIERS: For each ε>0 choose C_{H,ε}≥1 before all t≥0, x∈ℝ and finite real p≥2.
SOURCE_CONCLUSION: ‖u(t,x)‖ₚ ≤ C_{H,ε} exp((K_H+ε)t_{p,H}).
CONSTANT_SCOPE: Fix a=H+½ and δ>0 with aδ<ε. A constant depending only on H,ε absorbs the large-scale remainder and the compact-range supremum.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_ham_up#stationarity, prop_mom#chaos-series, series-asymp, init_pos
ROUTES: -
ROUTE_FOR: -
EDGE: prop_ham_up#stationarity | WXZ26_HAM_main.tex#prop_mom-upper@L3066-L3067 | For each t and real p reduce the norm at arbitrary x to x=0.
EDGE: prop_mom#chaos-series | WXZ26_HAM_main.tex#prop_mom-upper@L3075-L3087 | Apply the deterministic positive series bound to the stationary moment.
EDGE: series-asymp | WXZ26_HAM_main.tex#prop_mom-upper@L3086-L3091 | The log-series equals (K_H+aδ)t_{p,H}+o(t_{p,H}); strict slack absorbs the remainder, while compact scales are bounded.
EDGE: init_pos | WXZ26_HAM_main.tex#prop_mom-upper@L3091-L3093 | The time-zero solution equals one; increase the uniform prefactor to at least one.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: joint_lim
KIND: step
TITLE: Quantifier closure of the sharp two-sided estimate
STATEMENT_SOURCE: WXZ26_HAM_main.tex#joint_lim@L2882-L2886
PROOF_SOURCE: WXZ26_HAM_main.tex#joint_lim@L3092-L3094
CONTRACT_ID: WXZ.joint_lim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Let u solve (ham).
SOURCE_QUANTIFIERS: For each fixed x∈ℝ and all joint ways of sending t_{p,H} to infinity with t>0 and finite real p≥2.
SOURCE_CONCLUSION: log ‖u(t,x)‖ₚ / t_{p,H} tends to K_H.
CONSTANT_SCOPE: For each fixed ε the additive logs of both prefactors vanish after division by t_{p,H}; then ε tends to zero. Every path has the same K_H.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_mom#lower, prop_mom#upper
ROUTES: -
ROUTE_FOR: -
EDGE: prop_mom#lower | WXZ26_HAM_main.tex#joint_lim@L3092-L3094 | Use the universal prefactor to bound the joint liminf by K_H.
EDGE: prop_mom#upper | WXZ26_HAM_main.tex#joint_lim@L3092-L3094 | Uniformity in t,p for each ε bounds the joint limsup by K_H+ε.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: freq_def
KIND: definition
TITLE: Permutation-summed squared wave resolvent at time frequency ω
STATEMENT_SOURCE: WXZ26_HAM_main.tex#freq_def@L3113-L3119
PROOF_SOURCE: WXZ26_HAM_main.tex#freq_def@L3103-L3119
CONTRACT_ID: WXZ.freq_def
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For integer n≥1 and ω∈ℝ set η_{σ,k}=Σ_{j≤k} ξ_{σ(j)}.
SOURCE_CONCLUSION: F_n(ω)=∫_{ℝⁿ}∏_j |ξ_j|^{1−2H} |Σ_{σ∈S_n}∏_{k=1}^n((1−iω)^2+|η_{σ,k}|²)^{-1}|²dξ.
CONSTANT_SCOPE: The unnormalized permutation sum is inside the modulus squared; no (2π)^{-n} or n! is included in F_n(ω).
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: freq_def#transform
KIND: step
TITLE: Symmetrized temporal transform before taking the spatial norm
STATEMENT_SOURCE: WXZ26_HAM_main.tex#freq_def-transform@L3101-L3119
PROOF_SOURCE: WXZ26_HAM_main.tex#freq_def-transform@L3101-L3119
CONTRACT_ID: WXZ.freq_def#transform
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every n≥1 and real temporal frequency ω, extend e^{-t}f̃_{n,t,0} by zero for t<0 and transform with kernel e^{iωt}.
SOURCE_CONCLUSION: F_n(ω)/(1+ω²)=(2π)^n(n!)² ‖ℱ_t[e^{-t}f̃_{n,t,0}](ω)‖²_{ℋ^{⊗n}}.
CONSTANT_SCOPE: The 1/n! average precedes the squared norm, producing (n!)² on this side. The spatial Plancherel normalization contributes (2π)^n.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_wker#laplace-product, lem_wker, model, ker_w, freq_def
ROUTES: -
ROUTE_FOR: -
EDGE: lem_wker#laplace-product | WXZ26_HAM_main.tex#freq_def-transform@L3101-L3109 | Evaluate the ordered kernel's Laplace transform at 1−iω before permutation averaging.
EDGE: lem_wker | WXZ26_HAM_main.tex#freq_def-transform@L3101-L3105 | Its polynomial-in-t norm bound ensures the damped zero-extended kernel is time integrable in the tensor space.
EDGE: model | WXZ26_HAM_main.tex#freq_def-transform@L3105-L3111 | The covariance tensor norm carries the factor (2π)^{-n} in spatial Fourier variables.
EDGE: ker_w | WXZ26_HAM_main.tex#freq_def-transform@L3104-L3109 | Symmetrize the spatial arguments by permutation averaging at the transform stage.
EDGE: freq_def | WXZ26_HAM_main.tex#freq_def-transform@L3113-L3119 | The remaining squared permutation sum with partial frequencies and spectral weights is exactly F_n(ω).
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: freq_def#zero
KIND: step
TITLE: Zero temporal frequency matches the Brownian moment
STATEMENT_SOURCE: WXZ26_HAM_main.tex#freq_def-zero@L3120-L3123
PROOF_SOURCE: WXZ26_HAM_main.tex#freq_def-zero@L3120-L3123
CONTRACT_ID: WXZ.freq_def#zero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every integer n≥1.
SOURCE_CONCLUSION: F_n(0)=F_n=(2^H π)^n E[Y^n], where the middle F_n is the weighted nonnegative Brownian permutation integral.
CONSTANT_SCOPE: The canonical factor (2^Hπ)^n is exact. The moment here is signed, including odd integer n.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: freq_def, def_Dn, eq_Y-moment
ROUTES: -
ROUTE_FOR: -
EDGE: freq_def | WXZ26_HAM_main.tex#freq_def-zero@L3120-L3123 | At ω=0 the time transform is the real Laplace transform at 1 and each denominator becomes 1+∣η∣².
EDGE: def_Dn | WXZ26_HAM_main.tex#freq_def-zero@L3120-L3123 | Identify the resulting nonnegative squared permutation integral with the Brownian F_n.
EDGE: eq_Y-moment | WXZ26_HAM_main.tex#freq_def-zero@L3121-L3123 | Convert that integral to the normalized moment.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail#group-shift
KIND: step
TITLE: Factor complex group amplitudes into two real shifts
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail-group-shift@L3209-L3231
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail-group-shift@L3209-L3231
CONTRACT_ID: WXZ.lem_tail#group-shift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For integer n≥1, 1≤j≤n, real ω and x=ξ_j with the other spatial frequencies fixed.
SOURCE_CONCLUSION: Collect permutations with σ(1)=j; write η_{σ,k}=x+a_{σ,k}, their amplitudes as B_j(x,ω), and their nonnegative zero-frequency sums as A_j(x)=B_j(x,0). Then |B_j(x,ω)|²≤A_j(x+ω)A_j(x−ω).
CONSTANT_SCOPE: Exact comparison; no magnitude loss depending on the number of permutations.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: freq_def
ROUTES: -
ROUTE_FOR: -
EDGE: freq_def | WXZ26_HAM_main.tex#lem_tail-group-shift@L3209-L3218 | Partition the sum by its first index, giving one common shift in all partial frequencies for each group.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: With q(u)=(1+u²)⁻¹ one has |(1−iω)²+u²|⁻¹=√(q(u+ω)q(u−ω)); triangle and Cauchy–Schwarz over the group yield the comparison.

NODE: lem_tail#weight
KIND: step
TITLE: Split the spatial weight between the shifted frequencies
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail-weight@L3233-L3262
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail-weight@L3233-L3262
CONTRACT_ID: WXZ.lem_tail#weight
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For n≥1 and all real x,ω let ρ_n(x)=|x|+1/n.
SOURCE_CONCLUSION: |x|^{1−2H} ≤ (1+n|ω|)^{½−H}[ρ_n(x+ω)ρ_n(x−ω)]^{½−H}.
CONSTANT_SCOPE: Coefficient one, uniform in x,ω,n. The exponent ½−H is positive.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Bound |x| by the larger shifted regularized weight and by (1+n|ω|) times the smaller one; multiply and raise to the positive power.

NODE: lem_tail#shifted-integral
KIND: step
TITLE: Control a frequency group by its regularized zero-frequency integral
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail-shifted-integral@L3263-L3270
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail-shifted-integral@L3263-L3270
CONTRACT_ID: WXZ.lem_tail#shifted-integral
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For each n≥1, group j, real ω and fixed other frequencies.
SOURCE_CONCLUSION: ∫ |x|^{1−2H}|B_j(x,ω)|²dx ≤ (1+n|ω|)^{½−H} ∫ρ_n(y)^{1−2H} A_j(y)²dy.
CONSTANT_SCOPE: No adjustable constant.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail#group-shift, lem_tail#weight
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail#group-shift | WXZ26_HAM_main.tex#lem_tail-shifted-integral@L3263-L3269 | Bound the group amplitude by shifted zero-frequency factors.
EDGE: lem_tail#weight | WXZ26_HAM_main.tex#lem_tail-shifted-integral@L3263-L3269 | Split its weight across those factors; Cauchy–Schwarz in x and y=x±ω give equal comparison integrals.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail#remove-weight
KIND: step
TITLE: Remove the regularized zero-frequency weight by translation
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail-remove-weight@L3272-L3284
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail-remove-weight@L3272-L3284
CONTRACT_ID: WXZ.lem_tail#remove-weight
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For each n≥1, each group j and fixed remaining frequencies.
SOURCE_CONCLUSION: A_j(x)≤exp(n|x−y|)A_j(y) and ∫ρ_n(x)^{1−2H}A_j(x)²dx≤e²∫|y|^{1−2H}A_j(y)²dy.
CONSTANT_SCOPE: The cost e² does not grow with n or the other frequencies.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail#group-shift
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail#group-shift | WXZ26_HAM_main.tex#lem_tail-remove-weight@L3272-L3277 | Each A_j summand is a product of n translates of q; ∣(log q)′∣≤1 controls it under a shift by 1/n.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Translate the two half-lines outward by 1/n, obtaining |y|=ρ_n(x); both Jacobians are one.

NODE: lem_tail#group-sum
KIND: step
TITLE: Compare all temporal frequencies to the nonnegative permutation integral
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail-group-sum@L3287-L3298
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail-group-sum@L3287-L3298
CONTRACT_ID: WXZ.lem_tail#group-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every n≥1 and real ω.
SOURCE_CONCLUSION: F_n(ω)≤e² n(1+n|ω|)^{½−H}F_n, where F_n is the Brownian zero-frequency integral.
CONSTANT_SCOPE: Only n from Cauchy–Schwarz over the n first-index groups and the displayed frequency loss; no exponential cost in n.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: freq_def, lem_tail#shifted-integral, lem_tail#remove-weight, def_Dn
ROUTES: -
ROUTE_FOR: -
EDGE: freq_def | WXZ26_HAM_main.tex#lem_tail-group-sum@L3287-L3292 | Regroup the full squared sum and bound it by n times the sum of group squares.
EDGE: lem_tail#shifted-integral | WXZ26_HAM_main.tex#lem_tail-group-sum@L3287-L3294 | Bound each integral in the coordinate ξ_j with other frequencies held fixed.
EDGE: lem_tail#remove-weight | WXZ26_HAM_main.tex#lem_tail-group-sum@L3287-L3295 | Apply the uniform e² regularization-removal bound in each group.
EDGE: def_Dn | WXZ26_HAM_main.tex#lem_tail-group-sum@L3293-L3298 | Nonnegative zero-frequency group sums obey Σ A_j² ≤ (Σ A_j)² pointwise; integrate to identify F_n.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: freq_int-F
KIND: step
TITLE: Integrate the frequency comparison with only polynomial loss
STATEMENT_SOURCE: WXZ26_HAM_main.tex#freq_int-F@L3204-L3208
PROOF_SOURCE: WXZ26_HAM_main.tex#freq_int-F@L3299-L3307
CONTRACT_ID: WXZ.freq_int-F
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: There exists C_H>0 such that for every n≥1.
SOURCE_CONCLUSION: ∫_ℝ F_n(ω)/(1+ω²)dω ≤ C_H n^{3/2−H} F_n.
CONSTANT_SCOPE: C_H depends only on H. The tail integral converges because ½−H<1.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem_tail#group-sum
ROUTES: -
ROUTE_FOR: -
EDGE: lem_tail#group-sum | WXZ26_HAM_main.tex#freq_int-F@L3299-L3305 | Use 1+n∣ω∣≤n(1+∣ω∣), pull out the n-dependent factor and integrate the remaining power against the Cauchy weight.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_tail
KIND: lemma
TITLE: Temporal-frequency integral bounded by a Brownian moment
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_tail@L3133-L3141
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_tail@L3203-L3308
CONTRACT_ID: WXZ.lem_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model. Use the stopped Brownian cross-interaction and the permutation-weighted frequency integral defined in the manuscript.
SOURCE_QUANTIFIERS: There exists C_H>0 such that for all integers n≥1.
SOURCE_CONCLUSION: ∫_ℝ F_n(ω)/(1+ω²)dω ≤ C_H n^{3/2−H}(2π/2^{1−H})^n E[Y^n].
CONSTANT_SCOPE: The same C_H works at every positive integer n.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: freq_int-F, freq_def#zero
ROUTES: -
ROUTE_FOR: -
EDGE: freq_int-F | WXZ26_HAM_main.tex#lem_tail@L3204-L3208 | Reduce the asserted bound to the integrated frequency comparison against F_n.
EDGE: freq_def#zero | WXZ26_HAM_main.tex#lem_tail@L3204-L3208 | Use the Brownian moment identity to replace F_n by (2^Hπ)^n E[Y^n], as in 3120–3123.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: gamma_id
KIND: step
TITLE: Gamma-weighted coefficient norm and Plancherel comparison
STATEMENT_SOURCE: WXZ26_HAM_main.tex#gamma_id@L3312-L3327
PROOF_SOURCE: WXZ26_HAM_main.tex#gamma_id@L3312-L3327
CONTRACT_ID: WXZ.gamma_id
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For n≥1 put b=2H+2.
SOURCE_CONCLUSION: Γ(bn+1)2^{−bn−1}‖f̃_{n,1,0}‖²=∫_0^∞e^{−2t}‖f̃_{n,t,0}‖²dt=[(2π)^{n+1}(n!)²]^{-1}∫ F_n(ω)/(1+ω²)dω ≤ C_H n^{3/2−H}(n!)^{−2}2^{(H−1)n}E[Y^n].
CONSTANT_SCOPE: One C_H independent of n. Temporal Plancherel contributes one additional 1/(2π).
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: coeff_scale, plan, freq_def#transform, lem_tail
ROUTES: -
ROUTE_FOR: -
EDGE: coeff_scale | WXZ26_HAM_main.tex#gamma_id@L3312-L3319 | Integrate t^{bn}e^{-2t} after replacing the coefficient norm by its time-one value times t^{bn}.
EDGE: plan | WXZ26_HAM_main.tex#gamma_id@L3313-L3321 | Apply Plancherel in the extended time variable with its canonical Fourier normalization.
EDGE: freq_def#transform | WXZ26_HAM_main.tex#gamma_id@L3314-L3321 | Substitute the symmetrized transform norm, retaining the factorial normalization and all spatial (2π) factors.
EDGE: lem_tail | WXZ26_HAM_main.tex#gamma_id@L3321-L3327 | Bound the frequency integral and simplify (2^Hπ)^n/(2π)^{n+1}.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem_brown
KIND: lemma
TITLE: Bound the unit-time symmetrized wave kernel by Brownian moments
STATEMENT_SOURCE: WXZ26_HAM_main.tex#lem_brown@L3144-L3151
PROOF_SOURCE: WXZ26_HAM_main.tex#lem_brown@L3311-L3347
CONTRACT_ID: WXZ.lem_brown
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: There exists C_H>0 such that for all integers n≥1.
SOURCE_CONCLUSION: ‖f̃_{n,1,0}‖²_{ℋ^{⊗n}} ≤ C_H n² (n!)^{−(2H+4)}[2^{H−1}/(1+H)^{2+2H}]^n E[Y^n].
CONSTANT_SCOPE: C_H only; the exponential base is explicit to the n-th power and n² is subexponential.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: gamma_id, stir
ROUTES: -
ROUTE_FOR: -
EDGE: gamma_id | WXZ26_HAM_main.tex#lem_brown@L3338-L3343 | Multiply the gamma-weighted moment bound by 2^{bn+1}/Γ(bn+1).
EDGE: stir | WXZ26_HAM_main.tex#lem_brown@L3333-L3346 | With b=2+2H apply the uniform inverse-gamma bound after absorbing finitely many n; the polynomial powers add to 2.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: claim#absolute-moments
KIND: step
TITLE: Subcritical exponential integrability bounds all absolute moments
STATEMENT_SOURCE: WXZ26_HAM_main.tex#claim-absolute-moments@L3158-L3174
PROOF_SOURCE: WXZ26_HAM_main.tex#claim-absolute-moments@L3158-L3174
CONTRACT_ID: WXZ.claim#absolute-moments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: Choose any 0<λ<λ_*=(2/G_H)^{(1+H)/2}; take integer n→∞ before letting λ↑λ_*.
SOURCE_CONCLUSION: limsup_{n→∞}(E[|Y|^n]/(n!)²)^{1/n} ≤ 4/λ_*².
CONSTANT_SCOPE: The prefactor E exp(λ√|Y|) may depend on H and λ, but not on n. No integrability at the threshold is used.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop_exp, stir, ieq_exp, lem_prod#finite-positive
ROUTES: -
ROUTE_FOR: -
EDGE: prop_exp | WXZ26_HAM_main.tex#claim-absolute-moments@L3158-L3169 | The 2n-th exponential-series term bounds E∣Y∣^n by a binomial factor, λ^{-2n}(n!)² and the finite subcritical expectation.
EDGE: stir | WXZ26_HAM_main.tex#claim-absolute-moments@L3166-L3173 | Stirling gives binom(2n,n)^{1/n}→4 before the threshold limit.
EDGE: ieq_exp | WXZ26_HAM_main.tex#claim-absolute-moments@L3158-L3159 | Identify the threshold λ_* for the subcritical exponential moments used in the bound.
EDGE: lem_prod#finite-positive | WXZ26_HAM_main.tex#claim-absolute-moments@L3158-L3169 | Strict positivity and finiteness of G_H yield 0<λ_*<∞ for the choice of λ and the limit from below.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: claim#rate
KIND: step
TITLE: Convert the Brownian moment rate to the exact wave coefficient rate
STATEMENT_SOURCE: WXZ26_HAM_main.tex#claim-rate@L3175-L3185
PROOF_SOURCE: WXZ26_HAM_main.tex#claim-rate@L3175-L3185
CONTRACT_ID: WXZ.claim#rate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For integer n tending to infinity, use the symmetrized order-n wave coefficient at time one and position zero.
SOURCE_CONCLUSION: limsup_{n→∞} [(n!)^{2H+2}‖f̃_{n,1,0}‖²]^{1/n} ≤ G_H^{1+H}/(1+H)^{2+2H}=(2K_H/(1+2H))^{1+2H}.
CONSTANT_SCOPE: n-th roots discard C_H n²; the exponential base retains every H-dependent factor.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: claim#absolute-moments, lem_brown, ieq_exp, tpHK
ROUTES: -
ROUTE_FOR: -
EDGE: claim#absolute-moments | WXZ26_HAM_main.tex#claim-rate@L3175-L3178 | Use the absolute-moment limsup in place of the signed E[Y^n], which is bounded above by its absolute counterpart.
EDGE: lem_brown | WXZ26_HAM_main.tex#claim-rate@L3175-L3182 | Insert the moment comparison for the time-one symmetrized kernel, with its factorial and exponential factors.
EDGE: ieq_exp | WXZ26_HAM_main.tex#claim-rate@L3177-L3184 | Substitute the defined threshold λ_* into 4/λ_*² to obtain the asserted rate.
EDGE: tpHK | WXZ26_HAM_main.tex#claim-rate@L3177-L3184 | Rewrite the resulting G_H expression using the exact K_H from the theorem.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: claim#zero
KIND: step
TITLE: Zeroth-order endpoint in the sharp coefficient estimate
STATEMENT_SOURCE: WXZ26_HAM_main.tex#claim-zero@L3057-L3063
PROOF_SOURCE: WXZ26_HAM_main.tex#claim-zero@L3186-L3189
CONTRACT_ID: WXZ.claim#zero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: At n=0, for each δ>0.
SOURCE_CONCLUSION: The uniform prefactor in the coefficient estimate must also cover the unit zeroth chaos coefficient.
CONSTANT_SCOPE: Same C_{H,δ} as for positive n, chosen at least one.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: chaos-u
ROUTES: -
ROUTE_FOR: -
EDGE: chaos-u | WXZ26_HAM_main.tex#claim-zero@L3186-L3189 | The statement's extension to n=0 uses the unit coefficient convention at 825; the written final bound stops at n≥1.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: The last quantifier in the written proof is n≥1, whereas the lemma states n≥0. The zeroth coefficient is defined as 1 at 825, and the eventual prefactor is initially taken as 1 at 3187; the endpoint is not explicitly checked.

NODE: claim
KIND: lemma
TITLE: Sharp all-order estimate for time-one symmetrized coefficients
STATEMENT_SOURCE: WXZ26_HAM_main.tex#claim@L3056-L3064
PROOF_SOURCE: WXZ26_HAM_main.tex#claim@L3157-L3193
CONTRACT_ID: WXZ.claim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Fix −1/4 < H < 1/2 in the one-dimensional model.
SOURCE_QUANTIFIERS: For every δ>0 there exists C_{H,δ}>0 such that for all integers n≥0.
SOURCE_CONCLUSION: ‖f̃_{n,1,0}‖²_{ℋ^{⊗n}} ≤ C_{H,δ}(n!)^{−(2H+2)}(2K_H/(1+2H)+δ)^{(1+2H)n}.
CONSTANT_SCOPE: C_{H,δ} is independent of n; the δ allowance is inside the exponential base.
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: claim#rate, claim#zero, lem_wker
ROUTES: -
ROUTE_FOR: -
EDGE: claim#rate | WXZ26_HAM_main.tex#claim@L3185-L3189 | Positive 1+2H and slack δ upgrade the limsup to constant one for large n, then enlarge the prefactor for the finitely many smaller positive orders.
EDGE: claim#zero | WXZ26_HAM_main.tex#claim@L3186-L3189 | The statement includes order zero in its common prefactor; the text ends its final estimate at n≥1.
EDGE: lem_wker | WXZ26_HAM_main.tex#claim@L3187-L3189 | Each exceptional positive order has finite time-one kernel norm, so one finite prefactor handles them all.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: slice_d
REVIEWER: review_cd
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **169**
* Frozen anchors: **8**
* Versioned statement contracts: **169**
* Total edges: **366**
* Root-closure nodes: **169**
* Dependency leaves in root closure: **35**
* Assumption boundary leaves: **1**
* External boundary leaves: **18**
* Alternative routes: **0**
* Topology review queue: **0**
* Explicit source gaps: **4**
* Coverage items: **1090**; excluded: **278**

### Roots

* `def_sol` [REVIEWED; frozen] — contract `WXZ.def_sol@1`
* `thm_ham` [REVIEWED; frozen] — contract `WXZ.thm_ham@1`
* `thm_mom` [REVIEWED; frozen] — contract `WXZ.thm_mom@1`
* `cor_mom` [REVIEWED; frozen] — contract `WXZ.cor_mom@1`
* `ext_sol` [REVIEWED; frozen] — contract `WXZ.ext_sol@1`
* `ext_sol_unique` [REVIEWED; frozen] — contract `WXZ.ext_sol_unique@1`
* `ext_mom` [REVIEWED; frozen] — contract `WXZ.ext_mom@1`
* `ext_cor_mom` [REVIEWED; frozen] — contract `WXZ.ext_cor_mom@1`

### Topology review queue

* _(none)_

### Dependency leaves in root closure

* `conv_sum#partial-sym` [REVIEWED] — Contraction under symmetrization with a reserved noise variable
* `def_A-n` [REVIEWED] — Adjacent-increment monomial expansion and its exponent set
* `def_Dn` [REVIEWED] — The zero-frequency n-fold weighted permutation resolvent integral F_n
* `def_fLt` [REVIEWED] — Local time and the Fourier occupation formula
* `ext.BCC22` [REVIEWED] — Balan, Chen and Chen, Theorem 1.6
* `ext.BCC22.covariance-cases` [REVIEWED] — BCC22, Assumption B and Example 1.3
* `ext.BCC22.variational` [REVIEWED] — BCC22, variational convention (1.7)
* `ext.Che07.exponential-occupation` [REVIEWED] — Brownian specialization of Chen's exponential-clock moment calculation
* `ext.DZ10.varadhan` [REVIEWED] — Varadhan's integral lemma for bounded continuous functionals
* `ext.Ger12.series` [REVIEWED] — Gerhold, Theorem 1, factorial power series asymptotic
* `ext.Hu17.wick-expansion` [REVIEWED] — Hu's Gaussian Wick-exponential chaos expansion
* `ext.MV16.compactification` [REVIEWED] — Compact metric space of unlabeled translation orbits of subprobabilities
* `ext.MV16.interaction-continuity` [REVIEWED] — Continuous extension of pair interactions to compactified configurations
* `ext.MV16.occupation-ldp` [REVIEWED] — Large deviations for normalized Brownian occupation orbits
* `ext.NP12.hypercontractivity` [REVIEWED] — Nourdin and Peccati, Corollary 2.8.14
* `ext.Nua06.chaos` [REVIEWED] — Nualart, Theorem 1.1.1 and formula (1.9)
* `ext.Nua06.divergence` [REVIEWED] — Nualart, Definition 1.3.1 and Proposition 1.3.7
* `ext.Sim82.decay` [REVIEWED] — Simon, Theorem C.3.4, exponential decay
* `ext.Tes14.essential-spectrum` [REVIEWED] — Teschl, Theorem 10.2, essential spectrum
* `ext.Tes14.ground-state` [REVIEWED] — Teschl, Theorem 10.13, positive ground state
* `ext.Tes14.minmax` [REVIEWED] — Teschl, Theorem 4.12 at n=1
* `ext.Tes14.selfadjoint` [REVIEWED] — Teschl, Theorem 6.4, bounded perturbation
* `freq_def` [REVIEWED] — Permutation-summed squared wave resolvent at time frequency ω
* `g_sup` [REVIEWED] — One-dimensional Sobolev sup bound
* `lem_band#cutoff-kernel` [REVIEWED] — Continuous positive-definite cutoff interaction kernel vanishing at infinity
* `lem_tail#weight` [REVIEWED] — Split the spatial weight between the shifted frequencies
* `lem_tail_Y#pair-resolvent` [REVIEWED] — Two-variable high-frequency resolvent tail
* `model` [REVIEWED] — One-dimensional Wick wave model and its normalized stationary noise
* `plan` [REVIEWED] — Normalized Plancherel identity
* `scalar_resolvent_bd` [REVIEWED] — Scalar complex wave resolvent estimate
* `spec_val` [REVIEWED] — Potential variational spectral value
* `stir` [REVIEWED] — Stirling comparison for Γ(an+1)
* `sym_bd` [REVIEWED] — Spatial symmetrization contracts tensor norms
* `wave-kernel` [REVIEWED] — Wave Green function and Fourier transform
* `wave_pot` [REVIEWED] — Classical wave problem with potential and constant initial data

### Assumption boundary leaves

* `model` [REVIEWED] — One-dimensional Wick wave model and its normalized stationary noise

### External boundary leaves

* `ext.BCC22` [REVIEWED] — Balan, Chen and Chen, Theorem 1.6
* `ext.BCC22.covariance-cases` [REVIEWED] — BCC22, Assumption B and Example 1.3
* `ext.BCC22.variational` [REVIEWED] — BCC22, variational convention (1.7)
* `ext.Che07.exponential-occupation` [REVIEWED] — Brownian specialization of Chen's exponential-clock moment calculation
* `ext.DZ10.varadhan` [REVIEWED] — Varadhan's integral lemma for bounded continuous functionals
* `ext.Ger12.series` [REVIEWED] — Gerhold, Theorem 1, factorial power series asymptotic
* `ext.Hu17.wick-expansion` [REVIEWED] — Hu's Gaussian Wick-exponential chaos expansion
* `ext.MV16.compactification` [REVIEWED] — Compact metric space of unlabeled translation orbits of subprobabilities
* `ext.MV16.interaction-continuity` [REVIEWED] — Continuous extension of pair interactions to compactified configurations
* `ext.MV16.occupation-ldp` [REVIEWED] — Large deviations for normalized Brownian occupation orbits
* `ext.NP12.hypercontractivity` [REVIEWED] — Nourdin and Peccati, Corollary 2.8.14
* `ext.Nua06.chaos` [REVIEWED] — Nualart, Theorem 1.1.1 and formula (1.9)
* `ext.Nua06.divergence` [REVIEWED] — Nualart, Definition 1.3.1 and Proposition 1.3.7
* `ext.Sim82.decay` [REVIEWED] — Simon, Theorem C.3.4, exponential decay
* `ext.Tes14.essential-spectrum` [REVIEWED] — Teschl, Theorem 10.2, essential spectrum
* `ext.Tes14.ground-state` [REVIEWED] — Teschl, Theorem 10.13, positive ground state
* `ext.Tes14.minmax` [REVIEWED] — Teschl, Theorem 4.12 at n=1
* `ext.Tes14.selfadjoint` [REVIEWED] — Teschl, Theorem 6.4, bounded perturbation

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `claim#zero` [REVIEWED] — Zeroth-order endpoint in the sharp coefficient estimate
* `ext_mom#profile-scaling` [REVIEWED] — Match the covariance pairing and dilate the unit Sobolev profiles
* `ext_sol_unique#solution-class` [REVIEWED] — Identify smooth-range mild solutions for the two integration orders
* `prop_chaos#pairing-integrability` [REVIEWED] — Physical covariance pairing and interchange for a local random field
<!-- END PROOF DEPGRAPH GENERATED -->
