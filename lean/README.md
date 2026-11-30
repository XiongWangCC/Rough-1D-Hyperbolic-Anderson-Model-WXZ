# Lean formalization of the WXZ manuscript

This package develops proofs for *Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics*. Verifying Theorems 1.1 and 1.2 and Corollary 1.3 requires only the rough regime. Theorem 1.1 assumes $H<1/2$ and gives the exact solvability threshold $H>-1/4$. Theorem 1.2 and Corollary 1.3 give the joint and fixed-parameter moment limits for $-1/4<H<1/2$ and real $p\ge2$. They hold for the constructed solution and every global solution on the prescribed Gaussian noise. Proposition 1.4 gives the finite- or infinite-horizon chaos criterion and Proposition 4.2 gives a uniform moment bound on the resulting solution. The paper and the package use the positive-sign angular Fourier transform and spectral density $|\xi|^{1-2H}/(2\pi)$. [Manuscript](../WXZ26_HAM_main.tex)

## Source and verification records

| Contents | Location |
|---|---|
| Mathematical proofs and public entry point | [WXZ modules](WXZ/) · [WXZ.lean](WXZ.lean) |
| Current status of the 67 source points | [Verification table](WXZ_Source_Point_Classification_and_Acceptance_Status.md) |
| Acceptance criteria and earlier verification rounds | [Formalization plan](FORMALIZATION_PLAN.md) · [Historical tables](archive/) |
| Manuscript results and Lean declarations | [Numbered results](coverage.yaml) · [Declarations](claims.yaml) · [Implementation working table](proof-dependencies.tsv) |
| P03 manuscript proof dependencies | [Frozen anchors, source graph and verification](p03/README.md) · [Independent review](p03/REVIEW.md) |
| Adapted libraries and their licenses | [Sources and reuse](SOURCE_AND_REUSE.md) · [Third-party files](third-party/) |

## Reproduce the local check

Run these commands in the repository's `lean/` directory. Lake uses Lean 4.35.0 and the Mathlib revision pinned in the manifest. The optional cache download saves a source build of Mathlib.

```sh
lake exe cache get
lake build WXZ
lake env lean Audit.lean
lake env leanchecker WXZ
lake env leanchecker MarkovSemigroups
lake env leanchecker ChenH1.Density
lake env leanchecker BrownianMotion KolmogorovExtension4
```

The package entry point lists the modules in the checkpoint. The claims file gives the exported declaration names, and the coverage file explains which numbered results have an additional mathematical input. An offline `lean-pkg` check validates those links. Published verification receipts and external statement comparison are separate operations. [Package entry point](WXZ.lean) · [Claims](claims.yaml) · [Paper coverage](coverage.yaml)

```sh
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

## What the proofs give

- **Deterministic kernels.** Each term in the expansion of the adjacent frequency weights chooses one endpoint of every edge. The sum of the resulting exponents has the required degree, and a single frequency can occur at most twice. The cumulative-frequency change of variables preserves Lebesgue volume in every degree. Full symmetrization and symmetrization with one reserved coordinate contract the product-space $L^2$ norm. [Frequency expansion](WXZ/FrequencySheets.lean) · [Jacobian](WXZ/CumulativeFrequency.lean) · [Symmetrization](WXZ/Symmetrization.lean)
- **Wave resolvents and the threshold.** For every $\mathrm{Re}\,z>0$ and every real frequency, the exact transform of the physical wave kernel is $1/(z^2+\xi^2)$. The scalar weighted resolvent is integrable for $0\le\alpha<3$. Its finite-dimensional spatial bound yields the exponent $-(1+2H)n/2$ uniformly in $n$ and $\omega$. For $H\le -1/4$, the explicit symmetrized second coefficient has infinite energy for every $t>0$, including the critical case. The identified second tensor of any local candidate would give the same kernel finite energy. This rules out a solution on every positive horizon. [Wave transform](WXZ/WaveLaplace.lean) · [Time Plancherel](WXZ/KernelPlancherel.lean) · [Scalar bound](WXZ/ScalarResolvent.lean) · [Spatial bound](WXZ/KernelWeight.lean) · [Second coefficient](WXZ/SecondChaos.lean) · [Local nonexistence](WXZ/SecondSpectralIdentification.lean)
- **Wiener–Itô series.** For the prescribed noise the package constructs the scalar and Hilbert-valued chaos expansions, proves Parseval with the factorial weights, and identifies the domain and action of the closed divergence by symmetrizing the vector coefficients. [Scalar series](WXZ/WienerItoDecomposition.lean) · [Vector series](WXZ/VectorSpectralIntegral.lean) · [Divergence criterion](WXZ/ChaosDivergenceCriterion.lean)
- **Random-field solution.** For $-1/4<H<1/2$ the physical chaos series gives a jointly measurable global solution with unit initial displacement and Schwartz-tested zero initial velocity. Its physical time convolution represents the spectral vector in the divergence domain. On every positive horizon, existence is equivalent to finiteness of the weighted physical kernel energies at every point. The proof identifies all coefficients of any solution and gives its exact second moment. [Theorem 1.1](WXZ/GlobalSolvability.lean) · [Proposition 1.4](WXZ/ChaosSolvabilityCriterion.lean)
- **Moments.** Theorem 1.2 proves the joint logarithmic moment limit on every global solution in $-1/4<H<1/2$. The constant is the variational value in equation (tpHK). Proposition 5.1 gives a lower factor of $1/2$ and a single upper constant for all real orders, times and positions at each positive rate slack. [Theorem and bounds](WXZ/ExactSolutionMoments.lean) · [Joint filter](WXZ/MomentLimits.lean)

- **Brownian representation.** The full-frequency interaction at two independent exponential clocks is the $L^2$ limit of the physical cutoffs. The even moments of the error satisfy the sharp radius bound for every $R\ge1$, and its rescaled square-root exponential has expectation at most 4 for a positive constant depending only on $H$. For every deterministic time pair the same cutoffs converge in $L^2$. A jointly measurable version evaluates almost surely to the stopped limit at the clocks, completing Lemma 3.3. [Joint limit](WXZ/FixedInteractionLimit.lean) · [Stopped limit and moments](WXZ/BrownianStoppedLimit.lean) · [Exponential estimate](WXZ/BrownianStoppedExponential.lean) The quantile decomposition of occupation profiles and the local Dirichlet estimates establish the fixed-band Laplace upper rate and the strictly subcritical stopped exponential moment. [Orbit extraction](WXZ/OccupationOrbitExtraction.lean) · [Lemmas 3.4 and 5.4](WXZ/ExactSolutionMoments.lean)

Lemma 3.5 bounds every positive integer signed moment of the stopped interaction on both sides by exponential multiples of the squared factorial. Remark 1.7 identifies the exact supremum of integrable positive square-root exponential parameters. The endpoint itself remains open. Both equivalents in Lemma 2.5 now hold with their exact constants for every positive real parameter. All 26 numbered items have local same-assumption proofs. [Signed moments](WXZ/SignedFactorialMoments.lean) · [Critical parameter](WXZ/CriticalBrownianMoment.lean) · [Gamma equivalent](WXZ/GammaAsymptotic.lean) · [Factorial-series equivalent](WXZ/FactorialSeriesAsymptotic.lean)

**Additional verification for $1/2\le H<1$.** The unnumbered paragraph after Corollary 1.3 invokes BCC22, Theorem 1.6, and matches its leading constant by spatial scaling. R08 proves the one-dimensional, unit-intensity specialization directly. For spatial white noise ($H=1/2$) and Riesz covariance ($1/2<H<1$), it identifies the physical variational value $\mathcal M(\gamma,1)=2^{(1-H)/(1+H)}\mathsf G_H$ and recovers the BCC22 moment limits. R09 proves the extended statements on the prescribed noise. For every $H<1$ and every positive horizon, a solution exists exactly when $H>-1/4$, with pointwise $L^2$ uniqueness. Throughout $-1/4<H<1$, every global solution satisfies the sharp joint log-moment limit and both fixed-parameter limits. [Manuscript extension](../WXZ26_HAM_main.tex#L793-L798) · [BCC22, Theorem 1.6](https://arxiv.org/pdf/2007.10203#page=5) · [Existence and uniqueness](WXZ/GlobalSolvability.lean) · [Physical Riesz energy](WXZ/RieszCovariance.lean) · [Moment theorems](WXZ/SmoothExtension.lean)

## 中文说明

定理 1.1 的假设是 $H<1/2$，定理 1.2 与推论 1.3 的假设是 $-1/4<H<1/2$。验证这三项只需覆盖各自的粗糙区间。推论 1.3 后的未编号段落引用 BCC22 定理 1.6 处理 $1/2\le H<1$。V29 将这段延拓作为附加验证，R08 核对一维白噪声和 Riesz 协方差下的变分常数与矩极限，R09 在完整参数范围给出可解性与矩渐近。[延拓证明](WXZ/SmoothExtension.lean)

第一阶段证明了复半平面上的波核 Laplace 公式、带权预解式的空间积分上界，以及 $H\le -1/4$ 时显式对称二阶核的能量发散。随机部分在给定噪声上证明了高斯多项式的全备性，构造了相应的闭散度算子，并实现了随机场的解定义。覆盖表收录的 26 个编号项均已按原假设证明。

定理 1.1 与定理 1.2 均已在论文的给定噪声和参数范围内完成形式化。V25 的分位数抽取证明了每个坐标闭包点的可数轨道表示，并给出实际两路径停时相互作用的严格次临界指数矩。将它接入物理核估计和混沌级数，得到实际解的双边矩界、联合极限及两个固定参数极限。[证明](WXZ/ExactSolutionMoments.lean) · [源点状态](WXZ_Source_Point_Classification_and_Acceptance_Status.md)
