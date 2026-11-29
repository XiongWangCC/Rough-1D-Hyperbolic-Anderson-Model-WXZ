# Lean formalization of the WXZ manuscript

This package develops proofs for *Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics*. The two main theorems concern the Skorokhod solution for the prescribed Gaussian noise. The first gives the exact solvability threshold $H>-1/4$ for $H<1/2$. The second gives joint moment asymptotics for real $p\ge 2$. The package proves Theorem 1.1 and the finite- or infinite-horizon chaos criterion in Proposition 1.4. Proposition 4.2 gives a uniform moment bound on the resulting solution for every finite real order $p\ge2$. Theorem 1.2 and Corollary 1.3 hold for the constructed solution and every global solution on the given noise. The paper and the package use the positive-sign angular Fourier transform and spectral density $|\xi|^{1-2H}/(2\pi)$. [Manuscript](../WXZ26_HAM_main.tex)

## Source and verification records

| Contents | Location |
|---|---|
| Mathematical proofs and public entry point | [WXZ modules](WXZ/) · [WXZ.lean](WXZ.lean) |
| Current status of the 67 source points | [V30 verification table](WXZ_源点分类与验收状态_V30.md) |
| Acceptance criteria and earlier verification rounds | [Formalization plan](FORMALIZATION_PLAN.md) · [Historical tables](archive/) |
| Manuscript results and Lean declarations | [Numbered results](coverage.yaml) · [Declarations](claims.yaml) · [Proof dependencies](proof-dependencies.tsv) |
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

For each $H<1$ and every positive horizon, a solution exists exactly when $H>-1/4$. Uniqueness holds pointwise in $L^2$. Throughout $-1/4<H<1$, every global solution has the sharp joint log-moment limit and both fixed-parameter limits. On the white and Riesz branches the package recovers BCC22 (1.9) with its physical variational value, time parameter and unit noise intensity. [Existence and uniqueness](WXZ/GlobalSolvability.lean) · [Physical Riesz energy](WXZ/RieszCovariance.lean) · [Moment theorems](WXZ/SmoothExtension.lean)

## 中文说明

第一阶段证明了复半平面上的波核 Laplace 公式、带权预解式的空间积分上界，以及 $H\le -1/4$ 时显式对称二阶核的能量发散。随机部分在给定噪声上证明了高斯多项式的全备性，构造了相应的闭散度算子，并实现了随机场的解定义。覆盖表收录 26 个编号项。全部 26 项均已按原假设证明。V29 完成未编号延拓，对每个 $H<1$ 验证可解性阈值，并在 $-1/4<H<1$ 验证实际解的精确矩渐近。

定理 1.1 与定理 1.2 均已在论文的给定噪声和参数范围内完成形式化。V25 的分位数抽取证明了每个坐标闭包点的可数轨道表示，并给出实际两路径停时相互作用的严格次临界指数矩。将它接入物理核估计和混沌级数，得到实际解的双边矩界、联合极限及两个固定参数极限。[证明](WXZ/ExactSolutionMoments.lean) · [源点状态](WXZ_源点分类与验收状态_V30.md)
