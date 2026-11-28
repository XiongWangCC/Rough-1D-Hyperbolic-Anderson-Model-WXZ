# Lean formalization of the WXZ manuscript

This package develops proofs for *Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics*. The two main theorems concern the Skorokhod solution for the prescribed Gaussian noise. The first gives the exact solvability threshold $H>-1/4$ for $H<1/2$. The second gives joint moment asymptotics for real $p\ge 2$. The package proves Theorem 1.1 and the finite- or infinite-horizon chaos criterion in Proposition 1.4. Proposition 4.2 gives a uniform moment bound on the resulting solution for every finite real order $p\ge2$. The sharp rate in Theorem 1.2 is in progress. The paper and the package use the positive-sign angular Fourier transform and spectral density $|\xi|^{1-2H}/(2\pi)$. [Manuscript](../WXZ26_HAM_main.tex)

## Reproduce the local check

Run these commands in the repository's `lean/` directory. Lake uses Lean 4.35.0 and the Mathlib revision pinned in the manifest. The optional cache download saves a source build of Mathlib.

```sh
lake exe cache get
lake build WXZ
lake env lean Audit.lean
lake env leanchecker WXZ
lake env leanchecker MarkovSemigroups
lake env leanchecker ChenH1.Density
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
- **Moments.** Lemma 2.1 proves the squared Sobolev profile estimate, strict positivity of the variational constant, and exact scaling at every positive coupling. Lemma 5.3 optimizes over admissible Schwartz potentials with positive spectral value. Uniform two-sided exponential bounds imply the joint logarithmic limit, and specializing the limit gives both formulas of Corollary 1.3. The upper bound on the factorial power series allows an arbitrarily small slack in its exponential rate. For Lemma 5.4 the factorial coefficient bound is proved conditional on Proposition 3.2’s subcritical exponential integrability and the signed Brownian moment comparison of Lemma 5.6. Proving the sharp moment bounds for the actual solution requires the deterministic potential argument and the Brownian occupation estimates. [Variational constant](WXZ/VariationalConstant.lean) · [Moment limits](WXZ/MomentLimits.lean) · [Factorial power series](WXZ/FactorialRate.lean) · [Brownian moment comparison](WXZ/BrownianMoments.lean)

## 中文说明

第一阶段证明了复半平面上的波核 Laplace 公式、带权预解式的空间积分上界，以及 $H\le -1/4$ 时显式对称二阶核的能量发散。随机部分在给定噪声上证明了高斯多项式的全备性，构造了相应的闭散度算子，并实现了随机场的解定义。覆盖表列出论文的 26 个编号条目，标明了推论 1.3 和引理 5.4 等结果仍需的输入。

在给定噪声上，定理 1.1 的两侧已通过 Lean 验证。命题 1.4 也给出了有限或无限时间窗上的混沌判据、解的展开及精确二阶矩。命题 4.2 中所有有限实数阶的粗矩界也已验收。引理 2.1 和引理 5.3 已给出变分常数、精确伸缩及势优化。接下来的下界需要确定性势波的正基态以及对实际解的 Wick 指数测试。[分阶段计划](PHASED_FORMALIZATION_PLAN.md) · [源点状态](WXZ_源点分类与验收状态_V10.md) · [上游复用](SOURCE_AND_REUSE.md)
