# Lean formalization of the WXZ manuscript

This package develops proofs for *Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics*. The two main theorems concern the Skorokhod solution for the prescribed Gaussian noise. The first gives the exact solvability threshold $H>-1/4$ for $H<1/2$. The second gives joint moment asymptotics for real $p\ge 2$. Both end-to-end proofs are open in this checkpoint. The paper and the package use the positive-sign angular Fourier transform and spectral density $|\xi|^{1-2H}/(2\pi)$. [Manuscript](../WXZ26_HAM_main.tex)

## Reproduce the local check

Run these commands in the repository's `lean/` directory. Lake uses Lean 4.35.0 and the Mathlib revision pinned in the manifest. The optional cache download saves a source build of Mathlib.

```sh
lake exe cache get
lake build WXZ
lake env lean Audit.lean
lake env leanchecker WXZ
```

The package entry point lists the modules in the checkpoint. The claims file gives the exported declaration names, and the coverage file explains which numbered results have an additional mathematical input. An offline `lean-pkg` check validates those links. Published verification receipts and external statement comparison are separate operations. [Package entry point](WXZ.lean) · [Claims](claims.yaml) · [Paper coverage](coverage.yaml)

```sh
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

## What the proofs give

- **Deterministic kernels.** Each term in the expansion of the adjacent frequency weights chooses one endpoint of every edge. The sum of the resulting exponents has the required degree, and a single frequency can occur at most twice. The cumulative-frequency change of variables preserves Lebesgue volume in every degree. Full symmetrization and symmetrization with one reserved coordinate contract the product-space $L^2$ norm. [Frequency expansion](WXZ/FrequencySheets.lean) · [Jacobian](WXZ/CumulativeFrequency.lean) · [Symmetrization](WXZ/Symmetrization.lean)
- **Wave resolvents and the threshold.** For every $\mathrm{Re}\,z>0$ and every real frequency, the exact transform of the physical wave kernel is $1/(z^2+\xi^2)$. The scalar weighted resolvent is integrable for $0\le\alpha<3$. Its finite-dimensional spatial bound yields the exponent $-(1+2H)n/2$ uniformly in $n$ and $\omega$. For $H\le -1/4$, the explicit symmetrized second coefficient has infinite energy for every $t>0$, including the critical case. The identified second tensor of any local candidate would give the same kernel finite energy. This rules out a solution on every positive horizon. [Wave transform](WXZ/WaveLaplace.lean) · [Time Plancherel](WXZ/KernelPlancherel.lean) · [Scalar bound](WXZ/ScalarResolvent.lean) · [Spatial bound](WXZ/KernelWeight.lean) · [Second coefficient](WXZ/SecondChaos.lean) · [Local nonexistence](WXZ/SecondSpectralIdentification.lean)
- **Wiener–Itô series.** Given orthogonal linear isometries realizing the homogeneous components, the factorially weighted squared-norm series is the exact convergence test. A uniform factorial majorant also yields uniform convergence. For the prescribed noise, a square-integrable observable orthogonal to all Gaussian monomials vanishes. This yields a closed divergence with a polynomial adjoint graph. The construction of the normalized multiple integrals and the identification of this divergence with their symmetrized series action are open. [Chaos series](WXZ/ChaosSeries.lean) · [Polynomial totality](WXZ/GaussianTotality.lean) · [Closed divergence](WXZ/GaussianCore.lean)
- **Random-field solution.** Definition 2.3 includes a jointly measurable version, local second-moment bounds, unit displacement, Schwartz-tested zero initial velocity, physical time convolution and a divergence-domain condition. The mild equality implies polynomial test identities and mean one. At the spatial origin these tests determine the explicit second coefficient almost everywhere for every local candidate. The correspondence of the Fourier representative and divergence with the paper’s chaos realization is tracked in the coverage ledger. [Definition](WXZ/RandomField.lean) · [Solution tests](WXZ/SolutionTests.lean) · [Manuscript targets](WXZ/Manuscript.lean)
- **Moments.** The scalar variational problem has its stated maximum. Uniform two-sided exponential bounds imply the joint logarithmic limit, and specializing the limit gives both formulas of Corollary 1.3. The upper bound on the factorial power series allows an arbitrarily small slack in its exponential rate. For Lemma 5.4 the factorial coefficient bound is proved conditional on Proposition 3.2’s subcritical exponential integrability and the signed Brownian moment comparison of Lemma 5.6. Proving the moment bounds for the actual solution requires the deterministic potential argument and the Brownian occupation estimates. [Variational constant](WXZ/VariationalConstant.lean) · [Moment limits](WXZ/MomentLimits.lean) · [Factorial power series](WXZ/FactorialRate.lean) · [Brownian moment comparison](WXZ/BrownianMoments.lean)

## 中文说明

第一阶段证明了复半平面上的波核 Laplace 公式、带权预解式的空间积分上界，以及 $H\le -1/4$ 时显式对称二阶核的能量发散。随机部分在给定噪声上证明了高斯多项式的全备性，构造了相应的闭散度算子，并实现了随机场的解定义。覆盖表列出论文的 26 个编号条目，标明了推论 1.3 和引理 5.4 等结果仍需的输入。

已从任意局部候选解识别原点的二阶 Wiener–Itô 核，证明它在乘积谱测度下几乎处处等于显式对称核。因此 $H\le -1/4$ 时每个正时间窗均无平方可积解。全局存在与唯一性的正向证明仍待完成。[实施计划](FORMALIZATION_PLAN.md) · [证明依赖](proof-dependencies.tsv) · [上游复用与文献输入](SOURCE_AND_REUSE.md)
