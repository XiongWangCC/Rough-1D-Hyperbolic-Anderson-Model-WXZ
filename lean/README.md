# Lean formalization of the WXZ manuscript

This package develops proofs for *Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics*. The two main theorems concern the Skorokhod solution for the prescribed Gaussian noise. The first gives the exact solvability threshold $H>-1/4$ for $H<1/2$. The second gives joint moment asymptotics for real $p\ge 2$. The package proves Theorem 1.1 and the finite- or infinite-horizon chaos criterion in Proposition 1.4. Proposition 4.2 gives a uniform moment bound on the resulting solution for every finite real order $p\ge2$. Theorem 1.2 has a proof conditional on the unit-time physical kernel estimate in Lemma 5.4. The paper and the package use the positive-sign angular Fourier transform and spectral density $|\xi|^{1-2H}/(2\pi)$. [Manuscript](../WXZ26_HAM_main.tex)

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
- **Moments.** Lemmas 2.1 and 5.3 give the positive variational constant, its exact scaling and the optimized potential constant. For every real Schwartz potential with positive variational value, a positive eigenfunction tests the physical Picard wave and gives its growth bound in Lemma 2.2. At each order the solution’s Wick pairing equals the physical Picard coefficient. Lemma 5.2 and the potential optimization then give $\lVert u(t,x)\rVert_p\ge\tfrac12\exp(\mathsf K_H t_{p,H})$ for each finite real $p\ge2$ and every point of the solution’s time horizon. The unit-time physical kernel bound implies the sharp upper estimate and the joint limit for every global solution. For every positive integer order, the full signed Brownian moment equals the normalized zero-frequency permutation integral. Lemma 5.5 bounds the temporal frequency integral with polynomial loss in the order. Lemma 5.6 now gives the signed-moment comparison for the physical symmetric tensor with the exact factorial and exponential factors. Theorem 1.2 follows from the strictly subcritical exponential moment in Proposition 3.2. Cutoff removal and independence reduce Proposition 3.2 to the stopped one-path exponential moment in Lemma 3.4. Integration against the exponential clock density reduces that moment to the fixed-time Laplace upper rate. Both assertions of Lemma 3.4 and Theorem 1.2 now follow from the closed-superlevel occupation probability bound for the actual Brownian path. The upper bound for arbitrary translated generator tests and the compact-cover argument are proved. Every strict generator test on a full probability orbit now gives a neighborhood bound. The remaining input is deterministic Dirichlet separation for general compactified configurations. [Wave and lower moments](WXZ/PotentialMomentLower.lean) · [Wick–Picard pairing](WXZ/PhysicalPotentialPairing.lean) · [Brownian coefficient estimate](WXZ/BrownianMoments.lean) · [Joint limit](WXZ/MomentLimits.lean) · [Local separation and Theorem 1.2](WXZ/OccupationLocalWitness.lean)

- **Brownian representation.** The full-frequency interaction at two independent exponential clocks is the $L^2$ limit of the physical cutoffs. The even moments of the error satisfy the sharp radius bound for every $R\ge1$, and its rescaled square-root exponential has expectation at most 4 for a positive constant depending only on $H$. For every deterministic time pair the same cutoffs converge in $L^2$. A jointly measurable version evaluates almost surely to the stopped limit at the clocks, completing Lemma 3.3. [Joint limit](WXZ/FixedInteractionLimit.lean) · [Stopped limit and moments](WXZ/BrownianStoppedLimit.lean) · [Exponential estimate](WXZ/BrownianStoppedExponential.lean)

## 中文说明

第一阶段证明了复半平面上的波核 Laplace 公式、带权预解式的空间积分上界，以及 $H\le -1/4$ 时显式对称二阶核的能量发散。随机部分在给定噪声上证明了高斯多项式的全备性，构造了相应的闭散度算子，并实现了随机场的解定义。覆盖表列出论文的 26 个编号条目，标明了推论 1.3 和引理 5.4 等结果仍需的输入。

在给定噪声上，定理 1.1 的两侧已通过 Lean 验证。命题 1.4 也给出了有限或无限时间窗上的混沌判据、解的展开及精确二阶矩。命题 4.2 中所有有限实数阶的粗矩界也已验收。引理 2.1 和引理 5.3 已给出变分常数、精确伸缩及势优化。引理 2.2 与 5.2 已从正基态和实际解的 Wick 指数测试推出命题 5.1 的尖锐矩下界。已在同一空间构造两条标准 Brownian 路径与两个独立时钟，并证明有限频带及其差的各阶有符号矩公式。引理 3.3 的确定时间极限有联合可测版本，其时钟取值与停时极限几乎必然相等。高频尾差的矩界、指数界与备注 3.1 的全部非负实数阶截断矩亦已验证。尖锐上界和联合极限已归约到引理 5.4 的单位时间核估计。全频有符号矩公式已覆盖每个正整数阶，引理 5.5 已给出时间频率积分的多项式界。引理 5.6 已按原假设证明，保留了物理对称核估计的阶乘幂与指数底数。定理 1.2 目前只需命题 3.2 的严格次临界指数矩。去截断已证，单路径停时指数矩已从引理 3.4 的确定时间 Laplace 上速率推出。已从实际路径的超水平集概率上界推出该速率及定理 1.2，任意平移测试的概率界及有限覆盖已证，单个概率轨道的严格生成元测试已给出邻域界，剩余是一般极限配置的 Dirichlet 局部分离。[分阶段计划](PHASED_FORMALIZATION_PLAN.md) · [源点状态](WXZ_源点分类与验收状态_V20.md) · [上游复用](SOURCE_AND_REUSE.md)
