# Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics

Xiong Wang, Panqiu Xia, and Guangqu Zheng

[Read the paper (PDF)](WXZ26_HAM_main.pdf) · [中文简介](#中文简介)

## Manuscript

| File | Description / 文件说明 |
| --- | --- |
| [WXZ26_HAM_main.pdf](WXZ26_HAM_main.pdf) | Current manuscript.<br>当前版本的论文全文（PDF）。 |
| [WXZ26_HAM_main.tex](WXZ26_HAM_main.tex) | LaTeX source, including the bibliography.<br>论文的 LaTeX 源文件，内含参考文献。 |

## Overview and main results

We study the one-dimensional hyperbolic Anderson model driven by a time-independent Gaussian field with spectral density $(2\pi)^{-1}|\xi|^{1-2H}$, where $H<\tfrac12$, in the Skorokhod sense. The analysis includes nonpositive values of the spatial spectral parameter $H$, beyond the usual fractional-Brownian-motion setting.

- **Optimal solvability.** A unique global square-integrable random-field solution exists exactly when $H>-\tfrac14$ in the rough regime. For $H\le-\tfrac14$, the second Wiener–Itô chaos diverges, ruling out a square-integrable random-field solution even locally in time.
- **Sharp moment asymptotics.** Throughout $-\tfrac14<H<\tfrac12$, the manuscript identifies the exact leading variational constant in the joint large-time and high-moment asymptotics, uniformly over all real moment orders $p\ge2$.
- **Full spectral range.** Combined with known results for $\tfrac12\le H<1$, these conclusions give optimal solvability and the same sharp moment formula throughout $-\tfrac14<H<1$.

The proofs use Wiener–Itô chaos expansions, Fourier–Plancherel estimates preserving wave-kernel cancellation, Gaussian exponential duality and ground-state testing, complex-resolvent comparison, and two-path Brownian occupation estimates.

### 中文简介

本文研究一维双曲 Anderson 模型在 Skorokhod 意义下的随机场解。驱动模型的高斯噪声与时间无关，其空间谱密度为 $(2\pi)^{-1}|\xi|^{1-2H}$，其中 $H<1/2$。空间谱参数 $H$ 可以取零或负值，超出了通常的分数布朗运动框架。

- **可解的充要条件。** 当且仅当 $H>-1/4$ 时，模型存在唯一的全局平方可积随机场解。当 $H\le -1/4$ 时，二阶 Wiener–Itô 混沌项的平方范数发散，因此即使在任意短的正时间区间内也不存在平方可积随机场解。
- **矩的精确渐近。** 在 $-1/4<H<1/2$ 内，论文用变分公式给出 $\log\|u(t,x)\|_p$ 在长时间与高阶矩联合极限下的精确首项系数。该结果适用于所有实数阶 $p\ge 2$，也涵盖固定矩阶而时间趋于无穷、或固定正时间而矩阶趋于无穷的情形。
- **完整的谱参数范围。** 结合 $1/2\le H<1$ 时的已有结果，上述可解性结论和矩渐近公式覆盖整个区间 $-1/4<H<1$。

证明通过 Wiener–Itô 混沌展开和保留波核抵消效应的 Fourier–Plancherel 估计确定可解性阈值，并借助高斯对偶、基态检验、预解算子比较和两条布朗路径的占用时间估计求得矩的渐近常数。

[阅读论文（PDF）](WXZ26_HAM_main.pdf) · [查看 LaTeX 源文件](WXZ26_HAM_main.tex) · [本地编译说明](#build-the-pdf)

## Lean formalization

The Lean companion proves the optimal solvability threshold in Theorem 1.1 and the chaos criterion on finite or infinite horizons in Proposition 1.4. Proposition 4.2 gives a moment bound for every finite real order. Lemma 2.1 constructs the positive variational constant and proves its scaling. Lemmas 2.2 and 5.2 identify the deterministic wave growth and transfer it to the stochastic solution. Optimizing over potentials with Lemma 5.3 gives the sharp lower bound in Proposition 5.1 at every finite real order $p\ge2$. Lean derives the matching upper bound and the joint limit in Theorem 1.2 from the sharp unit-time kernel estimate in Lemma 5.4. At the two independent exponential clocks, the Brownian interaction has a full-frequency limit with quantitative even-moment and square-root exponential bounds on its cutoff error. Lemma 3.3 identifies that limit with a jointly measurable deterministic-time interaction evaluated at the clocks. For every positive integer order, the full signed Brownian moment equals the normalized zero-frequency permutation integral. Lemma 5.5 bounds the temporal frequency integral with polynomial loss in the order. Lemma 5.6 now gives the signed-moment comparison for the physical symmetric tensor with the exact factorial and exponential factors. Theorem 1.2 follows from the strictly subcritical exponential moment in Proposition 3.2. Cutoff removal and independence reduce Proposition 3.2 to the stopped one-path exponential moment in Lemma 3.4. Integration against the exponential clock density reduces that moment to the fixed-time Laplace upper rate. Both assertions of Lemma 3.4 and Theorem 1.2 now follow from the closed-superlevel occupation probability bound for the actual Brownian path. The upper bound for arbitrary translated generator tests and the compact-cover argument are proved. Every strict generator test on a full probability orbit now gives a neighborhood bound. In a represented family any finite set of positive-mass components admits simultaneous tests below their mass-weighted sum, even when the same profile occurs several times. Lean proves Dirichlet recovery for every probability orbit and every represented countable family. Theorem 1.2 still needs an orbit decomposition for every point of the coordinate closure. [Proof and build instructions](lean/README.md) · [Phased plan](lean/PHASED_FORMALIZATION_PLAN.md) · [Orbit inputs for Theorem 1.2](lean/WXZ/SingleOrbitRecovery.lean)

Lean 已证明定理 1.1 的最优可解性阈值，以及命题 1.4 在有限或无限时间窗上的混沌判据。命题 4.2 的全实数阶粗矩界也已验证，引理 2.1 的变分常数与伸缩、引理 5.3 的势优化均已证明。引理 2.2 的确定性波增长和引理 5.2 的固定势估计也已验证，合并后得到命题 5.1 对实际解的尖锐矩下界。Lean 已从引理 5.4 的单位时间核估计推出匹配的上界及定理 1.2 的联合极限。在两只独立指数时钟处，已证明辅助 Brownian 相互作用的全频极限存在，并给出其截断误差的偶数阶矩界与平方根指数界。引理 3.3 已证明确定时间的联合可测版本在时钟处几乎必然取到该极限。全频有符号矩公式已覆盖每个正整数阶，引理 5.5 已给出时间频率积分的多项式界。引理 5.6 已按原假设证明，保留了物理对称核估计的阶乘幂与指数底数。定理 1.2 目前只需命题 3.2 的严格次临界指数矩。去截断已证，单路径停时指数矩已从引理 3.4 的确定时间 Laplace 上速率推出。已从实际路径的超水平集概率上界推出该速率及定理 1.2，任意平移测试的概率界及有限覆盖已证，单个概率轨道的严格生成元测试已给出邻域界，给定轨道族表示时已能同时检出任意有限多个正质量分量，并相加其质量加权代价。已证明任意单轨道和给定可数轨道族的 Dirichlet 代价恢复。定理 1.2 仍需对每个坐标闭包点构造轨道分解。[中文说明](lean/README.md#中文说明) · [源点验收表](lean/WXZ_源点分类与验收状态_V24.md)

## Build the PDF

Use a TeX distribution such as TeX Live or MiKTeX with the packages required by the source, and run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error WXZ26_HAM_main.tex
```

Alternatively, run `pdflatex WXZ26_HAM_main.tex` repeatedly until cross-references stabilize. The bibliography is embedded in the source.

The source uses `\date{\today}`, so a rebuilt PDF displays its compilation date.
