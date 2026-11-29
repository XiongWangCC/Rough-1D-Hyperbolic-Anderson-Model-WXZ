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

The Lean companion proves both main theorems for the prescribed spatial Gaussian noise. Theorem 1.1 gives optimal solvability. For $-1/4<H<1/2$, Theorem 1.2 proves finiteness of all real moments of order $p\ge2$ and the joint limit for each fixed spatial point as $t_{p,H}$ diverges. The proof constructs the orbit decomposition needed for the Brownian estimate and identifies the leading constant with equation (tpHK). Proposition 5.1 gives the uniform two-sided bounds and Corollary 1.3 gives both fixed-parameter limits. The local ledger covers all 26 numbered manuscript items. For every $H<1$, the unnumbered extension gives the same solvability threshold and proves exact joint and fixed-parameter moment asymptotics throughout $-1/4<H<1$. It also identifies the leading constant in the one-dimensional white and Riesz cases of BCC22. [Theorem 1.2](lean/WXZ/ExactSolutionMoments.lean) · [Full-range proof](lean/WXZ/SmoothExtension.lean) · [Lean package](lean/README.md) · [Manuscript coverage](lean/coverage.yaml)

Lean 已在给定高斯噪声上证明两条主定理。对于 $-1/4<H<1/2$，定理 1.2 验证了实际解的有限实数阶矩和精确联合极限。证明覆盖矩阶增大、时间趋零而 $t_{p,H}$ 仍趋于无穷的情形。命题 5.1 和推论 1.3 分别给出双边界和两个固定参数的极限。全部 26 个编号项均已验收。V29 将实际解的可解性阈值、精确联合矩极限及两个特化延拓到 $H<1$ 的相应区间，并验证 BCC22 的一维首项常数。[主定理证明](lean/WXZ/ExactSolutionMoments.lean) · [源点验收表](lean/WXZ_源点分类与验收状态_V30.md)

## Build the PDF

Use a TeX distribution such as TeX Live or MiKTeX with the packages required by the source, and run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error WXZ26_HAM_main.tex
```

Alternatively, run `pdflatex WXZ26_HAM_main.tex` repeatedly until cross-references stabilize. The bibliography is embedded in the source.

The source uses `\date{\today}`, so a rebuilt PDF displays its compilation date.
