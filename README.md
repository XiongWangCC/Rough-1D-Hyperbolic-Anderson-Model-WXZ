# Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics

[![Lean formalization](https://github.com/XiongWangCC/Rough-1D-Hyperbolic-Anderson-Model-WXZ/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/XiongWangCC/Rough-1D-Hyperbolic-Anderson-Model-WXZ/actions/workflows/lean.yml)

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
- **Extension to the full spectral range.** The unnumbered paragraph after Corollary 1.3 invokes Theorem 1.6 of Balan, Chen and Chen (BCC22) for $\tfrac12\le H<1$. Together the results give the solvability criterion for $H<1$ and sharp moment asymptotics for $-\tfrac14<H<1$, with the leading constants matched by spatial scaling. [Manuscript](WXZ26_HAM_main.tex#L795-L799) · [BCC22, Theorem 1.6](https://arxiv.org/pdf/2007.10203#page=5)

The proofs use Wiener–Itô chaos expansions, Fourier–Plancherel estimates preserving wave-kernel cancellation, Gaussian exponential duality and ground-state testing, complex-resolvent comparison, and two-path Brownian occupation estimates.

### 中文简介

本文研究一维双曲 Anderson 模型在 Skorokhod 意义下的随机场解。驱动模型的高斯噪声与时间无关，其空间谱密度为 $(2\pi)^{-1}|\xi|^{1-2H}$，其中 $H<1/2$。空间谱参数 $H$ 可以取零或负值，超出了通常的分数布朗运动框架。

- **可解的充要条件。** 当且仅当 $H>-1/4$ 时，模型存在唯一的全局平方可积随机场解。当 $H\le -1/4$ 时，二阶 Wiener–Itô 混沌项的平方范数发散，因此即使在任意短的正时间区间内也不存在平方可积随机场解。
- **矩的精确渐近。** 在 $-1/4<H<1/2$ 内，论文用变分公式给出 $\log\|u(t,x)\|_p$ 在长时间与高阶矩联合极限下的精确首项系数。该结果适用于所有实数阶 $p\ge 2$，也涵盖固定矩阶而时间趋于无穷、或固定正时间而矩阶趋于无穷的情形。
- **完整谱参数范围的延拓。** 推论 1.3 后的未编号段落对 $1/2\le H<1$ 引用 BCC22 定理 1.6，并通过空间伸缩核对首项常数。由此，可解性判据延拓至 $H<1$，精确矩渐近延拓至 $-1/4<H<1$。[论文原文](WXZ26_HAM_main.tex#L795-L799)

证明通过 Wiener–Itô 混沌展开和保留波核抵消效应的 Fourier–Plancherel 估计确定可解性阈值，并借助高斯对偶、基态检验、预解算子比较和两条布朗路径的占用时间估计求得矩的渐近常数。

[阅读论文（PDF）](WXZ26_HAM_main.pdf) · [查看 LaTeX 源文件](WXZ26_HAM_main.tex) · [本地编译说明](#build-the-pdf)

## Main result dependencies / 主要结果依赖图

![Figure 1. The solvability criterion (Theorem 1.1) gives the range for the lower and upper moment bounds. The bounds meet in Proposition 5.1, yielding Theorem 1.2 and then Corollary 1.3.](docs/figures/main-results.png)

在 $H<1/2$ 的范围内，二阶混沌项发散给出可解的必要条件，混沌核的阶乘估计给出充分条件，两者确定了定理 1.1 的临界值 $H=-1/4$。在可解区间 $-1/4<H<1/2$ 内，左支用基态估计和势函数优化得到矩的下界，右支用布朗占用估计和局部时矩控制混沌核，得到上界。两支在命题 5.1 汇合，上下界的首项系数相同，由此得到定理 1.2 的联合极限，再得到推论 1.3 中固定矩阶和固定时间的两个极限。[论文第 9 页，图 1](WXZ26_HAM_main.pdf#page=9)

## Lean formalization

The Lean proofs of Theorems 1.1 and 1.2 and Corollary 1.3 require only the rough regime. Theorem 1.1 assumes $H<1/2$ and gives optimal solvability for the prescribed noise. For $-1/4<H<1/2$, Theorem 1.2 proves finiteness of all real moments of order $p\ge2$ and the joint limit for each fixed spatial point as $t_{p,H}$ diverges. The proof constructs the orbit decomposition needed for the Brownian estimate and identifies the leading constant with equation (tpHK). Proposition 5.1 gives the uniform two-sided bounds and Corollary 1.3 gives both fixed-parameter limits on the same interval. The local ledger covers all 26 numbered manuscript items. [Theorem 1.2](lean/WXZ/ExactSolutionMoments.lean) · [Lean package](lean/README.md) · [Manuscript coverage](lean/coverage.yaml)

The companion proves the unnumbered extension directly as additional coverage. R08 recovers the BCC22 normalization and moment limits for one-dimensional spatial white noise ($H=1/2$) and Riesz covariance ($1/2<H<1$) at unit noise intensity. R09 extends solvability and moment asymptotics to the full parameter ranges stated above. [Full-range proof](lean/WXZ/SmoothExtension.lean) · [Verification table](lean/WXZ_Source_Point_Classification_and_Acceptance_Status.md)

验证定理 1.1、定理 1.2 与推论 1.3 只需覆盖各自的粗糙区间。定理 1.1 假设 $H<1/2$，定理 1.2 与推论 1.3 假设 $-1/4<H<1/2$。联合极限包括矩阶增大、时间趋零而 $t_{p,H}$ 仍趋于无穷的情形。全部 26 个编号项均已验收。V29 的 R08 和 R09 是对未编号延拓的附加验证。R08 在一维白噪声和 Riesz 协方差两种情形下核对 BCC22 的归一化与矩极限，R09 给出完整区间的可解性和矩渐近。[主定理证明](lean/WXZ/ExactSolutionMoments.lean) · [源点验收表](lean/WXZ_Source_Point_Classification_and_Acceptance_Status.md)

## Build the PDF

Use a TeX distribution such as TeX Live or MiKTeX with the packages required by the source, and run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error WXZ26_HAM_main.tex
```

Alternatively, run `pdflatex WXZ26_HAM_main.tex` repeatedly until cross-references stabilize. The bibliography is embedded in the source.

The source uses `\date{\today}`, so a rebuilt PDF displays its compilation date.
