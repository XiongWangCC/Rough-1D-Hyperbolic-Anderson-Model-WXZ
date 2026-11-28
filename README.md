# Hyperbolic Anderson model with time-independent rough noise: solvability and exact asymptotics

Xiong Wang, Panqiu Xia, and Guangqu Zheng

[Read the paper (PDF)](WXZ26_HAM_main.pdf) · [中文简介](#中文简介)

## Manuscript

| File | Description |
| --- | --- |
| [WXZ26_HAM_main.pdf](WXZ26_HAM_main.pdf) | Current manuscript. |
| [WXZ26_HAM_main.tex](WXZ26_HAM_main.tex) | LaTeX source, including the bibliography. |

## Overview and main results

We study the one-dimensional hyperbolic Anderson model driven by a time-independent Gaussian field with spectral density $(2\pi)^{-1}|\xi|^{1-2H}$, where $H<\tfrac12$, in the Skorokhod sense. The analysis includes nonpositive values of the spatial spectral parameter $H$, beyond the usual fractional-Brownian-motion setting.

- **Optimal solvability.** A unique global square-integrable random-field solution exists exactly when $H>-\tfrac14$ in the rough regime. For $H\le-\tfrac14$, the second Wiener–Itô chaos diverges, ruling out a square-integrable random-field solution even locally in time.
- **Sharp moment asymptotics.** Throughout $-\tfrac14<H<\tfrac12$, the manuscript identifies the exact leading variational constant in the joint large-time and high-moment asymptotics, uniformly over all real moment orders $p\ge2$.
- **Full spectral range.** Combined with known results for $\tfrac12\le H<1$, these conclusions give optimal solvability and the same sharp moment formula throughout $-\tfrac14<H<1$.

The proofs use Wiener–Itô chaos expansions, Fourier–Plancherel estimates preserving wave-kernel cancellation, Gaussian exponential duality and ground-state testing, complex-resolvent comparison, and two-path Brownian occupation estimates.

## Build the PDF

Use a TeX distribution such as TeX Live or MiKTeX with the packages required by the source, and run the following command from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error WXZ26_HAM_main.tex
```

Alternatively, run `pdflatex WXZ26_HAM_main.tex` repeatedly until cross-references stabilize. The bibliography is embedded in the source.

The source uses `\date{\today}`, so a rebuilt PDF displays its compilation date.

## 中文简介

本文研究由时间无关的空间粗糙高斯噪声驱动的一维双曲 Anderson 模型。在空间谱参数 $H<1/2$ 的范围内，模型存在唯一平方可积的 Skorokhod 随机场解，当且仅当 $H>-1/4$。在此可解范围内，论文还给出了解在长时间与高阶矩联合极限下的精确渐近常数。

[阅读论文（PDF）](WXZ26_HAM_main.pdf) · [查看 LaTeX 源文件](WXZ26_HAM_main.tex) · [本地编译说明](#build-the-pdf)
