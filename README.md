# Rough-1D-Hyperbolic-Anderson-Model-WXZ

Manuscript repository for **The 1D hyperbolic Anderson model with time-independent rough Gaussian noise: optimal solvability and sharp moment asymptotics**.

**Authors:** Xiong Wang, Panqiu Xia, and Guangqu Zheng.

## Manuscript

| File | Description |
| --- | --- |
| [WXZ26_HAM_main.pdf](WXZ26_HAM_main.pdf) | Manuscript PDF (October 12, 2026). |
| [WXZ26_HAM_main.tex](WXZ26_HAM_main.tex) | LaTeX source, including references and appendices. |

## Overview and main results

We study the one-dimensional hyperbolic Anderson model driven by a time-independent Gaussian field with spectral density $|\xi|^{1-2H}$, where $H<\tfrac12$, in the Skorokhod sense. The analysis includes nonpositive values of the spatial spectral parameter $H$, beyond the usual fractional-Brownian-motion setting.

- **Optimal solvability:** a unique global square-integrable random-field solution exists exactly when $H>-\tfrac14$ in the rough regime. For $H\le-\tfrac14$, the second Wiener–Itô chaos diverges, ruling out a square-integrable random-field solution even locally in time.
- **Sharp moment asymptotics:** throughout $-\tfrac14<H<\tfrac12$, the manuscript identifies the exact leading variational constant in the joint large-time and high-moment asymptotics, uniformly over all real moment orders $p\ge2$.
- **Full spectral range:** combined with known results for $\tfrac12\le H<1$, these conclusions give optimal solvability and the same sharp moment formula throughout $-\tfrac14<H<1$.

The proofs use Wiener–Itô chaos expansions, Fourier–Plancherel estimates preserving wave-kernel cancellation, Gaussian exponential duality and ground-state testing, complex-resolvent comparison, and two-path Brownian occupation estimates.

## Build the PDF

Use a TeX distribution such as TeX Live or MiKTeX with the packages required by the source, and run from the repository root:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error WXZ26_HAM_main.tex
```

Alternatively, run `pdflatex WXZ26_HAM_main.tex` repeatedly until cross-references stabilize. The bibliography is embedded in the source; no external `.bib` file or BibTeX step is needed.

The source uses `\date{\today}`, so a rebuilt PDF displays its compilation date.
