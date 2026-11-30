# P03 acceptance record / P03 验收记录

**PASS · 2026-11-30.** The eight interfaces match proof revision `5db582153375fcf4415042cef704b2625ecca6f0`. Xiong Wang confirmed the five manuscript comparisons for that revision. The TeX SHA-256 is `2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64`. [Author sign-off / 作者签认](../PHASED_FORMALIZATION_PLAN.md#p03-signoff) · [Frozen anchors / 根声明](FROZEN_ANCHORS.json)

**八个根的依赖均已通过独立复核。** 正式图有 169 个节点、366 条直接依赖，均可从根到达。1090 项源文覆盖记录中，812 项映射到图内节点，278 项列明排除理由。共有 35 个无前置依赖的节点，其中有 1 个模型假设、18 项外部输入。验证器报告备选证明路线 0 条、待审节点 0 个。所有节点均有源文覆盖。文中分参数情形得到的各支结论，共同支撑完整参数范围的定理。[正式图汇总](DEPGRAPH.md#dashboard) · [覆盖清单](DEPGRAPH_COVERAGE.md)

## Root-by-root results / 逐根结果

Closure counts include the root itself. Different roots share prerequisites. 下表按根列出所有可沿依赖边追溯到的节点数量，含该根。

| Graph root / 图根 | Frozen Lean interface / 冻结声明 | Manuscript / 原文 | Nodes / 节点数 | Verdict / 结论 |
|---|---|---|---:|---|
| [def_sol](DEPGRAPH.md#L611) | [`WXZ.IsSkorokhodSolutionOn`](anchors/DefSol.lean) | [TeX 1495-1533](../../WXZ26_HAM_main.tex#L1495) | 5 | PASS |
| [thm_ham](DEPGRAPH.md#L2804) | [`WXZ.optimalSolvability`](anchors/ThmHam.lean) | [TeX 722-726](../../WXZ26_HAM_main.tex#L722) | 56 | PASS |
| [thm_mom](DEPGRAPH.md#L3744) | [`WXZ.momentTheoremFor`](anchors/ThmMom.lean) | [TeX 738-764](../../WXZ26_HAM_main.tex#L738) | 154 | PASS |
| [cor_mom](DEPGRAPH.md#L1602) | [`WXZ.solution_moment_corollary`](anchors/CorMom.lean) | [TeX 769-790](../../WXZ26_HAM_main.tex#L769) | 155 | PASS |
| [ext_sol](DEPGRAPH.md#L1689) | [`WXZ.solutionOn_iff_lt_one`](anchors/ExtSol.lean) | [TeX 793-798](../../WXZ26_HAM_main.tex#L793) | 61 | PASS |
| [ext_sol_unique](DEPGRAPH.md#L1486) | [`WXZ.uniqueSolutionOn_iff_lt_one`](anchors/ExtSolUnique.lean) | [TeX 793-798](../../WXZ26_HAM_main.tex#L793) | 61 | PASS |
| [ext_mom](DEPGRAPH.md#L1574) | [`WXZ.solution_exact_moments_lt_one`](anchors/ExtMom.lean) | [TeX 793-798](../../WXZ26_HAM_main.tex#L793) | 163 | PASS |
| [ext_cor_mom](DEPGRAPH.md#L1630) | [`WXZ.solution_moment_corollary_lt_one`](anchors/ExtCorMom.lean) | [TeX 793-798](../../WXZ26_HAM_main.tex#L793) | 164 | PASS |

## Independent review / 独立审阅

Four agents extracted the proof structure from the source. Separate AI reviewers checked each slice against the manuscript, and a fresh reviewer (`review_global`) traced all eight roots after the slice reviews. The central writer incorporated their corrections. Xiong Wang’s signature applies to the five statement comparisons. 各轮独立复核由不同于撰写者的 AI 审阅者完成。作者签认的范围和本轮依赖图审阅的人员职责分别列明。

| Scope / 范围 | Review evidence / 复核记录 |
|---|---|
| Introduction, definitions and back matter / 引言、定义与文末资料 | [review_a](reviews/intro-and-preliminaries.md) |
| Brownian estimates / 布朗运动估计 | [review_b](reviews/brownian.md) |
| Solvability and sharp moments / 可解性与精确矩估计 | [review_cd](reviews/solvability-and-moments.md) |
| Each of the 212 original worksheet edges / 旧表全部 212 条边 | [review_legacy](reviews/working-graph.md) · [Crosswalk / 逐边对照](WORKING_GRAPH_CROSSWALK.tsv) |
| All eight complete root closures / 八个根的完整依赖 | [review_global](reviews/global.md) |

For the extension, BCC22 Theorem 1.6 is used at unit intensity in one dimension. At $H=1/2$ the covariance is spatial white noise. For $1/2<H<1$ it is a positive multiple of the Riesz kernel with $\alpha=2-2H$. The manuscript proves the rough branch. 原文在推论 1.3 之后引用 BCC22。该文献对两种协方差分别给出结论，换算时间尺度和变分归一化后得到 WXZ 的矩常数。[WXZ](../../WXZ26_HAM_main.tex#L793-L798) · [BCC22, Theorem 1.6](https://arxiv.org/pdf/2007.10203#page=5)

## Arguments left implicit in the manuscript / 原文省略的论证

The graph records 4 reviewed `SOURCE_GAP` nodes. Each identifies a premise or intermediate calculation that the printed argument uses implicitly. These records locate the steps for readers comparing the manuscript with the signed production proofs.

| Node / 节点 | What the source leaves implicit / 对读提示 |
|---|---|
| [ext_sol_unique#solution-class](DEPGRAPH.md#L1457) | Transfer BCC22’s solution and uniqueness to each WXZ time horizon. 在两种 Fourier 号数和测试函数空间之间对应同一给定噪声，交换时间积分与散度，并核对弱初值和局部解类。 |
| [ext_mom#profile-scaling](DEPGRAPH.md#L1659) | Identify the physical and spectral variational values on the white and Riesz branches. 补足单位剖面的物理与谱配对、空间伸缩以及正有限变分值的传递。 |
| [prop_chaos#pairing-integrability](DEPGRAPH.md#L3475) | Justify the physical pairing and the interchange of integrals for an arbitrary local solution. 从局部候选解的条件说明物理配对可积及 Fubini 交换。 |
| [claim#zero](DEPGRAPH.md#L4723) | Include the zeroth chaos term in the sharp coefficient estimate. 该估计陈述覆盖零阶，原证明末句处理正整数阶，零阶使用常数核等于一的约定。 |

## Verification / 复验

- All eight isolated Lean interfaces matched the ABI of the original exports. The structure, its projections and the seven signed production theorems passed the declaration checks. 八个单声明文件可由接口验证器独立比对。
- The independent inventory reproduced 842 manuscript units directly from the signed TeX. The formal graph validator passed with required review, complete coverage, initial Lean status, full reachability and an up-to-date generated dashboard. 源文清点和图结构复验见[命令说明](README.md#reproduce-the-validation--复验)。
- `lake build WXZ` completed 3,795 jobs. The axiom audit checked 3,775 WXZ declarations. Kernel replay covered all 249 WXZ modules and 47 vendored modules, matched by name against source. Lean 构建、公理审计及全模块内核回放均通过。
- The offline `lean-pkg` checks passed for the 461 registered claims and the 26 numbered results at the original assumptions. The command skipped five checks that use external comparisons, registry data or checkout receipts. 这些外部核对另按覆盖登记办理。[Coverage / 覆盖表](../coverage.yaml)
