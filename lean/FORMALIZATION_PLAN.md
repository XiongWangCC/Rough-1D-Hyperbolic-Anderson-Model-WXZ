# WXZ 论文的 Lean 形式化计划

对给定噪声及 $H<1/2$，定理 1.1 已证明 $H>-1/4$ 时存在唯一全局解，$H\le-1/4$ 时每个正时间窗均无局部解。命题 1.4 的全阶混沌判据、任意解的展开及二阶矩已验证。命题 4.2 已证明。对全部有限实数 $p\ge2$、时间 $t\ge0$ 和位置 $x$，同一全局解满足 $\lVert u(t,x)\rVert_p\le C_H\exp(C_H t_{p,H})$，常数只依赖 $H$。备注 4.3 已验证点态初速度在 $H>0$ 与 $H\le0$ 的分界。引理 2.1 已证明平方剖面的 Sobolev 乘积估计，构造了正变分值 $\mathsf G_H$ 并求得其精确伸缩律。引理 5.3 已用该值确定实势变分优化的系数 $\mathsf K_H$。引理 2.2 和 5.2 已证明，实际解对所有有限实数 $p\ge2$ 满足 $\lVert u(t,x)\rVert_p\ge \tfrac12\exp(\mathsf K_H t_{p,H})$。V25 已按论文原假设证明定理 1.2 的联合矩渐近、命题 5.1 的尖锐双边界和推论 1.3 的两个特化。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) · [可解性](WXZ/GlobalSolvability.lean) · [混沌判据](WXZ/ChaosSolvabilityCriterion.lean) · [粗矩界](WXZ/PhysicalRoughMomentBound.lean) · [引理 2.1](WXZ/VariationalProfileTheorem.lean) · [引理 5.3](WXZ/PotentialOptimization.lean) · [确定性波与矩下界](WXZ/PotentialMomentLower.lean) · [矩极限](WXZ/MomentLimits.lean)

| 本目录的文件 | 用途 |
|---|---|
| [proof-dependencies.tsv](proof-dependencies.tsv) | 源码级工作图。每行列出节点、前置节点、证明或使用处的 TeX 行号和交付条件。节点粒度为可独立交付的引理或工作包。 |
| [coverage.yaml](coverage.yaml) | 论文级覆盖表，收录全部 26 个编号项。按纸面标签或编号与源码对照。 |
| [claims.yaml](claims.yaml) | WXZ 已登记的 Lean 声明。含已编译的局部证明及显式前提。 |
| [分阶段实施计划](PHASED_FORMALIZATION_PLAN.md) | 各阶段的前置依赖、可并行的证明和交付条件。 |
| [源点分类与验收状态](WXZ_Source_Point_Classification_and_Acceptance_Status.md) | 67 个源点的分类汇总、逐项证据与剩余验收条件。 |
| [SOURCE_AND_REUSE.md](SOURCE_AND_REUSE.md) | 两条证明路线的数学接口、外部文献，以及两个上游库中 7 组有证明体的声明及其适用条件。 |

源码基准是仓库提交 `be8541d48f6555502a03b859b5cf7c2608a40805`，TeX 的 SHA-256 是 `2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64`。本文中的行号均可在该快照复核。[论文源码](https://github.com/XiongWangCC/Rough-1D-Hyperbolic-Anderson-Model-WXZ/blob/be8541d48f6555502a03b859b5cf7c2608a40805/WXZ26_HAM_main.tex)

## 三条工作线

| 工作线 | 从哪里开始 | 交付给下一环的结果 |
|---|---|---|
| 确定性积分估计 | 统一 Fourier 约定，识别一维物理波核与 sinc 乘子，证明复半平面的 `Lapa`。独立证明 `scalar_resolvent_bd` 的因式分解和带权积分界。 | 时间 Plancherel、单纯形核、幂次分配与伸缩给出 `lem_wker`。最大权重指数为 $2(1-2H)$；它严格小于 3 恰对应 $H>-1/4$。反方向在二阶核的同号区域证明非负积分发散，临界点也发散。 |
| Wiener–Itô 混沌展开 | 在真实谱 Hilbert 空间上刻画所给等距高斯过程，建立对称张量、多重积分等距性、完备性及实数阶超压缩性。 | 给出 $L^2(\sigma(W))$ 正交展开、Hilbert 值展开和闭散度的级数判据。需要区分保留积分变量的部分对称化与散度使用的全对称化。 |
| 随机场解的定义与识别 | 按 `def_sol` 编码时空联合可测、各点噪声可测、局部矩形 $L^2$ 有界及两项初始条件。先形成物理时间卷积，再验证谱代表和散度定义域。 | 对任意解作 Wick 配对递推，得到共同时间窗上的逐点唯一性。由核估计构造显式解，验证其初值与温和方程，再由逐点唯一性识别任意解在每一阶的核，导出展开和二阶矩。 |

下图只显示几个汇合点。TSV 的 `prerequisites` 给出完整工作图中的前置关系。一个节点可以在 Lean 中拆成多个文件或声明。

```mermaid
flowchart TD
  W["波核、复 Laplace 与标量积分估计"] --> K["未对称核上界"]
  C["等距高斯过程、混沌、闭散度"] --> I["任意解的核识别"]
  D["随机场解的定义"] --> I
  C --> E["构造并检验解"]
  D --> E
  K --> E
  I --> A["任意解的混沌展开与二阶矩判据"]
  D --> Q["Wick 递推与任意两解的逐点唯一性"]
  Q --> I
  E --> I
  Q --> H["最优可解性阈值"]
  E --> H
  N["对称二阶核发散"] --> H
  E --> L["Wick 测试、基态、变分优化给出下界"]
  B["Brownian 占用测度、截断尾和指数矩"] --> U["复频率比较和混沌求和给出上界"]
  E --> U
  L --> M["精确联合矩渐近"]
  U --> M
  M --> R["固定 p 与固定 t 的两个推论"]
```

## 如何记录已证、借用和假设

当前 26 项包括 19 条定理、命题、引理或推论，1 个定义和 6 条备注。局部证明见 [claims.yaml](claims.yaml)，逐条对应状态以 [coverage.yaml](coverage.yaml) 为准。V25 完成单位时间核估计及实际解的矩定理。上游证明的版本、参数范围和归一化在 [SOURCE_AND_REUSE.md](SOURCE_AND_REUSE.md) 中列出。

| 数学身份 | 在计划和台账中的处理 |
|---|---|
| 论文给定的模型数据 | 给定概率空间、噪声的联合高斯性与协方差、初值；定理明确量化这些数据。布朗路径和独立指数时钟属于矩上界的辅助构造。 |
| 上游已有证明 | 固定版本、导入具体声明、证明与 WXZ 定义的转换，然后对本地准确类型运行 consumer 和公理检查。 |
| 依赖外部数学定理 | 例如 Nualart 的混沌与散度定理、Schrödinger 基态和占用测度大偏差。先记录书目、精确输入及消费者。可用显式形参先证明一个条件命题；后续为本模型提供实例，逐项消除形参。 |
| WXZ 局部已证 | 将实际导出的 Lean 声明加入 `claims.yaml`，记录范围及余留输入，再更新对应覆盖行。局部引理的证据只归给该步骤。|
| 原论文同假设结论 | 全部 26 个编号项按论文原假设通过。V29 另行验证推论 1.3 后一段的宽参数延拓。作者签认、外部声明比对及注册收据另行记录。[论文级覆盖表](coverage.yaml) |

例如可以早期证明“假定所给函数满足 `thm_mom` 的联合极限，则有 `cor_mom` 的两个极限”。此时应在声明里显式传入联合极限，记录已证明的蕴含和输入；当该函数被识别为真实解的对数矩、且联合极限已经证明时，再更新推论的覆盖状态。

## 实施顺序及验收

一个**源点**对应一项可以单独核对的数学结论或模型接口。表格以稳定 ID 对应论文标签（无标签时给出编号）及 TeX 行号。同一标签可以拆为数个源点。前置栏列直接使用的源点或工作图节点。可独立验证的分支可以并行开展。[论文源码](../WXZ26_HAM_main.tex) · [节点依赖及源码位置](proof-dependencies.tsv)

[版本与目标](#wxz-pkg) · [确定性核](#wxz-det) · [谱空间与混沌](#wxz-space) · [局部非存在性](#wxz-negative) · [全阶识别与构造](#wxz-construct) · [矩下界](#wxz-lower) · [矩上界](#wxz-upper) · [主矩定理](#wxz-limits) · [备注与延拓](#wxz-side) · [验收记录](#wxz-log)

**两条主定理均已验收。** S16 给出最优可解性阈值。M16 给出同一噪声驱动的实际解的精确联合矩渐近。M09 对所有坐标闭包点提取轨道族，得到有限频带的占用测度上界。M10 和 M12 给出 M13 的单位时间核界，M14–M17 完成双边估计与极限。[轨道分解](WXZ/OccupationOrbitExtraction.lean) · [主定理与精确常数](WXZ/ExactSolutionMoments.lean)

| 状态 | 判定依据 |
|---|---|
| 已验收 | 本行约定的交付条件已满足。有 Lean 证明的条目须能定位声明和成功验证轮次。版本锁、作者审阅等文档条目按行内约定核对。 |
| 条件通过 | 声明已验证，但仍显式要求本行目标应当提供的数学输入。证据栏列明输入及后续接入点。 |
| 部分完成 | 已有可定位的子结论。证据栏同时列出达到本行验收条件所缺的部分。 |
| 待证明 | 尚无完成本行交付的证明。文档或接口审阅使用“待核对”。 |
| 验证失败 | 本轮构建、声明回放或公理审计失败。记录失败项和最近成功版本，修复后重新验收。 |

下表累计到 **V25**，每项只评价该行写明的范围。V01 的历史快照保留在逐轮验收记录下。论文编号项是否达到同假设覆盖，由 [coverage.yaml](coverage.yaml) 单独记录。

<a id="wxz-pkg"></a>

### 0　版本、模型接口与声明

| ID | 源点 | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| P01 | 两个上游库与本地包 | — | 选定可复现的 Lean/Mathlib 锁，记录被采用的归一化和上游声明来源，验证 WXZ 统一入口。 | **已验收**。Lean 4.35.0、Mathlib `56a0058`。本地采用 WXZ 正号角频率约定。两库的适用范围与版本差异已有记录。[锁文件](lake-manifest.json) · [复用清单](SOURCE_AND_REUSE.md) |
| P02 | `def_sol`、`thm_ham`、`thm_mom`（1495–1533、722–765） | P01 | 给出可编译的 Lean 目标类型，显式呈现给定噪声、解的相等方式、时间范围和联合极限。 | **已验收**（声明）。[解定义](WXZ/RandomField.lean) · [两条主定理的目标谓词](WXZ/Manuscript.lean) |
| P03 | 论文与 Lean 定义的对应、正式证明图锚点 | P02 | 记录作者对核心声明的量词、模型对应和共享见证的核对。冻结版本后验证 Armstrong 的正式依赖图。 | **已验收**。Xiong Wang 已就 `5db5821` 签认全部五项。八个根声明的接口与签认版本相符，正式图已通过源文复核和严格验证。[作者签认](PHASED_FORMALIZATION_PLAN.md#p03-signoff) · [依赖复核](#p03-depgraph) |

<a id="wxz-det"></a>

### 1　波核、预解式与确定性谱能量

本分支涉及时空中的物理核 $f_{n,t,x}$、按频率列表递归定义的复值函数 `orderedWave`、乘积谱测度下的 $L^2$ 等价类。D03 与 D09 已将物理核接入有限谱能量。D10 已把其 Fourier 代表送入实 Hilbert 张量空间，D12 已在该空间证明引理 4.1。二阶核谱能量发散与候选解有限能量的矛盾见非存在性工作线。

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| D01 | `four`、`mild_w`，530–554。`plan`，1065–1073 | 实线 Lebesgue 测度 | 对 $t\ge0$ 证明物理核可积，其正号、无归一化 Fourier 变换在所有实频率为 $t\,\mathrm{sinc}(t\xi)$，零频取 $t$。对 $L^1\cap L^2$ 函数证明同一约定的 Plancherel 平方范数公式，系数为 $1/(2\pi)$。 | **已验收**。[物理波核](WXZ/WaveFourier.lean) · [Plancherel](WXZ/Plancherel.lean) |
| D02 | `Lapa`，1578–1589 | D01 | 对每个 $\operatorname{Re}z>0$ 和 $\eta\in\mathbb R$ 证明阻尼乘子在正半轴绝对可积，积分等于 $(z^2+\eta^2)^{-1}$。包括 $\eta=0$ 和后续使用的 $z=1-i\omega$。 | **已验收**。`fourierPositive_waveKernel_laplace` 直接作用于物理核的 Fourier 变换。[证明](WXZ/WaveLaplace.lean) |
| D03 | `ker_w`，822–837。`four_ker`，1568–1577 | D01 | 对任意 $n\ge1$ 定义时间单纯形上的物理核。给出足够的绝对可积性以交换空间及时间积分。证明其 $n$ 维 Fourier 变换等于 $e^{ix\sum_j\xi_j}$ 乘以按正确次序传入累计频率 $\eta_j$ 的 `orderedWave`。另列 $f_0=1$、$t=0$ 的边界。 | **已验收 · V04**。`physicalOrderedKernel_eq_simplexIntegral` 将递归核与严格时间单纯形积分逐点对应，`physicalOrderedKernel_mass` 给出空间质量，`spatialFourier_physicalOrderedKernel` 给出任意阶、任意空间点的相位与反序累积频率。已核对零阶、零时间、零频及二阶特化 `orderedSpectralKernel_zero_frequency`、`orderedSpectralKernel_two`。[单纯形](WXZ/PhysicalTimeSimplex.lean) · [Fourier 公式](WXZ/PhysicalOrderedFourier.lean) · [特例](WXZ/OrderedKernelSpecializations.lean) |
| D04 | `Lapa`，1580–1589。`lem_wker` 证明，2514–2556 | D01、D02 | 固定任意长度的实频率列表，证明正半轴递归信号的 Laplace 变换等于 $z^{-1}\prod_j(z^2+\eta_j^2)^{-1}$。对 $z=1-i\omega$ 的时间 Plancherel 公式保留 $1/(2\pi)$ 及 $(1+\omega^2)^{-1}$。 | **已验收**。`orderedWave_laplace`、`orderedWave_plancherel` 覆盖递归信号。D03、D09 已将其应用于论文的全阶实际物理核。[Laplace](WXZ/OrderedKernel.lean) · [时间能量](WXZ/KernelPlancherel.lean) |
| D05 | `scalar_resolvent_bd`，2487–2512 | 实数与复数积分 | 对每个 $0\le\alpha<3$，先选定 $C_\alpha>0$，对所有实 $\omega$ 同时证明绝对可积性和带权上界 $C_\alpha(1+\omega^2)^{(\alpha-2)/2}$。 | **已验收**。已有分母精确分解及上述统一估计。[标量预解式](WXZ/ScalarResolvent.lean) |
| D06 | `inner1`，2557–2595 | D05 | 证明累计频率换元保 Lebesgue 测度。将 $a=1-2H$ 的相邻差权重展开成至多 $2^n$ 项。每坐标幂次在 $\{0,a,2a\}$ 且总和为 $an$。验证 $-1/4<H<1/2$ 时 $2a<3$，推得全部空间积分可积且至多 $C_H^n(1+\omega^2)^{-(1+2H)n/2}$。 | **已验收**。最终的 `spatial_resolvent_bound` 在 $n,\omega$ 之前选取常数。[累计换元](WXZ/CumulativeFrequency.lean) · [幂次分配](WXZ/FrequencySheets.lean) · [积分结论](WXZ/KernelWeight.lean) |
| D07 | `ker_scale`，2599–2607。`coeff_scale`，3066–3075 | D01、D03 | 对所有 $c>0$，完成 $t\mapsto ct$ 的逐频伸缩并消去平移相位。对归一化乘积谱测度换元，推出未对称及全对称能量均乘以 $t^{(2H+2)n}$。能量尚未证有限时使用非负扩展积分。 | **已验收 · V04**。`spectralMeasure_pi_map_dilate` 给出归一化乘积测度的换元。`physicalOrderedEnergy_dilate`、`physicalSymmetricEnergy_dilate` 对所有正伸缩因子和任意空间点给出有序及全对称核的扩展实能量伸缩，因子为 $c^{(2H+2)n}$。[测度换元](WXZ/SpectralDilation.lean) · [物理能量](WXZ/PhysicalSymmetricFourier.lean) |
| D08 | `sym_bd`，1592–1603。`lem_wker` 前，2446–2454 | 乘积谱测度上的 $L^2$ | 给定乘积空间的 $L^2$ 核，证明全排列平均收缩。固定最后一个积分变量时，证明前面变量的排列平均同样收缩。保留这两个不同的算子。 | **已验收**。已有 `symmetrizeKernel_norm_le`、`symmetrizeExceptLast_norm_le`。[对称化](WXZ/Symmetrization.lean) |
| D09 | `inner1` 及其后，2540–2607 | D03、D04、D06、D07 | 定义实际核的谱能量为乘积谱测度下的非负扩展积分。证明时间与频率联合可测，交换非负积分，带入 D06 并在 $\omega$ 上积分，得到阻尼时间积分上界 $C_H^n$。用 D07 的伸缩推出每个 $t>0$ 的能量有限，另证 $t=0$ 的值。 | **已验收 · V04**。`measurable_orderedSpectralKernel` 与 `orderedSpectralEnergy_damped_eq` 给出联合可测性与 Tonelli–Plancherel 恒等式，总系数为 $(2\pi)^{-(n+1)}$。`physicalOrderedEnergy_damped_bound` 和伸缩给出每个正时间的有限能量，正阶的零时间由 `physicalOrderedEnergy_time_zero` 验证。[谱积分](WXZ/OrderedSpectralEnergy.lean) · [物理核](WXZ/PhysicalKernelEnergy.lean) |
| D10 | `cov`，519–529。`four_ker`、`lem_wker`，1568–1577、2454–2470 | D03、D09。谱空间的张量积实现 | 将有限能量的核构造成 $\mathcal H^{\otimes n}$ 元素。证明该元素的谱代表确为 D03 的物理 Fourier 核，且其平方范数等于 D09 的能量。为全对称化和保留积分变量的部分对称化给出一致的代表。 | **已验收 · V05**。`physicalOrderedTensor_ae`、`physicalSymmetricTensor_ae` 将同一物理核的有序及全对称 Fourier 代表送入实张量空间。两条 `_norm_sq` 等式给出 D09 的谱能量。`symmetrizeKernel_spectralPureTensor` 用交错子集和实现极化。`physicalPartialTensor_ae` 对前 $n$ 个坐标平均并固定末坐标，`physicalPartialTensor_norm_le` 给出收缩。[实际张量与范数](WXZ/PhysicalTensorPower.lean) · [极化](WXZ/SymmetricTensorAverage.lean) · [部分对称张量](WXZ/PhysicalPartialTensor.lean) |
| D11 | `gam_low`，1611–1623。`gamma_id`，3311–3326 | Gamma 积分 | 对精确伸缩的标量质量 $m(t)=t^b m(1)$、$b>-1$，计算 $e^{-2t}$ 加权积分为 $2^{-(b+1)}\Gamma(b+1)m(1)$。另对任意 $a>0,n\ge1$ 给出 $\Gamma(an+1)\ge e^{-2n}(n!)^a$。 | **已验收**。前一式的伸缩前提是其接口。后一式为独立的不等式，不能代替锋利渐近式 `stir`。[Gamma 积分](WXZ/KernelTime.lean) |
| D12 | `lem_wker`、`unsym_resolvent_bd`、`wker_bd`，2456–2470、2594–2615 | D07–D11 | 对 $-1/4<H<1/2$、所有 $t\ge0$、$x\in\mathbb R$、$n\ge1$，先证明未对称平方范数至多 $C_H^n t^{(2H+2)n}/\Gamma((2H+2)n+1)$，再推出阶乘分母及全对称核界。常数对 $n,t,x$ 一致。 | **已验收 · V05**。`physicalTensor_gamma_factorial_bounds` 对每个 $-1/4<H<1/2$ 给出同一 $K(H)>0$，对所有 $n\ge1,t\ge0,x\in\mathbb R$ 同时控制有序实张量平方范数和全对称平方范数，给出论文的 Gamma 和阶乘分母。本地按原假设登记引理 4.1，外部 comparator 尚待核对。[引理 4.1](WXZ/PhysicalTensorPower.lean) · [论文覆盖](coverage.yaml) |
| D13 | 引理 2.5 `lem_series`（1611–1647） | log Stirling 与格点高斯极限（原文引用 Ger12 定理 1） | 对每个实数 $a>0$，给出 `stir` 和 `series-asymp` 的完整渐近等价，包括幂前因子和首项常数。 | **已验收 · V28**。对每个实数 $a>0$，`factorial_series_asymptotic` 证明原级数与论文首项之比趋于 $1$，包括 $(2\pi)^{(1-a)/2}/\sqrt a$。结合 `gamma_factorial_asymptotic`、`gamma_factorial_lower`、`factorial_series_global_bound`，引理 2.5 的两个等价式与两个全区间推论均已验证。[级数渐近](WXZ/FactorialSeriesAsymptotic.lean) · [Gamma 渐近](WXZ/GammaAsymptotic.lean) |

<a id="wxz-space"></a>

### 2　谱空间、Wiener–Itô 混沌及解定义

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| S01 | `cov`, `four`, `ss_FGF`（520–532，1082–1111） | 给定论文的空间等距高斯场 | 对任意 $H<1/2$，以实 Schwartz 函数的正号角频率 Fourier 像的实线性张成闭包实现噪声 Hilbert 空间。证明检验函数的协方差和平方范数对应谱密度 $(2\pi)^{-1}\lvert\xi\rvert^{1-2H}$。 | **已验收**。以给定噪声为模型数据，`spectralSpace_norm_sq`、`SpatialGaussianField.test_covariance` 保留归一化。[谱空间与噪声](WXZ/RandomField.lean#L141) |
| S02 | `def_sol`, `mild_w`（542–554，1495–1533） | S01 | 编码正时间窗内的联合可测与噪声可测代表、局部矩形 $L^2$ 界、初位移、Schwartz 测试的零初速度、先作物理时间卷积再取散度、逐点 $L^2$ 温和等式及逐点唯一性的比较关系。 | **已验收（定义）**。`IsSkorokhodSolutionOn`、`EqualOnHorizon` 和缩短时间窗引理已实现。空间 Fourier 代表明确要求几乎处处空间可积、并与每个空间截面的 $L^2$ 类相符。解的构造见 S10–S14。[解谓词](WXZ/RandomField.lean#L326) |
| S03 | `ss_chaos_sol`, 散度与多项式对偶（1443–1470，1480–1493） | S01 | 在噪声可测的 $L^2$ 子空间中证明高斯多项式全性。以所有柱多项式的分部积分公式构造闭的部分线性散度算子，并证明其图唯一。 | **已验收**。`polynomial_totality` 和 `divergence` 给出特定高斯场上的算子。与齐次混沌系数逐项作用的等价性列于 S05。[多项式全性](WXZ/GaussianTotality.lean#L207) · [闭散度构造](WXZ/GaussianTotality.lean#L218) · [图的闭性](WXZ/GaussianCore.lean#L134) |
| S04 | `iso`, Wiener–Itô 唯一展开（1443–1470） | S01、S03 | 从给定 $W$ 构造每个对称阶 $I_n$，证明 $E[I_m(f)I_n(g)]=0$（不同阶）及同阶的 $n!$ 等距关系，并证明像的正交直和张成 $L^2(\sigma(W))$。包含零阶常数与 Hilbert 值版本。 | **已验收 · V06**。标量 $L^2(\sigma(W))$ 的正交展开保留原噪声、低阶积分与 $n!$ 归一化。对任意实 Hilbert 值噪声可测变量，`vectorHomogeneousChaos_isHilbertSum` 给出全空间的正交直和。特别在 $L^2(\sigma(W);\mathcal H)$ 中，`vectorSpectralEquiv` 将各阶与前 $n$ 坐标对称、末坐标自由的实谱张量等距对应。`vectorSpectralCoefficient_expansion` 重建原变量，`vectorSpectralCoefficient_of_hasSum` 确定任意收敛展开的系数。其平方范数满足 $\lVert X\rVert^2=\sum_n n!\lVert f_n\rVert^2$。[标量展开](WXZ/WienerItoDecomposition.lean) · [低阶兼容](WXZ/SpectralWienerItoLowOrder.lean) · [向量正交直和](WXZ/HilbertChaos.lean) · [实际张量系数](WXZ/VectorSpectralIntegral.lean) · [系数唯一性](WXZ/VectorChaosPairing.lean) |
| S05 | `div`, `sym_bd`（1480–1493，1592–1602，2449–2454） | S03、S04 | 对 $v\in L^2(\Omega;\mathcal H)$ 的实际混沌系数证明 $v\in\mathrm{Dom}(\delta)$ 当且仅当提升一阶并完全对称化后的级数在 $L^2$ 收敛。证明其和等于 S03 构造的散度。 | **已验收 · V06**。`GaussianDivergence.domain_iff_chaosSummable` 证明噪声可测的 $v\in L^2(\Omega;\mathcal H)$ 属于给定散度的定义域，当且仅当其向量系数保留的末变量参与全对称化后，升一阶的标量 Wiener–Itô 级数在 $L^2$ 中可和。`graph_iff_chaosSeries` 证明级数的和就是 $\delta(v)$。[张量系数](WXZ/VectorSpectralIntegral.lean) · [散度定义域和值](WXZ/ChaosDivergenceCriterion.lean) |
| S06 | `chaos_hyp`（1470–1478） | S04 | 对所有有限实数 $p\ge2$ 及每阶对称核证明 $\lVert I_n(f)\rVert_p\le(p-1)^{n/2}\sqrt{n!}\lVert f\rVert$。若先引用 Nourdin–Peccati，明确登记未消去的输入。 | **已验收 · V08**。对给定噪声的每个对称实张量、每个阶数 $n$ 和每个有限实数 $p\ge2$，`spectralWienerIto_hypercontractivity` 同时给出 $I_n(f)\in L^p$ 和 $\lVert I_n(f)\rVert_p\le(p-1)^{n/2}\sqrt{n!}\,\lVert f\rVert$。`standardMehlerL2Bound_critical` 在每个有限维标准高斯空间证明精确临界收缩，保留 $p=2$ 端点。有限 Wick 和的估计在各阶闭包中保留同一常数。标准高斯收缩使用固定提交的 MarkovSemigroups 移植。[标准高斯收缩及全阶结论](WXZ/StandardMehlerBound.lean) · [有限维转移](WXZ/FiniteMehlerCoordinates.lean) · [稠密延拓](WXZ/ChaosHypercontractiveExtension.lean) · [上游版本和本地调整](third-party/markov-semigroups/PORTING.md) |
| S07 | 谱对偶 `Hast`、`id_lap-phi-psi`（1112–1155） | S01、D01 | 在论文的加权对偶空间上证明分数 Laplacian 与谱对偶的配对恒等式，并验证后续极化、变分中使用的测试类在相应空间稠密。 | **已验收 · V07**。在 $H<1/2$，`dualSpectralToFunctional` 将权重 $\lvert\xi\rvert^{2H-1}/(2\pi)$ 的实 Hermitian 空间等距识别为连续实对偶。乘子 $\lvert\xi\rvert^{2H-1}$ 及逆乘子、无权 Fourier 配对、物理 $L^2$ 代表下的 $\int V\phi$ 和离零实 Schwartz 测试的稠密性均已证明。$0<H<1/2$ 时所有 Schwartz 测试均具有有限对偶范数，$H\le0$ 时连续的可容许频谱在零点消失。[乘子及对偶](WXZ/WeightedSpectralDuality.lean#L216) · [离零测试类](WXZ/WeightedSpectralDuality.lean#L434) · [两种配对](WXZ/WeightedSpectralDuality.lean#L536) |
| S08 | 定义 2.3 `def_sol` 的模型对应（1495–1533） | S02、S05 | 证明本地的 Fourier 代表要求与论文卷积实现等价，并将本地闭散度与论文的级数作用对应。 | **已验收 · V07**。对任一局部场和每个内部 $t>0,x$，联合可测性、局部矩形 $L^2$ 界与每个 $y$ 的时间 Bochner 可积性给出有限波锥上的空间可积控制。`representsConvolution_iff_bochnerFourier` 对任意谱向量 $v$ 证明两种代表等价。物理样本代表在每个 $y$ 上 $P$-几乎处处相符。联合频谱代表 $B(\omega,\xi)$ 在谱测度几乎每个 $\xi$ 上代表空间 Bochner Fourier 变换，并在 $P$-几乎每个 $\omega$ 上代表 $v(\omega)$。在 $H<1/2$，`mild_iff_bochner_chaos` 将本地散度域及温和等式等价为该 Fourier 条件及升阶混沌级数的收敛和值。P03 单独记录作者核对。[论文定义](../WXZ26_HAM_main.tex#L1495) · [解及代表的量词](WXZ/RandomField.lean#L292) · [Bochner 对应与温和等式](WXZ/BochnerPhysicalConvolution.lean) |

<a id="wxz-negative"></a>

### 3A　局部不存在性与二阶混沌

目标是在 $H\leq-1/4$ 时，对每个正时限 $T\in(0,\infty]$ 排除定义 2.3 中的解。只须选定 $x=0$ 和一个 $0<t<T$，因此这条证明路径不依赖全阶混沌完备性。下表的 $S_t$ 指 `SecondChaos.symmetricCoefficient t`，$\mu_H(d\xi)=\lvert\xi\rvert^{1-2H}d\xi/(2\pi)$。

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| N01 | `cov` 522。`def_sol` 1495–1533。`div` 1486 | S01、S02。给定候选解 | 由温和方程导出均值为 1，以及零、一、二次测试恒等式。二次测试减去协方差，得到混合 Wick 乘积。 | **已验收**。对任意满足定义的候选解成立，两个方向可以不同。[解的混合 Wick 测试恒等式](WXZ/SolutionTests.lean#L76) |
| N02 | `ker_w` 828。`id_lap-phi-psi` 1148。`prop_chaos` 的递推 2764–2808 | N01 | 对物理卷积验证加权 Fubini 交换。从一阶测试得到三角核和带平移相位的一阶谱乘子。二阶测试等于两个有序确定性配对的和。 | **已验收**。可逐次追踪空间积分、时间积分和期望。[加权 Fubini](WXZ/ConvolutionFubini.lean#L84)、[两项确定性配对](WXZ/SpectralPairing.lean#L166)、[一阶乘子](WXZ/SecondWaveTransform.lean#L86) |
| N03 | `four_ker` 1569。`phi` 2374–2395 | 波核 Fourier 公式、二次时间单形 | 在 $x=0$ 把物理二阶核的有序 Fourier 变换化成 $K_t(a,a+b)$，并证明交换 $a,b$ 后取平均等于 $S_t(a,b)$。零频处沿用 sinc 定义，非零频率才使用商式。 | **已验收**。此处给出对称系数里的 $1/2$。[物理核变换及对称化](WXZ/SecondWaveTransform.lean#L104)、[非零频率的商式](WXZ/SecondChaos.lean#L228) |
| N04 | `iso` 1450。`prop_chaos` 的必要性 2764–2821 | N01–N03 | 对任意实 Schwartz 函数 `φ, ψ` 证明，候选解在 $(t,0)$ 对 Wick 对的期望等于 $2\int\mathrm{Re}(\widehat\phi(a)\widehat\psi(b))S_t(a,b)\,d\mu_H(a)d\mu_H(b)$。 | **已验收**。`secondWick_schwartz_kernel` 已识别这个明确的系数。适用于全部 $H<1/2$。[最新核配对定理](WXZ/WaveSpectralTests.lean#L360) |
| N05 | `iso` 1450。`cond_w` 851。核识别 2809–2821 | N04 | 对每个给定的有限正交归一 Wick 测试族，证明谱配对平方和 $≤\Vert u(t,0)-1\Vert _2^2$。记录一阶 Schwartz 测试在噪声 Hilbert 空间中生成稠密实线性包。 | **已验收**（给定正交归一族的界）。Bessel 上界显式要求 `ho : Orthonormal ...`，已有稠密性恰是一阶闭线性包。二者均已验证。[有限能量上界与一阶稠密性](WXZ/WaveSpectralTests.lean#L386) |
| N06 | `phi` 2396–2441 | N03、谱协方差权重 | 在 $a>4/t,\ 1/(2t)<b\leq1/t$ 上证明两项同号且 $K_t(a,b)\geq t^2/(4\pi a^2)$。由尾积分 $\int_{4/t}^\infty a^{-2-4H}da$ 得到原频率变量下 $S_t^2$ 的加权积分等于 $+\infty$。 | **已验收**。原坐标公式包含两个 $1/(2\pi)$ 因子，已覆盖 $H=-1/4$ 的 $a^{-1}$ 尾部。[条带下界](WXZ/SecondChaos.lean#L55)、[临界尾积分](WXZ/SecondChaos.lean#L115)、[原频率能量](WXZ/SecondChaos.lean#L257) |
| N07 | `iso` 1450。`cond_w` 851。必要性起点 2764–2787 | S01、N01 的 Wick 对 | 在实际噪声 $W$ 上证明两组 Wick 对的内积等于两种交叉配对之和。将 $h\odot k\mapsto W(h)W(k)-\langle h,k\rangle$ 连续延拓到二阶对称 Hilbert 张量空间，得到 $\Vert I_2(f)\Vert _2^2=2\Vert f\Vert ^2$。 | **已验收 · V02**。从给定噪声的 Gaussian 矩母函数求出四阶矩并极化，证明 Wick 对的两个交叉配对。有限张量和上的范数恒等式消去表示的选择，再连续延拓至对称张量平方的完备化。单位方向的对角 Wick 对平方范数为 2，正交单位方向为 1。[混合内积](WXZ/WickFourthMoment.lean#L103) · [张量生成元](WXZ/SecondWickIsometry.lean#L151) · [全空间范数公式](WXZ/SecondWickIsometry.lean#L155) |
| N08 | `id_lap-phi-psi` 1148。`prop_chaos` 的极化与频域识别 2809–2821 | N04、N05、N07 | 将候选解的二阶投影表示成对称谱 $L^2(\mu_H\otimes\mu_H)$ 元素，利用实 Schwartz 乘积测试、极化及局部化，证明其代表几乎处处等于 $S_t$。推出 $2\int \lvert S_t\rvert^2d(\mu_H\otimes\mu_H)\leq\Vert u(t,0)-1\Vert _2^2$。 | **已验收 · V03**。二阶积分的半伴随从候选解提取有限能量张量。乘积谱空间中的同一代表满足全部 Schwartz 配对。Hermitian 测试的极化和逐坐标的光滑紧支撑测试识别其显式实代表，递增方框耗尽频域。只需显式核局部可积。已导出含因子 2 的能量界。[同一代表与测试公式](WXZ/SecondSpectralIdentification.lean#L159) · [能量界](WXZ/SecondSpectralIdentification.lean#L176) |
| N09 | `thm_ham` 722–726。不存在性结论 2434–2443 | N06、N08 | 用乘积带密度测度改写 N08 的能量积分，使其与 N06 的 Lebesgue 加权积分完全一致。对任意正 $T$ 取一个有限正 $t$ 满足 `ENNReal.ofReal t < T`，包括 $T=\infty$，从有限能量与无穷能量的矛盾推出 `¬ IsSkorokhodSolutionOn T W δ u`。 | **已验收 · V03**。在噪声的乘积谱测度下，显式二阶核的非负平方积分等于无穷。N08 给出同一函数的平方可积代表，两者矛盾。最终定理适用于任意给定的 $W,\delta,u$ 和任意 $T>0$，含 $H=-1/4$ 和 $T=\infty$。[谱能量发散](WXZ/SecondEnergyObstruction.lean#L13) · [局部非存在性定理](WXZ/SecondSpectralIdentification.lean#L189) |

<a id="wxz-construct"></a>

### 3B　全阶识别、构造与主定理

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| S09 | `prop_chaos` 必要性及唯一性（2764–2821） | S02、S04、N09、S11–S13、全局解与逐点唯一性 | 对每阶识别实际系数为论文的对称物理核。导出精确二阶矩、`cond_w` 和解在每个 $(t,x)$ 的 $L^2$ 唯一性。 | **已验收 · V07**。对同一给定噪声上的任意局部解，先用 `equalOnHorizon` 与显式全局解的限制逐点比较，再由 Wiener–Itô 展开唯一性识别每阶系数为显式对称物理核。`physicalChaosCharacterization` 给出其严格阈值、每个内部时空点的正阶 $L^2$ 展开、系数唯一性与包含常数 $1$ 的实际二阶矩。[逐点唯一性](WXZ/WickDirectionalDuality.lean) · [任意解的系数与二阶矩](WXZ/ChaosSolvabilityCriterion.lean) |
| S10 | `chaos-u`, `cond_w`, `ham_tail`, `ham_up`（819–836，2632–2669） | S04、S06、D12、`lem_series` | 构造实际随机场截断和在每个有限时间条带、全空间、所有有限实数 $p\ge2$ 下一致的 $L^p$ 极限，并得 `ham_up` 的 $p,t$ 指数及 $p=2$ 的加权平方和。 | **已验收 · V08**。每个有限实数 $p\ge2$ 上，`physicalChaos_uniform_Lp` 证明实际 Wiener–Itô 部分和在 $[0,T]\times\mathbb R$ 一致收敛到同一物理场。尾和由只含 $H$ 的确定性常数、$\sqrt{p-1}\,t^{H+1}$ 和 $(n!)^{H+1/2}$ 控制。`physicalLp_hasSum` 将每个内部时空点的展开传给任一局部解；$p=2$ 的 Parseval 公式已在 S15 验收。[阶乘控制与样本识别](WXZ/PhysicalLpChaosSeries.lean) · [全实阶一致收敛及尾界](WXZ/GlobalMomentBounds.lean) |
| S11 | `def_sol` 可测性与局部有界性（1495–1499，2668–2684） | D12、S10、`ker_scale` | 推出候选级数的 $L^2$ 联合连续性，选择联合可测且每点噪声可测的版本，核对所有有限矩形上的有界性。 | **已验收 · V06**。`continuous_physicalChaosCandidate` 给出非负时间与空间参数到 $L^2(\Omega)$ 的联合连续性。`physicalCandidateField_value` 将同一级数识别为所选场的 $L^2$ 值。该场的样本关于 $(t,x,\omega)$ 联合可测，每个固定 $(t,x)$ 的截面对 $\sigma(W)$ 可测。有限时间条带上的界对全部 $x$ 一致。[参数连续性](WXZ/PhysicalChaosContinuity.lean) · [联合代表、逐点可测与条带上界](WXZ/PhysicalCandidateField.lean) |
| S12 | `init_pos`, `init_vel`（1501–1513，2686–2707） | S04、D03、D10、D12、S10、S11 | 初值等于 $1$ 且逐点 $L^2$ 收敛至 $1$。证明与实 Schwartz 函数的 Bochner 配对可积并在除以 $t$ 后趋零。分别控制配对的一阶项和高阶余项，覆盖 $-1/4<H\le0$。 | **已验收 · V06**。同一 `physicalCandidateField` 满足 $u(0,x)=1$ 及逐点 $L^2$ 右极限。每个实 Schwartz 函数 $\varphi$ 的空间配对 Bochner 可积。一阶配对为 $O(t^2)$，二阶以上尾部除以 $t$ 后趋零。`physicalCandidateField_initial_velocity` 据此证明完整配对除以 $t$ 后在 $L^2$ 中趋零，覆盖整个 $-1/4<H<1/2$。[初值、尾部与 Fourier 核](WXZ/PhysicalInitialTrace.lean) · [一阶估计与完整弱初速度](WXZ/PhysicalInitialVelocity.lean) |
| S13 | `conv_sum`, `div`, `mild_w`（1515–1529，2710–2751） | S03–S05、D03、D10、D12、S10、S11 | 先对候选场作 Bochner 时间卷积。保留最后一个空间坐标证明卷积截断在 $L^2(\Omega;\mathcal H)$ 收敛，从物理 $L^1$ 与有界频段上的极限识别其 Fourier 代表，最后用散度闭性获得温和等式。 | **已验收 · V07**。对每个固定 $(t,x)$，同一时间 Bochner 卷积有联合可测的样本代表，且对每个 $y$ 逐截面相符。`physicalCandidateField_convolution_fourier` 由全部 Wick 配对及可数分离族证明，对 $P$-几乎处处的 $\omega$、谱测度几乎处处的 $\xi$，其 Fourier 变换就是向量混沌的谱代表。该向量属于同一噪声的散度域，散度等于 $u(t,x)-1$，给出温和方程。[物理卷积](WXZ/PhysicalConvolutionKernels.lean) · [Wick 分离](WXZ/ConvolutionFourierUniqueness.lean) · [Fourier 识别与全局解](WXZ/GlobalSolvability.lean) · [散度值](WXZ/PhysicalChaosDivergence.lean) |
| S14 | `prop_ham_up`（2632–2644，2646–2752） | S09、S10–S13 | 当 $-1/4<H<1/2$ 时组装唯一全局解，同时导出点态 `cond_w` 和所有有限 $p\ge2$ 的矩界。构造仅使用 S09 的任意解系数识别来取得唯一性。 | **已验收 · V08**。在 $-1/4<H<1/2$，`physicalRoughMomentProposition` 为每个给定噪声构造唯一全局物理解，验证正阶核能量和有限。对每个有限实数 $p\ge2$、$t\ge0$ 和 $x$，实际样本属于 $L^p$，且 $\lVert u(t,x)\rVert_p\le C_H\exp(C_H t_{p,H})$。同一个正数 $C_H$ 先于概率空间、噪声及 $p,t,x$ 选取。`physicalRoughMomentBound_all_solutions` 将界传给每个局部解的内部时空点。[精确时间与矩阶标度](WXZ/PhysicalRoughMomentBound.lean) · [命题 4.2 及任意解上界](WXZ/GlobalMomentBounds.lean) |
| S15 | `prop_chaos` 双向判据（847–864，2754–2821） | N06、S09、S13 和正向全局解 | 对任意 $0<T\le\infty$ 证明可解当且仅当每个时空点的加权核级数有限。充分性先取二阶项推出 $H>-1/4$，再限制已构造的全局解。给出展开、二阶矩和唯一性。 | **已验收 · V07**。对 $H<1/2$、任意给定噪声及每个 $0<T\le\infty$，`physicalChaosCharacterization` 给出局部解存在当且仅当正阶和 $\sum_{n\ge1} n!\,\lVert\widetilde f_{n,t,x}\rVert^2$ 对所有 $t<T,x$ 有限。能量取扩展非负实数，在排除阈值及以下参数前也有定义。充分方向由二阶发散排除 $H\le-1/4$，再限制正向全局解。任意解满足逐点唯一性、全阶识别、正阶展开及含零阶项的二阶矩公式。[二阶能量](WXZ/PhysicalSecondEnergyCriterion.lean) · [混沌判据及其结论](WXZ/ChaosSolvabilityCriterion.lean) |
| S16 | `thm_ham`（722–726，2439–2442，2847–2850） | S03、N09、S09 的唯一性及正向全局存在。论文对应见 S08 | 证明 `OptimalSolvability W`。固定任意给定噪声，在全部 $H<1/2$ 下用同一散度得全局唯一解当且仅当 $H>-1/4$。不可解侧排除每个非零局部时间窗。 | **已验收 · V07**。`optimalSolvability` 对每个给定噪声 $W$ 取其闭散度。在 $-1/4<H<1/2$，显式物理混沌场为全局解，任意两解在共同时间窗内逐点 $L^2$ 相等。在 $H\le-1/4$，二阶核能量排除任意 $0<T\le\infty$ 上的局部解，包含临界点。该定理的量词采用 S02 的解定义。[阈值定理](WXZ/GlobalSolvability.lean#L75) · [唯一性](WXZ/WickDirectionalDuality.lean) · [非存在性](WXZ/SecondSpectralIdentification.lean#L189) |

<a id="wxz-lower"></a>

### 4A　变分问题与矩下界

表中 $S=t_{p,H}$、$G=\mathsf G_H$、$K=\mathsf K_H$，区间为 $-1/4<H<1/2$。前置栏中的 TeX 标签可定位到确定性估计、混沌或解构造分支。

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| M01 | `G_H, lem_prod, M_exp`，758–762、1165–1274 | 谱空间、Plancherel、弱导数 | 对每个实 $g\in W^{1,2}$ 证明 $g^2$ 的谱代表及乘积范数估计，推出 $0<G<\infty$，并证明每个 $\kappa>0$ 的变分值为 $\kappa^{2/(1+H)}G$。 | **已验收 · V10**。在 $-1/4<H<1/2$，对每个实 $W^{1,2}(\mathbb R)$ 剖面 $g$，包括零剖面，`weakProfile_product_bound` 构造 $g^2$ 的正号 Fourier 谱代表，证明 $\lVert g^2\rVert_{\mathcal H}\le 4\lVert g\rVert_2^{1+H}\lVert g'\rVert_2^{1-H}$。弱导数的光滑逼近、平方的乘积法则和 Fourier 导数乘子共同给出证明。`variationalConstant_positive_scaling` 证明单位剖面上的上确界 $0<\mathsf G_H<\infty$，满足论文的 `IsVariationalConstant`，且每个 $\kappa>0$ 都有 $\mathsf G_H(\kappa)=\kappa^{2/(1+H)}\mathsf G_H$。[弱剖面逼近](WXZ/WeakProfileDensity.lean) · [平方的弱导数](WXZ/WeakProfileSquare.lean) · [上确界与伸缩](WXZ/VariationalSupremum.lean) · [引理 2.1](WXZ/VariationalProfileTheorem.lean) |
| M02 | `spec_val, spec_bot, wave_grow`，1275–1439 | 一维波核、Picard 迭代、Schrödinger 谱理论 | 对实 Schwartz 势且 $\Lambda(V)>0$，构造确定性波，取得正、可积且导数衰减的基态，导出 $F''=\Lambda(V)F$ 和 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。 | **已验收 · V11**。对实 Schwartz 势 $V$，$\Lambda(V)>0$ 保证存在单位 $H^1$ 极大化者。对绝对值剖面再用 Euler–Lagrange 方程，得到 $C^2\cap L^2$ 的非负本征函数。二阶常微分方程的初值唯一性给出逐点严格正性。该基态及其导数的指数衰减允许在全线上分部积分。实际 Picard 解具有经典导数及条带界，用基态测试得 $F^{\prime\prime}=\Lambda(V)F$。`potentialWaveGrowth` 对每个 $t\ge0$ 给出 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。这条变分证明只使用 `spec_val`，论文另述的自伴算子全谱恒等式 `spec_bot` 尚无独立 Lean 声明。[极大化者](WXZ/PotentialMaximizer.lean) · [正基态](WXZ/PotentialEigenfunction.lean) · [导数及衰减](WXZ/GroundStateDecay.lean) · [实际波的正则性](WXZ/PotentialClassical.lean) · [引理 2.2](WXZ/PotentialMomentLower.lean) |
| M03 | `chaos-z, exp_norm, S_trans, lem_prof`，2899–2996 | M02、谱对偶、全阶混沌等距、势与确定性波的平移 | 对有限对偶范数的实 Schwartz 势证明 Wick 指数的全阶展开，逐项匹配 Picard 系数，再经 Hölder 与伸缩得到 $\log\lVert u(t,x)\rVert_p\ge S(\sqrt{\Lambda(V)}-\lVert V\rVert_{\mathcal H^*}^2/2)-\log2$。在 $H\le0$ 时处理势的零平均及变号。 | **已验收 · V11**。在 $-1/4<H<1/2$，对每个可容许实 Schwartz 势，`SchwartzPotentialRep.inner_diagonal_eq_potentialPicardTerm` 逐阶识别对角张量配对与 Picard 系数；求和得到 $\mathbb E[u(t,x)Z_V]=w_V(t,x)$。平移势、Hölder、伸缩与引理 2.2 给出固定势下界。`IsSkorokhodSolutionOn.fixedPotential_log_lower` 对每个 $\Lambda(V)>0$、有限实数 $p\ge2$、内部 $t>0$ 及指定 $x$，给出 $\log\lVert u(t,x)\rVert_p\ge t_{p,H}(\sqrt{\Lambda(V)}-\lVert V\rVert_{\mathcal H^*}^2/2)-\log 2$。对 $H\le0$，已验证可容许势的空间积分为零且非零势同时取正负值。[Fourier 反演](WXZ/SchwartzPotentialPhase.lean) · [逐阶配对与求和](WXZ/PhysicalPotentialPairing.lean) · [引理 5.2](WXZ/PotentialMomentLower.lean) · [零平均与变号](WXZ/PotentialSign.lean) |
| M04 | `dual_id, common_C`，3000–3041 | M01、谱对偶及稠密性 | 在固定对偶范数球面上证明 $\sup_V\int Vg^2=\sqrt\kappa\lVert g^2\rVert_{\mathcal H}$，交换上确界并保留 $\Lambda(V)>0$ 的限制，最后得到 $K$。 | **已验收 · V10**。对平方剖面的实际 Fourier 谱代表，已将谱对偶配对识别为 $\int Vg^2$。在每个 $\kappa>0$ 的精确对偶范数球面上，`potentialSpherePairings_isLUB` 得到 $\sqrt\kappa\lVert g^2\rVert_{\mathcal H}$。交换实 Schwartz 势与单位弱导数剖面的上确界，`potentialSphereValues_isLUB` 给出 $\sup_V\Lambda(V)=\kappa^{1/(1+H)}\mathsf G_H$。`common_C` 在 $\Lambda(V)>0$ 的势上完成半径优化，得到 $\sup_V(\sqrt{\Lambda(V)}-\lVert V\rVert_{\mathcal H^*}^2/2)=\mathsf K_H$，其中 $\mathsf G_H$ 取 M01 构造的同一个数。[实际平方剖面配对](WXZ/SquaredProfilePairing.lean) · [精确球面](WXZ/PotentialSphere.lean) · [引理 5.3](WXZ/PotentialOptimization.lean) |
| M05 | `prof_bd, mom_bounds` 下界，3043–3047 | M03、M04、初值 | 对每个实 $p\ge2$、每个 $t\ge0,x\in\mathbb R$，得到 $\lVert u(t,x)\rVert_p\ge\tfrac12 e^{KS}$。$t=0$ 使用实际解的初值。 | **已验收 · V11**。`physicalMoment_sharp_lower` 将引理 5.2 的固定势下界对 M04 中同一组可容许势取上确界。对每个实 $p\ge2$、$t\ge0$ 和每个 $x$，实际场满足 $\lVert u(t,x)\rVert_p\ge\tfrac12\exp(\mathsf K_H t_{p,H})$。在 $t=0$ 直接使用实际场的初位移。`IsSkorokhodSolutionOn.sharpMoment_lower` 将此界传给每个局部解的内部时刻。[命题 5.1 下界](WXZ/PotentialMomentLower.lean) · [变分系数](WXZ/PotentialOptimization.lean) |

<a id="wxz-upper"></a>

### 4B　Brownian 占用测度与矩上界

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| M06 | `def_fLt, def_YR, def_XR`，1652–1730、1783–1811 | Brownian 路径、占用测度、独立指数时钟 | 在同一概率空间构造两条独立标准 Brownian 路径和一对独立 Exp(1) 时钟，时钟与路径独立。实现两路径截断量 $Y_R$、单路径量 $X_R$ 及对称截断所得的实值性。 | **已验收 · V12**。两条连续标准 Brownian 路径与两个单位指数时钟已在同一概率空间构造，四者联合独立。双路径截断实值，单路径截断非负，两者对路径样本、带宽和终止时间联合可测。`clock_survival` 给出非负时间的生存概率。[概率模型](WXZ/BrownianModel.lean) · [时钟](WXZ/BrownianTimeGaps.lean) |
| M07 | `lem_tail_Y, ieq_tail_Y, exp33`，1820–1844、1923–2111 | M06、Brownian 增量特征函数、时间单纯形排列 | 对所有正偶数 $n$ 得到尾差界 $C^n(n!)^2 R^{-(2H+1/2)n}$，建立固定时间及随机时钟的 $L^2$ 极限、联合可测版本及 $Y(\tau,\tau')=\mathbf Y$ 几乎必然，推出尾差指数可积性。 | **已验收 · V15**。对每个确定的 $s,t\ge0$，二阶截断误差至多为停时误差的 $e^{s+t}$ 倍。实半径截断在 $L^2$ 中收敛。同一列半径给出联合可测的 $Y(s,t)$，并且 $Y(\tau,\tau')=\mathbf Y$ 几乎必然。结合 V14 的所有正偶数阶的尾差矩界与平方根指数界，引理 3.3 已验收。[二阶比较](WXZ/FixedInteractionMoments.lean) · [联合可测版本](WXZ/FixedInteractionLimit.lean) · [指数界](WXZ/BrownianStoppedExponential.lean) |
| M08 | `eq_Y-moment, def_Dn`，2254–2287 | M06、M07 | 对每个整数 $n\ge1$，将截断量的有符号矩转成非负 Fourier 排列积分，取极限并作 $\xi=\sqrt2\eta$ 换元，证明 $\mathbb E[\mathbf Y^n]=(2^{-H}/\pi)^n F_n$。 | **已验收 · V16**。对每个整数 $n\ge1$，停时截断量的有符号矩沿实半径收敛，频率侧的非负积分有限。换元 $\xi=\sqrt2\,\eta$ 给出 $\mathbb E[\mathbf Y^n]=(2^{-H}/\pi)^n F_n(0)$，含奇数阶。[有符号矩收敛](WXZ/StoppedMomentConvergence.lean) · [全频矩及常数](WXZ/FullBrownianMoments.lean) |
| M09 | `lem_band, band_lap, band_kill`，1845–1865、2113–2253 | M01、M06、MV16 平移轨道紧化及占用测度 LDP、DZ10 的 Varadhan 引理 | 对每个截断半径证明截断泛函在紧化空间上的有界连续性，得到固定时间的精确速率上界，并在随机时钟处对 $0<\lambda<\lambda_*/2$ 证明指数可积。 | **已验收 · V25**。每个坐标闭包点已构造出总质量至多 1 的可数轨道族。实际 Brownian 路径的闭超水平集估计给出引理 3.4 的扩展实数 limsup 和独立指数时钟处的严格次临界界。[轨道分解](WXZ/OccupationOrbitExtraction.lean) · [引理 3.4](WXZ/ExactSolutionMoments.lean) |
| M10 | `prop_exp, ieq_exp`，1732–1747、1879–1921 | M07、M09 | 对模型实际构造的 $\mathbf Y$ 和每一个 $0<\lambda<(2/G)^{(1+H)/2}$ 证明 $\mathbb E e^{\lambda\sqrt{\lvert\mathbf Y\rvert}}<\infty$。 | **已验收 · V25**。`stopped_subcritical_integrability` 在实际两路径、两时钟上证明全部严格次临界参数的全频平方根指数可积性。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |
| M11 | `freq_def, lem_tail, freq_int`，3102–3142、3203–3309 | Fourier 核、复预解式、M08 | 按排列首坐标分组，比较两个平移的实预解式乘积，证明 $\int F_n(\omega)/(1+\omega^2)\,d\omega\le C_H n^{3/2-H}F_n(0)$ 并识别 $F_n(0)=(2^H\pi)^n\mathbb E[\mathbf Y^n]$。 | **已验收 · V16**。对 $-1/4<H<1/2$，按首坐标分组控制复排列和的交叉项。时间频率积分有限，且至多为 $C_H n^{3/2-H}(2^H\pi)^n\mathbb E[\mathbf Y^n]$，同一正数 $C_H$ 适用于所有 $n\ge1$。引理 5.5 按原假设成立。[空间频率比较](WXZ/WeightedFrequencyGroups.lean) · [引理 5.5](WXZ/FrequencyMomentComparison.lean) |
| M12 | `coeff_scale, lem_brown, gamma_id`，3066–3075、3144–3155、3311–3347 | M08、M11、对称核、时间 Plancherel、Gamma/Stirling | 得到时间一的实际对称核平方范数上界 `brown_bd`，保留 $n^2/(n!)^{2H+4}$、$[2^{H-1}/(1+H)^{2+2H}]^n$ 和有符号矩。尺度恒等式对任意 $t>0,n\ge0$ 成立。 | **已验收 · V17**。对 $-1/4<H<1/2$ 和所有整数 $n\ge1$，引理 5.6 已在实际单位时间对称张量与同一个停时相互作用上证明。平方前取排列平均，做时间 Plancherel 并对谱测度积分，再用单侧 Gamma 比较，保留论文的 $n^2$、$(n!)^{2H+4}$ 与指数底数。[Gamma 恒等式](WXZ/SymmetricFrequencyEnergy.lean) · [引理 5.6](WXZ/PhysicalBrownianComparison.lean) |
| M13 | `claim, ieq_claim`，3056–3064、3157–3195 | M01、M10、M12 | 对每个 $\delta>0$ 得到时间一实际对称核的 带任意小速率余量的精确系数界，用同一个常数控制所有 $n\ge0$。 | **已验收 · V25**。`sharp_unit_kernel_bound` 对每个正余量以同一常数控制所有阶数，包括零阶。命题 3.2 和引理 5.6 已提供其两项输入。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |
| M14 | `series-asymp, coeff_scale, mom_bounds` 上界，1611–1647、3066–3099 | M12、M13、解的混沌表示、实阶超压缩 | 对任意 $\varepsilon>0$，从时间一核界和 $(p-1)^{n/2}$ 得到 $\lVert u(t,x)\rVert_p\le C_{H,\varepsilon}e^{(K+\varepsilon)S}$。可在所需的上界处直接用带任意小余量的阶乘幂级数估计。 | **已验收 · V25**。`sharp_solution_moment_bounds` 的上界对给定噪声的每个全局解成立，常数对实阶数、时间和空间位置一致。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |

<a id="wxz-limits"></a>

### 4C　双边矩界、联合极限及推论

| ID | 论文源点（标签、TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| M15 | `prop_mom, mom_bounds`，2873–2894、3043–3099 | M05、M14 | 在同一实际解和同一变分 $G,K$ 上合并上下界。对所有 $p\ge2,t\ge0,x$ 共用 $C_{H,\varepsilon}\ge1$。 | **已验收 · V25**。`sharp_solution_moment_bounds` 给出命题 5.1 的双边矩界，下界保留因子 1/2，上界允许任意正余量。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |
| M16 | `thm_mom, tpHK, joint_lim`，738–765、2873–2894 | M01、M15、`prop_ham_up` | 对每个 $x$ 证明所有实 $p\ge2$、$t\ge0$ 的可积性，并在 $S\to\infty$ 的联合滤子上得到极限 $K$。$G$ 由论文的单位 Sobolev 剖面变分式给出。 | **已验收 · V25**。`momentTheoremFor` 在给定噪声上证明全部全局解的有限矩与精确联合极限。`physical_solution_exact_moments` 应用于已构造的解。`leadingConstant_eq_paper` 核对原文常数。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |
| M17 | `cor_mom`，767–791 | M16 | 对固定实数 $p\ge2$ 和固定正时间 $t$ 分别给出两个极限，保留相应系数 $K(p-1)^{1/(2H+1)}$ 和 $K t^{(2H+2)/(2H+1)}$。 | **已验收 · V25**。`solution_moment_corollary` 对同一全局解给出固定实阶数和固定正时间的两个极限，两者共用一个正变分值。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |

<a id="wxz-side"></a>

### 5　编号备注、旁支引理与光滑区间

下列附属源点各自验收。前置栏使用 [工作图](proof-dependencies.tsv) 的节点名，便于回到对应的主线。

| ID | 论文源点（TeX 行） | 前置 | 本行验收条件 | 当前状态及证据 |
|---|---|---|---|---|
| R01 | 备注 1.5（957–979） | `thm_ham`、`second_div` | 对 $H<1,s>0$ 证明谱积分有限当且仅当 $H>1-s$。代入 $s=1,3/2$ 并核对 CDST25 的协方差非负假设。 | **已验收 · V26**。`spectralThreshold_iff` 覆盖全部 $H<1,s>0$ 和临界等号。`solvable_without_dalang` 与 `three_halves_finite_without_local_solution` 对给定噪声验证两个例区间。`nonnegative_covariance_requires_half` 对应 CDST25 所用的非负性条件。[谱判据及两个区间](WXZ/SpectralThreshold.lean) · [非负性限制](WXZ/CovarianceSign.lean) |
| R02 | 备注 1.6（980–1005） | `thm_mom`、`lower`、`lem_tail` | 比较 BCC22 的 $\alpha=2-2H$ 与 WXZ 矩标度。验证粗糙区协方差的符号，以及 $H\le0$ 时势函数的零频限制。 | **已验收 · V26**。`exists_negative_covariance_test` 用同一个非负 Schwartz 测试覆盖全部 $H<1/2$。`no_nonnegative_covariance_square` 排除非负核卷积平方，`homogeneous_moment_scale` 与 `frequency_loss_root` 验证尺度及多项式损失。结合实势变号、M05、M11、M16 验收。[符号与尺度](WXZ/CovarianceSign.lean) · [实势](WXZ/PotentialSign.lean) |
| R03 | 备注 1.7（1006–1035） | `prop_exp`、`lem_brown`、`lower`、`upper` | 由严格次临界有限性及严格超临界发散证明临界参数的上确界。边界取值留开放。 | **已验收 · V27**。`stopped_exponential_critical_supremum` 证明可积正参数的上确界为 $\lambda_*=(2/\mathsf G_H)^{(1+H)/2}$。`stopped_supercritical_not_integrable` 用单位 Schwartz 势的波增长检验实际核，直接排除 $\lambda>\lambda_*$。`solution_order_two_limsup_of_stopped_exponential` 保留原文 $p=2,x=0$ 的精确速率因子。端点本身依论文保留开放。[临界参数与两个 limsup](WXZ/CriticalBrownianMoment.lean) |
| R04 | 备注 2.4（1535–1565） | `def_sol`、`wave`、`rem_vel` | 证明 $H\le0$ 时瞬时波核谱范数发散，核对先作时间卷积再取散度及弱初速度。 | **已验收 · V08**。对 $r>0$，当 $H\le0$ 时，平移波核的平方谱能量 $(2\pi)^{-1}\int_{\mathbb R}\sin^2(r\xi)\lvert\xi\rvert^{-1-2H}\,d\xi$ 无穷。任一局部解在每个内部时空点的均值为 1。若 $0\le s<t$ 且 $s$ 在时间窗内，瞬时随机核 $G_{t-s}(x-\cdot)u(s,\cdot)$ 的谱代表将使其均值等于上述无限能量的波核；`no_instantaneousWave_representative` 据此排除 $L^2(\Omega;\mathcal H)$ 中的代表。S13 已验证时间积分后取散度，S12 与 R07 给出弱初速度及点态分界。[带归一化的谱能量](WXZ/InstantaneousWaveEnergy.lean) · [任意解的均值与代表的排除](WXZ/InstantaneousWaveObstruction.lean) · [点态初速度](WXZ/PointwiseInitialVelocity.lean) |
| R05 | 备注 3.1（1715–1728） | `brownian`、`lem_tail_Y` | 证明占用 Fourier 乘子的逐路径界、截断相互作用的矩，以及粗糙区双路径极限的解释。 | **已验收 · V15**。截断 Fourier 乘子满足逐路径时间界，双路径截断满足 $C_H R^{2-2H}st$ 界。在两只时钟处，每个有限非负实数阶绝对矩均存在。对 $-1/4<H\le0$，用双路径截断的 $L^2$ 极限定义全频配对，已验证随机时钟取值等式，所用假设中无需单条路径局部时属于噪声 Hilbert 空间。[逐路径界](WXZ/Occupation.lean) · [实数阶矩](WXZ/ClockMoments.lean) · [全频配对](WXZ/FixedInteractionLimit.lean) |
| R06 | 引理 3.5 `rmk_Y-moment`（2289–2365） | `eq_Y-moment`、`prop_exp` | 对所有正整数 $n$，以仅依赖 $H$ 的正数 $c_H,C_H$ 从两侧控制有符号矩 $\mathbb E[Y^n]/(n!)^2$。 | **已验收 · V27**。`stopped_signed_factorial_bounds` 在实际双路径停时量上以一对正数统一控制所有 $n\ge1$ 的有符号矩。`momentFrequencyIntegral_factorial_lower` 在同一立方体计数排列，得 $F_n\ge (1/200)^n(n!)^2$。上界取 $\lambda_*/2$。独立核对 $n=1,3$ 和原文的 $15^{-n}n!$ 平方根下界。[引理 3.5](WXZ/SignedFactorialMoments.lean) |
| R07 | 备注 4.3 `rem_init` / `rem_vel`（2823–2845） | `construct`、`four_ker`、`chaos_iso` | 在存在区间证明 $H>0$ 时点态初速度一致趋零。对 $-1/4<H\le0$ 给出一阶混沌正下界，分别处理 $H=0$、$H<0$。 | **已验收 · V08**。对给定噪声的任一全局解，若 $0<H<1/2$，则 $\lVert (u(t,x)-1)/t\rVert_2\le C_H t^H$，对所有空间点一致。若 $-1/4<H\le0$，平方范数至少为 $t^{2H}A_H$，其中 $A_H=(2\pi)^{-1}\int_{\mathbb R}(1-\cos\xi)^2\lvert\xi\rvert^{-3-2H}\,d\xi$ 严格为正且有限。已验证被积函数在零点附近和无穷远处的幂次界。$H=0$ 给出正的固定下界，$H<0$ 时范数在每个 $x$ 发散至正无穷。两种情况下均保留 S12 的空间弱初速度。[一阶谱积分](WXZ/FirstVelocityEnergy.lean) · [三个参数区间](WXZ/PointwiseInitialVelocity.lean) · [弱初速度](WXZ/PhysicalInitialVelocity.lean) |
| R08 | `BCC22`（793–798） | 文献 BCC22 定理 1.6 | 在其适用区间重现或导入 BCC22 的结论，核对空间白噪声端点和谱常数换算。 | **已验收 · V29**。`Riesz.profile_energy` 给出任意单位弱 $H^1$ 剖面的 Riesz 双积分及其 Fourier 系数。白噪声取 $\int g^4$。`BCC.physicalVariationalValue_eq` 在两支上得到 $\mathcal M=2^{(1-H)/(1+H)}\mathsf G_H$。`BCC.solution_limit` 在一维、单位噪声强度下重证 BCC22 式 (1.9)，包括时间标度和首项常数。`BCC.absolute_moment_limits` 另给出式 (1.10)、(1.11) 中实际绝对矩的两个极限。 [Riesz 能量](WXZ/RieszCovariance.lean) · [标度与常数](WXZ/BCCNormalization.lean) · [BCC22 矩结论](WXZ/SmoothExtension.lean) |
| R09 | `smooth_extension`（793–798） | R08、`thm_ham`、`thm_mom`、`cor_mom` | 在 $1/2\le H<1$ 接入 BCC22 的可解性及矩结论，与粗糙参数区间拼合，验证变换后的常数。 | **已验收 · V29**。`solutionOn_iff_lt_one` 和 `uniqueSolutionOn_iff_lt_one` 在每个 $H<1$、每个正时限上验证存在性阈值和逐点 $L^2$ 唯一性。`solution_exact_moments_lt_one` 和 `solution_moment_corollary_lt_one` 对 $-1/4<H<1$ 的任意给定噪声上的全局解，证明全部实数阶 $p\ge2$ 的矩有限、精确联合极限及固定矩阶和固定正时间两个极限。 [给定噪声上的唯一解](WXZ/GlobalSolvability.lean) · [时间频率积分](WXZ/WeightedFrequencyGroups.lean) · [完整延拓](WXZ/SmoothExtension.lean) |

<a id="wxz-log"></a>

### 每次验证后怎样回填

1. 从上表选定本轮涉及的 ID。若一个新引理有独立的论文来源或验收条件，先增加新行，保留既有 ID。
2. 在 `lean/` 运行 `lake build WXZ`、`lake env lean Audit.lean`，用 `lake env leanchecker WXZ.模块名` 回放本轮涉及的模块。核对导出的声明类型、参数范围和额外数学前提。若修改声明台账或论文覆盖，再运行下节的两条 `lean-pkg` 检查。
3. 在**同一次本地变更**中更新每个受影响源点的“当前状态及证据”，填写轮次、声明或文件、仍缺的输入，并在下表追加记录。复验后状态未变化也记录。验证失败时填写失败命令或声明及最近通过的轮次。只在下游源点的验收条件也得到验证时才更新它。
4. 新的可复用声明登记到 [claims.yaml](claims.yaml)。论文编号项的覆盖类别或剩余输入发生变化时，同步更新 [coverage.yaml](coverage.yaml)。源点的局部成功与论文同假设整体验收分别记录。

| 轮次 / 日期 | 被验源码 | 涉及源点及状态 | 命令与结果 | 剩余输入 |
|---|---|---|---|---|
| V01 · 2026-11-28 | `9c58af1` | 全表首次核对。各 ID 的初始状态见下方 V01 快照。 | `lake build WXZ`、`LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ` 通过。`lake env lean Audit.lean` 检查 527 个 WXZ 声明。`lean-pkg` 离线检查通过 52 个登记声明、26 个论文编号项。5 项需注册资料、比较配置或收据的检查跳过。 | 各行列明余项。论文覆盖为 0 项同假设、3 项带输入、23 项在覆盖外。 |
| V02 · 2026-11-28 | WXZ/WickFourthMoment.lean (c869dcc8f840)、WXZ/SecondWickIsometry.lean (e80209305702) | N07 待证明 → 已验收。N08、N09 仍待证明。S04 仍为部分完成。 | 全包构建通过，公理审计检查 547 个 WXZ 声明，两新增模块均经 leanchecker 回放。lean-pkg 离线检查共 56 个登记声明、26 项论文覆盖，5 项跳过。 | N08 需将候选解的二阶张量代表与显式核几乎处处对应。N09 仍需有限能量与发散的矛盾。 |
| V03 · 2026-11-28 | 基于 1ac3824 的本地差异，入口与 10 个涉及的 Lean 模块内容摘要 918952376fe9。主声明位于 [SecondSpectralIdentification](WXZ/SecondSpectralIdentification.lean#L159)。 | N08、N09 待证明 → 已验收。S16 待证明 → 部分完成。S09、R01 仍为部分完成。 | 全包构建、涉及模块及全包 leanchecker 回放通过。公理审计通过 599 个 WXZ 声明。另行实例化了临界点的无限时间窗和负向定理的完整时间量词。lean-pkg 离线检查通过 64 个登记声明和 26 个论文条目，跳过 5 项外部核对。 | N08、N09 均已达到验收条件。S16 的正向全局存在与唯一性仍待证明。 |
| V04 · 2026-11-28 | 数学基线 `30c2710`，计划基线 `ee1d1ef`。本轮改动的 20 个 Lean 文件按路径排序，依次拼接 UTF-8 路径、NUL、文件内容、NUL，SHA-256 前缀为 `765360a97f37`。本轮入口为 [WXZ.lean](WXZ.lean)，包括 [零频与二阶验证](WXZ/OrderedKernelSpecializations.lean)。 | D03、D07、D09 部分完成 → 已验收。D10 待证明 → 部分完成。D12、S04 保持部分完成。 | `lake build WXZ` 通过（3401 项），全包 leanchecker 回放通过。`Audit.lean` 通过 794 个 WXZ 声明，仅用 `propext`、`Classical.choice`、`Quot.sound`。86 个已登记 Lean 声明全部由 `import WXZ` 后的 `#check` 核对。`lean-pkg` 离线通过 86 个声明、26 个编号条目，0 项同假设、3 项带输入、23 项覆盖外，5 项外部检查跳过。 | D10 须证具体物理核属于实张量空间及范数识别，D12 须据此给出引理 4.1 的实张量版本。S04 仍需各阶像的完备性与 Hilbert 值展开。 |
| V05 · 2026-11-28 | 以 V04 `927937c` 为基线，13 个变更的 Lean 文件（含入口）沿用 V04 的内容摘要算法，SHA-256 前缀为 `63a9a6a6ef12`。冻结叶模块为 [部分张量](WXZ/PhysicalPartialTensor.lean)、[低阶兼容](WXZ/SpectralWienerItoLowOrder.lean)、[物理混沌级数](WXZ/PhysicalChaosSeries.lean)。 | D10、D12 部分完成 → 已验收。S04、S09、S10 保持部分完成。 | 全包构建通过（3413 项），全包内核回放成功。公理审计通过 980 个项目声明。107 个已登记声明均经 `import WXZ` 后的 `#check` 核对。`lean-pkg` 离线通过 107 个声明及 26 个论文编号项，其中 1 项同假设、3 项带输入、22 项覆盖外，5 项外部检查跳过。 | 正向随机场仍需 Hilbert 值展开与散度域、任意解系数识别、联合可测版本、初值及温和等式。全实阶矩界另需超压缩。 |
| V06 · 2026-11-28 | V05 基线 `0603c2e`。本轮 20 个 Lean 文件按 V04 算法计算的 SHA-256 前缀为 `8d11e4571b83`。证明包括[任意解唯一性](WXZ/WickDirectionalDuality.lean)、[候选场连续性](WXZ/PhysicalChaosContinuity.lean)、[实际场](WXZ/PhysicalCandidateField.lean)、[完整弱初速度](WXZ/PhysicalInitialVelocity.lean)、[向量张量系数](WXZ/VectorSpectralIntegral.lean)。 | S04、S05 部分完成 → 已验收。S11、S12 待证明 → 已验收。S09、S13、S16 仍为部分完成。 | 全包构建通过（3437 项），公理审计通过 1255 个 WXZ 声明，仅用 `propext`、`Classical.choice`、`Quot.sound`。135 个已登记声明经 `#check` 核对。离线 `lean-pkg` 通过 135 个声明及 26 个编号项，其中 1 项同假设、3 项带输入、22 项覆盖外，5 项外部检查跳过。物理散度模块的定向内核回放及冻结源码的全包 `leanchecker` 回放均成功（退出码 0）。 | S13 需证明物理卷积与实际向量混沌的代表逐样本、逐频率几乎处处相等。S09 另需对任意解识别全部显式核。 |
| V07 · 2026-11-28 | V06 基线 `89bcdda`。本轮源码包含[卷积识别与阈值](WXZ/GlobalSolvability.lean)、[全阶混沌判据](WXZ/ChaosSolvabilityCriterion.lean)、[加权对偶](WXZ/WeightedSpectralDuality.lean)和 [Mehler 公式](WXZ/WickMehler.lean)。 | S07、S13、S16 部分完成 → 已验收。S06、S14、R02 待证明 → 部分完成。S09 部分完成 → 已验收，S15 待证明 → 已验收。S08 条件通过 → 已验收。 | 按 V04 的路径及内容算法，19 个变更 Lean 文件的 SHA-256 前缀为 `0e0158661b43`。`lake build WXZ` 通过 3459 项，`Audit.lean` 检查 1484 个 WXZ 声明，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。从 `import WXZ` 核对全部 156 个登记声明。离线 `lean-pkg` 检查通过 156 个声明及 26 个论文编号项，其中 4 项同假设、2 项带输入、20 项在覆盖外，5 项外部检查跳过。对同一冻结源码执行 `LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ`，全包内核回放通过，退出码为 0。 | 全实阶超压缩、实际解的粗矩上界和精确矩渐近仍待证明。 |
| V08 · 2026-11-28 | V07 基线 `fb4235b`。本轮检查[标准高斯收缩](WXZ/StandardMehlerBound.lean)、[全实阶粗矩](WXZ/GlobalMomentBounds.lean)、[初速度分界](WXZ/PointwiseInitialVelocity.lean)及[瞬时波核的谱能量](WXZ/InstantaneousWaveEnergy.lean)。 | S06、S10、S14 部分完成 → 已验收。R07 待证明 → 已验收。R04 部分完成 → 已验收。M01 保持部分完成。 | 按 V04 的路径及内容算法，29 个变更 Lean 文件的 SHA-256 前缀为 `d2fa35c909e2`。`lake build WXZ` 通过 3503 项。`Audit.lean` 按定义所在的源模块核对公理依赖，覆盖公有和私有声明。2092 个 WXZ 声明及 825 个本地移植模块声明只使用 `propext`、`Classical.choice`、`Quot.sound`。对同一冻结源码执行 `leanchecker`，117 个 WXZ 模块与另行回放的 17 个 MarkovSemigroups 模块均通过，两次退出码均为 0。从 `import WXZ` 核对全部 177 个登记声明。离线 `lean-pkg` 检查通过 177 个声明和 26 个编号项，其中 7 项同假设、2 项带输入、17 项在覆盖外，5 项外部检查跳过。 | 变分常数、尖锐双边矩界与实际解的联合极限仍待证明。 |
| V09 · 2026-11-28 | V08 基线 `7b3c002`。M01 增加[平方可积能量的频率插值](WXZ/ProfileFrequencyInterpolation.lean)及[平方剖面的代表和变分值](WXZ/VariationalWitness.lean)。 | M01 保持部分完成，67 个源点的分类计数与 V08 相同。 | 按 V04 的路径及内容算法，3 个变更 Lean 文件的 SHA-256 前缀为 `2620cb0221a4`。`lake build WXZ` 通过 3505 项。按源模块审计的 2107 个 WXZ 声明和 825 个移植模块声明仅使用 `propext`、`Classical.choice`、`Quot.sound`。对同一冻结源码执行内核回放，119 个 WXZ 模块全部通过，退出码为 0。另行回放的 17 个 MarkovSemigroups 模块也全部通过。从 `import WXZ` 核对全部 183 个登记声明。离线 `lean-pkg` 检查通过 183 个声明及 26 个编号项，其中 7 项同假设、2 项带输入、17 项在覆盖外，5 项外部检查跳过。 | 需从任意弱导数剖面得到平方函数及其导数的谱关系，证明乘积估计，再由伸缩证明变分常数存在、严格为正及精确伸缩律。 |
| V10 · 2026-11-28 | V09 基线 `37717bb`。将 Le Chen 的 $H^1$ 密度证明移植到当前工具链并转至实坐标后，在一般实弱导数剖面上，光滑逼近、平方的弱导数和 Fourier 导数乘子给出乘积估计。保范满射伸缩与一个平滑单位剖面给出正变分值及其精确伸缩。实际有序物理核的 Picard 级数对有界可测势在每个有限时间条带上一致收敛，在条带上的有界联合可测类中逐点唯一地解温和方程，并具有阶乘逐项界和 $\cosh(t\sqrt M)$ 上界。实际场与 Wick 指数的期望已展开为对角张量系数和。从真实对偶范数球面的配对等式出发，交换上确界并优化半径，得到 $\Lambda(V)>0$ 势的精确系数。[Wick 指数与实际场](WXZ/WickExponentialExpansion.lean) · [引理 5.3](WXZ/PotentialOptimization.lean) · [上游来源与许可证](third-party/chen-h1/NOTICE.md) · [引理 2.1](WXZ/VariationalProfileTheorem.lean) · [确定性 Picard 级数](WXZ/PotentialPicard.lean) · [温和方程与唯一性](WXZ/PotentialWaveEquation.lean) | M01 与 M04 部分完成 → 已验收，M02 待证明 → 部分完成。 | 按 V04 的路径及内容算法，27 个变更 Lean 文件的 SHA-256 前缀为 `39726672bbd7`。`lake build WXZ` 通过 3534 项。按源模块审计的 2383 个 WXZ 声明、825 个 MarkovSemigroups 声明和 58 个 ChenH1 声明仅使用 `propext`、`Classical.choice`、`Quot.sound`。对冻结源码运行 `leanchecker`，141 个 WXZ 模块全部通过内核回放，退出码为 0。另行回放的 17 个 MarkovSemigroups 模块与 1 个 ChenH1 模块也全部通过。从 `import WXZ` 核对全部 211 个登记声明。离线 `lean-pkg` 检查通过 211 个声明和 26 个编号项，其中 9 项同假设、3 项带输入、14 项在覆盖外，5 项外部检查跳过。 | M02 尚需证明正谱值驱动的增长下界。M03 尚需把实际随机解与确定性势波配对并推出固定势下界，再把 M04 的系数用于 M05。Brownian 上界分支及实际解的联合极限仍在证明中。 |
| V11 · 2026-11-28 | V10 基线 `0799ca4`。变分极大化者的绝对值给出正基态，基态测试建立确定性波增长。实际随机解逐阶的 Wick 指数配对等于确定性 Picard 系数。Hölder、伸缩及变分优化给出指定空间点的实际矩下界。[引理 2.2、5.2 与命题 5.1 下界](WXZ/PotentialMomentLower.lean) · [实势零平均与变号](WXZ/PotentialSign.lean) | M02、M03 部分完成 → 已验收。M05 待证明 → 已验收。R02 保持部分完成。 | 相对 V10 基线 `0799ca4`，按 V04 的路径及内容算法，17 个变更 Lean 文件的 SHA-256 前缀为 `b086afb896aa`。`lake build WXZ` 通过 3556 项。2522 个 WXZ、825 个 MarkovSemigroups 和 58 个 ChenH1 声明的公理审计均仅列出 `propext`、`Classical.choice`、`Quot.sound`。清理旧构建产物后，全包 `leanchecker` 回放通过，退出码为 0。回放清单逐名匹配 155 个 `WXZ/` 源模块及 `WXZ` 根入口，共 156 个模块。另行回放的 17 个 MarkovSemigroups 模块和 1 个 ChenH1 模块也全部通过。公共入口已核对 225 个登记声明。离线 `lean-pkg` 检查通过 225 个声明和 26 个论文编号项，其中 11 项同假设、2 项带输入、13 项在覆盖外，5 项外部检查跳过。 | M06–M14 还需实际 Brownian 相互作用的构造、次临界指数矩与物理核的精确比较。M15、M16 还缺实际解的尖锐上界，M17 仍以联合极限为输入。 |
| V12 · 2026-11-29 | 基线 6521640。36 个变更 Lean 文件按仓库根相对路径与内容计算的 SHA-256 前缀为 1ca77d3ad712。 | M06 已验收。M07、M08 待证明 → 部分完成。M14、M16 部分完成 → 条件通过，M15 待证明 → 条件通过。M13 与 M17 条件通过。 | 全包构建 3687 项。逐名回放 WXZ 161、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别覆盖 2593、825、58、742、84 个声明。242 条登记声明从公开入口核对。离线 lean-pkg 的 26 项覆盖为 11 项同假设、4 项带输入、11 项在覆盖外，5 项外部检查跳过。 | 定理 1.2 唯一额外输入是引理 5.4 的单位时间核估计。M10 与 M12 仍须在同一可测全频相互作用上证明。 [本轮源点表](archive/WXZ_源点分类与验收状态_V12.md) |
| V13 · 2026-11-29 | 基线 8326825。5 个变更 Lean 文件按仓库根相对路径与内容计算的 SHA-256 前缀为 2e6a936622ae。 | M07、M08、R05 均保持部分完成。完成全部正整数阶的停止占用 Fourier 排列公式、有限带及环带的有符号矩公式，并将正偶数阶环带绝对矩控制为 $(n!)^2$ 乘单个有序积分。 | 全包构建 3691 项。内核回放逐名匹配 WXZ 165、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别覆盖 2659、825、58、742、84 个声明。254 条登记声明均经公开入口检查。离线 lean-pkg 覆盖 26 项，其中 11 项同假设、4 项带输入、11 项在覆盖外，5 项外部检查跳过。 | M07 仍缺有序积分的半径衰减与全频极限。M08 仍缺去截断与频率换元，R05 仍缺随机时钟处的全频识别。M16 继续依赖引理 5.4。[V13 源点表](archive/WXZ_源点分类与验收状态_V13.md) |
| V14 · 2026-11-29 | 基线 2a07b76。6 个变更 Lean 文件按仓库根相对路径与内容计算的 SHA-256 前缀为 31db3b3b5708。 | M07、R05 部分完成。由 `killedCutoff_even_tail_bound` 得到停时全频极限 `tendsto_stoppedInteraction`，以 `stoppedInteraction_even_tail`、`stoppedInteraction_exponential_tail` 验证论文 (ieq_tail_Y)、(exp33)。M08 的全频有符号矩尚待识别。 | 全包构建 3695 项通过。内核逐名核对 WXZ 169、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别覆盖 2707、825、58、742、84 个声明。260 条登记声明经公开入口检查。离线 lean-pkg 26 个编号中 11 项同假设、4 项带输入、11 项在覆盖外，5 项外部检查跳过。 | M07 尚缺确定时间极限、联合可测版本与随机时钟取值识别。M10 仍需 M09 的固定频带估计。M16 仍依赖引理 5.4。[V14 源点表](archive/WXZ_源点分类与验收状态_V14.md) |
| V15 · 2026-11-29 | 基线 a5a09a2。8 个变更 Lean 文件按仓库根相对路径与内容计算的 SHA-256 前缀为 78cd90121ac7。 | M07、R05 由部分完成升为已验收。`cutoff_sub_second_bound` 给出固定时间尾差界，`exists_measurable_interaction` 给出同时适用于所有确定时间对的联合可测版本及其停时识别。`integrable_killedCutoff_abs_rpow` 覆盖全部有限非负实数阶。 | 全包构建 3699 项。逐名匹配内核回放 WXZ 172、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别覆盖 2740、825、58、742、84 个声明。268 条登记声明均经公开入口检查。26 个论文编号项中 13 项同假设、4 项带输入、9 项在覆盖外，5 项外部检查跳过。 | 引理 3.3 和备注 3.1 登记为同假设。M08 仍需全频有符号矩和常数，M09 仍需固定频带 Laplace 上界，M16 继续依赖引理 5.4。[V15 源点表](archive/WXZ_源点分类与验收状态_V15.md) |
| V16 · 2026-11-29 | 基线 989371a。8 个变更 Lean 文件按仓库根相对路径与内容计算的 SHA-256 前缀为 c93ccbadea48。 | M08、M11 升为已验收。实半径去截断、正负部分解及乘积谱测度伸缩给出全频有符号矩等式。首坐标分组与平移比较给出引理 5.5 的全时间频率界。 | 全包构建 3704 项。逐名匹配内核回放 WXZ 177、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别覆盖 2825、825、58、742、84 个声明。276 条登记声明均经公开入口检查。26 个编号项中 14 项同假设、4 项带输入、8 项在覆盖外。离线检查跳过 5 项外部核对。 | M12 还需物理对称核的时间 Plancherel 等式及 Gamma 比较。M09、M10 的严格次临界指数矩分支尚待完成，M16 仍条件通过。[V16 源点表](archive/WXZ_源点分类与验收状态_V16.md) |
| V17 · 2026-11-29 | 基线 e640176。12 个变更 Lean 文件内容及仓库根相对路径的 SHA-256 前缀为 1391df537973。 | M12 由部分完成升为已验收。D13 给出所需的实参数 Gamma 单侧界。M10 由待证明升为条件通过，路径和时钟的独立性、参数平分和严格次临界去截断已证。M09 从待证明升为部分完成，时钟的积分公式已证。引理 3.4 的确定时间 Laplace 上速率可直接推出 M16。 | 全包 3714 项，逐名回放 WXZ 185、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 2879、825、58、742、84 个声明。核对全部 291 条登记声明。26 个编号项中 15 项同假设、5 项带输入、6 项在覆盖外。离线覆盖检查跳过 5 项外部核对。 | 引理 5.6 已按原假设证明，定理 1.2 仍需引理 3.4 的确定时间单路径 Laplace 上速率。[V17 源点表](archive/WXZ_源点分类与验收状态_V17.md) |
| V18 · 2026-11-29 | 基线 9c414c8。本轮 7 个 Lean 文件的路径与内容 SHA-256 前缀 d51c815ead36。 | M09 仍部分完成，已识别实际占用谱能量、可数配置变分常数，并在实时间证明有界泛函的 Laplace 上界。全阶相对位置测试坐标的闭包紧，有限带泛函在其上有连续延拓。已从实际路径的弱 Markov 性推出离散热半群占用权重的期望界。M16 仍条件通过，输入已归约到实际 Brownian 占用测度的闭超水平集概率界。 | 全包 3725 项。逐名内核回放 WXZ 190、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 2970、825、58、742、84 个声明。核对全部 313 条登记声明。 | 引理 3.4 从覆盖外转为带输入。26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V18 源点表](archive/WXZ_源点分类与验收状态_V18.md) |
| V19 · 2026-11-29 | 基线 8ba9ea2。本轮 11 个 Lean 文件的路径与内容 SHA-256 前缀 896977ed549a。 | M09 部分完成。连续时间生成元、任意平移中心的概率速率、紧集有限覆盖、光滑平方密度的代价恢复和 Dirac 轨道的局部测试已通过。M16 条件通过，主定理入口只需确定性的局部 Dirichlet 分离。 | 全包 3736 项。逐名内核回放 WXZ 200、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 3048、825、58、742、84 个声明。核对全部 327 条登记声明。 | 26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V19 源点表](archive/WXZ_源点分类与验收状态_V19.md) |
| V20 · 2026-11-29 | 基线 b7f486d。本轮 4 个 Lean 文件的路径与内容 SHA-256 前缀 99d17fa00a49。 | M09 部分完成。已将单个概率轨道上的严格生成元积分界提升为开邻域测试。光滑平方密度和含正质量原子的概率均已验证对应代价阈值。M16 条件通过，主定理入口只需确定性的局部 Dirichlet 分离。 | 全包 3739 项。逐名内核回放 WXZ 202、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 3075、825、58、742、84 个声明。核对全部 334 条登记声明。 | 26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V20 源点表](archive/WXZ_源点分类与验收状态_V20.md) |
| V21 · 2026-11-29 | 基线 9263a37。本轮 5 个 Lean 文件的路径与内容 SHA-256 前缀 13c8209c3419。 | M09 部分完成。已在给定表示的轨道族中证明逸散质量公式、分量级局部测试和带泛函恒等式。已证共同中心的闭支撑两两不交时阈值可相加。M16 条件通过，剩余输入已拆为全体闭包点的表示与一般轨道族的联合代价恢复。 | 全包 3742 项。逐名内核回放 WXZ 205、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 3104、825、58、742、84 个声明。核对全部 345 条登记声明。 | 26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V21 源点表](archive/WXZ_源点分类与验收状态_V21.md) |
| V22 · 2026-11-29 | 基线 f876cf8。本轮 8 个 Lean 文件的路径与内容 SHA-256 前缀 8b84c82efe7d。 | M09 部分完成。已证两分量联合选点和加权代价之和，包含重轨道。已证一般有限子族的代价转移与单轨道识别可推出可数族恢复。M16 条件通过，仍需全体闭包点的分解、一般单轨道恢复与任意有限子族转移。 | 全包 3751 项通过。逐名内核回放 WXZ 212、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 3187、825、58、742、84 个声明。核对全部 355 条登记声明。 | 26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V22 源点表](archive/WXZ_源点分类与验收状态_V22.md) |
| V23 · 2026-11-29 | 基线 a255e03。本轮 12 个 Lean 文件的路径与内容 SHA-256 前缀 f66ee3429c49。 | M09 部分完成。任意有限子族的联合选点、加权代价转移已验收。单独复验三个质量各为 1/3 的相同剖面副本。M16 条件通过，主入口仅需全体闭包点的轨道分解与一般单轨道 Dirichlet 恢复。 | 全包 3760 项通过。逐名内核回放 WXZ 221、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别为 3329、825、58、742、84 个声明。核对全部 364 条登记声明。 | 26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V23 源点表](archive/WXZ_源点分类与验收状态_V23.md) |
| V24 · 2026-11-29 | 基线 2950aac。本轮 8 个 Lean 文件的路径与内容 SHA-256 前缀 fc3651aae730。 | M09 部分完成。任意单轨道与给定可数轨道族的 Dirichlet 代价恢复已证明。对有跳跃密度的区间均匀律独立复验无限代价。全体闭包点均可用单列概率在全部测试上同时逼近。M16 条件通过，唯一额外输入是从序列提取轨道分解。 | 全包 3769 项通过。逐名内核回放 WXZ 228、MarkovSemigroups 17、ChenH1 1、BrownianMotion 26、KolmogorovExtension4 3 个模块。公理审计分别覆盖 3391、825、58、742、84 个声明。377 条登记声明的类型与公理均已核对。 | 26 个编号项中 15 项同假设、6 项带输入、5 项在覆盖外。离线检查跳过 5 项外部核对。[V24 源点表](archive/WXZ_源点分类与验收状态_V24.md) |
| V25 · 2026-11-29 | 基线 4cac609。本轮 6 个 Lean 文件的路径与内容 SHA-256 前缀 be13c5e18571。 | M09 由部分完成升为已验收，M10、M13–M17 由条件通过升为已验收。轨道分解、全频停时指数矩和单位时间尖锐核界已接入给定噪声上的实际解。定理 1.2 的联合极限与论文常数均已证明，推论 1.3 的两个极限共用同一变分常数。 | 全包 3774 项通过。逐名回放 WXZ、MarkovSemigroups、ChenH1、BrownianMotion、KolmogorovExtension4 各 233、17、1、26、3 个模块。公理审计各覆盖 3470、825、58、742、84 个声明。395 条登记声明已核对类型与公理。独立复验了矩阶增大且时间趋零的路径及零时刻的非整数阶矩。 | 26 个编号项中 21 项同假设，5 项在覆盖外。离线模式跳过 5 项外部核对。[V25 源点表](archive/WXZ_源点分类与验收状态_V25.md) |
| V26 · 2026-11-29 | 基线 2603e58。 | R01、R02 由部分完成升为已验收，R08 由待证明升为部分完成。8 个声明证明谱积分判据、两个可解性例区间、协方差负测试、卷积平方的障碍、尺度及频率损失。另有 4 个声明验证宽区间的谱测试和白噪声端点。 | 全包 3777 项，逐名内核回放 WXZ 236 个模块和四个依赖包的 17、1、26、3 个模块。公理审计通过 3495 个项目声明及依赖声明。407 条公开声明已检查类型与公理。独立验证临界等号、两个 H 阈值处的负配对与可解性反例、H=3/4 的谱测试和积分。 | 23/26 个编号项按原假设验证。离线核对跳过 5 个外部检查。[V26 源点表](archive/WXZ_源点分类与验收状态_V26.md) |
| V27 · 2026-11-29 | 基线 `b87e7f7`。 | R06、R03 从待证明升为已验收。R06 证明全体正整数阶有符号矩的双侧阶乘界。R03 证明严格超临界发散、可积参数的上确界，以及两个保留参数的 limsup。D13 仍为部分完成，新增 `stir` 含首项常数的实参数渐近与全区间级数界，尚缺 `series-asymp`。 | 全包 3784 项通过。逐名内核回放 WXZ 239 个模块及四个依赖包的 17、1、26、3 个模块。审计 3552 个项目声明与四包声明，核对 419 条公开声明的类型和公理。七项独立检验覆盖一、三阶的共同常数、原文频率常数、临界两侧、严格速率差、Gamma 的整数与非整数参数和指数级数。 | 25/26 个编号项按原假设验证，离线模式跳过 5 项外部核对。[V27 源点表](archive/WXZ_源点分类与验收状态_V27.md) |
| V28 · 2026-11-29 | 基线 `047226d`。 | D13 已验收，引理 2.5 两个精确等价式和两个全区间推论均已验证。R08 仍部分完成，已证半梯度谱变分值和白噪声物理值。R09 从待证明升为部分完成，已证全范围确定性级数判据。Riesz 物理协方差、光滑分支实际解与矩极限、P03 作者签认仍待完成。 | 全包 3788 项通过。内核逐名回放 242 个 WXZ 模块及四个依赖包的 17、1、26、3 个模块。审计项目 3641 个声明和依赖包，检查 433 条公开声明及 7 个边界实例。 | 26/26 个编号项按原假设验证。离线模式跳过 5 项外部核对。[V28 源点表](archive/WXZ_源点分类与验收状态_V28.md) |
| V29 · 2026-11-29 | 基线 `b08643c`。 | R08、R09 由部分完成升为已验收。在一维、单位噪声强度下，白噪声和 Riesz 两支的物理变分常数及 BCC22 式 (1.9)–(1.11) 已证明。对所有 $H<1$，已在给定噪声上证明可解性阈值，并在 $-1/4<H<1$ 上证明精确联合矩极限。 | 全包 3795 项。Lean 内核逐名回放 249 个 WXZ 模块和四个依赖包的 17、1、26、3 个模块。公理审计覆盖 3775 个项目声明和四包声明。检查 461 条登记声明、8 项本轮独立调用和 8 项历史回归。 | 26/26 个论文编号项按原假设通过。离线覆盖检查跳过 5 项外部核对。67 个源点中尚余 P03 作者签认。[V29 源点表](archive/WXZ_源点分类与验收状态_V29.md) |
| V30 · 2026-11-29 | 复核证明版本 `5db5821`。 | 逐一复核九类 67 个源点。P01 核对工具链及 9 个锁定依赖。65 个形式化源点直接核对 150 次声明引用。P03 等待作者确认定义和量词并签认版本。 | 构建 3795 项。内核逐名回放 249 个 WXZ 模块和 47 个依赖模块，公理审计 3775 个项目声明。核对全部 461 条登记声明的类型、公理和实际模块归属，重跑 16 项边界及回归调用。 | TeX 正文的 26 个编号项与覆盖表逐一匹配。离线检查跳过 5 项外部核对。[本轮分类复核表](https://github.com/XiongWangCC/Rough-1D-Hyperbolic-Anderson-Model-WXZ/blob/5291445995876585362c3b0fefc2289c599a9cd6/lean/WXZ_%E6%BA%90%E7%82%B9%E5%88%86%E7%B1%BB%E4%B8%8E%E9%AA%8C%E6%94%B6%E7%8A%B6%E6%80%81_V30.md) |
| P03 作者签认 · 2026-11-30 | 证明提交 `5db5821`，论文 TeX 的 SHA-256 与核对稿一致。 | **待核对 → 部分完成**。Xiong Wang 已签认五项，说明 $1/2\le H<1$ 使用 BCC22 定理 1.6。 | 构建 3795 项通过。内核逐名回放全部 249 个 WXZ 模块和 47 个移植依赖模块。公理审计覆盖 3775 个 WXZ 声明。从公共入口核对 17 项定义或定理，对 10 个声明列出公理，验证 $H=-1/4,1/2,3/4$ 三个实例。从编译环境核对 16 条直接依赖。 | 源码工作图 106 个节点、212 条边均通过引用和无环检查。正式图验证待完成。离线台账检查通过 461 个声明的模式及 26 个编号项的对应，另有 5 项离线检查跳过。[五项签认](PHASED_FORMALIZATION_PLAN.md#p03-signoff) · [依赖复核](#p03-depgraph) |
| P03 正式依赖图 · 2026-11-30 | 沿用作者签认的证明提交 `5db5821` 和同一 TeX。 | **部分完成 → 已验收**。八个根声明均与签认版本的 Lean 接口匹配。 | 分段独立核对后另做全图审阅。Armstrong 严格验证通过，169 个节点、366 条直接依赖、1090 项覆盖登记。全包构建通过 3795 项，公理审计通过 3775 个 WXZ 声明，内核逐名回放全部 249 个 WXZ 模块及 47 个依赖模块。 | 26/26 个论文编号项仍按原假设通过。原文省略的论证逐处登记。[正式依赖图](p03/DEPGRAPH.md) · [独立审阅及复验](p03/REVIEW.md) |

当前共 67 项，全部已验收。[源点验收表](WXZ_Source_Point_Classification_and_Acceptance_Status.md) · [V29 历史快照](archive/WXZ_源点分类与验收状态_V29.md)

V01 的逐项快照如下。后续更新当前状态时保留此快照。

| V01 状态 | 源点 ID |
|---|---|
| 已验收 | P01、P02、D01、D02、D04、D05、D06、D08、D11、S01、S02、S03、N01、N02、N03、N04、N05、N06 |
| 条件通过 | S08、M13、M17 |
| 部分完成 | D03、D07、D09、D12、D13、S04、S05、S07、S09、S10、S13、M01、M03、M04、M06、M12、M14、M16、R01、R04、R05 |
| 待证明 | D10、S06、N07、N08、N09、S11、S12、S14、S15、S16、M02、M05、M07、M08、M09、M10、M11、M15、R02、R03、R06、R07、R08、R09 |
| 待核对 | P03 |

以后按 **V16、V17、…** 追加，每次写明被验的代码版本或可定位的本地差异、各 ID 的前后状态和验证结果。历史轮次保留原记录。

<a id="p03-depgraph"></a>

## 两种验收各检查什么

Xiong Wang 的[签认记录](PHASED_FORMALIZATION_PLAN.md#p03-signoff)确定了五项表述及其适用版本。复核 `5db5821` 的[源码工作图](proof-dependencies.tsv)得到 106 个不同节点、212 条前置关系。每个引用均能定位，拓扑排序覆盖全部节点。宽区间延拓经一维归一化比较引用文献节点 `BCC22`。

正式图冻结了签认提交的八个 Lean 接口，记录每个声明的论文位置、导出名及 ABI 哈希。逐条回到论文核对每条边的使用位置后，分段审阅者和一位独立的全图审阅者完成复核。Armstrong 验证器的审阅、覆盖、初始状态与全图可达性检查均通过。正式图含 169 个节点、366 条直接依赖，覆盖清单含 1090 项。旧工作表的 212 条边另附逐条对照。图中保留原文省略的论证及光滑区间引用 BCC22 定理 1.6 的范围。[八个根与复验命令](p03/README.md) · [正式依赖图](p03/DEPGRAPH.md) · [源文覆盖清单](p03/DEPGRAPH_COVERAGE.md) · [独立审阅记录](p03/REVIEW.md) · [旧工作表对照](p03/WORKING_GRAPH_CROSSWALK.tsv)

在仓库根运行以下命令可检查本计划随附的覆盖文件。基线以 `lean-pkg` 0.30.0 检查；从有真实 Lean 声明的阶段起，再用固定提交的构建、公理清单和 comparator 记录支持对应的覆盖升级。[lean-pkg 的论文配套流程](https://github.com/lean-pkg/lean-pkg/blob/bd9a165a52bb7d52246a0e3654e367ccdf9d9333/docs/paper-companion.md)

```sh
lean-pkg claims check --file lean/claims.yaml
lean-pkg coverage check --file lean/coverage.yaml --claims lean/claims.yaml
```

## 二阶系数识别的历史记录

以下按完成顺序保留各次验证的数学说明。每段中的“下一步”指当时的依赖；当前状态以 N01–N09 为准。

已从任意局部候选解的温和方程推出混合二阶 Wick 测试恒等式。卷积代表在选择两个测试方向之前固定，因此同一个代表适用于所有测试对。下一步须把右侧两个一阶配对化为确定性时间积分，并在谱测试方向的稠密类上识别其对称 Fourier 核。完成该识别后，还需把候选解的有限二阶投影能量与已证的无穷谱能量联系起来。[Lean 声明](WXZ/SolutionTests.lean)

已验证物理卷积的均值等于确定性三角核，且二阶 Wick 测试的两项等于与谱向量 $\mathbb E[W(k)v]$、$\mathbb E[W(h)v]$ 的内积。仍须在支集避开零频的光滑谱测试函数上，把这些 Bochner 均值与物理空间的 Fourier 积分配对，再用一阶测试迭代得到显式二阶核。物理卷积代表按空间点几乎处处相等，谱代表按样本和谱测度几乎处处相等，这一步需要相应的积分交换。[卷积测试证明](WXZ/ConvolutionTests.lean)

已证明物理卷积在闭光锥外为零，从局部矩形界得到其截面 L² 范数的可积空间上界。对任意平方可积随机权重与定义中的任一联合可测物理代表，已验证加权期望与空间 Fourier 积分逐频交换。取单位权重得到确定性三角核的 Fourier 变换。接下来需要在谱 Hilbert 空间中将这一物理公式与 Bochner 均值的等价类配对，再用一阶测试迭代并识别对称二阶核。[Fourier 积分交换](WXZ/ConvolutionFubini.lean)

### 已完成两个一阶配对的计算

对任意谱 Hilbert 空间测试方向，`spectral_weighted_pair` 把加权 Bochner 均值的内积写成谱测度下的 Fourier 配对。`secondWick_deterministic` 从温和方程出发，对每一对测试方向给出两个确定性迭代积分之和。`secondTest_bessel` 进一步证明，若所取的 Wick 测试向量正交归一，则任一有限族的系数平方和都由同一个候选解在该点的中心化二阶矩控制。[谱配对和有限能量界](WXZ/SpectralPairing.lean)

在空间原点，`physicalSecondTransform_symm` 对所有实频率（包括零频）证明，两个有序物理波核的逐频变换取平均恰等于 `SecondChaos.symmetricCoefficient`。要完成非存在性证明，还需在稠密的共轭对称谱测试类上证明上述迭代积分等于与此系数的双谱积分，核对 Wick 测试对应的因子 2，并由谱能量发散构造突破有限能量界的测试族。这两条定理目前分别以任意谱方向和固定频率为输入。[显式波核的逐频计算](WXZ/SecondWaveTransform.lean)

其中最内层三角核的时空换序已由 `triangle_transform` 验证。`first_spectral_multiplier` 因而直接用平移相位乘时间积分的 sinc 乘子给出任意候选解在任意位置的一阶 Gaussian 测试值。剩余的换序涉及外层谱测试和第二个波核。[一阶显式谱乘子](WXZ/SecondWaveTransform.lean)

### 二阶核已在实 Schwartz 谱测试方向上识别

对任意局部候选解、任意正时间（严格小于其存在时限）和任意两个实 Schwartz 测试函数，`secondWick_schwartz_kernel` 在空间原点把二阶 Wick 测试值写成乘积谱测度下的单个积分。被积函数是两个 Fourier 测试函数乘积的实部乘以 `2 * SecondChaos.symmetricCoefficient`。因子 2 来自两种时间次序。证明利用一阶测试的共轭对称性，并以绝对可积估计分别交换时间、空间和频率积分。`spectralSpace_eq_schwartz_test_closure` 证明这些测试方向的实线性张成稠密。[二阶核识别及稠密性](WXZ/WaveSpectralTests.lean)

**非存在性仍待证明。** 现在需要将测试恒等式提升为对称 Hilbert 张量空间中的有限能量表示。须处理二阶 Wick 测试的正交归一化（包括对角项），并证明该表示与显式核作为局部可积函数几乎处处相等，或直接构造违反有限 Bessel 界的测试族。单凭谱噪声空间里测试方向的稠密性，还无法对能量无穷的核使用 Parseval 等式。

`schwartz_kernel_energy_bound` 已将 Bessel 界直接写成显式对称核积分的有限平方和，条件是所选混合 Wick 测试向量正交归一。若沿测试族构造路线继续，现在可以直接针对该不等式给出反例族。[有限能量约束](WXZ/WaveSpectralTests.lean)

V03 已完成上述缺口。实值物理测试可实现任意 Hermitian Schwartz 频域测试。将紧支撑乘积测试的两个因子分别作奇偶分解，利用交换及同时反射频率的对称性得到普通实乘积测试恒等式。逐坐标用基本引理并在递增方框上取截断，即得同一二阶核的几乎处处等式和带因子 2 的能量界。[局部识别](WXZ/SpectralTestSeparation.lean#L69) · [二阶系数与非存在性](WXZ/SecondSpectralIdentification.lean#L159)
