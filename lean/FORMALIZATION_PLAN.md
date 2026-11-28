# WXZ 论文的 Lean 形式化计划

目标是对给定噪声验证论文的可解性定理 `thm_ham`、精确矩渐近定理 `thm_mom` 及推论 `cor_mom`。确定性工作线的首个目标是波核的复 Laplace 变换 `Lapa`，继而是可解性正向证明中的带权积分估计 `scalar_resolvent_bd`。同时可独立开发反向证明中的二阶核发散。全篇另有 6 条编号备注，覆盖表逐条保留；光滑参数区间的文献延拓单独验收。

| 本目录的文件 | 用途 |
|---|---|
| [proof-dependencies.tsv](proof-dependencies.tsv) | 源码级工作图。每行列出节点、前置节点、证明或使用处的 TeX 行号和交付条件。节点粒度为可独立交付的引理或工作包。 |
| [coverage.yaml](coverage.yaml) | 论文级覆盖表，收录全部 26 个编号项。按纸面标签或编号与源码对照。 |
| [claims.yaml](claims.yaml) | WXZ 已登记的 Lean 声明。含已编译的局部证明及显式前提。 |
| [SOURCE_AND_REUSE.md](SOURCE_AND_REUSE.md) | 两条证明路线的数学接口、外部文献，以及两个上游库中 7 组有证明体的声明及其适用条件。 |

源码基准是仓库提交 `be8541d48f6555502a03b859b5cf7c2608a40805`，TeX 的 SHA-256 是 `2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64`。本文中的行号均可在该快照复核。[论文源码](https://github.com/XiongWangCC/Rough-1D-Hyperbolic-Anderson-Model-WXZ/blob/be8541d48f6555502a03b859b5cf7c2608a40805/WXZ26_HAM_main.tex)

## 三条工作线

| 工作线 | 从哪里开始 | 交付给下一环的结果 |
|---|---|---|
| 确定性积分估计 | 统一 Fourier 约定，识别一维物理波核与 sinc 乘子，证明复半平面的 `Lapa`。独立证明 `scalar_resolvent_bd` 的因式分解和带权积分界。 | 时间 Plancherel、单纯形核、幂次分配与伸缩给出 `lem_wker`。最大权重指数为 $2(1-2H)$；它严格小于 3 恰对应 $H>-1/4$。反方向在二阶核的同号区域证明非负积分发散，临界点也发散。 |
| Wiener–Itô 混沌展开 | 在真实谱 Hilbert 空间上刻画所给等距高斯过程，建立对称张量、多重积分等距性、完备性及实数阶超压缩性。 | 给出 $L^2(\sigma(W))$ 正交展开、Hilbert 值展开和闭散度的级数判据。需要区分保留积分变量的部分对称化与散度使用的全对称化。 |
| 随机场解的定义与识别 | 精确实现 `def_sol`。时空联合可测、对噪声可测、矩形上局部 $L^2$ 有界；初位移取 1；速度对所有 Schwartz 测试函数以弱形式取 0。先形成物理时间卷积，再识别其谱代表并验证散度定义域。 | 对任意解，测试、递推、极化并识别其逐阶系数，推出必要性与逐点 $L^2$ 唯一性。反方向，从未对称核估计构造可测版本、核对初值、卷积及闭散度。 |

下图只显示几个汇合点。TSV 的 `prerequisites` 给出完整工作图中的前置关系。一个节点可以在 Lean 中拆成多个文件或声明。

```mermaid
flowchart TD
  W["波核、复 Laplace 与标量积分估计"] --> K["未对称核上界"]
  C["等距高斯过程、混沌、闭散度"] --> I["任意解的核识别"]
  D["随机场解的定义"] --> I
  C --> E["构造并检验解"]
  D --> E
  K --> E
  I --> H["可解性充要条件"]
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

当前 26 项包括 19 条定理、命题、引理或推论，1 个定义和 6 条备注。局部证明见 [claims.yaml](claims.yaml)，逐条对应状态以 [coverage.yaml](coverage.yaml) 为准。给定联合极限后，固定矩阶与固定时间的推论已有 Lean 证明。对真实解的联合极限本身仍属独立任务。上游证明的版本、参数范围和归一化在 [SOURCE_AND_REUSE.md](SOURCE_AND_REUSE.md) 中列出。

| 数学身份 | 在计划和台账中的处理 |
|---|---|
| 论文给定的模型数据 | 给定概率空间、噪声的联合高斯性与协方差、初值；定理明确量化这些数据。布朗路径和独立指数时钟属于矩上界的辅助构造。 |
| 上游已有证明 | 固定版本、导入具体声明、证明与 WXZ 定义的转换，然后对本地准确类型运行 consumer 和公理检查。 |
| 依赖外部数学定理 | 例如 Nualart 的混沌与散度定理、Schrödinger 基态和占用测度大偏差。先记录书目、精确输入及消费者。可用显式形参先证明一个条件命题；后续为本模型提供实例，逐项消除形参。 |
| WXZ 局部已证 | 将实际导出的 Lean 声明加入 `claims.yaml`，记录范围及余留输入，再更新对应覆盖行。局部引理的证据只归给该步骤。|
| 原论文同假设结论 | 当本地端到端声明编译、量词和模型定义经作者核对、构建和公理检查绑定到固定提交，并通过相应比较验证时，才把整条结果计入同假设覆盖。 |

例如可以早期证明“假定所给函数满足 `thm_mom` 的联合极限，则有 `cor_mom` 的两个极限”。此时应在声明里显式传入联合极限，记录已证明的蕴含和输入；当该函数被识别为真实解的对数矩、且联合极限已经证明时，再更新推论的覆盖状态。

## 实施顺序及验收

| 阶段 | 工作 | 验收 |
|---|---|---|
| 0　声明与依赖试编译 | 在本仓库 `lean/` 设 Lake 包。先试 Chen 的 Lean 4.35.0 / Mathlib `56a0058`，对照 RoughSheSwe 的 4.34.1 / `d13f23b`。分别导入所需模块，再尝试共同编译，记录锁文件。拟定模型、根定理及主要接口的精确 Lean 声明供作者逐条核对。 | 实际 consumer 验证一维类型转换、Fourier 常数与零频值；保存可重建的单一版本组合。若代价过高，选用一个锁，在该版本只移植有出处的所需引理。 |
| 1　首个确定性结果 | 证明 `Lapa`，单独处理零频、绝对可积性和 $\mathrm{Re}\,z>0$。随后证明 `scalar_resolvent_bd`。另一路做 `second_div`。 | 代入 $z=1-i\omega$；常数仅依赖 $\alpha$，涵盖 $0\le\alpha<3$。二阶发散用扩展非负积分或非可积性表述，检查 $H=-1/4$ 的对数发散。 |
| 2　谱空间、核、混沌 | 实现权重谱空间与对偶；证明 `four_ker`、`ker_scale`、`lem_wker`。并行开展 `chaos_iso`、`chaos_hyp`、`div` 的 Mathlib/上游检索、适配或构造。 | 任意给定噪声上的等距、完备和散度定义域都能实例化。正向覆盖 $-1/4<H<1/2$；反向所需的空间定义覆盖所有 $H\le-1/4$。 |
| 3　可解性 | 按图分别证明任意解的系数识别、解的构造、端点非存在，再组装 `prop_chaos`、`prop_ham_up`、`thm_ham`。 | 正向得到全局解，反向排除任何正长度区间上的解。审查卷积顺序、部分对称化和按测试函数取初速度的定义。 |
| 4A　矩下界 | `lem_prod`、`wave_grow`、Wick 指数测试、`lem_prof`、`common_C`。 | 得到 $\tfrac12\exp(K_H t_{p,H})$；允许变号势，在 $H\le0$ 保留有限对偶范数对零频的限制。 |
| 4B　矩上界 | 构造两条独立 Brownian 路径的截断泛函；分开处理高频余项和固定频带的占用测度大偏差，再经 `prop_exp`、`lem_tail`、`lem_brown`、`claim` 与级数渐近得到上界。 | 导出同一个 $K_H$。对每个 $\varepsilon>0$，前因子只依赖 $H,\varepsilon$；保留排列求和、阶乘和 $2\pi$ 常数。 |
| 5　主结果与附属项 | 由上下界夹逼证明 `thm_mom`，再证明 `cor_mom`。逐行处理备注、粗略 Brownian 矩引理及文献延拓。 | 极限沿 $t_{p,H}\to\infty$，允许所有实数 $p\ge2$。分别核对固定 $p$ 与固定正 $t$ 的系数。延拓到 $1/2\le H<1$ 时另行提供 BCC22 的假设和归一化转换。 |

阶段 1 和阶段 2 的基础设施可以并行。阶段 4A 的确定性变分工作、4B 的 Brownian 工作也可提前；只有把它们接到所构造的解上时才依赖阶段 3。优先验证是否已有可导入的 Wiener–Itô 完备性和紧化占用测度 LDP 实现。这两项一旦需要从头开发，会显著扩大随机分析工作量；仍可先交付确定性引理和清楚标出前提的上下界。

## 两种验收各检查什么

Armstrong 的 `build-proof-dependency-graph` 将“作者已批准且冻结的单声明文件、根声明及 ABI 清单”作为正式图的起点。作为论文基准的提交只包含 TeX、PDF 和 README；本地工作包已另有 Lean 实现。这里提供的是按源码定位的前置工作图，可用于审查证明路线；尚无冻结的 Lean 锚点或正式图认证。下一轮应先请作者审阅 `def_sol`、`thm_ham`、`thm_mom` 的完整 Lean 类型和量词，再按该技能补全逐边使用位置、源码覆盖清单，独立复查并运行其 `proof_depgraph.py` 的正式验证。尤其要核对随机场等价关系、联合极限的定义、常数依赖和共享见证。[Armstrong 的技能说明](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/1837b95b3d5a9fd8d311367603902ad7fe261adf/skills/build-proof-dependency-graph/SKILL.md)

在仓库根运行以下命令可检查本计划随附的覆盖文件。基线以 `lean-pkg` 0.30.0 检查；从有真实 Lean 声明的阶段起，再用固定提交的构建、公理清单和 comparator 记录支持对应的覆盖升级。[lean-pkg 的论文配套流程](https://github.com/lean-pkg/lean-pkg/blob/bd9a165a52bb7d52246a0e3654e367ccdf9d9333/docs/paper-companion.md)

```sh
lean-pkg claims check --file lean/claims.yaml
lean-pkg coverage check --file lean/coverage.yaml --claims lean/claims.yaml
```

## 二阶系数识别进度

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
