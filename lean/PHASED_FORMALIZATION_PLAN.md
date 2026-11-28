# WXZ 分阶段 Lean 形式化计划

本计划覆盖论文的 67 个源点。V08 已验证定理 1.1、命题 1.4，以及命题 4.2 对所有有限实数 $p\ge2$ 的矩上界。当前主线进入阶段 4 的变分常数与矩下界，阶段 5 的 Brownian 构造可并行启动。两条路线将在定理 1.2 汇合。[V08 验收表](WXZ_源点分类与验收状态_V08.md) · [逐轮验收记录](FORMALIZATION_PLAN.md#wxz-log)

V08 共 41 项已验收、2 项条件通过、11 项部分完成、12 项待证明、1 项待作者核对。

## 里程碑与执行顺序

| 阶段 | 源点 | 可复用的结果 | 本阶段的交付与验收 |
|---|---|---|---|
| 0　模型与负向阈值 | P01–P03、N01–N09 | 给定噪声、解类型、二阶 Wick 等距、临界及以下局部非存在性 | P03 单独记录作者对量词、等价关系和归一化的核对。证明工作可继续。 |
| 1　确定性核与积分 | D01–D13 | D01–D12 已在实际核上验收，含引理 4.1 | D13 单独补引理 2.5 的两个完整渐近等价式，含首项常数。现有阶乘级数上界已用于命题 4.2。 |
| 2　给定噪声上的混沌 | S01–S08 | 标量与向量 Wiener–Itô 展开、闭散度判据、实谱对偶 | S06 已由维数一致的有限维 Mehler 收缩、同阶本征式与闭包延拓验收。S08 已验证任意局部场的 Bochner Fourier 表述与样本代表表述等价。 |
| 3　可解性及粗矩界 | S09–S16 | 定理 1.1、命题 1.4 的时间窗判据、实际解的展开及二阶矩 | S09–S16 均已验收。S10 的条带一致收敛与 S14 的粗矩界已在同一实际解上证明。 |
| 4　变分问题与下界 | M01–M05 | S07 的谱对偶、Wick 指数的矩、标量优化及实际随机解 | M01 与 M02 分开启动，汇入 M03、M04，验收 M05 对实际解的精确下界。 |
| 5　Brownian 表示与上界 | M06–M14 | 截断估计、核伸缩、给定数学输入时的系数界及级数速率上界 | 构造随机时钟与相互作用；分别证明指数可积性和排列交叉项比较。汇入 M13 再推出 M14，保持精确指数。 |
| 6　矩渐近 | M15–M17 | 从双边界到联合极限，以及联合极限的两个特化 | 用同一解、同一组常数接上 M05 和 M14，依次验收命题 5.1、定理 1.2 和推论 1.3。 |
| 7　备注与光滑区 | R01–R09 | 负向阈值、弱初速度、离零谱测试及已有截断估计 | 随前置证据分别验收备注。R08 核对 BCC22，R09 最后拼接到 $1/2\le H<1$。 |

### 阶段 0　沿用已验收的底座

- **版本与声明。** 沿用 P01、P02 的工具链和模型类型。P03 核对 `IsSkorokhodSolutionOn`、`OptimalSolvability`、`MomentTheoremFor` 的时间量词、噪声可测性、解的相等方式和常数见证。作者核对后冻结声明并复核正式证明图。该项与数学实现并行。[主声明](WXZ/Manuscript.lean) · [源码依赖图](proof-dependencies.tsv)
- **负向可解性。** N01–N06 已给出候选解测试与显式核发散，N07 给出二阶等距，N08、N09 完成谱代表识别与局部非存在性。后续复用 `no_local_solution_of_le_neg_quarter`。若调整张量、Fourier 或噪声接口，回放该定理并核对临界点及无限时限实例。[负向定理](WXZ/SecondSpectralIdentification.lean#L189)

### 阶段 1　从物理核到引理 4.1

| 工作单元 | Lean 交付与独立验收条件 |
|---|---|
| 已验收 D03 | `physicalOrderedKernel_eq_simplexIntegral`、`physicalOrderedKernel_mass` 与 `spatialFourier_physicalOrderedKernel` 提供严格单纯形积分、空间绝对可积性及任意阶变换。低阶兼容性复用 `orderedSpectralKernel_two`，零频复用 `orderedSpectralKernel_zero_frequency`。 |
| 已验收 D07、D09 | `physicalOrderedEnergy_dilate`、`physicalSymmetricEnergy_dilate` 已保留乘积谱测度和时间幂。`physicalOrderedEnergy_damped_eq` 与 `physicalOrderedEnergy_damped_bound` 连接实际物理核、全频预解式及逐点有限性。 |
| 已验收 D10 | `physicalOrderedTensor_ae`、`physicalSymmetricTensor_ae` 及相应平方范数等式将实际 Fourier 核与给定噪声的实张量对应。`physicalPartialTensor_ae` 在 $n+1$ 阶只平均前 $n$ 个坐标，末变量固定。`physicalPartialTensor_norm_le` 给出其范数收缩。[有序及全对称张量](WXZ/PhysicalTensorPower.lean) · [部分张量](WXZ/PhysicalPartialTensor.lean) |
| 已验收 D12 | `physicalTensor_gamma_factorial_bounds` 证明引理 4.1。每个 $-1/4<H<1/2$ 有同一 $K(H)>0$，对所有 $n\ge1,t\ge0,x$ 同时给出未对称张量的 Gamma 界、阶乘界及全对称平方范数的收缩。本地覆盖登记为 `same-assumptions`，外部 comparator 尚待核对。[引理 4.1](WXZ/PhysicalTensorPower.lean) · [覆盖台账](coverage.yaml) |
| D13 的两种交付 | 先用已有阶乘级数上界供应 S10、M14 所需的速率余量。引理 2.5 单独验收完整 Stirling、Gerhold 渐近等价式及首项常数。 |

可直接调用的输入包括正号角频率的波核变换、累计频率换元、阻尼时间 Plancherel 和空间预解式估计。[物理波核](WXZ/WaveFourier.lean) · [时间递归](WXZ/OrderedKernel.lean) · [累计频率](WXZ/CumulativeFrequency.lean) · [时间等式](WXZ/KernelPlancherel.lean) · [空间界](WXZ/KernelWeight.lean)

### 阶段 2　从二阶等距到全阶 Wiener–Itô 理论

1. **S04 的标量展开。** 在给定 $W$ 生成的 $L^2(\sigma(W))$ 上，`homogeneousChaos_isHilbertSum`、`exists_spectralWienerIto_expansion` 和 `spectralWienerIto_expansion_unique` 给出直和、唯一系数、重建及含 $n!$ 的 Parseval。`spectralWienerIto_zero_equiv`、`spectralWienerIto_one_equiv`、`spectralWienerIto_two_compat` 在整个相应空间上对应常数、原噪声和原有二阶张量积分。[标量分解](WXZ/WienerItoDecomposition.lean) · [低阶兼容](WXZ/SpectralWienerItoLowOrder.lean)
2. **S04 的 Hilbert 值系数。** `vectorHomogeneousChaos_isHilbertSum` 对任意完备实 Hilbert 目标给出噪声可测空间的正交直和。在 $\mathcal H$ 值情形，`vectorSpectralIntegral` 积分前 $n$ 个对称坐标，保留末坐标为输出。`vectorSpectralCoefficient_expansion` 给出原变量的 $L^2$ 重建及带 $n!$ 的 Parseval，S05 可对其系数作全对称化。[向量直和](WXZ/HilbertChaos.lean) · [向量谱积分与系数](WXZ/VectorSpectralIntegral.lean)
3. **S05、S08 的散度对应。** `domain_iff_chaosSummable` 与 `graph_iff_chaosSeries` 已将向量系数全对称化、提升一阶的级数与给定噪声的闭散度定义域及散度值对应。S08 从任意场的联合可测性、局部矩形界和时间 Bochner 可积性出发，已证明物理卷积的 Bochner Fourier 代表与逐样本代表等价，且原温和方程与同一噪声上的升阶级数表述等价。[解定义的对应](WXZ/BochnerPhysicalConvolution.lean)[散度图与级数判据](WXZ/ChaosDivergenceCriterion.lean) · [本地代表谓词](WXZ/RandomField.lean)
4. **S06 与 S07 分别验收。** S06 已在给定噪声的同阶空间中证明实数 $p\ge2$ 的超压缩，保留因子 $(p-1)^{n/2}$。S07 已证明加权谱对偶、带 $1/(2\pi)$ 的物理配对、离零光滑测试的稠密性，以及 $H\le0$ 时连续对偶谱代表的零频条件，供 M04 与 R02 调用。[加权谱对偶](WXZ/WeightedSpectralDuality.lean)N08 的二阶乘积测试分离引理可作低阶校验。

上游复用按声明和具体假设核对。Rough-SHE-SWE 的 Fourier 归一化、Chen 项目的有限 Wick 公式和 Sobolev 接口均有固定版本索引。每次接入时验证适用的噪声、测度和常数。尤其要检查超压缩依赖链中的数学公理。[二阶基准](WXZ/SecondWickIsometry.lean) · [多项式全性](WXZ/GaussianTotality.lean) · [上游复用清单](SOURCE_AND_REUSE.md)

### 阶段 3　全局解、时间窗判据与实际解的矩

| 源点 | 交付与验收范围 |
|---|---|
| S11、S12 | 同一候选场具有联合可测代表、逐点噪声可测性、时空 $L^2$ 连续性和条带有界性。已证明单位初位移以及对每个实 Schwartz 测试的弱零初速度，覆盖 $-1/4<H\le0$。[候选场](WXZ/PhysicalCandidateField.lean) · [弱初速度](WXZ/PhysicalInitialVelocity.lean) |
| S13 | 每阶、每个方向的 Wick 配对都给出同一个保留末频率的部分对称核。取可数稠密方向并交换零集后，在固定 $(t,x)$ 上，物理时间卷积的空间 Fourier 变换对几乎每个样本与向量混沌的谱代表几乎处处相等。调用已证散度，得到该场的温和方程。[逐阶配对](WXZ/PhysicalConvolutionContraction.lean) · [代表识别和全局解](WXZ/GlobalSolvability.lean) |
| S16 | `optimalSolvability` 在每个给定 $W$ 上成立。$-1/4<H<1/2$ 时存在唯一全局解，唯一性按每个固定时空点的 $L^2$ 等价类理解；$H\le-1/4$ 时每个正时限均无解，含临界值。[定理 1.1](WXZ/GlobalSolvability.lean) |
| S09、S15 | 将实际全局解限制在任意 $0<T\le\infty$，由局部唯一性识别任意解的全部核系数及二阶矩。反向从实际二阶核在正时间的发散推出阈值。验收命题 1.4 的逐点条件、两个方向以及含单位零阶项的展开。[二阶实际能量](WXZ/PhysicalSecondEnergyCriterion.lean) · [时间窗判据](WXZ/ChaosSolvabilityCriterion.lean) |
| S10、S14 | 在任意有限时间条带和全空间，对每个有限实数 $p\ge2$，实际混沌和在 $L^p$ 中一致收敛到同一解。单一 $C_H$ 对全部 $p,t,x$ 给出 $\|u(t,x)\|_p\le C_H e^{C_Ht_{p,H}}$，并已转移至任意给定噪声上存在时限内的每个局部解。[命题 4.2 及其推广](WXZ/GlobalMomentBounds.lean) |

S06 的决定性输入在本项目的 Lean/Mathlib 4.35 下已从源码构建。取 $p>2$ 和半群时间 $s=\log\sqrt{p-1}$，高斯 Mehler 算子给出精确的 $(p-1)^{n/2}$ 因子；$p=2$ 用恒等算子。该定理和应用它的矩界均无外部数学前提。[标准高斯收缩及全阶估计](WXZ/StandardMehlerBound.lean) · [17 个上游模块的移植记录](third-party/markov-semigroups/PORTING.md)

### 阶段 4　变分常数与下界

| 优先顺序 | 可单独编译的结果 | 源点验收 |
|---|---|---|
| M01 · 一维 Sobolev 估计 | 已对实 $C^1$ 紧支撑函数证明逐点 $\lvert g(x)\rvert^2\le 2\|g\|_2\|g'\|_2$，保留论文常数。将 Chen 的 $\mathbb R^1$ 测试函数逼近运输到本项目的实线弱导数表示，逼近需同时控制 $g$ 和 $g'$。[已验证的光滑情形](WXZ/SobolevProfileBound.lean) | 对一般 $W^{1,2}(\mathbb R)$ 的函数和差取得一致有界代表，包含零函数。 |
| M01 · 平方剖面的谱代表 | 证明 $(g^2)'=2gg'$。取 $s=1/2-H$，对 Fourier 域的零阶和一阶平方能量做 Hölder 插值。WXZ 使用正号角频，导数乘子为 $-i\xi$，谱密度带 $1/(2\pi)$。 | 为所有 $g$ 构造 Hermitian 谱代表并证 $\|g^2\|_{\mathcal H}\le C_H\|g\|_2^{1+H}\|g'\|_2^{1-H}$。 |
| M01 · 变分常数 | 对归一化剖面取 $g_a(x)=\sqrt a\,g(ax)$。验证两个范数的伸缩、逆伸缩及正测试剖面；用乘积上界控制上确界。 | 对同一 $\mathsf G_H$ 证明 $0<\mathsf G_H<\infty$，并对所有 $\kappa>0$ 得到 $\mathsf G_H(\kappa)=\kappa^{2/(1+H)}\mathsf G_H$。 |
| M02 · 确定性势方程 | 对实 Schwartz 势构造 Picard 解。当变分谱值 $\Lambda(V)>0$ 时，用一维 Schrödinger 正基态配对得到标量常微分方程。 | 对单位初位移、零初速度及所有 $t\ge0$，得到 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。可与 M01 并行。 |

- **M03、M04 分开交付。** M03 接入同一解的平稳性、实际混沌展开和 Wick 指数，在势测试下逐项识别确定性 Picard 系数。M04 用 M01 和 S07 在对偶范数球面上证明优化公式，处理 $H\le0$ 的零平均约束，并保留正谱值条件。
- **M05 验收。** 对同一解、所有 $p\ge2,t\ge0,x$，证明下界 $\tfrac12\exp(\mathsf K_H t_{p,H})$。零时间由初值处理。这里的 $\mathsf G_H$ 也是阶段 5 的输入。以该变分定义确定上下界共同使用的 $\mathsf K_H$。[变分定义](WXZ/Manuscript.lean) · [标量优化](WXZ/VariationalConstant.lean) · [Wick 指数](WXZ/WickExponential.lean)

### 阶段 5　Brownian 输入与上界

M06 的第一个接口是两条具有连续轨道的标准 Brownian 路径和两个 Exp(1) 时钟的联合概率律。Mathlib 已有有限维高斯投影族、独立增量的性质及指数分布。需要在同一概率空间实现这些过程、取得连续可测版本，并验证路径与时钟的独立性，之后才能在随机时刻代入截断积分。

| 工作单元 | 交付与验收 |
|---|---|
| M06 → M07 → M08 | 在同一概率空间构造两条独立 Brownian 路径及两个独立单位指数时钟，验证路径与时钟独立。由偶数阶尾界构造联合可测的二时间 $L^2$ 极限。证明在随机时钟取值与截断极限相容。再在独立增量上展开排列和，导出实际相互作用的有符号矩，包含奇数阶及谱归一化。 |
| M01、M06 → M09。M07、M09 → M10 | 固定频带先核对 MV16 的占用测度紧化与大偏差输入、DZ10 的 Varadhan 引理及泛函的有界连续性。将频带估计与高频尾合并，验收每个 $0<\lambda<(2/\mathsf G_H)^{(1+H)/2}$ 的指数可积性。若大偏差定理暂以假设传入，在 M09 及下游台账中明确记录。 |
| M11 → M12 | 确定性的排列比较可提前开展，以 M08 识别零频值。证明频率积分相对零频值只损失论文给定的 $C_H n^{3/2-H}$。结合 D03、D04、D07、谱能量和 Gamma/Stirling 估计，保留全对称核平方的交叉项、阶乘及指数常数，交付单位时间核与 Brownian 有符号矩的比较。 |
| M01、M10、M12 → M13 → M14 | 将已编译的条件定理用于实际 $\mathbf Y$、实际对称核和共同的 $\mathsf G_H$，消去指数可积性与矩比较假设。用精确时间伸缩、S06、实际解级数及 D13 所需的速率上界求和。验收任意 $\varepsilon>0$ 下，$C_{H,\varepsilon}$ 对全部 $p,t,x$ 统一。 |

该阶段分别跟踪“严格次临界指数可积性”和“保持精确指数常数的核比较”。二者同时接入才能消去 M13 的条件。[截断占用量](WXZ/Occupation.lean) · [条件系数定理](WXZ/BrownianMoments.lean#L178) · [阶乘幂级数](WXZ/FactorialRate.lean)

### 阶段 6　精确联合矩渐近

定义 $t_{p,H}=(p-1)^{1/(2H+1)}t^{(2H+2)/(2H+1)}$。M15 对同一个实际解合并上下界，核对前因子 $1/2$、上界的 $\varepsilon$ 余量，以及常数独立于 $p,t,x$。M16 将双边界传给已有联合极限引理，同时提供所有 $t\ge0$ 的有限矩和 M01 的变分常数见证。根声明应推出 `MomentTheoremFor H W`，涵盖每个固定 $x$ 及任意满足 $t_{p,H}\to\infty$ 的联合变化。M17 调用已有推论，分别取固定 $p\ge2$ 和固定 $t>0$，核对精确极限常数。三项分别验收。[联合极限机制](WXZ/MomentLimits.lean) · [根声明与推论](WXZ/Manuscript.lean#L55)

### 阶段 7　按依赖交付备注和扩展

| 源点 | 可启动的工作 | 最终验收节点 |
|---|---|---|
| R01、R02 | 先算标量积分阈值，核对协方差符号、零平均势及 BCC22 参数 | R01 接入 S16 并核对 CDST25。R02 接入 M05、M11、M16 比较尺度 |
| R04、R07 | 瞬时波核谱能量、任意解的均值障碍及点态初速度已验证 | 空间测试的弱初速度在存在区间内为零。逐点情形在 $H>0$ 时关于 $x$ 一致趋零，$H=0$ 时有严格正下界，$H<0$ 时范数趋于无穷。[积分顺序](WXZ/InstantaneousWaveObstruction.lean) · [初速度](WXZ/PointwiseInitialVelocity.lean) |
| R05、R06 | 随 M06、M07 记录截断量、随机时钟和全频极限 | R05 验证双路径解释。R06 由 M08、M10 得到包括奇数阶下界的双侧阶乘界 |
| R03 | 从 M10 得到严格次临界一侧 | 合并 M05、M12、M14 做严格超临界反证，识别上确界。端点取值依论文保留开放 |
| R08、R09 | R08 可先对照 BCC22 的参数、白噪声端点与归一化 | R09 在 R08、S16、M16、M17 后拼接到 $1/2\le H<1$ |

## 每次形式化后的回填

在 `lean/` 运行下列检查。内核回放以公共入口 WXZ 为准。变更台账时运行最后两条离线检查。

```sh
lake build WXZ
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ MarkovSemigroups
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。按分类表和论文编号覆盖表分别记录源点验收与论文覆盖。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)
