# WXZ 分阶段 Lean 形式化计划

V06 沿用 V05 数学基线 `0603c2e`。67 个源点中，30 项已验收、3 项条件通过、16 项部分完成、17 项待证明、1 项待核对。引理 4.1 及 $H\le -1/4$ 时的局部非存在性已验收，任意两解在共同时间窗内的逐点唯一性已证明。**最靠近定理 1.1 的缺口是为同一候选场验证物理时间卷积的空间 Fourier 变换与实际向量混沌的谱代表相等。** 精确矩渐近还需该全局解及上下界的共同变分常数。[V06 分类表](WXZ_源点分类与验收状态_V06.md) · [源点、论文行号与验收标准](FORMALIZATION_PLAN.md#实施顺序及验收)

## 里程碑

| 阶段 | 可进入的条件 | 优先交付 | 阶段验收 |
|---|---|---|---|
| 0　复用基线与模型核对 | V06 | 复用 N01–N09。并行推进 P03 | 已有负向定理可直接调用。P03 以作者核对及冻结记录验收 |
| 1　确定性核 | D01–D12 已验收 | 供阶段 3 调用实际有序、全对称和保留末坐标的核。独立推进 D13 | 引理 4.1 的实张量版本已验收。引理 2.5 的完整数值渐近仍单列 |
| 2　实际噪声上的混沌与散度 | 标量及 Hilbert 值展开、闭散度定义域与级数作用已验收 | S08 核对物理代表的可积性与零集量词。S06 实阶超压缩及 S07 加权对偶可并行 | S04、S05 可直接用于 S13 的实际向量级数 |
| 3　全局解和阈值 | D12、S11、S12 及任意两解的唯一性已具备 | 对同一场完成 S13 的卷积代表和散度温和方程，组装 S16。并行推进 S09 的显式系数识别与 S06 粗矩界 | 得到正向全局存在及定理 1.1。S15 单列时限判据，S14 还须实阶矩界 |
| 4　变分常数与矩下界 | M01、M02 可先行。随机解配对等待阶段 3 | M01、M02 → M03、M04 → M05 | 实际解的下界保留精确常数与前因子 |
| 5　Brownian 估计与矩上界 | M06 可立即启动。M09 还需 M01。最终求和需实际解 | M06–M10 的概率估计与 M11–M12 的核比较汇合于 M13、M14 | 消去引理 5.4 的外部数学输入，得到精确速率上界 |
| 6　联合极限与推论 | M05、M14、正向解及共同的变分常数 | M15 → M16 → M17 | 命题 5.1、定理 1.2、推论 1.3 依次达到论文假设 |
| 7　备注与扩展 | 随各自前置结果交付 | R01–R08 分别验收，R09 最后拼接 | 分清粗糙区主定理、临界开放问题和外部光滑区结果 |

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
3. **S05、S08 的散度对应。** `domain_iff_chaosSummable` 与 `graph_iff_chaosSeries` 已将向量系数全对称化、提升一阶的级数与给定噪声的闭散度定义域及散度值对应。S08 余下的工作是比较论文和本地定义对物理卷积 Fourier 代表的要求。[散度图与级数判据](WXZ/ChaosDivergenceCriterion.lean) · [本地代表谓词](WXZ/RandomField.lean)
4. **S06 与 S07 分别验收。** S06 先对有限高斯多项式证明实数 $p\ge2$ 的超压缩，再延拓至同阶空间，保留因子 $(p-1)^{n/2}$。S07 确定加权谱对偶、配对公式与所需测试类的稠密性，供 S09 和 M04 调用。N08 的二阶乘积测试分离引理可作低阶校验。

上游复用按声明和具体假设核对。Rough-SHE-SWE 的 Fourier 归一化、Chen 项目的有限 Wick 公式和 Sobolev 接口均有固定版本索引。每次接入时验证适用的噪声、测度和常数。尤其要检查超压缩依赖链中的数学公理。[二阶基准](WXZ/SecondWickIsometry.lean) · [多项式全性](WXZ/GaussianTotality.lean) · [上游复用清单](SOURCE_AND_REUSE.md)

### 阶段 3　分开构造解和证明任意解唯一

| 路线 | 前置与验收 |
|---|---|
| 任意解的必要性与唯一性 · S09 | `wickPower_time_recursion` 与 `equalOnHorizon` 已从任意解的温和方程导出共同时间窗上的逐点 $L^2$ 唯一性。下一项是将方向 Wick 配对逐阶识别为物理核，从而给出任意解的精确二阶矩和 `cond_w`。[任意解唯一性](WXZ/WickDirectionalDuality.lean) |
| 构造具体候选场 · S10、S11 | `physicalCandidateField` 的 $L^2$ 值即实际混沌级数。已证时空 $L^2$ 联合连续、样本联合可测、逐点噪声可测及有限时间条带一致有界。S10 中全实阶 $p>2$ 的一致收敛与粗矩界等待 S06。[连续性](WXZ/PhysicalChaosContinuity.lean) · [候选场](WXZ/PhysicalCandidateField.lean) |
| 初值与温和方程 · S12、S13 | `physicalCandidateField_initial_velocity` 已对所有实 Schwartz 测试证明零初速度，含 $-1/4<H\le0$。该场的单位初位移、逐点 $L^2$ 右极限和 Bochner 时间可积性也已验证。实际向量系数已满足散度判据，散度等于标量场减一。S13 尚需将此向量的谱代表与物理卷积的 Fourier 变换几乎处处对应。[完整初值](WXZ/PhysicalInitialVelocity.lean) · [候选场](WXZ/PhysicalCandidateField.lean) |
| 主定理与判据 · S14–S16 | S16 的负向结论与任意两解唯一性已证。给定同一噪声和散度，正向全局存在即可完成根声明。S14 另需所有有限实 $p\ge2$ 的粗矩界。S15 将任意解的核平方和判据与正向全局解的时间限制结合，覆盖 $T=\infty$。 |

为避免循环，证明 S09 和构造候选场时均无需调用完整的 S15。完成 `OptimalSolvability W` 后，再结合 S08 核对论文定义和覆盖状态。矩下界还需同一实际解的空间平稳性，可从核的平移相位和给定高斯场的协方差证明。[解谓词及时间限制](WXZ/RandomField.lean) · [混沌级数](WXZ/ChaosSeries.lean) · [主定理类型](WXZ/Manuscript.lean#L43)

### 阶段 4　变分常数与下界

- **M01、M02 可先行。** M01 为每个单位 $W^{1,2}$ 剖面的平方构造谱代表，证明乘积界、$0<\mathsf G_H<\infty$ 和耦合参数的精确伸缩。M02 对实势构造确定性 Picard 解，用一维 Schrödinger 正基态的配对和标量微分方程导出所需的双曲余弦下界。这两项都能先于随机场构造开展。
- **M03、M04 分开交付。** M03 接入同一解的平稳性、实际混沌展开和 Wick 指数，在势测试下逐项识别确定性 Picard 系数。M04 用 M01 和 S07 在对偶范数球面上证明优化公式，处理 $H\le0$ 的零平均约束，并保留正谱值条件。
- **M05 验收。** 对同一解、所有 $p\ge2,t\ge0,x$，证明下界 $\tfrac12\exp(\mathsf K_H t_{p,H})$。零时间由初值处理。这里的 $\mathsf G_H$ 也是阶段 5 的输入。以该变分定义确定上下界共同使用的 $\mathsf K_H$。[变分定义](WXZ/Manuscript.lean) · [标量优化](WXZ/VariationalConstant.lean) · [Wick 指数](WXZ/WickExponential.lean)

### 阶段 5　Brownian 输入与上界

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
| R04、R07 | 单独证明瞬时波核的谱可积性分界 | 正向解构造后比较弱初速度和点态初速度，分开 $H>0,H=0,H<0$ 三种情况 |
| R05、R06 | 随 M06、M07 记录截断量、随机时钟和全频极限 | R05 验证双路径解释。R06 由 M08、M10 得到包括奇数阶下界的双侧阶乘界 |
| R03 | 从 M10 得到严格次临界一侧 | 合并 M05、M12、M14 做严格超临界反证，识别上确界。端点取值依论文保留开放 |
| R08、R09 | R08 可先对照 BCC22 的参数、白噪声端点与归一化 | R09 在 R08、S16、M16、M17 后拼接到 $1/2\le H<1$ |

## V06 后的下一轮工作单

| 并行路线 | 下一项证明 | 可执行的验收 |
|---|---|---|
| S08 的解定义对应 | 将正式化中的 `RepresentsConvolution` 与论文对物理卷积 Bochner 积分和频率代表的约定逐项对照。 | 核对空间截面的 $P$ 零集与逐样本 Fourier 变换的谱测度零集。散度的 Wiener–Itô 级数作用由 S05 供应。 |
| S07 → S09 | 由已验证的方向 Wick 递推与离零测试的谱对偶，对每个内部时空点识别任意解的显式系数。 | 用所识别的物理核写出该解的二阶矩、展开与必要的 `cond_w`。保留 `equalOnHorizon` 和原点二阶识别作回归验证。 |
| S13 → S16 | 对实际向量混沌的谱代表和实际物理时间卷积 $\psi$ 作同一 Fourier 识别。现有 $\psi$ 联合可测、逐截面正确、几乎处处空间可积。 | 在每个 $(t,x)$ 证明对 $P$ 几乎所有 $\omega$、谱测度几乎所有 $\xi$ 的等式。用已证向量散度、初值、唯一性及负向定理闭合定理 1.1。[物理代表](WXZ/PhysicalConvolutionKernels.lean) · [实际向量散度](WXZ/PhysicalChaosDivergence.lean) |
| S06 → S10、S14 | 给已构造的实际 $I_n$ 证明实阶超压缩，保留 $(p-1)^{n/2}$，再对真实候选级数求和。 | 对每个有限实数 $p\ge2$ 和每个 $[0,T]\times\mathbb R$ 验证一致 $L^p$ 收敛及论文的粗矩界，完成命题 4.2 的矩估计部分。 |

S11、S12 已在同一候选场上验收。S13 继续验证该场的温和方程，S09 也可在正向存在完成后，由局部唯一性识别任意解的显式系数。矩渐近可并行推进 M01 的平方剖面与 M06 的 Brownian 路径和时钟。[实际候选场](WXZ/PhysicalCandidateField.lean) · [闭散度](WXZ/GaussianTotality.lean)

### S13 的 Fourier 代表识别

固定 $-1/4<H<1/2$、$t>0$ 和 $x\in\mathbb R$。记 $\psi(\omega,y)$ 为 `sampleWaveConvolution`，$V$ 为同一点的向量混沌和 `physicalVectorChaosCandidate`。已证 $\psi$ 联合可测、逐空间截面代表正确且几乎处处空间可积，$V$ 的散度等于标量场减一。[物理代表](WXZ/PhysicalConvolutionKernels.lean) · [向量混沌和](WXZ/PhysicalVectorChaos.lean) · [实际散度](WXZ/PhysicalChaosDivergence.lean)

1. **固定末频率 $\xi$。** 证明 $\widehat\psi(\cdot,\xi)$ 给出 $L^2(P;\mathbb C)$ 随机变量，把它与任意有限阶 Wiener–Itô 测试的期望移入空间和时间积分。沿用正号相位 $e^{i\xi y}$，核对 $1/2$ 波核系数以及谱测度中的 $(2\pi)^{-1}$。
2. **固定混沌阶 $n$。** 从时间递推识别上一步的确定性系数。前 $n$ 个坐标只作部分对称化，输出频率 $\xi$ 保持自由。分别核对零阶期望与一般 $x$ 的平移相位，并验证相应的有限阶积分配对。
3. **先在有界谱窗口上比较。** 将 $V$ 限制到窗口，以任意阶测试和测试族的稠密性，证明其展开与物理 Fourier 变换在乘积测度下相等。取递增窗口耗尽频域，再用 Fubini 得到定义要求的顺序，对 $P$ 几乎所有 $\omega$，对 $\mu_H$ 几乎所有 $\xi$，$V(\omega)(\xi)=\widehat\psi(\omega,\xi)$。
4. **组装正向存在与阈值。** 用该等式调用 `physicalCandidateField_solution_of_convolution_fourier`，再把得到的全局存在见证交给 `optimalSolvability_of_global_existence`。在正向区间，可把该显式解限制到任意给定时限，再由 `equalOnHorizon` 与任意解逐点比较，把显式系数、展开和二阶矩转给该解，完成 S09 所需识别。[构造的充分条件](WXZ/PhysicalChaosDivergence.lean) · [阈值定理](WXZ/PositiveSolvability.lean) · [局部唯一性](WXZ/WickDirectionalDuality.lean)

## 每次形式化后的回填

在 `lean/` 运行下列检查。内核回放以本轮的 PhysicalCandidateField 为例，实际验收时使用本轮修改的模块。变更台账时运行最后两条离线检查。

```sh
lake build WXZ
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ.PhysicalCandidateField
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。本计划对应 V06 之后的排期，下一次验证按实际完成内容登记。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)
