# WXZ 分阶段 Lean 形式化计划

V05 从 V04 基线 `927937c` 推进。67 个源点中，26 项已验收、3 项条件通过、18 项部分完成、19 项待证明、1 项待核对。引理 4.1 已在实际实张量上证明。给定噪声上的混沌候选场已在每个有限时间条带上一致 $L^2$ 收敛。**第一个主目标是完成正向区间的全局存在与唯一性，和 N09 合成定理 1.1。第二个主目标是对同一个解证明精确联合矩渐近，并导出推论 1.3。** 阶段编号表示交付顺序，可以同时推进有独立输入的工作。V06 起继续按实际验证结果追加轮次，一个阶段可跨多轮。[V05 分类表](WXZ_源点分类与验收状态_V05.md) · [源点、论文行号与验收标准](FORMALIZATION_PLAN.md#实施顺序及验收)

## 里程碑

| 阶段 | 可进入的条件 | 优先交付 | 阶段验收 |
|---|---|---|---|
| 0　复用基线与模型核对 | V05 | 复用 N01–N09。并行推进 P03 | 已有负向定理可直接调用。P03 以作者核对及冻结记录验收 |
| 1　确定性核 | D01–D12 已验收 | 供阶段 3 调用实际有序、全对称和保留末坐标的核。独立推进 D13 | 引理 4.1 的实张量版本已验收。引理 2.5 的完整数值渐近仍单列 |
| 2　实际噪声上的混沌与散度 | S01–S03、N07 及 S04 的标量正交展开、低阶兼容已具备 | 接出 Hilbert 值张量系数和 S05 散度公式。S06 超压缩、S07 谱对偶可并行。S08 汇合模型对应 | 给定噪声上的全阶等距、完备性及散度公式可供解构造调用 |
| 3　全局解和阈值 | D12 核界与 S10 的 $L^2$ 候选场已具备 | S09 任意解测试与 S11–S13 候选场验证汇合。组装 S14、S15、S16 | 得到正向全局解、唯一性、有限时间判据及定理 1.1 |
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
2. **S04 的 Hilbert 值系数。** 在噪声可测的 $L^2(\Omega;\mathcal H)$ 上构造分阶投影，将其具体识别为前 $n$ 个变量对称、末坐标保留的实张量。验收需要重建、唯一性与带 $n!$ 的 Parseval，使 S05 可对实际系数作全对称化。
3. **S05、S08 的散度对应。** 先对有限 Hilbert 值混沌证明散度把核全对称化并提升一阶。用对偶、截断及闭图证明无限级数的定义域充要条件。再核对物理时间卷积的 Fourier 代表和论文中的散度作用，分别消去 S08 的两项输入。
4. **S06 与 S07 分别验收。** S06 先对有限高斯多项式证明实数 $p\ge2$ 的超压缩，再延拓至同阶空间，保留因子 $(p-1)^{n/2}$。S07 确定加权谱对偶、配对公式与所需测试类的稠密性，供 S09 和 M04 调用。N08 的二阶乘积测试分离引理可作低阶校验。

上游复用按声明和具体假设核对。Rough-SHE-SWE 的 Fourier 归一化、Chen 项目的有限 Wick 公式和 Sobolev 接口均有固定版本索引。每次接入时验证适用的噪声、测度和常数。尤其要检查超压缩依赖链中的数学公理。[二阶基准](WXZ/SecondWickIsometry.lean) · [多项式全性](WXZ/GaussianTotality.lean) · [上游复用清单](SOURCE_AND_REUSE.md)

### 阶段 3　分开构造解和证明任意解唯一

| 路线 | 前置与验收 |
|---|---|
| 任意解的必要性与唯一性 · S09 | 从候选解的温和方程和 S05 的多项式测试递推。用 D03、S07 和极化识别每个阶、每个空间点的系数。由 S04 的分级完备性推出精确二阶矩和两个候选解在每个时空点的 $L^2$ 相等。整个推导对任意候选解成立。 |
| 构造具体候选场 · S10、S11 | V05 的 `physicalChaosCandidate` 是逐点噪声可测的 $L^2$ 等价类。`physicalChaosTerm_uniform` 已在每个 $[0,T]\times\mathbb R$ 给出一致收敛，`physicalChaosCandidate_norm_sq` 已给出含零阶的精确二阶矩。S11 需选择时空与样本联合可测的同一版本并证明局部界。另用 S06 与阶乘级数上界扩展至所有有限实 $p\ge2$，得到 S10 所需的粗矩界。 |
| 初值与温和方程 · S12、S13 | 对同一个版本核对 $t=0$ 的单位位移和 Schwartz 测试意义的零初速度，含 $-1/4<H\le0$。在卷积级数中保留积分变量，对应物理时空卷积与谱极限，再由散度的定义域与闭性得到温和等式。 |
| 主定理与判据 · S14–S16 | 用上述两路得到正向全局解及唯一性，以所有实 $p\ge2$ 的粗矩界完成 S14。就 S16 的目标类型，可在 $L^2$ 存在和唯一性就绪时先与 N09 组装，使用同一个给定噪声与散度。S15 的必要性取自 S09。充分性由二阶能量有限推出 $H>-1/4$，再将正向全局解限制到给定时间窗，涵盖 $T=\infty$。 |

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

## V05 后的下一轮工作单

| 并行路线 | 下一项证明 | 可执行的验收 |
|---|---|---|
| S04 → S05 → S08 | 将 Hilbert 值噪声可测变量的每阶分量识别为保留末坐标的实际张量。先在有限多项式上验证散度对偶与全对称升阶的计算，再取闭图极限。 | 在给定 $W$ 上检验域判据的充要性和散度值，特别核对常数与一阶坐标。S08 另须核对物理卷积的 Fourier 代表条件。 |
| S07 → S09 | 完成分数 Laplacian 的加权谱对偶、配对与离零测试类的稠密性。用 S05 的测试式，从任意候选解的温和方程逐阶递推，极化识别全部物理张量。 | 任意内部时间和任意空间点都可调用。由标量展开的唯一性取得两个候选解的逐点 $L^2$ 相等，并使任意解满足混沌判据和二阶矩公式。保留 N08 的原点二阶回归。 |
| S11 → S12 | 在现有 `physicalChaosCandidate` 上证明时空 $L^2$ 连续性，选取联合可测版本并核对局部矩界。在同一版本上处理初位移与空间弱初速度。 | 验证 $t=0$ 的单位位移及右极限，对每个实 Schwartz 测试函数证明配对除以 $t$ 后收敛到零，含 $-1/4<H\le0$。 |
| S11、S05 → S13 | 将 `physicalPartialTensor` 的级数与该版本的时间卷积对应。先识别物理 $L^1$ 极限与谱代表，再以 S05 的双向域判据和闭性计算散度。 | 对每个 $(t,x)$ 得到代表、散度域成员资格及同一场的温和等式。将这一构造与 S09 汇合，验证 S15 和 S16。 |
| S06 → S10、S14 | 给已构造的实际 $I_n$ 证明实阶超压缩，保留 $(p-1)^{n/2}$，再对真实候选级数求和。 | 对每个有限实数 $p\ge2$ 和每个 $[0,T]\times\mathbb R$ 验证一致 $L^p$ 收敛及论文的粗矩界，完成命题 4.2 的矩估计部分。 |

S11 和 S12 可以从已验收的 D12 和 S10 的平方可积候选场先行。S09 仅使用任意候选解的定义与测试关系，S13 验证所构造的场。精确矩渐近分支仍可并行推进 M01 的平方剖面与 M06 的 Brownian 路径和时钟。[物理候选场](WXZ/PhysicalChaosSeries.lean) · [闭散度](WXZ/GaussianTotality.lean)

## 每次形式化后的回填

在 `lean/` 运行下列检查。内核回放以本轮的 PhysicalPartialTensor 为例，实际验收时使用本轮修改的模块。变更台账时运行最后两条离线检查。

```sh
lake build WXZ
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ.PhysicalPartialTensor
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。本计划对应 V05 之后的排期，下一次验证按实际完成内容登记。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)
