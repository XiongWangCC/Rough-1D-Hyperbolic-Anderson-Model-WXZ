# WXZ 分阶段 Lean 形式化计划

本计划覆盖论文的 67 个源点。截至 V09，项目已验证定理 1.1、命题 1.4，以及命题 4.2 对所有有限实数 $p\ge2$ 的矩上界。当前主线进入阶段 4 的变分常数与矩下界，阶段 5 的 Brownian 构造可并行启动。两条路线将在定理 1.2 汇合。[V09 验收表](WXZ_源点分类与验收状态_V09.md) · [逐轮验收记录](FORMALIZATION_PLAN.md#wxz-log)

67 个源点中，41 项已验收、2 项条件通过、11 项部分完成、12 项待证明、1 项待作者核对。本计划的数学范围是原文的一维模型。定理 1.2 是下一个主定理里程碑，引理 2.1（M01）是下一项优先验收的论文结果。

## 里程碑与执行顺序

| 阶段 | 源点 | 可复用的结果 | 本阶段的交付与验收 |
|---|---|---|---|
| 0　模型与负向阈值 | P01–P03、N01–N09 | 给定噪声、解类型、二阶 Wick 等距、临界及以下局部非存在性 | P03 单独记录作者对量词、等价关系和归一化的核对。复用 N09 的局部非存在性继续下游证明。 |
| 1　确定性核与积分 | D01–D13 | D01–D12 已在实际核上验收，含引理 4.1 | D13 单独补引理 2.5 的两个完整渐近等价式，含首项常数。现有阶乘级数上界已用于命题 4.2。 |
| 2　给定噪声上的混沌 | S01–S08 | 标量与向量 Wiener–Itô 展开、闭散度判据、实谱对偶 | S06 已由维数一致的有限维 Mehler 收缩、同阶本征式与闭包延拓验收。S08 已验证任意局部场的 Bochner Fourier 表述与样本代表表述等价。 |
| 3　可解性及粗矩界 | S09–S16 | 定理 1.1、命题 1.4 的时间窗判据、实际解的展开及二阶矩 | S09–S16 均已验收。S10 的条带一致收敛与 S14 的粗矩界已在同一实际解上证明。 |
| 4　变分问题与下界 | M01–M05 | S07 的谱对偶、Wick 指数的矩、标量优化及实际随机解 | M01 与 M02 并行启动，汇入 M03、M04，验收 M05 对实际解的精确下界。 |
| 5　Brownian 表示与上界 | M06–M14 | 截断估计、核伸缩、给定数学输入时的系数界及级数速率上界 | 构造随机时钟与相互作用；分别证明指数可积性和排列交叉项比较。汇入 M13 再推出 M14，保持精确指数。 |
| 6　矩渐近 | M15–M17 | 从双边界到联合极限，以及联合极限的两个特化 | 用同一解、同一组常数接上 M05 和 M14，依次验收命题 5.1、定理 1.2 和推论 1.3。 |
| 7　备注与光滑区 | R01–R09 | 负向阈值、弱初速度、离零谱测试及已有截断估计 | 随前置证据分别验收备注。R08 核对 BCC22，R09 最后拼接到 $1/2\le H<1$。 |

### 剩余 26 项怎样安排

下表每个源点只计一次。第二列给出本轮基线，第三列给出下一次推进时应拿到的证明。后文分阶段列出数学验收条件。

| 工作 | 当前状态 | 下一份交付 | 何时接入下游 |
|---|---|---|---|
| M01、M02 | M01 部分完成，M02 待证明 | M01 先做实线弱导数的光滑逼近与平方求导。M02 可同时证明确定性势的 Picard 级数收敛 | M01 供 M04、M09 共用。M02 的增长界供 M03 |
| M03、M04、M05 | M03、M04 部分完成，M05 待证明 | 将 Wick 指数测试的每阶配对识别为 Picard 系数；独立完成固定半径的对偶优化 | M03、M04 在 M05 合并，得到实际解的尖锐下界 |
| M06、M07、M08 | M06 部分完成，M07、M08 待证明 | 在辅助概率空间实现双路径双时钟，再取截断的可测极限、计算全部有符号矩 | M07 供 M10；M08 供 M11、M12 和 R06 |
| M09、M10 | 均待证明 | 固定频带上验证大偏差原理的假设，再用 M07 控制高频尾 | M10 为 M13 提供严格次临界的指数可积性 |
| M11、M12 | M11 待证明，M12 部分完成 | 先做全排列频率比较；接上 M08 后估计单位时间全对称核的平方范数 | M12 为 M13 提供实际核与 Brownian 矩的比较 |
| M13、M14 | M13 条件通过，M14 部分完成 | 先写出“实际核系数界推出实际解矩上界”的推论，再以 M01、M10、M12 消去 M13 的前提 | M14 给出与 M05 同一常数的尖锐上界 |
| M15、M16、M17 | M15 待证明，M16 部分完成，M17 条件通过 | 合并同一解的双边界，验收联合极限，最后特化两种单参数极限 | 依次交付命题 5.1、定理 1.2、推论 1.3 |
| D13、R01、R02、R03、R05、R06、R08、R09 | D13、R01、R02、R05 部分完成，其余待证明 | D13 的 Gamma 渐近优先供应 M12。R01 的标量积分及 R08 的文献核对可同时做；其余按阶段 7 回填 | D13 的完整级数等价式、R03 的上确界及光滑区延拓各自验收 |
| P03 | 待作者核对 | 对照论文签认模型、量词、常数与相等方式，冻结声明后复核依赖图 | 与数学证明并行，计入全文验收 |

### 阶段 0　沿用已验收的底座

- **版本与声明。** 沿用 P01、P02 的工具链和模型类型。P03 核对 `IsSkorokhodSolutionOn`、`OptimalSolvability`、`MomentTheoremFor` 的时间量词、噪声可测性、解的相等方式和常数见证。作者核对后冻结声明并复核正式证明图。该项与数学实现并行。[主声明](WXZ/Manuscript.lean) · [源码依赖图](proof-dependencies.tsv)
- **负向可解性。** N01–N06 已给出候选解测试与显式核发散，N07 给出二阶等距，N08、N09 完成谱代表识别与局部非存在性。后续复用 `no_local_solution_of_le_neg_quarter`。N01–N03 提供温和方程测试与 Fourier 配对，N04 在稠密测试类识别二阶配对，N05 用有限正交 Wick 测试族给出能量上界，N06 给出其谱能量发散，N07–N09 将有限二阶张量与同一核比较。若调整复用接口，回放 N09 并核对临界点及无限时限实例。[负向定理](WXZ/SecondSpectralIdentification.lean#L189)

### 阶段 1　从物理核到引理 4.1

| 工作单元 | Lean 交付与独立验收条件 |
|---|---|
| 已验收 D03 | `physicalOrderedKernel_eq_simplexIntegral`、`physicalOrderedKernel_mass` 与 `spatialFourier_physicalOrderedKernel` 提供严格单纯形积分、空间绝对可积性及任意阶变换。低阶兼容性复用 `orderedSpectralKernel_two`，零频复用 `orderedSpectralKernel_zero_frequency`。 |
| 已验收 D07、D09 | `physicalOrderedEnergy_dilate`、`physicalSymmetricEnergy_dilate` 已保留乘积谱测度和时间幂。`physicalOrderedEnergy_damped_eq` 与 `physicalOrderedEnergy_damped_bound` 连接实际物理核、全频预解式及逐点有限性。 |
| 已验收 D10 | `physicalOrderedTensor_ae`、`physicalSymmetricTensor_ae` 及相应平方范数等式将实际 Fourier 核与给定噪声的实张量对应。`physicalPartialTensor_ae` 在 $n+1$ 阶只平均前 $n$ 个坐标，末变量固定。`physicalPartialTensor_norm_le` 给出其范数收缩。[有序及全对称张量](WXZ/PhysicalTensorPower.lean) · [部分张量](WXZ/PhysicalPartialTensor.lean) |
| 已验收 D12 | `physicalTensor_gamma_factorial_bounds` 证明引理 4.1。每个 $-1/4<H<1/2$ 有同一 $K(H)>0$，对所有 $n\ge1,t\ge0,x$ 同时给出未对称张量的 Gamma 界、阶乘界及全对称平方范数的收缩。本地覆盖登记为 `same-assumptions`，外部 comparator 尚待核对。[引理 4.1](WXZ/PhysicalTensorPower.lean) · [覆盖台账](coverage.yaml) |
| D13 的两种交付 | 先用已有阶乘级数上界供应 S10、M14 所需的速率余量。引理 2.5 单独验收完整 Stirling、Gerhold 渐近等价式及首项常数。 |

D01、D02 给出波核 Fourier 和 Laplace 变换，D04 给出有序信号的阻尼时间 Plancherel，D05、D06 给出标量和乘积空间的预解式估计。D08 控制全对称及部分对称平均，D11 计算伸缩后的 Gamma 积分。D13 的第一项交付是证明原文 `stir` 的 Gamma 比值等价式，保留与 $n$ 有关的幂次供 M12 使用；再对每个 $a>0$ 证明 `series-asymp` 的级数比值趋于 $1$，包括首项常数 $(2\pi)^{(1-a)/2}/\sqrt a$。M14 可直接使用已验收的单侧级数界。[物理波核](WXZ/WaveFourier.lean) · [时间递归](WXZ/OrderedKernel.lean) · [累计频率](WXZ/CumulativeFrequency.lean) · [时间等式](WXZ/KernelPlancherel.lean) · [空间界](WXZ/KernelWeight.lean)

### 阶段 2　从二阶等距到全阶 Wiener–Itô 理论

S01 固定给定噪声的谱空间，S02 固定物理解和逐点唯一性的含义，S03 给出高斯多项式全性和闭散度。这三项已验收，下面的积分与解都在同一个给定噪声上构造。

1. **S04 的标量展开。** 在给定 $W$ 生成的 $L^2(\sigma(W))$ 上，`homogeneousChaos_isHilbertSum`、`exists_spectralWienerIto_expansion` 和 `spectralWienerIto_expansion_unique` 给出直和、唯一系数、重建及含 $n!$ 的 Parseval。`spectralWienerIto_zero_equiv`、`spectralWienerIto_one_equiv`、`spectralWienerIto_two_compat` 在整个相应空间上对应常数、原噪声和原有二阶张量积分。[标量分解](WXZ/WienerItoDecomposition.lean) · [低阶兼容](WXZ/SpectralWienerItoLowOrder.lean)
2. **S04 的 Hilbert 值系数。** `vectorHomogeneousChaos_isHilbertSum` 对任意完备实 Hilbert 目标给出噪声可测空间的正交直和。在 $\mathcal H$ 值情形，`vectorSpectralIntegral` 积分前 $n$ 个对称坐标，保留末坐标为输出。`vectorSpectralCoefficient_expansion` 给出原变量的 $L^2$ 重建及带 $n!$ 的 Parseval，S05 可对其系数作全对称化。[向量直和](WXZ/HilbertChaos.lean) · [向量谱积分与系数](WXZ/VectorSpectralIntegral.lean)
3. **S05、S08 的散度对应。** `domain_iff_chaosSummable` 与 `graph_iff_chaosSeries` 已将向量系数全对称化、提升一阶的级数与给定噪声的闭散度定义域及散度值对应。S08 从任意场的联合可测性、局部矩形界和时间 Bochner 可积性出发，已证明物理卷积的 Bochner Fourier 代表与逐样本代表等价，且原温和方程与同一噪声上的升阶级数表述等价。[解定义的对应](WXZ/BochnerPhysicalConvolution.lean) · [散度图与级数判据](WXZ/ChaosDivergenceCriterion.lean) · [本地代表谓词](WXZ/RandomField.lean)
4. **S06 与 S07 分别验收。** S06 已在给定噪声的同阶空间中证明实数 $p\ge2$ 的超压缩，保留因子 $(p-1)^{n/2}$。S07 已证明加权谱对偶、带 $1/(2\pi)$ 的物理配对、离零光滑测试的稠密性，以及 $H\le0$ 时连续对偶谱代表的零频条件，供 M04 与 R02 调用。N08 的二阶乘积测试分离引理可作低阶校验。[加权谱对偶](WXZ/WeightedSpectralDuality.lean)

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

在整个阶段固定 $-1/4<H<1/2$。M01 要求对任意实 $g\in W^{1,2}(\mathbb R)$ 先证明乘积界，求变分上确界时才要求 $\|g\|_2=1$。以下各行分别登记 Lean 声明，沿用原源点 ID。

| 源点与顺序 | 实施内容 | 可独立验收的结果 |
|---|---|---|
| M01 · 实线上的逼近 | 把 Chen 的一维坐标等距运输到 $\mathbb R$，核对 Lebesgue 测度、测试函数与分部积分公式，再调用 `H1Density.h1TestDense 1`。 | 对任意满足弱导数恒等式的 $g,d\in L^2$，给出**同一列**紧支撑光滑函数 $\phi_n$，使 $\phi_n\to g$、$\phi_n'\to d$ 同时在 $L^2$ 收敛。 |
| M01 · 平方的弱导数 | 用已证紧支撑剖面的点态估计和几乎处处收敛子列得到一般剖面的本质上界。借助 $L^1$ 收敛在测试函数积分中过极限。 | 给出 $g^2,2gd\in L^1\cap L^2$，并在原测试类上证明 $(g^2)'=2gd$；普通 $L^2$ 代表的逐点界以几乎处处表述。 |
| M01 · 平方的谱代表 | 置 $s=1/2-H$，证明具体平方及其导数的正号 Fourier 变换满足乘子 $-i\xi$。将它和上一步的可积性传给已验证的 `exists_spectralProfile_interpolation`。该定理已在零阶和一阶能量之间完成 Hölder 插值并构造 Hermitian 谱向量。 | 对每个 $g$（含零剖面）证明 $\|g^2\|_{\mathcal H}\le C_H\|g\|_2^{1+H}\|g'\|_2^{1-H}$，常数只依赖 $H$，归一化为 $(2\pi)^{-1}$。 |
| M01 · 上确界与伸缩 | 给出一个单位测试剖面。令 $g_a(x)=\sqrt a\,g(ax)$，验证此变换与逆变换保持弱导数定义；平方剖面的谱范数乘 $a^{1-H}$，导数平方范数乘 $a^2$。 | 上界、非空性和小 $a$ 时的正值共同给出 $G>0$ 和 `IsVariationalConstant H G`。双向伸缩给出对每个 $\kappa>0$ 的 $\mathsf G_H(\kappa)=\kappa^{2/(1+H)}G$。到此验收引理 2.1。 |
| M02 · 确定性波 | 先对实 Schwartz 势 $V$ 证明单位初位移、零初速度的 Picard 级数收敛；定义变分谱值 $\Lambda(V)$。在 $\Lambda(V)>0$ 时取得正的可积基态及分部积分所需的导数衰减。 | 将波与基态配对，得到标量 ODE 和初值，对全部 $t\ge0$ 导出 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。 |
| M03 · 随机解的势测试 | 展开 Wick 指数，用全阶等距将与实际解的配对逐阶识别为 $w_V$ 的 Picard 系数。证明解的平移同分布，或平移势并验证对偶范数及势波方程的平移公式。 | 对**每个固定 $x$**、每个可容许且 $\Lambda(V)>0$ 的势得到势测试下界。Hölder 的代价为 $\|V\|_{\mathcal H^*}^2/[2(p-1)]$，再用势的伸缩产生 $t_{p,H}$。 |
| M04 · 球面优化 | 在半径 $\sqrt\kappa$ 的对偶球面上，以离零光滑谱测试逼近并重新归一化。配对的上确界为 $\sqrt\kappa\|g^2\|_{\mathcal H}$。在 $H\le0$ 时保留测试势在零频消失的限制。 | 交换剖面与势的上确界，证明可取 $\Lambda(V)>0$ 的逼近势，然后调用 `VariationalConstant.isGreatest_profile` 得到 $\mathsf K_H$。 |
| M05 · 交付下界 | 将 M03、M04 应用于同一解，$t=0$ 单独用单位初值。 | 对所有有限实数 $p\ge2$、$t\ge0$、$x\in\mathbb R$，得到 $\|u(t,x)\|_p\ge\tfrac12 e^{\mathsf K_Ht_{p,H}}$。 |

**M01 已通过的子步骤**　已有紧支撑 $C^1$ 剖面的逐点界。对满足 Fourier 导数关系的 $L^1\cap L^2$ 函数对 $(f,d)$，V09 给出了 $f$ 的谱代表及范数插值界，保留精确的 $(2\pi)^{-1}$。单位剖面的平方在零频的 Fourier 值为 $1$；若有谱代表，它唯一且范数为正。满足论文变分定义的实数也至多有一个。这些结果可用于 M01 的正性和 M15 的常数识别。[光滑剖面估计](WXZ/SobolevProfileBound.lean) · [频谱插值](WXZ/ProfileFrequencyInterpolation.lean) · [谱代表与常数唯一性](WXZ/VariationalWitness.lean) · [变分定义](WXZ/Manuscript.lean)

**上游复用**　Chen 的密度结果与本项目使用同一 Mathlib 提交 `56a0058`。首个交付先核对一维坐标、保体积性和测试函数导数；引用 Fourier 梯度定理时再换算普通频率与角频率。Rough-SHE-SWE 的复用清单用于对照 Fourier 约定，实际证明沿用本项目 D01 的变换、S07 的带权对偶及现有的标量优化。[Chen 固定版本的密度定理](https://github.com/chenle02/stratonovich-ham-second-moment-lean/blob/06bda0f397275b8592f0190a398fd0b2f12c7cdc/StratonovichHAMSecondMoment/H1Density.lean#L575) · [复用清单](SOURCE_AND_REUSE.md) · [谱对偶](WXZ/WeightedSpectralDuality.lean) · [标量优化](WXZ/VariationalConstant.lean)

### 阶段 5　Brownian 表示与尖锐上界

设 $\lambda_*=(2/\mathsf G_H)^{(1+H)/2}$。M06–M10 使用辅助 Brownian 概率空间；M11、M12 通过数值矩把它与原噪声上的确定性混沌核联系起来。

| 源点 | 先做什么 | 验收条件 |
|---|---|---|
| M06 | Mathlib 提供有限维高斯投影族和 `IsBrownianReal`。实现标准连续路径，在乘积空间构造两条独立路径和两个独立 Exp(1) 时钟，验证四者的联合独立性。 | 两路径截断量 $Y_R(s,t)$ 及单路径量 $X_R(t)$ 联合可测。在对称频带上证明 $Y_R$ 实值，使随机时钟求值有定义。 |
| M07 | 用增量特征函数和时间单纯形排列控制正偶数阶尾矩；先取得固定时间及随机时钟的 $L^2$ 极限。 | 构造联合可测版本并证明 $Y(\tau,\tau')=\mathbf Y$ 几乎必然。尾界包含 $(n!)^2R^{-(2H+1/2)n}$，可推出尾差的平方根指数可积性。 |
| M08 | 将截断量的有符号矩转成非负的 Fourier 排列积分。用高阶偶矩控制去截断，在积分端换元 $\xi=\sqrt2\,\eta$。 | 对**每个整数** $n\ge1$（含奇数）证明 $\mathbb E[\mathbf Y^n]=(2^{-H}/\pi)^n F_n(0)$。 |
| M09 | 在 MV16 的平移轨道紧化上建立占用测度大偏差原理，核对总质量至多 $1$、速率 $\tfrac12\sum_j\|g_j'\|_2^2$；证明固定频带泛函有界连续，使 DZ10 的 Varadhan 引理可用。 | 固定时间速率上界为 $2^{(1-H)/(1+H)}\lambda^{2/(1+H)}\mathsf G_H$。积分掉单个时钟后，对每个 $\lambda<\lambda_*/2$、$\lambda>0$ 得指数可积。引用的定理若仍是 Lean 参数，逐项登记于覆盖表。 |
| M10 | 将有限带的双路径上界与 M07 高频尾合并，选 Hölder 指数留出与临界值之间的余量。 | 在实际 $\mathbf Y$ 上，对每个 $0<\lambda<\lambda_*$ 验证 $\mathbb E\exp(\lambda\sqrt{\lvert\mathbf Y\rvert})<\infty$。 |
| M11 | 先对全排列和证明确定性比较 $\int F_n(\omega)/(1+\omega^2)\,d\omega\le C_H n^{3/2-H}F_n(0)$。此步可与 M06–M10 并行。 | 接 M08 的零频等式，得到积分与有符号矩之间的精确指数因子。 |
| M12 | 先平均各排列的复 Laplace 振幅，再平方做 Plancherel。接入 M11、D07 及 Gamma 比较，保留排列间的交叉项。 | 单位时间物理对称核的平方范数上界含 $n^2/(n!)^{2H+4}$、$[2^{H-1}/(1+H)^{2+2H}]^n$ 和 $\mathbb E[\mathbf Y^n]$。 |
| M13 | 为 `coefficient_bound_of_brownian_comparison` 依次提供 M01 的 $G$、M10 的指数矩、M12 的比较式和实际核序列。 | 对每个 $\delta>0$，一常数 $C_{H,\delta}$ 控制全部 $n\ge0$ 的实际系数。检查 $n=0$ 的归一化及 `VariationalConstant.sharpCoefficient_base`。 |
| M14 | 可先用 S06、S10、D07 和现有单侧阶乘级数引理写出以 M13 为前提的实际解上界。设 $a=H+1/2$，先选 $\delta$，再选级数估计的余量。 | 接上已消去前提的 M13，得到 $\|u(t,x)\|_p\le C_{H,\varepsilon}e^{(\mathsf K_H+\varepsilon)t_{p,H}}$。每个 $\varepsilon>0$ 的同一常数适用于所有 $p,t,x$。各阶能量与 $x$ 无关的已证等式可直接用于这一侧。 |

这条路线中，M10 和 M12 分别提供指数可积性与核比较，缺少任何一项时 M13 都保留“条件通过”。[路径截断量](WXZ/Occupation.lean) · [条件系数定理](WXZ/BrownianMoments.lean) · [时间伸缩](WXZ/PhysicalSymmetricFourier.lean) · [阶乘级数](WXZ/FactorialRate.lean)

### 阶段 6　联合极限及两个特化

记 $S=t_{p,H}=(p-1)^{1/(2H+1)}t^{(2H+2)/(2H+1)}$，并令 $\mathsf K_H=(1+2H)\mathsf G_H^{(1+H)/(1+2H)}/[2(1+H)^{(2+2H)/(1+2H)}]$。

| 源点 | 前置 | 最终声明的验收条件 |
|---|---|---|
| M15 · 命题 5.1 | M05、M14 | 在同一实际解、同一变分常数上合并双边界。下界保留 $1/2$；每个 $\varepsilon>0$ 的上界常数先于 $p,t,x$ 选取，覆盖 $t=0$。 |
| M16 · 定理 1.2 | M01、M15、S14 | 从 `import WXZ` 可直接调用以 `MomentTheoremFor W` 为结论的定理。它覆盖该 $W$ 的任意全局解；$t\ge0$ 的有限矩和每个固定 $x$ 的联合极限共用同一个变分见证。极限只要求 $p\ge2,t>0,S\to\infty$，包括 $p\to\infty,t\downarrow0$ 但 $S\to\infty$ 的情形。 |
| M17 · 推论 1.3 | M16 | 将 M16 交给 `corollary_of_exactMoments`，得到固定 $p\ge2$ 时的常数 $\mathsf K_H(p-1)^{1/(2H+1)}$，以及固定 $t>0$ 时的常数 $\mathsf K_H t^{(2H+2)/(2H+1)}$。 |

[实际解的有限矩](WXZ/GlobalMomentBounds.lean) · [联合极限的现有推论](WXZ/MomentLimits.lean) · [根声明与推论](WXZ/Manuscript.lean)

### 阶段 7　备注、文献和光滑区间

| 源点 | 启动条件 | 交付与验收 |
|---|---|---|
| R01 · 谱积分判据 | 可立即做标量积分，复用 S16 | 对 $H<1,s>0$ 证明积分有限当且仅当 $H>1-s$，含临界处的发散。代入 $s=1$ 时在 $-1/4<H\le0$ 仍有解，代入 $s=3/2$ 时在 $-1/2<H\le-1/4$ 虽积分有限却无解。核对 CDST25 的非负协方差假设。 |
| R02 · 符号与尺度 | 共享 R01 的协方差测试；已具 S07 | 可取非负测试 $\varphi(x)=x^2e^{-x^2/2}$，用 Fourier 公式和分部积分证明协方差在它上面取负值；再证明 $H\le0$ 时非零可容许势变号，并接入 M05、M11、M16 核对粗糙区的尺度。 |
| R03 · 临界参数 | M10、M05、M12 及上界的求和论证 | 用严格次临界有限性及严格超临界的反证，得到可积参数集合的上确界 $\lambda_*$。$\lambda=\lambda_*$ 的取值按论文保留开放。 |
| R04、R07 · 积分次序及初速度 | 已验收 | 复用任意解在 $H\le0$ 的瞬时核代表障碍和空间弱初速度；逐点速度在 $H>0$、$H=0$、$H<0$ 的分界均已验证。[积分顺序](WXZ/InstantaneousWaveObstruction.lean) · [点态初速度](WXZ/PointwiseInitialVelocity.lean) |
| R05 · 截断解释 | M06、M07 | 从截断的逐路径界和独立时钟得到截断量的各阶矩，接上全频双路径极限和随机时钟处的几乎必然等式。 |
| R06 · 有符号矩的阶乘增长 | M08、M10 | 下界用 M08 的正排列积分；上界用 M10。两侧以只依赖 $H$ 的正数控制 $\mathbb E[\mathbf Y^n]/(n!)^2$，包括奇数阶。 |
| R08 · BCC22 对应 | 文献核对可立即启动 | $H=1/2$ 用一维空间白噪声分支，$1/2<H<1$ 用 $\alpha=2-2H$ 的 Riesz 协方差分支。核对噪声强度、解定义及 $\mathcal M(\gamma,1)=2^{(1-H)/(1+H)}\mathsf G_H$；外部输入另列。 |
| R09 · 光滑区延拓 | R08、S16、M16、M17 | 拼接后，可解性判据覆盖 $H<1$，矩渐近及推论覆盖 $-1/4<H<1$。分别检查 $H=1/2$ 和开端点 $H=1$。 |

[论文的延拓与开放问题](../WXZ26_HAM_main.tex#L793) · [引用及版本](SOURCE_AND_REUSE.md)

## 每次形式化后的回填

在 `lean/` 运行下列检查。内核回放以公共入口 WXZ 为准，并单独回放移植的高斯半群模块。变更台账时运行最后两条离线检查。

```sh
lake build WXZ
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ
LEAN_NUM_THREADS=1 lake env leanchecker --verbose MarkovSemigroups
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。按分类表和论文编号覆盖表分别记录源点验收与论文覆盖。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)

**每轮记录格式**　记录「源点 ID｜本轮证明的声明与源码版本｜旧状态 → 新状态｜仍缺的数学前提｜构建、内核及台账检查结果」。例如 M01 本轮为“部分完成 → 部分完成”：已验收带 Fourier 导数关系的频谱插值；将该关系用于所有弱 Sobolev 剖面的平方仍是下一轮的任务。

**全文验收**　逐项核对 67 个源点，再核对 26 个论文编号项。对定理 1.1、1.2 及推论 1.3 从公共入口检查完整类型和原假设；复核每个外部定理的模型、常数及剩余参数。P03 记录作者核对的 TeX 和 Lean 版本、签认的量词及正式依赖图。论文保留开放的临界指数矩端点和高维问题，随文记录在对应位置。
