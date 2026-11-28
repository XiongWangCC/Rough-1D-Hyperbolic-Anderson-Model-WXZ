# WXZ 分阶段 Lean 形式化计划

本计划覆盖论文的 67 个源点。截至 V10，项目已验证定理 1.1、命题 1.4，以及命题 4.2 对所有有限实数 $p\ge2$ 的矩上界。阶段 4 已验收引理 2.1 的变分常数和引理 5.3 的精确势优化，当前主线是确定性势波的增长下界及其向随机解的转移，阶段 5 的 Brownian 构造可并行启动。两条路线将在定理 1.2 汇合。[V10 验收表](WXZ_源点分类与验收状态_V10.md) · [逐轮验收记录](FORMALIZATION_PLAN.md#wxz-log)

67 个源点中，43 项已验收、2 项条件通过、10 项部分完成、11 项待证明、1 项待作者核对。本计划的数学范围是原文的一维模型。定理 1.2 是下一个主定理里程碑，下一项优先验收的论文结果是引理 2.2（M02）。

## 里程碑与执行顺序

| 阶段 | 源点 | 可复用的结果 | 本阶段的交付与验收 |
|---|---|---|---|
| 0　模型与负向阈值 | P01–P03、N01–N09 | 给定噪声、解类型、二阶 Wick 等距、临界及以下局部非存在性 | P03 单独记录作者对量词、等价关系和归一化的核对。复用 N09 的局部非存在性继续下游证明。 |
| 1　确定性核与积分 | D01–D13 | D01–D12 已在实际核上验收，含引理 4.1 | D13 单独补引理 2.5 的两个完整渐近等价式，含首项常数。现有阶乘级数上界已用于命题 4.2。 |
| 2　给定噪声上的混沌 | S01–S08 | 标量与向量 Wiener–Itô 展开、闭散度判据、实谱对偶 | S06 已由维数一致的有限维 Mehler 收缩、同阶本征式与闭包延拓验收。S08 已验证任意局部场的 Bochner Fourier 表述与样本代表表述等价。 |
| 3　可解性及粗矩界 | S09–S16 | 定理 1.1、命题 1.4 的时间窗判据、实际解的展开及二阶矩 | S09–S16 均已验收。S10 的条带一致收敛与 S14 的粗矩界已在同一实际解上证明。 |
| 4　变分问题与下界 | M01–M05 | S07 的谱对偶、Wick 指数的矩、标量优化及实际随机解 | M01、M04 已验收。M02 需要由正谱值产生正基态，M03 需要把实际解的势测试识别为确定性波。两项汇入 M05。 |
| 5　Brownian 表示与上界 | M06–M14 | 截断估计、核伸缩、给定数学输入时的系数界及级数速率上界 | 构造随机时钟与相互作用；分别证明指数可积性和排列交叉项比较。汇入 M13 再推出 M14，保持精确指数。 |
| 6　矩渐近 | M15–M17 | 从双边界到联合极限，以及联合极限的两个特化 | 用同一解、同一组常数接上 M05 和 M14，依次验收命题 5.1、定理 1.2 和推论 1.3。 |
| 7　备注与光滑区 | R01–R09 | 负向阈值、弱初速度、离零谱测试及已有截断估计 | 随前置证据分别验收备注。R08 核对 BCC22，R09 最后拼接到 $1/2\le H<1$。 |

### 剩余 24 项怎样安排

下表每个源点只计一次。第二列给出本轮基线，第三列给出下一次推进时应拿到的证明。后文分阶段列出数学验收条件。

| 工作 | 当前状态 | 下一份交付 | 何时接入下游 |
|---|---|---|---|
| M02 | 部分完成 | 对谱值为正的实 Schwartz 势构造正基态；从现有 Picard 解证明经典波方程及有限条带导数界 | 从已构造的唯一有界温和解导出所有正谱值势的增长下界，供 M03 |
| M03、M05 | M03 部分完成，M05 待证明 | 把实际解与 Wick 指数的配对逐阶化为物理 Picard 系数，接上 M02 的增长界 | M05 以已验收的 M04 优化固定势的下界 |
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

固定 $-1/4<H<1/2$。V10 在论文假设下完成引理 2.1 和引理 5.3。确定性波的 Picard 级数、温和方程和条带内唯一性均已验证。余下的证明须将变分谱值的增长率实现为波的增长率，再将波的增长转移至同一随机场。

| 源点 | 已有证明 | 验收或下一项交付 |
|---|---|---|
| M01 · 已验收 | 将 Chen 的 $C_c^\infty$ 联合逼近运输到实线。由此得一般弱剖面的几乎处处上界、$(g^2)'=2gg'$ 及其正号 Fourier 导数公式。谱插值给出 $\|g^2\|_{\mathcal H}\le 4\|g\|_2^{1+H}\|g'\|_2^{1-H}$，包括零剖面。 | 已对实际单位剖面证明 $0<\mathsf G_H<\infty$ 及每个 $\kappa>0$ 的 $\mathsf G_H(\kappa)=\kappa^{2/(1+H)}\mathsf G_H$。M04 与 M09 可引用同一上确界。[引理 2.1](WXZ/VariationalProfileTheorem.lean) · [密度来源及许可](third-party/chen-h1/NOTICE.md) |
| M02 · 部分完成 | 有界可测势的有序物理核级数在有限条带一致收敛，是该条带上唯一的有界联合可测温和解。已给出精确的逐项阶乘上界与 $\cosh(t\sqrt{\|V\|_\infty})$ 上界。另已实现 $\Lambda(V)$ 的变分上确界，若它为正，则可选紧支撑光滑的正能量测试。 | 对每个 $\Lambda(V)>0$ 的可容许势，取得 $C^2\cap L^2$ 正本征函数，并从温和解导出经典波方程与条带导数界。已证的衰减、分部积分及配对 ODE 随即给出 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。[Picard 级数](WXZ/PotentialPicard.lean) · [温和方程与唯一性](WXZ/PotentialWaveEquation.lean) · [物理势的变分谱值](WXZ/PotentialSpectralValue.lean) · [两项显式输入的增长定理](WXZ/PotentialGrowth.lean) |
| M03 · 部分完成 | 实际解与 Wick 指数的期望配对等于全部谱核与势方向张量的内积之和。已证 Wick 指数的实数阶范数、实际 $\Lambda(V)$ 的伸缩、势的对偶范数伸缩，以及确定性波和平移势的对应。 | 将实际解每阶张量与势方向的配对识别为 $\int f_{n,t,x}\prod_j V(y_j)\,dy$，令全阶和等于确定性波。对每个固定 $x$ 代入 M02 的下界、Hölder 及缩放后的势。[实际解的指数测试](WXZ/WickExponentialExpansion.lean) · [势伸缩](WXZ/SchwartzPotentialDilation.lean) · [波的平移](WXZ/PotentialTranslation.lean) |
| M04 · 已验收 | 归一化稠密的实 Schwartz 势给出精确球面上确界 $\sqrt\kappa\|g^2\|_{\mathcal H}$。在球面交换势与单位剖面的优化后，$\sup_V\Lambda(V)=\kappa^{1/(1+H)}\mathsf G_H$。 | `common_C` 已在 $\Lambda(V)>0$ 的全部可容许实 Schwartz 势上证明精确的 $\mathsf K_H$，并处理 $H\le0$ 的奇异对偶权重。[球面逼近](WXZ/PotentialSphere.lean) · [引理 5.3](WXZ/PotentialOptimization.lean) |
| M05 · 待证明 | M04 已给出固定势目标的精确上确界。 | 将 M03 固定势下界优化，$t=0$ 单独用单位初值，为所有有限实数 $p\ge2,t\ge0,x\in\mathbb R$ 得到 $\|u(t,x)\|_p\ge\tfrac12 e^{\mathsf K_H t_{p,H}}$。 |

#### 下一批可单独验证的证明

| 顺序与源点 | 要证明的声明 | 怎样验收 |
|---|---|---|
| 4.1　M02，变分极值 | 在单位 $L^2$ 球面选最大化序列。用能量界控制一阶弱导数，在紧区间取收敛子列，以 $V(x)\to0$ 控制势能尾部。结合 $\Lambda(V)>0$ 与齐次性，证明极限仍有单位质量。 | 产出达到实际 $\Lambda(V)$ 的单位弱剖面。核对能量、弱导数和归一化都属于同一个极限。 |
| 4.2　M02，正基态 | 对非负极值剖面作紧支撑变分，得到 $\psi''=(\Lambda(V)-V)\psi$；由一维方程得到 $C^2$ 代表，用常微分方程的初值唯一性得出严格正性。 | 由 $\Lambda(V)>0$ 直接构造 `HasPositivePotentialEigenfunction V`。其可积性及前两阶导数的指数衰减可调用已验证的定理。[基态衰减](WXZ/GroundStateDecay.lean) |
| 4.3　M02，经典波（与 4.1 并行） | 对实际 Picard 场的一维 Duhamel 公式求导，处理光锥边界项，验证 $t=0$ 的右导数和有限条带上一、二阶导数的界。 | 对实 Schwartz 势构造 `HasClassicalPotentialWave V`。与 4.2 合用后，引理 2.2 只取论文给定的假设，推出每个 $t\ge0$ 的增长下界，再将 M02 升为已验收。[所需的两个输入](WXZ/PotentialGrowth.lean) |
| 4.4　M03，逐阶测试（与 M02 并行） | 对可容许势 $V$ 的噪声方向 $h_V$，证明第 $n$ 阶实际谱核与 $h_V^{\otimes n}$ 的内积等于物理 `potentialPicardTerm V n t x`。用同一势的乘积在置换下不变处理对称化；核对 Fourier 常数及零频的可积性。 | 得到对所有 $n$ 的等式，含第零阶的单位项。接到已有 Wick 指数的配对级数，推出 $\mathbb E[u(t,x)Z(h_V)]=w_V(t,x)$。[实际解的配对级数](WXZ/WickExponentialExpansion.lean) · [物理 Picard 项](WXZ/PotentialPicard.lean) |
| 4.5　M03，固定空间点 | 把 4.4 用于平移及伸缩后的势。在固定 $x$ 处用 Hölder 控制配对，再对平移参数取上确界以接入 4.3 的空间上确界。 | 得到适用于每个固定 $x$ 和所有有限实 $p\ge2$ 的固定势下界，保留 $-\log 2$ 和实际势的对偶范数。此时验收 M03。[平移公式](WXZ/PotentialTranslation.lean) · [伸缩公式](WXZ/SchwartzPotentialDilation.lean) |
| 4.6　M05，尖锐下界 | 将 4.5 应用于全部正谱值的可容许势，引用 M04 的精确上确界。$t=0$ 直接用单位初值。 | 在同一实际全局解上推出 $\|u(t,x)\|_p\ge\tfrac12\exp(\mathsf K_H t_{p,H})$，供阶段 6 与矩上界合并。[势的精确优化](WXZ/PotentialOptimization.lean) |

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

在 `lean/` 运行下列检查。内核回放以公共入口 WXZ 为准，并单独回放移植的高斯半群及 Sobolev 密度模块。变更台账时运行最后两条离线检查。

```sh
lake build WXZ
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ
LEAN_NUM_THREADS=1 lake env leanchecker --verbose MarkovSemigroups
LEAN_NUM_THREADS=1 lake env leanchecker --verbose ChenH1.Density
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。按分类表和论文编号覆盖表分别记录源点验收与论文覆盖。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)

**每轮记录格式**　记录「源点 ID｜本轮证明的声明与源码版本｜旧状态 → 新状态｜仍缺的数学前提｜构建、内核及台账检查结果」。例如 M01 在 V09 为部分完成，当时一般弱剖面的 Fourier 导数关系尚缺。V10 证明该关系、乘积界、变分上确界及伸缩后，M01 升为已验收。

**全文验收**　逐项核对 67 个源点，再核对 26 个论文编号项。对定理 1.1、1.2 及推论 1.3 从公共入口检查完整类型和原假设；复核每个外部定理的模型、常数及剩余参数。P03 记录作者核对的 TeX 和 Lean 版本、签认的量词及正式依赖图。论文保留开放的临界指数矩端点和高维问题，随文记录在对应位置。
