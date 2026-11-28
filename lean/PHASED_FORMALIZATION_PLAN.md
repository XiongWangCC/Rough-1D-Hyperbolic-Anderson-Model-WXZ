# WXZ 分阶段 Lean 形式化计划

截至 V11，阶段 4 的 M01–M05 已全部验收。对 $-1/4<H<1/2$、每个有限实数 $p\ge2$、$t\ge0$ 和指定位置 $x$，实际全局解满足 $\lVert u(t,x)\rVert_p\ge\tfrac12\exp(\mathsf K_H t_{p,H})$。此前已验证定理 1.1、命题 1.4 和命题 4.2 的粗矩上界。命题 5.1 的尖锐上界、定理 1.2 的联合极限及推论 1.3 对实际解的结论仍待证明。[命题 5.1 的下界](WXZ/PotentialMomentLower.lean) · [V11 验收表](WXZ_源点分类与验收状态_V11.md) · [逐轮验收记录](FORMALIZATION_PLAN.md#wxz-log)

67 个源点中，46 项已验收、2 项条件通过、8 项部分完成、10 项待证明、1 项待作者核对。按本轮要求，形式化工作在阶段 4 的尖锐下界处暂停。阶段 5–7 保留原有顺序，列出恢复工作时可采用的路线及验收条件。

## 里程碑与执行顺序

| 阶段 | 源点 | 可复用的结果 | 本阶段的交付与验收 |
|---|---|---|---|
| 0　模型与负向阈值 | P01–P03、N01–N09 | 给定噪声、解类型、二阶 Wick 等距、临界及以下局部非存在性 | P03 单独记录作者对量词、等价关系和归一化的核对。复用 N09 的局部非存在性继续下游证明。 |
| 1　确定性核与积分 | D01–D13 | D01–D12 已在实际核上验收，含引理 4.1 | D13 单独补引理 2.5 的两个完整渐近等价式，含首项常数。现有阶乘级数上界已用于命题 4.2。 |
| 2　给定噪声上的混沌 | S01–S08 | 标量与向量 Wiener–Itô 展开、闭散度判据、实谱对偶 | S06 已由维数一致的有限维 Mehler 收缩、同阶本征式与闭包延拓验收。S08 已验证任意局部场的 Bochner Fourier 表述与样本代表表述等价。 |
| 3　可解性及粗矩界 | S09–S16 | 定理 1.1、命题 1.4 的时间窗判据、实际解的展开及二阶矩 | S09–S16 均已验收。S10 的条带一致收敛与 S14 的粗矩界已在同一实际解上证明。 |
| 4　变分问题与下界 | M01–M05 | S07 的谱对偶、Wick 指数的矩、标量优化及实际随机解 | M01–M05 全部已验收。引理 2.2 给出确定性波增长，引理 5.2 将它转移到实际解，M04 的精确优化给出命题 5.1 的下界。 |
| 5　Brownian 表示与上界 | M06–M14 | 截断估计、核伸缩、给定数学输入时的系数界及级数速率上界 | 后续构造随机时钟与相互作用，分别证明指数可积性和排列交叉项比较。汇入 M13 再推出 M14，保持精确指数。 |
| 6　矩渐近 | M15–M17 | 从双边界到联合极限，以及联合极限的两个特化 | M05 的实际下界已验收，后续用同一解、同一组常数接上 M14 的尖锐上界，依次验收命题 5.1、定理 1.2 和推论 1.3。 |
| 7　备注与光滑区 | R01–R09 | 负向阈值、弱初速度、离零谱测试及已有截断估计 | 随前置证据分别验收备注。R08 核对 BCC22，R09 最后拼接到 $1/2\le H<1$。 |

### 剩余 21 个源点

下表每个源点只计一次。第二列列出 V11 的验收状态，第三列说明下一次推进时所需的证明。后文分阶段列出数学验收条件。

| 工作 | 当前状态 | 下一份交付 | 何时接入下游 |
|---|---|---|---|
| M06、M07、M08 | M06 部分完成，M07、M08 待证明 | 在辅助概率空间实现双路径双时钟，再取截断的可测极限、计算全部有符号矩 | M07 供 M10；M08 供 M11、M12 和 R06 |
| M09、M10 | 均待证明 | 固定频带上验证大偏差原理的假设，再用 M07 控制高频尾 | M10 为 M13 提供严格次临界的指数可积性 |
| M11、M12 | M11 待证明，M12 部分完成 | 先做全排列频率比较；接上 M08 后估计单位时间全对称核的平方范数 | M12 为 M13 提供实际核与 Brownian 矩的比较 |
| M13、M14 | M13 条件通过，M14 部分完成 | 先写出“实际核系数界推出实际解矩上界”的推论，再以 M01、M10、M12 消去 M13 的前提 | M14 给出与 M05 同一常数的尖锐上界 |
| M15、M16、M17 | M15 待证明，M16 部分完成，M17 条件通过 | 将 M14 待证的尖锐上界与已验收的实际下界合并，验证联合极限及其两种特化 | 依次交付命题 5.1、定理 1.2、推论 1.3 |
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

固定 $-1/4<H<1/2$。V10 已验证变分值 $\mathsf G_H$ 的存在与伸缩，并通过确定性势优化识别了系数 $\mathsf K_H$。V11 在论文假设下将该系数接入实际解的下界。

| 源点 | 已有证明 | 验收结论及用途 |
|---|---|---|
| M01 · 已验收 | 将 Chen 的 $C_c^\infty$ 联合逼近运输到实线。由此得一般弱剖面的几乎处处上界、$(g^2)'=2gg'$ 及其正号 Fourier 导数公式。谱插值给出 $\|g^2\|_{\mathcal H}\le 4\|g\|_2^{1+H}\|g'\|_2^{1-H}$，包括零剖面。 | 已对实际单位剖面证明 $0<\mathsf G_H<\infty$ 及每个 $\kappa>0$ 的 $\mathsf G_H(\kappa)=\kappa^{2/(1+H)}\mathsf G_H$。M04 与 M09 可引用同一上确界。[引理 2.1](WXZ/VariationalProfileTheorem.lean) · [密度来源及许可](third-party/chen-h1/NOTICE.md) |
| M02 · 已验收 | 在单位弱 Sobolev 剖面上取得正谱值 $\Lambda(V)$ 的极大化者。取绝对值，利用 Euler–Lagrange 方程与一维初值唯一性得到严格正的 $C^2\cap L^2$ 本征函数。已验证基态及其导数衰减，实际 Picard 波满足经典方程与条带导数界。 | 对每个正谱值实 Schwartz 势与每个 $t\ge0$，基态配对给出 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。证明使用变分谱值 `spec_val`。原文的自伴算子谱底公式 `spec_bot` 仍可单独形式化。[正基态](WXZ/PotentialEigenfunction.lean) · [实际波的正则性](WXZ/PotentialClassical.lean) · [引理 2.2](WXZ/PotentialMomentLower.lean) |
| M03 · 已验收 | 正号 Fourier 反演将每阶对角张量配对化为物理 Picard 系数。全阶 Wick 指数展开给出 $\mathbb E[u(t,x)Z_V]=w_V(t,x)$。在指定位置 $x$ 平移和伸缩测试势，应用 Hölder 不等式和 M02。 | 对每个正谱值的可容许势、有限实数 $p\ge2$、$t>0$ 及 $x$，引理 5.2 给出 $\log\lVert u(t,x)\rVert_p\ge t_{p,H}(\sqrt{\Lambda(V)}-\lVert V\rVert_{\mathcal H^*}^2/2)-\log 2$。结论适用于每个解在其时间窗内的点。[逐阶测试与求和](WXZ/PhysicalPotentialPairing.lean) · [引理 5.2](WXZ/PotentialMomentLower.lean) |
| M04 · 已验收 | 归一化稠密的实 Schwartz 势给出精确球面上确界 $\sqrt\kappa\|g^2\|_{\mathcal H}$。在球面交换势与单位剖面的优化后，$\sup_V\Lambda(V)=\kappa^{1/(1+H)}\mathsf G_H$。 | `common_C` 已在 $\Lambda(V)>0$ 的全部可容许实 Schwartz 势上证明精确的 $\mathsf K_H$，并处理 $H\le0$ 的奇异对偶权重。[球面逼近](WXZ/PotentialSphere.lean) · [引理 5.3](WXZ/PotentialOptimization.lean) |
| M05 · 已验收 | 用 M04 的精确上确界优化 M03 的固定势下界，$t=0$ 使用单位初位移。 | `physicalMoment_sharp_lower` 对实际全局解证明 $\lVert u(t,x)\rVert_p\ge\tfrac12\exp(\mathsf K_H t_{p,H})$。`IsSkorokhodSolutionOn.sharpMoment_lower` 将同一界转移至任意局部解的内部时刻。M15 可直接使用该结论。[命题 5.1 的下界](WXZ/PotentialMomentLower.lean) |

#### 最近验收批次　V11

M02、M03 由“部分完成”升为“已验收”，M05 由“待证明”升为“已验收”。同批验证了 R02 的零平均与变号子结论。R02 的负协方差测试和尺度比较仍待证明。阶段 5 的 Brownian 上界保留在下一批计划中。[V11 逐项证据](WXZ_源点分类与验收状态_V11.md) · [R02 的符号结论](WXZ/PotentialSign.lean)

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
| R02 · 符号与尺度 | S07 已提供谱对偶。$H\le0$ 时，已验证非零可容许势零平均且取正负值 | 仍需对非负测试（如 $\varphi(x)=x^2e^{-x^2/2}$）证明协方差取负值，并结合已验收的 M05 与后续 M11、M16 核对 BCC22 和粗糙区的尺度。[实势零平均与变号](WXZ/PotentialSign.lean) |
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
