# WXZ Lean 形式化源点分类与验收状态

V18 共 67 个源点。M09 新增单轨道识别、可数配置变分估计及 Laplace 上界。引理 3.4 的两个结论均已在额外的超水平集概率上界下验证，M09 仍部分完成，定理 1.2（M16）仍条件通过。[本轮记录](../FORMALIZATION_PLAN.md#wxz-log) · [V17 历史快照](WXZ_源点分类与验收状态_V17.md)

| 类别 | 源点 | 已验收 | 条件通过 | 部分完成 | 待证明 | 待核对 |
|---|---|---:|---:|---:|---:|---:|
| A. 版本、声明与论文对应 | P01–P03 | 2 | 0 | 0 | 0 | 1 |
| B. 波核、积分与确定性估计 | D01–D13 | 12 | 0 | 1 | 0 | 0 |
| C. 谱空间、混沌与解定义 | S01–S08 | 8 | 0 | 0 | 0 | 0 |
| D. 临界及以下的局部非存在性 | N01–N09 | 9 | 0 | 0 | 0 | 0 |
| E. 全阶系数、解构造与可解性主定理 | S09–S16 | 8 | 0 | 0 | 0 | 0 |
| F. 变分问题与矩下界 | M01–M05 | 5 | 0 | 0 | 0 | 0 |
| G. Brownian 占用测度与矩上界 | M06–M14 | 5 | 3 | 1 | 0 | 0 |
| H. 双边矩界、联合极限与推论 | M15–M17 | 0 | 3 | 0 | 0 | 0 |
| I. 备注、旁支引理与光滑区间延拓 | R01–R09 | 3 | 0 | 2 | 4 | 0 |
| **合计** | **67 个** | **52** | **6** | **4** | **4** | **1** |

下表中，**已验收**的行写明已经验证的范围及其下游用途；**条件通过**的行指出仍需为论文模型证明的前提。其余行列出完成验收所需的具体结果。

## A. 版本、声明与论文对应

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| P01 | 固定 Lean、Mathlib 与上游复用版本 | 已验收 | Lean 4.35.0、Mathlib 锁文件、WXZ 的 Fourier 约定和统一构建入口均已核对。 |
| P02 | 把解定义和两条主定理写成准确的 Lean 类型 | 已验收 | 已编码给定噪声、解的相等方式、存在时限及联合矩极限。两条主定理的证明分别在 S16、M16 验收。 |
| P03 | 作者核对核心声明与论文是否一致 | 待核对 | 请作者核对 `def_sol`、`thm_ham`、`thm_mom` 的量词、解的等价关系和共享常数。记录确认版本后，冻结声明并验证正式证明依赖图。 |

## B. 波核、积分与确定性估计

D01–D12 已验收。引理 4.1 给出实际有序及全对称实张量在全部空间点的统一估计，可直接用于正向混沌级数。D13 的精确渐近等价式仍待证明。

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| D01 | 一维物理波核的 Fourier 变换与 Plancherel 公式 | 已验收 | 已验证全部实频率的 sinc 公式、零频值和平方范数中的 $1/(2\pi)$。 |
| D02 | 波核在复右半平面的 Laplace 变换 | 已验收 | 已证明 $\operatorname{Re}z>0$ 时绝对可积及精确变换公式，包括零频和 $z=1-i\omega$。 |
| D03 | 任意阶物理时间单纯形核的 Fourier 公式 | 已验收 | `physicalOrderedKernel_eq_simplexIntegral` 将递归核与严格时间单纯形积分逐点对应，`physicalOrderedKernel_mass` 给出空间质量，`spatialFourier_physicalOrderedKernel` 给出任意阶、任意空间点的相位与反序累积频率。已核对零阶、零时间、零频及二阶特化 `orderedSpectralKernel_zero_frequency`、`orderedSpectralKernel_two`。[单纯形](../WXZ/PhysicalTimeSimplex.lean) · [Fourier 公式](../WXZ/PhysicalOrderedFourier.lean) · [特例](../WXZ/OrderedKernelSpecializations.lean) |
| D04 | 递归频率核的 Laplace 乘积和时间 Plancherel 公式 | 已验收 | 对任意有限频率列表已证。其物理核应用已在 D09 验收。 |
| D05 | 标量带权预解式积分 | 已验收 | 已对 $0\le\alpha<3$ 证明绝对可积及关于全部实 $\omega$ 的统一界。 |
| D06 | 高维频率换元、幂次分配与空间积分界 | 已验收 | 已证明换元保测度、权重展开及统一的 $C_H^n$ 型空间估计。 |
| D07 | 核及其能量的时间伸缩 | 已验收 | `spectralMeasure_pi_map_dilate` 给出归一化乘积测度的换元。`physicalOrderedEnergy_dilate`、`physicalSymmetricEnergy_dilate` 对所有正伸缩因子和任意空间点给出有序及全对称核的扩展实能量伸缩，因子为 $c^{(2H+2)n}$。[测度换元](../WXZ/SpectralDilation.lean) · [物理能量](../WXZ/PhysicalSymmetricFourier.lean) |
| D08 | 全对称化与保留最后一个变量的部分对称化 | 已验收 | 两种平均在乘积 $L^2$ 上均已证明为压缩，分别供解级数和散度被积函数使用。 |
| D09 | 从逐频估计得到实际核的有限谱能量 | 已验收 | `measurable_orderedSpectralKernel` 与 `orderedSpectralEnergy_damped_eq` 给出联合可测性与 Tonelli–Plancherel 恒等式，总系数为 $(2\pi)^{-(n+1)}$。`physicalOrderedEnergy_damped_bound` 和伸缩给出每个正时间的有限能量，正阶的零时间由 `physicalOrderedEnergy_time_zero` 验证。[谱积分](../WXZ/OrderedSpectralEnergy.lean) · [物理核](../WXZ/PhysicalKernelEnergy.lean) |
| D10 | 把有限谱能量的核实现为 $\mathcal H^{\otimes n}$ 元素 | 已验收 | `physicalOrderedTensor_ae`、`physicalSymmetricTensor_ae` 将同一物理核的有序及全对称 Fourier 代表送入实张量空间。两条 `_norm_sq` 等式给出 D09 的谱能量。`symmetrizeKernel_spectralPureTensor` 用交错子集和实现极化。`physicalPartialTensor_ae` 对前 $n$ 个坐标平均并固定末坐标，`physicalPartialTensor_norm_le` 给出收缩。[实际张量与范数](../WXZ/PhysicalTensorPower.lean) · [极化](../WXZ/SymmetricTensorAverage.lean) · [部分对称张量](../WXZ/PhysicalPartialTensor.lean) |
| D11 | 阻尼时间积分、Gamma 函数和阶乘下界 | 已验收 | 已验证精确伸缩质量的 Gamma 积分和 Gamma–阶乘下界，可用于 D12。 |
| D12 | 引理 4.1：实际核的统一 Gamma 界和阶乘界 | 已验收 | `physicalTensor_gamma_factorial_bounds` 对每个 $-1/4<H<1/2$ 给出同一 $K(H)>0$，对所有 $n\ge1,t\ge0,x\in\mathbb R$ 同时控制有序实张量平方范数和全对称平方范数，给出论文的 Gamma 和阶乘分母。本地按原假设登记引理 4.1，外部 comparator 尚待核对。[引理 4.1](../WXZ/PhysicalTensorPower.lean) · [论文覆盖](../coverage.yaml) |
| D13 | 引理 2.5：Gamma 与阶乘幂级数的精确渐近 | 部分完成 | 已按正实参数证明引理 5.6 所需的单侧 Gamma 比较，保留精确的指数底数与 $n$ 的幂。引理 2.5 自身还需两个含首项常数的完整渐近等价式。[单侧 Gamma 比较](../WXZ/SharpGammaComparison.lean) |

## C. 谱空间、Wiener–Itô 混沌与解定义

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| S01 | 给定噪声的实谱 Hilbert 空间与协方差 | 已验收 | 已覆盖全部 $H<1/2$，验证实 Schwartz 测试、谱密度和协方差归一化。 |
| S02 | 本地 Skorokhod 随机场解的定义 | 已验收 | 联合可测性、局部矩界、初位移、弱初速度、先作时间卷积再取散度及逐点 $L^2$ 等式均已编码。与论文定义的对应另见 S08。 |
| S03 | 高斯多项式全备性与闭散度构造 | 已验收 | 已在给定噪声生成的 $L^2$ 子空间上证明多项式全备性，并由多项式对偶构造闭散度。 |
| S04 | 给定噪声上的全阶 Wiener–Itô 展开 | 已验收 | 标量 $L^2(\sigma(W))$ 的正交展开保留原噪声、低阶积分与 $n!$ 归一化。对任意实 Hilbert 值噪声可测变量，`vectorHomogeneousChaos_isHilbertSum` 给出全空间的正交直和。特别在 $L^2(\sigma(W);\mathcal H)$ 中，`vectorSpectralEquiv` 将各阶与前 $n$ 坐标对称、末坐标自由的实谱张量等距对应。`vectorSpectralCoefficient_expansion` 重建原变量，`vectorSpectralCoefficient_of_hasSum` 确定任意收敛展开的系数。其平方范数满足 $\lVert X\rVert^2=\sum_n n!\lVert f_n\rVert^2$。[标量展开](../WXZ/WienerItoDecomposition.lean) · [低阶兼容](../WXZ/SpectralWienerItoLowOrder.lean) · [向量正交直和](../WXZ/HilbertChaos.lean) · [实际张量系数](../WXZ/VectorSpectralIntegral.lean) · [系数唯一性](../WXZ/VectorChaosPairing.lean) |
| S05 | 用混沌级数刻画散度定义域 | 已验收 | `GaussianDivergence.domain_iff_chaosSummable` 证明噪声可测的 $v\in L^2(\Omega;\mathcal H)$ 属于给定散度的定义域，当且仅当其向量系数保留的末变量参与全对称化后，升一阶的标量 Wiener–Itô 级数在 $L^2$ 中可和。`graph_iff_chaosSeries` 证明级数的和就是 $\delta(v)$。[张量系数](../WXZ/VectorSpectralIntegral.lean) · [散度定义域和值](../WXZ/ChaosDivergenceCriterion.lean) |
| S06 | 实数阶 $p\ge2$ 的混沌超压缩 | 已验收 | 对给定噪声的每个对称实张量、每个阶数 $n$ 和每个有限实数 $p\ge2$，`spectralWienerIto_hypercontractivity` 同时给出 $I_n(f)\in L^p$ 和 $\lVert I_n(f)\rVert_p\le(p-1)^{n/2}\sqrt{n!}\,\lVert f\rVert$。`standardMehlerL2Bound_critical` 在每个有限维标准高斯空间证明精确临界收缩，保留 $p=2$ 端点。有限 Wick 和的估计在各阶闭包中保留同一常数。标准高斯收缩使用固定提交的 MarkovSemigroups 移植。[标准高斯收缩及全阶结论](../WXZ/StandardMehlerBound.lean) · [有限维转移](../WXZ/FiniteMehlerCoordinates.lean) · [稠密延拓](../WXZ/ChaosHypercontractiveExtension.lean) · [上游版本和本地调整](../third-party/markov-semigroups/PORTING.md) |
| S07 | 分数 Laplacian 的谱对偶及测试类稠密性 | 已验收 | 在 $H<1/2$，`dualSpectralToFunctional` 将权重 $\lvert\xi\rvert^{2H-1}/(2\pi)$ 的实 Hermitian 空间等距识别为连续实对偶。乘子 $\lvert\xi\rvert^{2H-1}$ 及逆乘子、无权 Fourier 配对、物理 $L^2$ 代表下的 $\int V\phi$ 和离零实 Schwartz 测试的稠密性均已证明。$0<H<1/2$ 时所有 Schwartz 测试均具有有限对偶范数，$H\le0$ 时连续的可容许频谱在零点消失。[乘子及对偶](../WXZ/WeightedSpectralDuality.lean#L216) · [离零测试类](../WXZ/WeightedSpectralDuality.lean#L434) · [两种配对](../WXZ/WeightedSpectralDuality.lean#L536) |
| S08 | 本地解定义与论文定义 2.3 的对应 | 已验收 | 对任一局部场和每个内部 $t>0,x$，联合可测性、局部矩形 $L^2$ 界与每个 $y$ 的时间 Bochner 可积性给出有限波锥上的空间可积控制。`representsConvolution_iff_bochnerFourier` 对任意谱向量 $v$ 证明两种代表等价。物理样本代表在每个 $y$ 上 $P$-几乎处处相符。联合频谱代表 $B(\omega,\xi)$ 在谱测度几乎每个 $\xi$ 上代表空间 Bochner Fourier 变换，并在 $P$-几乎每个 $\omega$ 上代表 $v(\omega)$。在 $H<1/2$，`mild_iff_bochner_chaos` 将本地散度域及温和等式等价为该 Fourier 条件及升阶混沌级数的收敛和值。P03 单独记录作者核对。[论文定义](../../WXZ26_HAM_main.tex#L1495) · [解及代表的量词](../WXZ/RandomField.lean#L292) · [Bochner 对应与温和等式](../WXZ/BochnerPhysicalConvolution.lean) |

## D. $H\le-1/4$ 时的局部非存在性

N01–N09 已全部验收。[各源点的 Lean 证明与论文位置](../FORMALIZATION_PLAN.md#wxz-negative)

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| N01 | 从任意候选解的温和方程推出低阶测试公式 | 已验收 | 均值为 1、一阶测试及两个不同方向的混合二阶 Wick 测试均已验证。 |
| N02 | 把两个一阶配对化为确定性积分 | 已验收 | 已证明加权 Fubini、三角核的一阶谱乘子，以及二阶测试等于两个有序确定性积分之和。 |
| N03 | 计算物理二阶核的逐频变换 | 已验收 | 已在 $x=0$ 识别有序核；交换两个频率并平均，得到显式对称核，含零频。 |
| N04 | 在实 Schwartz 测试方向上识别候选解的二阶核 | 已验收 | 对任意两个实 Schwartz 测试函数，混合 Wick 配对等于对显式对称核的双谱积分，归一化因子 **2** 已核对。 |
| N05 | 候选解对有限正交 Wick 测试族给出的能量上界 | 已验收 | 给定正交归一的有限测试族，显式核配对的平方和受候选解的中心化二阶矩控制。单变量 Schwartz 方向的稠密性也已验证。 |
| N06 | 显式对称二阶核的谱能量发散 | 已验收 | 对每个 $t>0$、$H\le-1/4$ 已证明能量为 $+\infty$，覆盖 $H=-1/4$ 的临界对数发散。 |
| **N07** | **实际噪声上的二阶 Wick 等距** | 已验收 | 由给定噪声的四阶高斯矩证明 Wick 对的两项交叉配对，并连续延拓到对称 Hilbert 张量平方，得到 $\lVert I_2(f)\rVert_2^2=2\lVert f\rVert^2$。[V02 证明](../WXZ/SecondWickIsometry.lean#L155) |
| **N08** | **由测试配对推出同一显式核具有有限能量** | 已验收 | 在空间原点、每个正的内部时刻，已从候选解提取有限能量的二阶张量。通过紧支撑乘积测试证明其谱代表几乎处处等于显式对称核，并导出带因子 2 的能量界。[V03 谱识别](../WXZ/SecondSpectralIdentification.lean#L159) · [能量界](../WXZ/SecondSpectralIdentification.lean#L176) |
| **N09** | **排除任意正时间窗上的局部解** | 已验收 | 在同一乘积谱测度下，候选解要求二阶能量有限，而 $H\le-1/4$ 时该能量无穷。已排除任意正时间窗上的平方可积解，含临界点和无限时限。[V03 最终定理](../WXZ/SecondSpectralIdentification.lean#L189) |

## E. 全阶系数、解构造与可解性主定理

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| S09 | 任意候选解的全阶系数识别与唯一性 | 已验收 | 对同一给定噪声上的任意局部解，先用 `equalOnHorizon` 与显式全局解的限制逐点比较，再由 Wiener–Itô 展开唯一性识别每阶系数为显式对称物理核。`physicalChaosCharacterization` 给出其严格阈值、每个内部时空点的正阶 $L^2$ 展开、系数唯一性与包含常数 $1$ 的实际二阶矩。[逐点唯一性](../WXZ/WickDirectionalDuality.lean) · [任意解的系数与二阶矩](../WXZ/ChaosSolvabilityCriterion.lean) |
| S10 | 用实际混沌级数构造候选场 | 已验收 | 每个有限实数 $p\ge2$ 上，`physicalChaos_uniform_Lp` 证明实际 Wiener–Itô 部分和在 $[0,T]\times\mathbb R$ 一致收敛到同一物理场。尾和由只含 $H$ 的确定性常数、$\sqrt{p-1}\,t^{H+1}$ 和 $(n!)^{H+1/2}$ 控制。`physicalLp_hasSum` 将每个内部时空点的展开传给任一局部解；$p=2$ 的 Parseval 公式已在 S15 验收。[阶乘控制与样本识别](../WXZ/PhysicalLpChaosSeries.lean) · [全实阶一致收敛及尾界](../WXZ/GlobalMomentBounds.lean) |
| S11 | 候选场的联合可测版本与局部有界性 | 已验收 | `continuous_physicalChaosCandidate` 给出非负时间与空间参数到 $L^2(\Omega)$ 的联合连续性。`physicalCandidateField_value` 将同一级数识别为所选场的 $L^2$ 值。该场的样本关于 $(t,x,\omega)$ 联合可测，每个固定 $(t,x)$ 的截面对 $\sigma(W)$ 可测。有限时间条带上的界对全部 $x$ 一致。[参数连续性](../WXZ/PhysicalChaosContinuity.lean) · [联合代表、逐点可测与条带上界](../WXZ/PhysicalCandidateField.lean) |
| S12 | 初位移和弱初速度 | 已验收 | 同一 `physicalCandidateField` 满足 $u(0,x)=1$ 及逐点 $L^2$ 右极限。每个实 Schwartz 函数 $\varphi$ 的空间配对 Bochner 可积。一阶配对为 $O(t^2)$，二阶以上尾部除以 $t$ 后趋零。`physicalCandidateField_initial_velocity` 据此证明完整配对除以 $t$ 后在 $L^2$ 中趋零，覆盖整个 $-1/4<H<1/2$。[初值、尾部与 Fourier 核](../WXZ/PhysicalInitialTrace.lean) · [一阶估计与完整弱初速度](../WXZ/PhysicalInitialVelocity.lean) |
| S13 | 时间卷积属于散度定义域并满足温和方程 | 已验收 | 对每个固定 $(t,x)$，同一时间 Bochner 卷积有联合可测的样本代表，且对每个 $y$ 逐截面相符。`physicalCandidateField_convolution_fourier` 由全部 Wick 配对及可数分离族证明，对 $P$-几乎处处的 $\omega$、谱测度几乎处处的 $\xi$，其 Fourier 变换就是向量混沌的谱代表。该向量属于同一噪声的散度域，散度等于 $u(t,x)-1$，给出温和方程。[物理卷积](../WXZ/PhysicalConvolutionKernels.lean) · [Wick 分离](../WXZ/ConvolutionFourierUniqueness.lean) · [Fourier 识别与全局解](../WXZ/GlobalSolvability.lean) · [散度值](../WXZ/PhysicalChaosDivergence.lean) |
| S14 | 命题 4.2：正向区间的唯一全局解与粗矩界 | 已验收 | 在 $-1/4<H<1/2$，`physicalRoughMomentProposition` 为每个给定噪声构造唯一全局物理解，验证正阶核能量和有限。对每个有限实数 $p\ge2$、$t\ge0$ 和 $x$，实际样本属于 $L^p$，且 $\lVert u(t,x)\rVert_p\le C_H\exp(C_H t_{p,H})$。同一个正数 $C_H$ 先于概率空间、噪声及 $p,t,x$ 选取。`physicalRoughMomentBound_all_solutions` 将界传给每个局部解的内部时空点。[精确时间与矩阶标度](../WXZ/PhysicalRoughMomentBound.lean) · [命题 4.2 及任意解上界](../WXZ/GlobalMomentBounds.lean) |
| S15 | 命题 1.4：有限或无限时间窗上的混沌判据 | 已验收 | 对 $H<1/2$、任意给定噪声及每个 $0<T\le\infty$，`physicalChaosCharacterization` 给出局部解存在当且仅当正阶和 $\sum_{n\ge1} n!\,\lVert\widetilde f_{n,t,x}\rVert^2$ 对所有 $t<T,x$ 有限。能量取扩展非负实数，在排除阈值及以下参数前也有定义。充分方向由二阶发散排除 $H\le-1/4$，再限制正向全局解。任意解满足逐点唯一性、全阶识别、正阶展开及含零阶项的二阶矩公式。[二阶能量](../WXZ/PhysicalSecondEnergyCriterion.lean) · [混沌判据及其结论](../WXZ/ChaosSolvabilityCriterion.lean) |
| **S16** | **定理 1.1：最优可解性阈值** | 已验收 | `optimalSolvability` 对每个给定噪声 $W$ 取其闭散度。在 $-1/4<H<1/2$，显式物理混沌场为全局解，任意两解在共同时间窗内逐点 $L^2$ 相等。在 $H\le-1/4$，二阶核能量排除任意 $0<T\le\infty$ 上的局部解，包含临界点。该定理的量词采用 S02 的解定义。[阈值定理](../WXZ/GlobalSolvability.lean#L51) · [唯一性](../WXZ/WickDirectionalDuality.lean) · [非存在性](../WXZ/SecondSpectralIdentification.lean#L189) |

## F. 变分问题与矩下界

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| M01 | Sobolev 乘积估计与变分常数 $\mathsf G_H$ | 已验收 | 在 $-1/4<H<1/2$，对每个实 $W^{1,2}(\mathbb R)$ 剖面 $g$，包括零剖面，`weakProfile_product_bound` 构造 $g^2$ 的正号 Fourier 谱代表，证明 $\lVert g^2\rVert_{\mathcal H}\le 4\lVert g\rVert_2^{1+H}\lVert g'\rVert_2^{1-H}$。弱导数的光滑逼近、平方的乘积法则和 Fourier 导数乘子共同给出证明。`variationalConstant_positive_scaling` 证明单位剖面上的上确界 $0<\mathsf G_H<\infty$，满足论文的 `IsVariationalConstant`，且每个 $\kappa>0$ 都有 $\mathsf G_H(\kappa)=\kappa^{2/(1+H)}\mathsf G_H$。[弱剖面逼近](../WXZ/WeakProfileDensity.lean) · [平方的弱导数](../WXZ/WeakProfileSquare.lean) · [上确界与伸缩](../WXZ/VariationalSupremum.lean) · [引理 2.1](../WXZ/VariationalProfileTheorem.lean) |
| M02 | 实势作用下确定性波方程的增长 | 已验收 | 对实 Schwartz 势 $V$，$\Lambda(V)>0$ 保证存在单位 $H^1$ 极大化者。对绝对值剖面再用 Euler–Lagrange 方程，得到 $C^2\cap L^2$ 的非负本征函数。二阶常微分方程的初值唯一性给出逐点严格正性。该基态及其导数的指数衰减允许在全线上分部积分。实际 Picard 解具有经典导数及条带界，用基态测试得 $F^{\prime\prime}=\Lambda(V)F$。`potentialWaveGrowth` 对每个 $t\ge0$ 给出 $\sup_x\lvert w_V(t,x)\rvert\ge\cosh(t\sqrt{\Lambda(V)})$。这条变分证明只使用 `spec_val`，论文另述的自伴算子全谱恒等式 `spec_bot` 尚无独立 Lean 声明。[极大化者](../WXZ/PotentialMaximizer.lean) · [正基态](../WXZ/PotentialEigenfunction.lean) · [导数及衰减](../WXZ/GroundStateDecay.lean) · [实际波的正则性](../WXZ/PotentialClassical.lean) · [引理 2.2](../WXZ/PotentialMomentLower.lean) |
| M03 | 用 Wick 指数测试随机解，得到固定势的下界 | 已验收 | 在 $-1/4<H<1/2$，对每个可容许实 Schwartz 势，`SchwartzPotentialRep.inner_diagonal_eq_potentialPicardTerm` 逐阶识别对角张量配对与 Picard 系数；求和得到 $\mathbb E[u(t,x)Z_V]=w_V(t,x)$。平移势、Hölder、伸缩与引理 2.2 给出固定势下界。`IsSkorokhodSolutionOn.fixedPotential_log_lower` 对每个 $\Lambda(V)>0$、有限实数 $p\ge2$、内部 $t>0$ 及指定 $x$，给出 $\log\lVert u(t,x)\rVert_p\ge t_{p,H}(\sqrt{\Lambda(V)}-\lVert V\rVert_{\mathcal H^*}^2/2)-\log 2$。对 $H\le0$，已验证可容许势的空间积分为零且非零势同时取正负值。[Fourier 反演](../WXZ/SchwartzPotentialPhase.lean) · [逐阶配对与求和](../WXZ/PhysicalPotentialPairing.lean) · [引理 5.2](../WXZ/PotentialMomentLower.lean) · [零平均与变号](../WXZ/PotentialSign.lean) |
| M04 | 对测试势优化，识别精确常数 $\mathsf K_H$ | 已验收 | 对平方剖面的实际 Fourier 谱代表，已将谱对偶配对识别为 $\int Vg^2$。在每个 $\kappa>0$ 的精确对偶范数球面上，`potentialSpherePairings_isLUB` 得到 $\sqrt\kappa\lVert g^2\rVert_{\mathcal H}$。交换实 Schwartz 势与单位弱导数剖面的上确界，`potentialSphereValues_isLUB` 给出 $\sup_V\Lambda(V)=\kappa^{1/(1+H)}\mathsf G_H$。`common_C` 在 $\Lambda(V)>0$ 的势上完成半径优化，得到 $\sup_V(\sqrt{\Lambda(V)}-\lVert V\rVert_{\mathcal H^*}^2/2)=\mathsf K_H$，其中 $\mathsf G_H$ 取 M01 构造的同一个数。[实际平方剖面配对](../WXZ/SquaredProfilePairing.lean) · [精确球面](../WXZ/PotentialSphere.lean) · [引理 5.3](../WXZ/PotentialOptimization.lean) |
| M05 | 实际解的精确矩下界 | 已验收 | `physicalMoment_sharp_lower` 将引理 5.2 的固定势下界对 M04 中同一组可容许势取上确界。对每个实 $p\ge2$、$t\ge0$ 和每个 $x$，实际场满足 $\lVert u(t,x)\rVert_p\ge\tfrac12\exp(\mathsf K_H t_{p,H})$。在 $t=0$ 直接使用实际场的初位移。`IsSkorokhodSolutionOn.sharpMoment_lower` 将此界传给每个局部解的内部时刻。[命题 5.1 下界](../WXZ/PotentialMomentLower.lean) · [变分系数](../WXZ/PotentialOptimization.lean) |

## G. Brownian 占用测度与矩上界

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| M06 | 两条独立 Brownian 路径、指数时钟及截断量 | 已验收 | 两条连续标准 Brownian 路径与两个单位指数时钟已在同一概率空间构造，四者联合独立。双路径截断实值，单路径截断非负，两者对路径样本、带宽和终止时间联合可测。`clock_survival` 给出非负时间的生存概率。[概率模型](../WXZ/BrownianModel.lean) · [时钟](../WXZ/BrownianTimeGaps.lean) |
| M07 | 双路径相互作用的全频极限和高频尾界 | 已验收 | 对每个确定的 $s,t\ge0$，二阶截断误差至多为停时误差的 $e^{s+t}$ 倍。实半径截断在 $L^2$ 中收敛。同一列半径给出联合可测的 $Y(s,t)$，并且 $Y(\tau,\tau')=\mathbf Y$ 几乎必然。结合 V14 的所有正偶数阶的尾差矩界与平方根指数界，引理 3.3 已验收。[二阶比较](../WXZ/FixedInteractionMoments.lean) · [联合可测版本](../WXZ/FixedInteractionLimit.lean) · [指数界](../WXZ/BrownianStoppedExponential.lean) |
| M08 | 被指数时钟截停的相互作用的有符号矩 | 已验收 | 对每个整数 $n\ge1$，停时截断量的有符号矩沿实半径收敛，频率侧的非负积分有限。换元 $\xi=\sqrt2\,\eta$ 给出 $\mathbb E[\mathbf Y^n]=(2^{-H}/\pi)^n F_n(0)$，含奇数阶。[有符号矩收敛](../WXZ/StoppedMomentConvergence.lean) · [全频矩及常数](../WXZ/FullBrownianMoments.lean) |
| M09 | 固定频带的占用测度大偏差界 | 部分完成 | 已证有限频带核实值、连续且在无穷远趋零。单轨道能量等于归一化路径的谱能量。可数带重数轨道族有统一质量界，有限代价剖面满足精确变分界。实时间的有限分割证明将超水平集概率界推出引理 3.4 两式。余下是在实际 Brownian 路径律下证明 `OccupationSuperlevelUpper`，已在全部相对位置测试坐标的紧闭包上证明泛函连续，实际事件为闭集原像。实际 Brownian 路径的离散热半群乘积期望及网格一致界已证。仍需连续时间概率界，以及极限配置和 Dirichlet 速率的识别。[离散占用界](../WXZ/BrownianHeatTilt.lean) · [紧闭包及其连续泛函](../WXZ/OccupationCoordinates.lean)[核与占用测度](../WXZ/CutoffSpatialKernel.lean) · [可数配置](../WXZ/BandConfiguration.lean) · [超水平集与引理 3.4](../WXZ/OccupationLaplaceUpper.lean) |
| M10 | 严格次临界的 Brownian 指数可积性 | 条件通过 | 由频带上的 Cauchy–Schwarz 不等式与两对路径、时钟的独立性，把参数平分到两条路径。M07 的尾界随后完成去截断。余下的输入是引理 3.4 对每个半径 $R\ge1$ 及 $0<b<\lambda_*/2$ 的单路径停时指数矩。[有限频带比较](../WXZ/StoppedSelfEnergy.lean) · [去截断](../WXZ/SubcriticalCutoffRemoval.lean) |
| M11 | 全时间频率排列积分与零频值的比较 | 已验收 | 对 $-1/4<H<1/2$，按首坐标分组控制复排列和的交叉项。时间频率积分有限，且至多为 $C_H n^{3/2-H}(2^H\pi)^n\mathbb E[\mathbf Y^n]$，同一正数 $C_H$ 适用于所有 $n\ge1$。引理 5.5 按原假设成立。[空间频率比较](../WXZ/WeightedFrequencyGroups.lean) · [引理 5.5](../WXZ/FrequencyMomentComparison.lean) |
| M12 | 用 Brownian 矩控制单位时间对称核 | 已验收 | 对 $-1/4<H<1/2$ 和所有整数 $n\ge1$，引理 5.6 已在实际单位时间对称张量与同一个停时相互作用上证明。平方前取排列平均，做时间 Plancherel 并对谱测度积分，再用单侧 Gamma 比较，保留论文的 $n^2$、$(n!)^{2H+4}$ 与指数底数。[Gamma 恒等式](../WXZ/SymmetricFrequencyEnergy.lean) · [引理 5.6](../WXZ/PhysicalBrownianComparison.lean) |
| M13 | 引理 5.4：单位时间混沌系数的精确阶乘界 | 条件通过 | 已验收的 M12 消去了有符号矩比较前提。对构造的停时相互作用证明命题 3.2 的严格次临界指数矩，即可得到单位时间核界。[引理 5.4 的剩余输入](../WXZ/StoppedMomentReduction.lean) |
| M14 | 实际解的精确矩上界 | 条件通过 | `physicalMoment_sharp_upper` 从单位时间核界给出 $K_H+\varepsilon$ 的上界，常数对所有 $p,t,x$ 一致。还需按论文原假设验收 M13。[实际矩上界](../WXZ/SharpMomentUpper.lean) |

## H. 双边矩界、联合极限与推论

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| M15 | 命题 5.1：实际解的双边矩界 | 条件通过 | `sharpMomentBounds_of_unitKernel` 在任意全局解上合并已验收下界与尖锐上界，唯一额外输入为 M13 的单位时间核界。[命题 5.1](../WXZ/SharpMomentAsymptotics.lean) |
| **M16** | **定理 1.2：精确联合矩渐近** | 条件通过 | 给定噪声上任意全局解的定理 1.2 已从单路径占用测度的超水平集概率上界推出。这个概率上界仍待证明。[条件定理](../WXZ/OccupationLaplaceUpper.lean) |
| M17 | 推论 1.3：固定矩阶与固定时间的两个极限 | 条件通过 | `momentCorollary_of_unitKernel` 由同一单位时间核界推出固定矩阶和固定时间的两个极限，两者共用实际变分常数。验收缺口同 M16。[推论 1.3](../WXZ/SharpMomentAsymptotics.lean) |

## I. 备注、旁支引理与光滑区间延拓

| 源点 | 基本描述 | 验收状态 | 完成验收所需工作或已验收范围 |
|---|---|---|---|
| R01 | 备注 1.5：谱积分判据与可解性阈值 | 部分完成 | $H>-1/4$ 的可解侧与 $H\le-1/4$ 的非存在侧已在 $H<1/2$ 上合并。仍需证明 $H<1,s>0$ 的标量谱积分判据 $H>1-s$，代入 $s=1,3/2$，并核对 CDST25 的协方差非负假设。[最优可解性](../WXZ/GlobalSolvability.lean#L51) |
| R02 | 备注 1.6：粗糙噪声的尺度与符号 | 部分完成 | 谱测度的伸缩指数为 $2-2H$。若 $H\le0$，`SchwartzPotentialRep.integral_eq_zero_of_nonpos` 证明可容许的实 Schwartz 势在空间上的积分为零，`SchwartzPotentialRep.takes_both_signs` 证明每个非零势同时取正值和负值。仍须构造非负测试函数上的负协方差配对，并核对 BCC22 的矩尺度和论文的频率比较。[实势零平均与变号](../WXZ/PotentialSign.lean) · [谱测度伸缩](../WXZ/SpectralDilation.lean) |
| R03 | 备注 1.7：Brownian 指数矩的临界参数 | 待证明 | 用严格次临界有限性和严格超临界时与波方程下界的矛盾，识别可积参数集合的上确界。论文保留临界点本身的取值问题。 |
| R04 | 备注 2.4：时间卷积与散度的次序 | 已验收 | 对 $r>0$，当 $H\le0$ 时，平移波核的平方谱能量 $(2\pi)^{-1}\int_{\mathbb R}\sin^2(r\xi)\lvert\xi\rvert^{-1-2H}\,d\xi$ 无穷。任一局部解在每个内部时空点的均值为 1。若 $0\le s<t$ 且 $s$ 在时间窗内，瞬时随机核 $G_{t-s}(x-\cdot)u(s,\cdot)$ 的谱代表将使其均值等于上述无限能量的波核；`no_instantaneousWave_representative` 据此排除 $L^2(\Omega;\mathcal H)$ 中的代表。S13 已验证时间积分后取散度，S12 与 R07 给出弱初速度及点态分界。[带归一化的谱能量](../WXZ/InstantaneousWaveEnergy.lean) · [任意解的均值与代表的排除](../WXZ/InstantaneousWaveObstruction.lean) · [点态初速度](../WXZ/PointwiseInitialVelocity.lean) |
| R05 | 备注 3.1：截断占用量及双路径解释 | 已验收 | 截断 Fourier 乘子满足逐路径时间界，双路径截断满足 $C_H R^{2-2H}st$ 界。在两只时钟处，每个有限非负实数阶绝对矩均存在。对 $-1/4<H\le0$，用双路径截断的 $L^2$ 极限定义全频配对，已验证随机时钟取值等式，所用假设中无需单条路径局部时属于噪声 Hilbert 空间。[逐路径界](../WXZ/Occupation.lean) · [实数阶矩](../WXZ/ClockMoments.lean) · [全频配对](../WXZ/FixedInteractionLimit.lean) |
| R06 | 引理 3.5：Brownian 有符号矩的双侧阶乘增长 | 待证明 | 对每个正整数 $n$ 证明 $c_H^n(n!)^2\le \mathbb E[Y^n]\le C_H^n(n!)^2$，包括奇数阶的下界。 |
| R07 | 备注 4.3：点态初速度的参数分界 | 已验收 | 对给定噪声的任一全局解，若 $0<H<1/2$，则 $\lVert (u(t,x)-1)/t\rVert_2\le C_H t^H$，对所有空间点一致。若 $-1/4<H\le0$，平方范数至少为 $t^{2H}A_H$，其中 $A_H=(2\pi)^{-1}\int_{\mathbb R}(1-\cos\xi)^2\lvert\xi\rvert^{-3-2H}\,d\xi$ 严格为正且有限。已验证被积函数在零点附近和无穷远处的幂次界。$H=0$ 给出正的固定下界，$H<0$ 时范数在每个 $x$ 发散至正无穷。两种情况下均保留 S12 的空间弱初速度。[一阶谱积分](../WXZ/FirstVelocityEnergy.lean) · [三个参数区间](../WXZ/PointwiseInitialVelocity.lean) · [弱初速度](../WXZ/PhysicalInitialVelocity.lean) |
| R08 | BCC22 的外部定理与归一化转换 | 待证明 | 导入或形式化其定理 1.6 在相应区间的结论，核对空间白噪声端点和谱常数转换。 |
| R09 | 向 $1/2\le H<1$ 的光滑区间延拓 | 待证明 | 将 R08 与粗糙区可解性、矩渐近和推论拼合，在统一归一化下验证各个常数。 |

本轮检查结果见[逐轮验收记录](../FORMALIZATION_PLAN.md#wxz-log)。论文覆盖分为 15 项同假设、6 项带输入、5 项在覆盖外。[编号项覆盖](../coverage.yaml)
