# WXZ 分阶段 Lean 形式化计划

截至 V25，M01–M17 全部已验收。定理 1.2 在给定噪声的每个全局解上成立。[主定理与精确常数](WXZ/ExactSolutionMoments.lean)

67 个源点中，61 项已验收、2 项部分完成、3 项待证明、1 项待作者核对。V26 剩余 6 项列在逐源点清单。

## 里程碑与执行顺序

| 阶段 | 源点 | 可复用的结果 | 本阶段的交付与验收 |
|---|---|---|---|
| 0　模型与负向阈值 | P01–P03、N01–N09 | 给定噪声、解类型、二阶 Wick 等距、临界及以下局部非存在性 | P03 单独记录作者对量词、等价关系和归一化的核对。复用 N09 的局部非存在性继续下游证明。 |
| 1　确定性核与积分 | D01–D13 | D01–D12 已在实际核上验收，含引理 4.1 | D13 单独补引理 2.5 的两个完整渐近等价式，含首项常数。现有阶乘级数上界已用于命题 4.2。 |
| 2　给定噪声上的混沌 | S01–S08 | 标量与向量 Wiener–Itô 展开、闭散度判据、实谱对偶 | S06 已由维数一致的有限维 Mehler 收缩、同阶本征式与闭包延拓验收。S08 已验证任意局部场的 Bochner Fourier 表述与样本代表表述等价。 |
| 3　可解性及粗矩界 | S09–S16 | 定理 1.1、命题 1.4 的时间窗判据、实际解的展开及二阶矩 | S09–S16 均已验收。S10 的条带一致收敛与 S14 的粗矩界已在同一实际解上证明。 |
| 4　变分问题与下界 | M01–M05 | S07 的谱对偶、Wick 指数的矩、标量优化及实际随机解 | M01–M05 全部已验收。引理 2.2 给出确定性波增长，引理 5.2 将它转移到实际解，M04 的精确优化给出命题 5.1 的下界。 |
| 5　Brownian 表示与上界 | M06–M14 | 占用测度的轨道分解、Dirichlet 恢复、实际双路径指数矩和频率比较 | 已验收，得到单位时间核界与实际解的尖锐矩上界。 |
| 6　矩渐近 | M15–M17 | 同一实际解的双边界和变分常数 | 已验收，得到定理 1.2 的联合极限和推论 1.3。 |
| 7　备注与光滑区 | R01–R09 | 负向阈值、弱初速度、离零谱测试及已有截断估计 | 随前置证据分别验收备注。R08 核对 BCC22，R09 最后拼接到 $1/2\le H<1$。 |

### 剩余源点的执行与验收

**基线**　计划更新于 2026-11-29，证明状态以 V26 验收记录为准。下面每个 ID 占一行，列明可以先做的子证明和最终验收条件。粗糙区矩估计统一取 $-1/4<H<1/2$。记 $Y_R(s,t)$ 为双路径在频带 $[-R,R]$ 的相互作用，$X_R(t)$ 为单路径对应的非负量，$\mathbf Y$ 为两个独立时钟处的全频极限，$\lambda_*=(2/\mathsf G_H)^{(1+H)/2}$。定义及归一化使用论文的 $1/(2\pi)$。[原文第三节](../WXZ26_HAM_main.tex#L1650) · [V26 的 67 项状态](WXZ_源点分类与验收状态_V26.md)

#### V25 复核后的八项计划

V26 已完成第一批，R08 已验证谱测试和白噪声能量。下一批为 R06 的有符号矩双侧界。[本轮状态](WXZ_源点分类与验收状态_V26.md)

从提交 `2603e58` 的 59 项已验收结果起步。优先做能同时供给两条备注的谱积分与负协方差测试，再完成有符号矩估计。D13 的精确渐近、R03 的锐利性和 R08 的文献对应可并行。下列批次描述预期交付，实际做完一项就单独记录一次验收。[逐项现状](WXZ_源点分类与验收状态_V25.md)

| 批次 | 源点与起始状态 | 第一份可复验的交付 | 整项验收条件 |
|---|---|---|---|
| 1　谱积分与协方差符号 | R01、R02 已验收（V26） | R01 证明一般谱积分判据。R02 构造整个 $H<1/2$ 共用的负协方差见证。两步可并行。 | R01 接上两个反例区间及 CDST25 非负性条件。R02 接上非负卷积平方根的排除、势变号、矩尺度及多项式损失的极限。两条备注分别验收。 |
| 2　有符号矩 | R06 待证明 | 用 M10 得绝对矩上界，用 M08 把有符号矩精确化为非负排列积分。 | 对实际停时量和所有整数 $n\ge1$ 同时证明上下界，常数只依赖 $H$。 |
| 3　临界指数矩 | R03 待证明 | 在假定某个严格超临界参数可积时，把该参数保留到 $p=2$ 的解矩上界。 | 从严格速率差推出矛盾，再与 M10 合并得到可积参数集合的上确界。 |
| 4　引理 2.5 的精确常数 | D13 部分完成 | 先完成实参数 Gamma 等价式，再独立完成阶乘幂级数的离散高斯近似。可从第一批起并行。 | 两个比值均趋于 1，且论文的全区间不等式均有证明。 |
| 5　外部定理在一维的对应 | R08 部分完成（V26） | 从第一批起核对 BCC22 的版本、白噪声分支、Riesz 分支，以及每一支实际提供的结论。 | 在 Lean 中导入有证明体的声明或补证缺项，在给定噪声和项目归一化下交付两个分支的可用定理。 |
| 6　宽参数区间拼接 | R09 待证明 | 在 R08 的类型确定后写出宽区间声明，并准备白噪声端点和开区间的独立调用。 | 用 R08、S16、M16、M17 证明宽区间的可解性、联合矩极限和两个特化。 |
| 作者核对，可从首批开始 | P03 待核对 | 准备论文与 Lean 声明的逐项对照，附固定版本和已有边界检查。 | 作者签认具体版本，处理意见并复核受影响的证明，冻结声明后核对正式依赖图。 |

**第一批的交接点。** R01 以非负函数的可积性表述结论。在原点附近用 $1-2H>-1$，在 $|\xi|\ge1$ 作双向幂比较，尾指数为 $1-2H-2s$；在 $H=1-s$ 单独检验对数发散。R02 可取非负 Schwartz 测试 $x^2e^{-x^2/2}$，按项目 Fourier 约定计算配对。记 $\beta=1-2H>0$，高斯矩递推把符号化为 $-\beta$ 乘以一个正数。此见证须覆盖 $H\le-1/4$，才能用于 R01 的第二个反例。R01 随即可分别代入 $s=1,3/2$，与 S16、N06、N09 对照。R02 另用 $\alpha=2-2H$ 化简时间和矩阶的幂，把 M11 中含固定乘法常数的多项式损失取 $n$ 次根，再与 M05、M16 相接。[备注 1.5 和 1.6](../WXZ26_HAM_main.tex#L957) · [实势的符号](WXZ/PotentialSign.lean)

**第二、三批共用的估计。** 复用 `absoluteMoment_bound_of_sqrt_exp`，它已保留参数 $4/\lambda^2$ 和阶乘平方。[可变参数的矩估计](WXZ/BrownianMoments.lean#L50) 原文先对任意 $\lambda>0$，从指数矩有限推出 $\mathbb E|\mathbf Y|^n\le (2n)!\lambda^{-2n}\mathbb E e^{\lambda\sqrt{|\mathbf Y|}}$。R06 取 $\lambda=\lambda_*/2$；下界从 $[-4,4]^n$ 上的 Cauchy–Schwarz 取得排列因子 $n!$，再用累计频率换元，把积分限制到体积为 1 的正负交替矩形。核对 $\sqrt{F_n}\ge 15^{-n}n!$ 与 M08 的谱归一化。独立调用 $n=1,3$，检查下界作用在有符号矩上。[有符号矩等式](WXZ/FullBrownianMoments.lean) · [引理 3.5 证明](../WXZ26_HAM_main.tex#L2289)

R03 保留可变的 $4/\lambda^2$ 直至混沌求和。若 $\lambda>\lambda_*$，选择足够小的速率余量，使 $p=2,x=0$ 的上速率严格小于 M05 的 $\mathsf K_H$；无余量时目标系数为 $\mathsf K_H(\lambda_*/\lambda)^{2/(1+2H)}$。开工先核对反证使用的噪声实例：若经解的下界推出矛盾，须能实例化一个实际空间高斯噪声，或改用确定性核下界。最终声明仅关于论文的 Brownian law。严格次临界和严格超临界足以识别上确界，论文保留 $\lambda=\lambda_*$ 的可积性问题。这一路径与 R06 的矩下界、D13 的完整渐近均可独立推进。[备注 1.7](../WXZ26_HAM_main.tex#L1006) · [现有核到矩的估计](WXZ/SharpMomentUpper.lean)

**第四批的两个验收点。** 对每个实数 $a>0$，先核对锁定 Mathlib 对实 Gamma 的 Stirling 支持；若从整数阶出发，可利用 $\log\Gamma$ 的凸性、Gamma 递推及相邻整数处的界作双侧夹逼。再令 $y=x^{1/a}$，在 $|n-y|\le y^{3/5}$ 对对数项作一致二阶展开，外侧用相邻项比值分别控制左右尾，中心离散高斯和给出宽度与首项。亦可导入覆盖任意实 $a>0$ 且有证明体的 Gerhold 特例。逐项核对原式中的 $\sqrt a$ 与 $1/\sqrt a$、幂前因子及 $n=0$ 的级数项。用 $a=1$ 检查指数级数，拼上有界区间得全区间界。[引理 2.5 原式](../WXZ26_HAM_main.tex#L1611) · [已有 Gamma 比较](WXZ/SharpGammaComparison.lean) · [已有级数上界](WXZ/FactorialRate.lean)

**第五、六批的依赖。** R08 的文献对照逐条列出噪声强度、Fourier 常数、初值、解与唯一性的意义，以及 $p,t$ 的联合极限。若 BCC22 定理 1.6 仅给出其中一部分，给其余结论指明准确来源并完成导入或本地证明。对 $H=1/2$ 用一维空间白噪声；对 $1/2<H<1$ 用 $\alpha=2-2H\in(0,1)$ 的 Riesz 协方差。先把 Schwartz 测试在 $H<1$ 的谱可积性接入给定噪声，再证明 $\mathcal M(\gamma,1)=2^{(1-H)/(1+H)}\mathsf G_H$ 和最终常数的一致性。若仍有外部输入，登记精确类型和未证假设，仅签收已证明的子步骤。R09 对 $H<1$ 写出同一可解性阈值，对 $-1/4<H<1$ 写出实际解的矩结论。分别在 $H=1/2,3/4$ 直接获得结论，并以 $H=-1/4$ 检查拼接后的非存在性；旧谓词的 $H<1/2$ 前件不能用于验收新分支。[论文延拓段](../WXZ26_HAM_main.tex#L793) · [原定理类型](WXZ/Manuscript.lean) · [噪声测试空间](WXZ/RandomField.lean)

**作者签认与逐轮结账。** P03 对照给定噪声、$[0,T)$、逐点 $L^2$ 唯一性、空间弱初速度、实数阶 $p$ 及共享的变分常数。记录作者意见所对应的 TeX 摘要和 Lean 提交；这一项可独立于数学批次验收。每完成一个子步骤，在当轮记录中写明源点、声明、剩余输入和前后状态。整项通过时从公共入口核对类型、公理、边界实例和全包回放，再同步分类表及适用的编号覆盖行。R01、R02、R03、D13、R06 各对应一个当前覆盖外的编号项；五项通过时，编号覆盖可从 21/26 达到 26/26。R08、R09 对应未编号段落，P03 对应作者签认，三项另计入 67 个源点。[验收台账](FORMALIZATION_PLAN.md#wxz-log) · [论文覆盖表](coverage.yaml)

<a id="p03-v26"></a>

#### P03 作者核对稿（V26，待签认）

论文 TeX 的 SHA-256 为 `2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64`。下表所列核心声明可在基线 `2603e58` 重现，V26 沿用这些声明。作者可按行记录同意的解释或需要改动的量词，并注明签认所对应的版本。

| 原文 | 需核对的 Lean 表述 |
|---|---|
| 定义 2.3 的场与时间窗 | 对所给噪声要求联合可测与噪声可测。Lean 用在实时间轴上定义的逐点平方可积场承载样本，在 $0\le t<T$ 施加局部方程、局部有界和噪声可测条件。全局时间窗为 $T=+\infty$。唯一性逐个时空点在 $L^2$ 中判断。[解类型](WXZ/RandomField.lean#L326) |
| 定义 2.3 的初值与散度 | 位移在每个空间点取 1，右极限以 $L^2$ 范数给出。速度对每个实 Schwartz 测试在空间积分后取右极限。物理时间卷积先作 Bochner 积分，再取 Fourier 代表并进入同一噪声的散度定义域。[原定义](../WXZ26_HAM_main.tex#L1495) · [卷积代表](WXZ/RandomField.lean#L292) |
| 定理 1.1 | 给定 $H<1/2$ 的噪声，$H>-1/4$ 一侧给出全局解及逐点唯一性。$H\le-1/4$ 一侧排除每个正时间窗，包括临界值及无限时间窗。[原式](../WXZ26_HAM_main.tex#L722) · [定理类型](WXZ/Manuscript.lean#L43) |
| 定理 1.2 与推论 1.3 | 实数阶 $p\ge2$ 的有限矩含 $t=0$。极限域为 $p\ge2,t>0$ 且论文尺度发散，每个固定 $x$ 的分子是对数 $L^p$ 范数。正变分值由所有单位弱 Sobolev 剖面的上确界定义，并在两个特化中共用。[原式](../WXZ26_HAM_main.tex#L738) · [联合滤子](WXZ/MomentLimits.lean#L24) · [显式常数及推论](WXZ/ExactSolutionMoments.lean#L79) |

#### 定理 1.2 所用的 M09 证明

对每个固定的 $R>0$、$a>0$，记 $X_R(t)$ 为实际 Brownian 路径到时间 $t$ 的单路径截断能量。公开声明所需的上界是：对每个 $\varepsilon>0$，所有充分大的 $t$ 满足
$$
\frac1t\log\mathbb E\exp\!\big(a\sqrt{X_R(t)}\big)
\le 2^{(1-H)/(1+H)}a^{2/(1+H)}\mathsf G_H+\varepsilon.
$$
下表拆开这个上界的数学依赖。各行共用 M09 编号。[论文引理 3.4](../WXZ26_HAM_main.tex#L1845) · [接收此上界的 Lean 定理](WXZ/FixedBandClock.lean)

| 子步骤 | 完成验收的条件 | V25 证据 |
|---|---|---|
| 有限频带核与占用泛函 | 从截断谱密度证明空间核连续、在无穷远趋零，在单个平移轨道上识别泛函值为 $t^{-1}\sqrt{X_R(t)}$，并给出一致上界。 | 已验证实核的连续性、无穷远衰减、实际路径逐点等式与可数族统一质量界。[空间核](WXZ/CutoffSpatialKernel.lean) · [配置界](WXZ/BandConfiguration.lean) |
| 平移轨道紧化 | 建立允许空配置与重数、总质量至多 $1$ 的轨道族空间。证明所需紧性，并用上一步的核证明平方根泛函连续。 | 已证配置泛函在分量独立平移和重排下不变，允许空族和重数。全部测试坐标的闭包已证紧，有限带泛函在其上连续。每个闭包点的可数轨道表示已由分位数抽取给出。[轨道分解](WXZ/OccupationOrbitExtraction.lean) · [坐标紧闭包](WXZ/OccupationCoordinates.lean) |
| 实际占用测度的大偏差上界 | 对该空间的闭集证明速度 $t$ 的上界，核对有限速率为 $\frac12\sum_j\lVert g'_j\rVert_2^2$。把随机变量识别为本项目的实际 Brownian 占用测度。 | 对任意有限组光滑测试，已证明同时选择任意实平移中心的概率速率。紧集上的逐点邻域测试经有限覆盖给出闭超水平集的速率。确定性的局部分离已由轨道分解和可数族代价恢复给出。[全部平移的速率](WXZ/TranslatedOccupationUpper.lean) · [有限覆盖](WXZ/OccupationLocalWitness.lean) |
| 变分估计与 Laplace 上界 | 对每个有限速率配置，以总质量约束和 M01 的变分伸缩控制有限带泛函减去速率。结合有界连续泛函的大偏差积分上界，导出上式的常数。 | 已对可数个质量加权单位剖面证明精确常数。有界泛函的有限分割论证将超水平集概率界变成所需 Laplace 上界。[变分界](WXZ/BandConfiguration.lean) · [概率到指数矩](WXZ/OccupationLaplaceUpper.lean) |
| 从确定时间到定理 1.2 | 对严格次临界参数证明上式的速率小于 $1$，积分掉时钟，再利用两对路径与时钟的独立性、全频尾差和引理 5.6 得到联合极限。 | 该速率上界及其下游已经证明。[时钟与主定理](WXZ/FixedBandClock.lean) · [独立性比较](WXZ/StoppedSelfEnergy.lean) |

**M09 的分项验收与余项**

| 分项 | V25 验收状态 | 可复验结果或完成判据 |
|---|---|---|
| 热半群到连续时间 | 已验收 | 对非负紧支撑 $C^3$ 函数 $v$，Taylor 余项的单侧一致界与路径 Riemann 和、Fatou 引理给出 $f=1+v$ 的指数矩上界，势为 $-f''/(2f)$。[热生成元](WXZ/HeatGenerator.lean) · [连续时间指数矩](WXZ/ContinuousOccupationTilt.lean) |
| 所有平移位置的同时估计 | 已验收 | 对任意固定有限组测试，任意选取中心的事件在阈值 $z$ 具有至多 $-z$ 的指数上速率。证明以可测有限并控制全体中心所给集合的外测度，保留了有限时间的多项式因子和路径越界误差。最终应用的频带超水平事件可测。[多项式覆盖](WXZ/TranslatedTestCover.lean) · [路径越界](WXZ/BrownianRange.lean) · [概率界](WXZ/TranslatedOccupationUpper.lean) |
| 紧集的有限覆盖 | 已验收 | 从每一点的确定性局部测试推出紧集的实际路径概率界，并接到引理 3.4 和定理 1.2。[有限覆盖及其下游](WXZ/OccupationLocalWitness.lean) |
| 单个概率轨道的邻域测试 | 已验收 | 任意严格生成元积分界都给出包含该点的开邻域，邻域内每个概率都允许选择自己的平移中心。证明使用各阶相对位置坐标表示锚点积分的幂矩。[邻域定理](WXZ/OccupationAnchorMoments.lean) |
| 光滑平方密度与含原子概率的代价测试 | 已验收 | 总质量为 1、具有非负紧支撑 $C^3$ 平方根的密度，在任意严格低于半 Dirichlet 能量的阈值有邻域测试。概率只要在一点有正质量，在任意有限阈值均有邻域测试。[两类单轨道](WXZ/SingleOrbitGenerator.lean) |
| 一般单分量的 Dirichlet 代价 | 已验收 | 阈值不可达给出唯一得分 $s$，再由分部积分构造密度 $w$。在 $w=0$ 处也证明平方根的弱导数等于 $-s\sqrt{w}/2$，得到精确能量与每个严格阈值。无 Sobolev 平方根时可达到任意有限阈值。[平方根原函数](WXZ/SquareRootPrimitive.lean) · [单轨道恢复](WXZ/SingleOrbitRecovery.lean) |
| 已给定轨道分解时检测一个分量 | 已验收 | 对所有质量和至多 1 的表示，已证锚点幂矩分解和逸散项，单个分量的局部测试以质量加权后传给整族。若该分量含原子，整族具有任意高的局部测试。光滑分量可取任意严格低于其加权代价的阈值。[轨道族测试](WXZ/OccupationFamilyWitness.lean) |
| 给定共同中心后的阈值相加 | 已验收 | 对任意有限族，正测试函数的生成元在闭支撑两两不交时逐点相加。对邻域内每个概率，若同一组中心达到各自阈值，积分后得到代价之和。[有限和与局部测试](WXZ/SeparatedOccupationGenerators.lean) |
| 双分量联合选点与代价相加 | 已验收 | 两个不同指标的分量可在同一开邻域任意分离，允许重轨道、其他分量和逸散质量。两个光滑平方密度给出质量加权半 Dirichlet 能量之和以下的每个阈值。[选点](WXZ/TwoComponentSelection.lean) · [代价](WXZ/TwoComponentGenerator.lean) |
| 任意有限子族的联合测试 | 已验收 | 连通图的边乘积给出单个相对坐标，不连通图的矩可分解。加入独立样本后得到带锚点的多项式测试。对各中心对同时截断，在互异指标的矩形上保留质量下界，进而得到同一组分离中心与加权代价之和。[图矩](WXZ/OrbitGraphIdentification.lean) · [选点](WXZ/FiniteComponentSelection.lean) · [转移](WXZ/FiniteComponentGenerator.lean) |
| 有限子族到可数族 | 已验收 | 给定任意可数轨道表示，联合代价恢复已证明，覆盖零质量、可求和及总能量发散。[可数族定理](WXZ/SingleOrbitRecovery.lean) |
| 所有闭包点的轨道分解 | 已验收 | 分位数抽取、分量内收敛和混合元组的逸散给出所有阶测试的坐标等式。[轨道分解](WXZ/OccupationOrbitExtraction.lean) |
| 定理 1.2 在论文原假设下的公开声明 | 已验收 | `momentTheoremFor` 在给定噪声上证明全部全局解的有限矩与精确联合极限。`physical_solution_exact_moments` 应用于已构造的解。`leadingConstant_eq_paper` 核对原文常数。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |

**M09 中轨道分解的验收顺序**

| 子步骤 | V25 状态 | 可在 Lean 中检查的结论 |
|---|---|---|
| 以序列逼近任意闭包点 | 已验收 | 对每个闭包点，存在同一列概率测度，使所有阶数、所有相对测试的坐标同时收敛。只要每一列有可表示的子列极限，极限唯一性便给出原点的表示。[序列归约](WXZ/OccupationSequences.lean) |
| 提取各个分量 | 已验收 | 在共同子列上，相对于可数稠密锚点的分位数位移几乎处处收敛。按第一个有限位移锚点划分可测分量。不同指标允许相同剖面。[抽取](WXZ/OccupationRankLimits.lean) · [分离](WXZ/OccupationRankComponents.lean) |
| 质量与全部测试坐标 | 已验收 | 分量质量和至多为 1。分量内相对坐标收敛，其余元组几乎处处逸出紧集。支配收敛给出全部测试的轨道积分和，全逸散情形给出零坐标。[轨道分解](WXZ/OccupationOrbitExtraction.lean) |
| 接入论文定理 | 已验收 | `momentTheoremFor` 在给定噪声上证明全部全局解的有限矩与精确联合极限。`physical_solution_exact_moments` 应用于已构造的解。`leadingConstant_eq_paper` 核对原文常数。[主定理与精确常数](WXZ/ExactSolutionMoments.lean) |

#### 逐源点验收清单

| 源点 | V26 状态 | 前置与要做的证明 | 升为“已验收”的判据 |
|---|---|---|---|
| P03 | 待核对 | 作者对照 `def_sol`、`thm_ham`、`thm_mom` 与当前公开声明，核对给定噪声、局部时间窗 $[0,T)$、逐点 $L^2$ 相等、弱初速度、$p,t,x$ 及变分常数的量词。 | 记录作者核对的 TeX 和 Lean 版本及结论。如有调整，修订声明，复核受影响的依赖和下游证明。数学各线可同时进行。[解定义](WXZ/RandomField.lean) · [主声明](WXZ/Manuscript.lean) |
| D13 | 部分完成 | 已按正实参数证明引理 5.6 所需的单侧 Gamma 比较，保留精确的指数底数与 $n$ 的幂。引理 2.5 自身还需两个含首项常数的完整渐近等价式。[单侧 Gamma 比较](WXZ/SharpGammaComparison.lean) | 对每个实 $a>0$，论文的 `stir` 和 `series-asymp` 两个比值各自趋于 1，含幂前因子、首项常数及全区间推论。以 $a=1$ 检查归一化。[引理 2.5 原式](../WXZ26_HAM_main.tex#L1611) · [已有级数上界](WXZ/FactorialRate.lean) |
| R03 | 待证明 | 次临界侧用 M10。严格超临界侧反设某 $\lambda>\lambda_*$ 指数矩有限，用 M12 及 M14 中保留可变指数的求和估计，在 $p=2,x=0$ 得到更小的速率，与 M05 矛盾。 | 可积参数集合的上确界等于 $\lambda_*$。严格超临界比较的速率为 $\mathsf K_H(\lambda_*/\lambda)^{2/(1+2H)}<\mathsf K_H$。端点 $\lambda=\lambda_*$ 的可积性按原文保留开放。[备注 1.7](../WXZ26_HAM_main.tex#L1006) |
| R06 | 待证明 | M08、M10。上界用 $\lambda_*/2$ 及 $(2n)!\le4^n(n!)^2$。下界在 $[-4,4]^n$ 限制排列积分，经累计频率换元在正负交替的矩形上取正下界。 | 选出只依赖 $H$ 的 $C_H\ge c_H>0$，对每个整数 $n\ge1$ 证明 $c_H^n(n!)^2\le\mathbb E[\mathbf Y^n]\le C_H^n(n!)^2$，含奇数阶下界。[引理 3.5](../WXZ26_HAM_main.tex#L2289) |
| R08 | 部分完成 | V26 已证宽区间谱测试与白噪声能量。 将 BCC22 定理 1.6 的一维结论分别对接 $H=1/2$ 的空间白噪声和 $1/2<H<1$ 的 Riesz 核。核对谱测度、噪声强度、初值、Skorokhod 解、矩阶与极限的量词。 | 在 WXZ 的归一化下证明 $\mathcal M(\gamma,1)=2^{(1-H)/(1+H)}\mathsf G_H$ 及尺度换算。若外部定理仍是输入，登记其精确类型、来源和余下证明。完成 Lean 中的导入或重证后验收。[原文的文献换算](../WXZ26_HAM_main.tex#L793) |
| R09 | 待证明 | R08 与 S16 接可解性。R08 与 M16、M17 接矩结论。写出覆盖新参数范围的声明并证明与两侧的噪声、解及常数相容。 | 可解性对所有 $H<1$ 给出同一阈值，矩定理及推论覆盖 $-1/4<H<1$。直接检验宽区间声明在 $H=1/2$ 及 $1/2<H<1$ 的结论，避免原 `MomentTheoremFor` 中 $H<1/2$ 的前件使结论真空成立。[原有主声明](WXZ/Manuscript.lean) · [延拓段](../WXZ26_HAM_main.tex#L793) |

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

#### 阶段 4 的验收批次　V11

M02、M03 由“部分完成”升为“已验收”，M05 由“待证明”升为“已验收”。同批验证了 R02 的零平均与变号子结论。R02 的负协方差测试和尺度比较仍待证明。阶段 5 的 Brownian 上界保留在下一批计划中。[V11 逐项证据](WXZ_源点分类与验收状态_V11.md) · [R02 的符号结论](WXZ/PotentialSign.lean)

### 阶段 5　Brownian 表示与尖锐上界

设 $\lambda_*=(2/\mathsf G_H)^{(1+H)/2}$。M06–M10 使用辅助 Brownian 概率空间；M11、M12 通过数值矩把它与原噪声上的确定性混沌核联系起来。

| 源点 | 先做什么 | 验收条件 |
|---|---|---|
| M06 · 已验收 | 四因子乘积概率空间 | 两条连续标准 Brownian 路径与两个单位指数时钟已在同一概率空间构造，四者联合独立。双路径截断实值，单路径截断非负，两者对路径样本、带宽和终止时间联合可测。`clock_survival` 给出非负时间的生存概率。[概率模型](WXZ/BrownianModel.lean) · [时钟](WXZ/BrownianTimeGaps.lean) |
| M07 · 已验收 | 同一概率空间上的确定时间极限与停时极限 | 对每个确定的 $s,t\ge0$，二阶截断误差至多为停时误差的 $e^{s+t}$ 倍。实半径截断在 $L^2$ 中收敛。同一列半径给出联合可测的 $Y(s,t)$，并且 $Y(\tau,\tau')=\mathbf Y$ 几乎必然。结合 V14 的所有正偶数阶的尾差矩界与平方根指数界，引理 3.3 已验收。[二阶比较](WXZ/FixedInteractionMoments.lean) · [联合可测版本](WXZ/FixedInteractionLimit.lean) · [指数界](WXZ/BrownianStoppedExponential.lean) |
| M08 · 已验收 | 对每个整数 $n\ge1$，停时截断量的有符号矩沿实半径收敛，频率侧的非负积分有限。换元 $\xi=\sqrt2\,\eta$ 给出 $\mathbb E[\mathbf Y^n]=(2^{-H}/\pi)^n F_n(0)$，含奇数阶。[有符号矩收敛](WXZ/StoppedMomentConvergence.lean) · [全频矩及常数](WXZ/FullBrownianMoments.lean) | 下游 M12 可直接调用。 |
| M09 | 在 MV16 的平移轨道紧化上建立占用测度大偏差原理，核对总质量至多 $1$、速率 $\tfrac12\sum_j\|g_j'\|_2^2$；证明固定频带泛函有界连续，使 DZ10 的 Varadhan 引理可用。 | 固定时间速率上界为 $2^{(1-H)/(1+H)}\lambda^{2/(1+H)}\mathsf G_H$。积分掉单个时钟后，对每个 $\lambda<\lambda_*/2$、$\lambda>0$ 得指数可积。引用的定理若仍是 Lean 参数，逐项登记于覆盖表。 |
| M10 | 将有限带的双路径上界与 M07 高频尾合并，选 Hölder 指数留出与临界值之间的余量。 | 在实际 $\mathbf Y$ 上，对每个 $0<\lambda<\lambda_*$ 验证 $\mathbb E\exp(\lambda\sqrt{\lvert\mathbf Y\rvert})<\infty$。 |
| M11 · 已验收 | 对 $-1/4<H<1/2$，按首坐标分组控制复排列和的交叉项。时间频率积分有限，且至多为 $C_H n^{3/2-H}(2^H\pi)^n\mathbb E[\mathbf Y^n]$，同一正数 $C_H$ 适用于所有 $n\ge1$。引理 5.5 按原假设成立。[空间频率比较](WXZ/WeightedFrequencyGroups.lean) · [引理 5.5](WXZ/FrequencyMomentComparison.lean) | 下游 M12 可直接调用。 |
| M12 · 已验收 | 对 $-1/4<H<1/2$ 和所有整数 $n\ge1$，引理 5.6 已在实际单位时间对称张量与同一个停时相互作用上证明。平方前取排列平均，做时间 Plancherel 并对谱测度积分，再用单侧 Gamma 比较，保留论文的 $n^2$、$(n!)^{2H+4}$ 与指数底数。[Gamma 恒等式](WXZ/SymmetricFrequencyEnergy.lean) · [引理 5.6](WXZ/PhysicalBrownianComparison.lean) | M13 可直接调用引理 5.6。 |
| M13 | M12 已提供比较式，余下是 M10 的严格次临界指数矩。 | 对每个 $\delta>0$，一常数 $C_{H,\delta}$ 控制全部 $n\ge0$ 的实际系数。检查 $n=0$ 的归一化及 `VariationalConstant.sharpCoefficient_base`。 |
| M14 | 已用 S06、S10、D07 和单侧阶乘级数引理证明以 M13 为前提的实际解上界。设 $a=H+1/2$，先选 $\delta$，再选级数估计的余量。 | 接上已消去前提的 M13，得到 $\|u(t,x)\|_p\le C_{H,\varepsilon}e^{(\mathsf K_H+\varepsilon)t_{p,H}}$。每个 $\varepsilon>0$ 的同一常数适用于所有 $p,t,x$。各阶能量与 $x$ 无关的已证等式可直接用于这一侧。 |

**两条独立证明线如何会合。** M07 已用停时二阶矩控制确定时间二阶矩，并以同一列截断的逐样本上极限构造联合可测代表。其停时取值与全频相互作用几乎必然一致。M09 对有限速率的轨道族 $\{g_j^2\}$ 要核对 $\sum_j\|g_j\|_2^2\le1$ 与速率 $\tfrac12\sum_j\|g_j'\|_2^2$。平方根泛函须在该紧化空间上有界连续。M10 中 $\sqrt{\lvert Y_R\rvert}\le(\sqrt{X_R}+\sqrt{X'_R})/2$ 的比较在有限频带使用，高频余项交给 M07。M11 的确定性部分以 $q(z)=(1+z^2)^{-1}$ 及 $1/n$ 平移控制首坐标分组，已证 $F_n(\omega)\le 2e^4n(1+n\lvert\omega\rvert)^{1/2-H}F_n(0)$。这项多项式损失与 Gamma 因子合并后已得到 M12 的 $n^2$。[尾差与固定时间极限](../WXZ26_HAM_main.tex#L2069) · [有限带大偏差估计](../WXZ26_HAM_main.tex#L2113)

M10 与 M12 已在同一停时相互作用上闭合，M13、M14 的纸面常数均已验收。[主定理与精确常数](WXZ/ExactSolutionMoments.lean)

### 阶段 6　联合极限及两个特化

V25 已消去单位时间核界前提，以下三项均已验收。

记 $S=t_{p,H}=(p-1)^{1/(2H+1)}t^{(2H+2)/(2H+1)}$，并令 $\mathsf K_H=(1+2H)\mathsf G_H^{(1+H)/(1+2H)}/[2(1+H)^{(2+2H)/(1+2H)}]$。

| 源点 | 前置 | 最终声明的验收条件 |
|---|---|---|
| M15 · 命题 5.1 | M05、M14 | 在同一实际解、同一变分常数上合并双边界。下界保留 $1/2$；每个 $\varepsilon>0$ 的上界常数先于 $p,t,x$ 选取，覆盖 $t=0$。 |
| M16 · 定理 1.2 | M01、M15、S14 | 从 `import WXZ` 可直接调用以 `MomentTheoremFor W` 为结论的定理。它覆盖该 $W$ 的任意全局解；$t\ge0$ 的有限矩和每个固定 $x$ 的联合极限共用同一个变分见证。极限只要求 $p\ge2,t>0,S\to\infty$，包括 $p\to\infty,t\downarrow0$ 但 $S\to\infty$ 的情形。 |
| M17 · 推论 1.3 | M16 | 将 M16 交给 `corollary_of_exactMoments`，得到固定 $p\ge2$ 时的常数 $\mathsf K_H(p-1)^{1/(2H+1)}$，以及固定 $t>0$ 时的常数 $\mathsf K_H t^{(2H+2)/(2H+1)}$。 |

M16 的本轮复验取 $H=0$、$p=1+r^3$、$t=1/r$。当 $r$ 趋于无穷时，时间趋零、尺度等于 $r$，归一化对数矩趋于 $\mathsf G_0/2$。独立复验也覆盖 $t=0$ 的非整数阶矩。M17 的两个极限共用一个变分值。[主定理与精确常数](WXZ/ExactSolutionMoments.lean)

### 阶段 7　备注、文献和光滑区间

| 源点 | 启动条件 | 交付与验收 |
|---|---|---|
| R01 · 谱积分判据 | 已验收 · V26 | `spectralThreshold_iff` 覆盖全部 $H<1,s>0$ 和临界等号。`solvable_without_dalang` 与 `three_halves_finite_without_local_solution` 对给定噪声验证两个例区间。`nonnegative_covariance_requires_half` 对应 CDST25 所用的非负性条件。[谱判据及两个区间](WXZ/SpectralThreshold.lean) · [非负性限制](WXZ/CovarianceSign.lean) |
| R02 · 符号与尺度 | 已验收 · V26 | `exists_negative_covariance_test` 用同一个非负 Schwartz 测试覆盖全部 $H<1/2$。`no_nonnegative_covariance_square` 排除非负核卷积平方，`homogeneous_moment_scale` 与 `frequency_loss_root` 验证尺度及多项式损失。结合实势变号、M05、M11、M16 验收。[符号与尺度](WXZ/CovarianceSign.lean) · [实势](WXZ/PotentialSign.lean) |
| R03 · 临界参数 | M10、M05、M12 及上界的求和论证 | 用严格次临界有限性及严格超临界的反证，得到可积参数集合的上确界 $\lambda_*$。$\lambda=\lambda_*$ 的取值按论文保留开放。 |
| R04、R07 · 积分次序及初速度 | 已验收 | 复用任意解在 $H\le0$ 的瞬时核代表障碍和空间弱初速度；逐点速度在 $H>0$、$H=0$、$H<0$ 的分界均已验证。[积分顺序](WXZ/InstantaneousWaveObstruction.lean) · [点态初速度](WXZ/PointwiseInitialVelocity.lean) |
| R05 · 已验收 | M06、M07 | 截断 Fourier 乘子满足逐路径时间界，双路径截断满足 $C_H R^{2-2H}st$ 界。在两只时钟处，每个有限非负实数阶绝对矩均存在。对 $-1/4<H\le0$，用双路径截断的 $L^2$ 极限定义全频配对，已验证随机时钟取值等式，所用假设中无需单条路径局部时属于噪声 Hilbert 空间。[逐路径界](WXZ/Occupation.lean) · [实数阶矩](WXZ/ClockMoments.lean) · [全频配对](WXZ/FixedInteractionLimit.lean) |
| R06 · 有符号矩的阶乘增长 | M08、M10 | 下界用 M08 的正排列积分；上界用 M10。两侧以只依赖 $H$ 的正数控制 $\mathbb E[\mathbf Y^n]/(n!)^2$，包括奇数阶。 |
| R08 · BCC22 对应 | 文献核对可立即启动 | $H=1/2$ 用一维空间白噪声分支，$1/2<H<1$ 用 $\alpha=2-2H$ 的 Riesz 协方差分支。核对噪声强度、解定义及 $\mathcal M(\gamma,1)=2^{(1-H)/(1+H)}\mathsf G_H$；外部输入另列。 |
| R09 · 光滑区延拓 | R08、S16、M16、M17 | 拼接后，可解性判据覆盖 $H<1$，矩渐近及推论覆盖 $-1/4<H<1$。分别检查 $H=1/2$ 和开端点 $H=1$。 |

R01 与 R02 可共用一个负协方差例子。对 $\varphi(x)=x^2 e^{-x^2/2}$，正号角频率 Fourier 变换是 $(1-\xi^2)e^{-\xi^2/2}$ 的正倍数。令 $\beta=1-2H>0$，以分部积分得 $I_{\beta+2}=(\beta+1)I_\beta$，其中 $I_\beta=\int_{\mathbb R}|\xi|^\beta e^{-\xi^2/2}\,d\xi>0$。配对的符号因此为负。如使用紧支撑测试定义正分布，再用非负光滑截断逼近。这个例子覆盖 $H<1/2$，包括 R01 的不可解区间。[备注 1.5 与 1.6](../WXZ26_HAM_main.tex#L957)

R08 先在 $H=1/2$ 对接 BCC22 定理 1.6(ii) 假设 B 的空间白噪声，再在 $1/2<H<1$ 对接 1.6(i) 假设 A 的 Riesz 核 $\alpha=2-2H\in(0,1)$。用同一谱归一化计算 $\mathcal M$，将文献中的 $\log\mathbb E|u|^p$ 按 $\log\lVert u\rVert_p=p^{-1}\log\mathbb E|u|^p$ 换算。R09 需为 $H<1$ 核对 Schwartz 测试及噪声空间的嵌入。低频处使用 $1-2H>-1$，并验证解在弱初速度和物理卷积上的对应。可解性部分可先验收为子结论，矩极限再接入 M16、M17。[测试向量的现有范围](WXZ/RandomField.lean#L159) · [论文的延拓与开放问题](../WXZ26_HAM_main.tex#L793) · [引用及版本](SOURCE_AND_REUSE.md)

## 每次形式化后的回填

在 `lean/` 运行下列检查。内核回放以公共入口 WXZ 为准，并单独回放移植的高斯半群及 Sobolev 密度模块。变更台账时运行最后两条离线检查。

```sh
lake build WXZ
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose WXZ
LEAN_NUM_THREADS=1 lake env leanchecker --verbose MarkovSemigroups
LEAN_NUM_THREADS=1 lake env leanchecker --verbose ChenH1.Density
LEAN_NUM_THREADS=1 lake env leanchecker --verbose BrownianMotion KolmogorovExtension4
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮先构建本轮模块，再从 `import WXZ` 对拟验收的定理执行 `#check` 和 `#print axioms`，核对完整类型、量词、模型及输入。按现行规则复验全包，记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。按分类表和论文编号覆盖表分别记录源点验收与论文覆盖。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)

**每轮记录格式**　记录「源点 ID｜本轮证明的声明与源码版本｜旧状态 → 新状态｜仍缺的数学前提｜构建、内核及台账检查结果」。例如 M01 在 V09 为部分完成，当时一般弱剖面的 Fourier 导数关系尚缺。V10 证明该关系、乘积界、变分上确界及伸缩后，M01 升为已验收。

**论文编号覆盖。** V26 的 26 个编号项中，23 项已按原假设证明，3 项在覆盖外。下表对应各章源点。[覆盖表](coverage.yaml)

| 章 | 本计划需回填的编号项 |
|---|---|
| 第 1 章 | M16 → 定理 1.2，M17 → 推论 1.3；R01、R02、R03 → 备注 1.5、1.6、1.7。 |
| 第 2 章 | D13 → 引理 2.5。 |
| 第 3 章 | R05 → 备注 3.1，M10 → 命题 3.2，M07 → 引理 3.3，M09 → 引理 3.4，R06 → 引理 3.5。 |
| 第 4 章 | 本章已登记的引理 4.1、命题 4.2、备注 4.3 在全包回放中复核。 |
| 第 5 章 | M15（含 M05、M14）→ 命题 5.1；M13、M11、M12 → 引理 5.4、5.5、5.6。 |

M06、M08 的声明登记到使用它们的论文结果。R08、R09 对应未编号的光滑区间延拓。P03 单列作者签认。每次从公共入口核对所用定理的完整类型与公理依赖，并在回放清单中匹配本次冻结的源码模块。离线覆盖检查跳过的外部比较、注册或收据检查另列结果。[V25 验收记录](FORMALIZATION_PLAN.md#wxz-log) · [编号覆盖](coverage.yaml)

**全文验收**　逐项核对 67 个源点，再核对 26 个论文编号项。对定理 1.1、1.2 及推论 1.3 从公共入口检查完整类型和原假设；复核每个外部定理的模型、常数及剩余参数。P03 记录作者核对的 TeX 和 Lean 版本、签认的量词及正式依赖图。论文保留开放的临界指数矩端点和高维问题，随文记录在对应位置。
