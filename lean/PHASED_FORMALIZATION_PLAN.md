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

### 剩余 21 个源点的执行与验收

**基线**　计划更新于 2026-11-29，证明状态取自本地提交 `e85eeba` 的 V11。下面每个 ID 占一行，列明可以先做的子证明和最终验收条件。粗糙区矩估计统一取 $-1/4<H<1/2$。记 $Y_R(s,t)$ 为双路径在频带 $[-R,R]$ 的相互作用，$X_R(t)$ 为单路径对应的非负量，$\mathbf Y$ 为两个独立时钟处的全频极限，$\lambda_*=(2/\mathsf G_H)^{(1+H)/2}$。定义及归一化使用论文的 $1/(2\pi)$。[原文第三节](../WXZ26_HAM_main.tex#L1650) · [V11 的 67 项状态](WXZ_源点分类与验收状态_V11.md)

#### 分批次序

| 批次 | 可以同时做的工作 | 本批交付给谁 |
|---|---|---|
| 第一批　概率模型与确定性准备 | 主线从 M06 的单路径、乘积概率空间和截断量开始。另一路完成 D13 的实参数 Gamma 比较、M11 的确定性频率不等式。P03 的作者核对、R01 的标量积分、R02 的协方差测试和 R08 的文献核对可独立开始。 | M06 给 M07、M08、M09、R05 提供同一概率空间。D13 的 Gamma 比较供应 M12，D13 的级数渐近可继续独立完成。 |
| 第二批　Brownian 与频率估计 | 在 M06 上并行推进 M07 的高频尾和 M09 的固定频带估计。M08 先做有限截断排列公式，再用 M07 去截断。将 M08 接入 M11 的零频等式。 | M07、M09 汇入 M10。M08、M11 与 Gamma 比较汇入 M12。R05 可随 M07 验收，R06 随 M08、M10 验收。 |
| 第三批　核系数与实际解 | 把 M10 和 M12 交给 M13，得到实际单位时间对称核的系数界。M14 的伸缩、超压缩和求和可提前以该界为输入编译，随后接上 M13。 | M14 给出与 M05 常数相配的上界。M12 的比较及保留参数的求和论证也供应 R03。 |
| 第四批　论文主结果 | 依次完成 M15 命题 5.1、M16 定理 1.2、M17 推论 1.3。用 M11 和 M16 补完 R02 的尺度比较。 | 每个给定噪声上的同一解满足双边界、联合极限及两个特化，常数均取自同一个变分值。 |
| 第五批　平滑区间与全文核验 | 用 R08 分支接入 $H=1/2$ 及 $1/2<H<1$ 的结论，完成 R09。汇总独立进行的 P03、D13 及备注验收。 | 逐项清点 67 个源点与 26 个论文编号项，注明文献适用范围、外部检查和原文保留的开放端点。 |

#### 首批工作的具体入口

1. **先验收 M06 的单路径输入。** 固定版本的 Mathlib 已有 `IsBrownianReal` 及有限维高斯律。优先试接 Remy Degenne 的 Brownian Motion 项目中基于 Lean 4.35.0 的提交 `10e82049`，其中已有 `isBrownianReal_brownian`、`continuous_brownian`、`measurable_brownian_uncurry`。该版本的 Mathlib 锁定值与 WXZ 不同。其投影极限另依赖 `kolmogorov_extension4` 提交 `c20f168e`。首个可独立验收的子任务是在 WXZ 的 Mathlib 上适配所用模块，核对公开声明、许可证与公理依赖。可直接使用过程 `brownian` 和概率律 `gaussianLimit`。若移植受阻，备选是用可数高斯方向构造协方差 $\min(s,t)$ 的过程，在二进时间网格上用增量矩界构造连续修正并核对其有限维律。[上游过程及连续版本](https://github.com/RemyDegenne/brownian-motion/blob/10e82049219340681075fc72767ff662fba465f0/BrownianMotion/Gaussian/BrownianMotion.lean#L426)
2. **再验收 M06 的乘积空间和截断量。** 在“两份路径律、两份 `expMeasure 1`”的乘积上取坐标，核对时钟非负和密度 $e^{-s}$，并证明过程与时钟的联合独立性。把连续样本和联合可测的过程接到 `Occupation.multiplier` 与 `Occupation.interaction`，分别检查零时间、共轭对称性、归一化和随机时钟处的求值。M06 交付后，M07 与 M09 可以各自开工。[截断积分与逐路径界](WXZ/Occupation.lean)
3. **独立启动 D13 与 M11。** D13 的 Gamma 部分可令 $m=\lfloor an\rfloor$、$r=an-m$，由 $\log\Gamma$ 的凸性和递推夹得 $m^r m!\le\Gamma(m+r+1)\le(m+1)^r m!$（$m\ge1$）。用整数 Stirling 控制 $0\le r<1$ 的误差。M11 先形成按首坐标分组的确定性不等式，用 $n=1$ 检查 $F_n(0)$ 的约定。M12 需要该 Gamma 比较与 M11 的频率估计，M14 的求和可以直接使用已有单侧级数界。[整数 Stirling](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Stirling.lean#L218) · [复预解式比较](../WXZ26_HAM_main.tex#L3203)
4. **提前核对外部输入。** M09 首先对照 MV16 推论 3.3、定理 4.1 及 DZ10 定理 4.3.1，列出所需的空间、速率函数与有界连续泛函。若暂无可直接使用的 Lean 证明，先用明确前提开发下游。可在带重数、允许空配置的轨道族空间证明闭集的大偏差上界，再用紧性和有限覆盖得到本题所需的 Laplace 上界，逐一消去前提。R08 同样先核对 BCC22 的两个噪声分支与矩公式。[外部依赖清单](SOURCE_AND_REUSE.md) · [BCC22 原文](https://arxiv.org/abs/2007.10203)

**可复核的下游草稿。** 工作区 `scratch/wxz-drafts/after-m05/` 中的 `SharpMomentUpper.lean` 和 `SharpMomentAsymptotics.lean` 分别以单位时间实际对称核的系数界 `SharpUnitKernelBound` 推导 M14 和 M15–M17。恢复这部分工作时，用当前源码分别构建、回放、从公共入口检查声明，再核对输入是否由 M13 实际提供。即使这些条件定理已编译，M10 的指数矩和 M12 的核比较仍需各自验收。

#### 逐源点验收清单

| 源点 | V11 状态 | 前置与要做的证明 | 升为“已验收”的判据 |
|---|---|---|---|
| P03 | 待核对 | 作者对照 `def_sol`、`thm_ham`、`thm_mom` 与当前公开声明，核对给定噪声、局部时间窗 $[0,T)$、逐点 $L^2$ 相等、弱初速度、$p,t,x$ 及变分常数的量词。 | 记录作者核对的 TeX 和 Lean 版本及结论。如有调整，修订声明，复核受影响的依赖和下游证明。数学各线可同时进行。[解定义](WXZ/RandomField.lean) · [主声明](WXZ/Manuscript.lean) |
| D13 | 部分完成 | 先把整数阶乘 Stirling 延至 $\Gamma(an+1)$ 的实参数比较，用于 M12。再证明 Gerhold 定理在正实轴、系数 $1/(n!)^a$ 的特例，或用主项及两侧尾和估计直接推出。 | 对每个实 $a>0$，论文的 `stir` 和 `series-asymp` 两个比值各自趋于 1，含幂前因子、首项常数及全区间推论。以 $a=1$ 检查归一化。[引理 2.5 原式](../WXZ26_HAM_main.tex#L1611) · [已有级数上界](WXZ/FactorialRate.lean) |
| M06 | 部分完成 | 构造从零出发、协方差 $\min(s,t)$ 的一维标准 Brownian 运动及可测连续路径版本。在辅助乘积概率空间取两条路径和两个 Exp(1) 时钟。把已证路径 Fourier 乘子接到四个坐标。 | 提供概率空间及四元联合独立性的见证。证明 $Y_R(s,t)$、$X_R(t)$ 联合可测，并由共轭对称性给出 $Y_R$ 实值与 $X_R\ge0$。在该空间可直接计算随机时钟处的值。[已有截断量](WXZ/Occupation.lean) |
| M07 | 待证明 | M06。对两个有限频带间的尾差，按时间单纯形分拆增量特征函数，对正偶数阶成对估计高频积分。先取随机时钟的 $L^2$ 极限，再由固定时间的局部一致二阶界及二进截断构造联合可测版本。 | 对所有 $s,t\ge0$ 建立 $L^2$ 极限，并有 $Y(\tau,\tau')=\mathbf Y$ 几乎必然。对每个偶数 $n\ge2,R\ge1$，尾矩有 $C_H^n(n!)^2R^{-(2H+1/2)n}$ 上界。同一组仅依赖 $H$ 的常数给出式 `exp33` 的一致指数界。[引理 3.3](../WXZ26_HAM_main.tex#L1820) |
| M08 | 待证明 | M06 的独立增量和时钟密度给出有限截断的全排列积分。用 M07 的偶数阶控制得到各整数阶收敛，在非负 Fourier 积分一侧取单调极限，再作 $\xi_j=\sqrt2\,\eta_j$ 换元。 | 对一切整数 $n\ge1$，包含奇数阶，得到有符号矩 $\mathbb E[\mathbf Y^n]=(2^{-H}/\pi)^n F_n(0)$，其中 $F_n(0)$ 使用未除以 $n!$ 的排列和，供 M11、M12 和 R06。[矩等式](../WXZ26_HAM_main.tex#L2254) |
| M09 | 待证明 | M06、M01。在平移轨道的紧化空间实现 MV16 所需的紧性和占用测度大偏差上界。证明有限带核实、正定、连续且在无穷远消失。验证相应泛函有界连续，用 Varadhan 上界和变分伸缩控制其增长率。 | 每个 $R,\lambda>0$ 均满足 `band_lap` 的确切速率上界 $2^{(1-H)/(1+H)}\lambda^{2/(1+H)}\mathsf G_H$。再积分掉 Exp(1) 时钟，得到每个 $0<\lambda<\lambda_*/2$ 的 `band_kill`。所有外部前提均有可回放的证明或经核对的 Lean 定理。[引理 3.4](../WXZ26_HAM_main.tex#L1845) |
| M10 | 待证明 | M07、M09。固定 $0<\lambda<\lambda_*$，选 $q>1$ 使 $q\lambda<\lambda_*$。用截断上的 Cauchy–Schwarz 及两条路径和时钟的独立性拆分单路径项，再取 $R$ 足够大吸收 Hölder 共轭指数乘出的尾项。 | 对 M07 构造的同一个 $\mathbf Y$，证明每个严格次临界参数下 $\mathbb E\exp(\lambda\sqrt{\lvert\mathbf Y\rvert})<\infty$，可直接填入 M13 的 `hexp`。[命题 3.2](../WXZ26_HAM_main.tex#L1732) |
| M11 | 待证明 | 确定性部分可先行。按首坐标将排列分组，利用复预解式分解、平移 $\pm\omega$ 和 Cauchy–Schwarz，控制分组的平方。最后用 M08 识别 $F_n(0)$。 | 对每个 $n\ge1$ 得到 $\int F_n(\omega)/(1+\omega^2)\,d\omega\le C_H n^{3/2-H}F_n(0)$，代入有符号矩后保留 $(2^H\pi)^n$ 的精确因子。[引理 5.5](../WXZ26_HAM_main.tex#L3129) |
| M12 | 部分完成 | D07、D13 的 Gamma 比较、M08、M11。对实际全对称核先平均复 Laplace 振幅，再取模平方。证明带 $(2\pi)^{n+1}(n!)^2$ 分母的时间 Plancherel 等式，代入时间伸缩。 | 时间一核的平方范数满足式 `brown_bd`，包括 $n^2/(n!)^{2H+4}$、$[2^{H-1}/(1+H)^{2+2H}]^n$ 及 $\mathbb E[\mathbf Y^n]$。求平均后平方产生的交叉项须保留。[引理 5.6](../WXZ26_HAM_main.tex#L3144) |
| M13 | 条件通过 | 实例化 M01 的 $G=\mathsf G_H$、M07 的可测代表、M10 的 `hexp` 及 M12 的 `hbrown`，将 `raw n` 取为实际时间一全对称张量的平方范数。 | 引理 5.4 的公开声明只需论文假设。对每个 $\delta>0$ 一个 $C_{H,\delta}$ 同时控制 $n\ge0$，阶乘幂为 $2H+2$，余下因子为 $(2\mathsf K_H/(1+2H)+\delta)^{(1+2H)n}$。核对 $n=0$ 的单位项。[现有条件定理](WXZ/BrownianMoments.lean) |
| M14 | 部分完成 | M13、D07、S06、S10、S14。将单位核伸缩至时间 $t$，用 $(p-1)^{n/2}$ 超压缩再作实际 $L^p$ 求和。先按 $\varepsilon$ 选系数余量，再选级数余量。 | 对每个 $\varepsilon>0$，一个 $C_{H,\varepsilon}\ge1$ 对所有有限实 $p\ge2,t\ge0,x\in\mathbb R$ 给出 $\lVert u(t,x)\rVert_p\le C_{H,\varepsilon}\exp((\mathsf K_H+\varepsilon)t_{p,H})$。检查 $t=0$、不同 $x$ 及实际解代表。[实际解的矩](WXZ/GlobalMomentBounds.lean) · [级数余量](WXZ/FactorialRate.lean) |
| M15 | 待证明 | 在同一个给定噪声、同一个实际解上合并 M05 与 M14，复用唯一性处理任意全局解。 | 命题 5.1 同时给出两侧界。下界保留 $1/2$，上下界共享变分见证，先取上界常数再量化 $p,t,x$。并接入逐点联合极限的推论。[下界](WXZ/PotentialMomentLower.lean) · [命题 5.1 原文](../WXZ26_HAM_main.tex#L2873) |
| M16 | 部分完成 | M01、M15、S14。把实际解的双边界代入 `MomentLimits.jointLimit_of_exp_bounds`，再与所有有限实阶矩的可积性封装在同一声明中。 | 公开定理给出 `MomentTheoremFor W`。对每个固定 $x$ 检查 $p\ge2,t>0,t_{p,H}\to\infty$ 的联合极限，包含 $p\to\infty,t\downarrow0$ 且尺度发散的路径。另覆盖 $t=0$ 的有限矩。[联合滤子](WXZ/MomentLimits.lean) · [定理 1.2 的类型](WXZ/Manuscript.lean) |
| M17 | 条件通过 | M16。将实际解的 `ExactMomentAsymptotics` 交给已有的 `corollary_of_exactMoments`，核对两个特化使用同一 $G$ 和同一 $x$。 | 固定 $p\ge2$ 令 $t\to\infty$，以及固定 $t>0$ 令 $p\to\infty$，分别得到原文的归一化和系数。公开推论可直接对论文的解使用。[推论 1.3](../WXZ26_HAM_main.tex#L767) · [已证的条件推论](WXZ/Manuscript.lean) |
| R01 | 部分完成 | 对 $H<1,s>0$ 在零附近及无穷远分别比较幂积分，包含临界处的对数发散。代入 $s=1$ 与 $s=3/2$，引用定理 1.1，并与 R02 共享负协方差测试，核对 CDST25 的非负条件。 | 证明谱积分有限当且仅当 $H>1-s$。给出 $-1/4<H\le0$ 有解而 $s=1$ 的积分发散，以及 $-1/2<H\le-1/4$ 的 $s=3/2$ 积分有限而无解两个例区间。[备注 1.5](../WXZ26_HAM_main.tex#L957) |
| R02 | 部分完成 | 复用已证的实势零均值、变号、谱伸缩和 M05。对非负测试给出负的协方差配对。用 $\alpha=2-2H$ 识别 BCC22 尺度。接入 M11 的多项式损失及 M16 的极限。 | 写出粗糙区协方差与非负卷积平方根的矛盾，以及频率比较中的 $n^{3/2-H}$ 取 $n$ 次根后趋于 1。连同 V11 的势变号结论完整覆盖备注。[符号结果](WXZ/PotentialSign.lean) · [备注 1.6](../WXZ26_HAM_main.tex#L980) |
| R03 | 待证明 | 次临界侧用 M10。严格超临界侧反设某 $\lambda>\lambda_*$ 指数矩有限，用 M12 及 M14 中保留可变指数的求和估计，在 $p=2,x=0$ 得到更小的速率，与 M05 矛盾。 | 可积参数集合的上确界等于 $\lambda_*$。严格超临界比较的速率为 $\mathsf K_H(\lambda_*/\lambda)^{2/(1+2H)}<\mathsf K_H$。端点 $\lambda=\lambda_*$ 的可积性按原文保留开放。[备注 1.7](../WXZ26_HAM_main.tex#L1006) |
| R05 | 部分完成 | M06、M07。由已有逐路径界和指数时钟的矩控制每个截断量，再引用联合可测的全频极限及随机时钟识别。 | 在同一概率模型下证明每个固定截断的所有正整数阶矩有限。$H\le0$ 的全频量采用双路径截断极限定义，单条局部时属于 $\mathcal H$ 的假设可从整条声明中消去。[备注 3.1](../WXZ26_HAM_main.tex#L1715) |
| R06 | 待证明 | M08、M10。上界用 $\lambda_*/2$ 及 $(2n)!\le4^n(n!)^2$。下界在 $[-4,4]^n$ 限制排列积分，经累计频率换元在正负交替的矩形上取正下界。 | 选出只依赖 $H$ 的 $C_H\ge c_H>0$，对每个整数 $n\ge1$ 证明 $c_H^n(n!)^2\le\mathbb E[\mathbf Y^n]\le C_H^n(n!)^2$，含奇数阶下界。[引理 3.5](../WXZ26_HAM_main.tex#L2289) |
| R08 | 待证明 | 将 BCC22 定理 1.6 的一维结论分别对接 $H=1/2$ 的空间白噪声和 $1/2<H<1$ 的 Riesz 核。核对谱测度、噪声强度、初值、Skorokhod 解、矩阶与极限的量词。 | 在 WXZ 的归一化下证明 $\mathcal M(\gamma,1)=2^{(1-H)/(1+H)}\mathsf G_H$ 及尺度换算。若外部定理仍是输入，登记其精确类型、来源和余下证明。完成 Lean 中的导入或重证后验收。[原文的文献换算](../WXZ26_HAM_main.tex#L793) |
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

**两条独立证明线如何会合。** M07 在固定 $s,t$ 处可先证二阶尾差 $\le C_H e^{s+t}R^{-(4H+1)}$，再用二进截断的增量和固定时间窗上的控制取得联合可测代表，最后借独立时钟证明两个极限几乎处处一致。M09 对有限速率的轨道族 $\{g_j^2\}$ 要核对 $\sum_j\|g_j\|_2^2\le1$ 与速率 $\tfrac12\sum_j\|g_j'\|_2^2$。平方根泛函须在该紧化空间上有界连续。M10 中 $\sqrt{\lvert Y_R\rvert}\le(\sqrt{X_R}+\sqrt{X'_R})/2$ 的比较在有限频带使用，高频余项交给 M07。M11 的确定性部分以 $q(z)=(1+z^2)^{-1}$ 及 $1/n$ 平移控制首坐标分组，得到 $F_n(\omega)\le e^2n(1+n\lvert\omega\rvert)^{1/2-H}F_n(0)$。这项多项式损失与 D13 的 Gamma 因子合并时必须恰给 M12 的 $n^2$。[尾差与固定时间极限](../WXZ26_HAM_main.tex#L2069) · [有限带大偏差估计](../WXZ26_HAM_main.tex#L2113)

这条路线中，M10 和 M12 分别提供指数可积性与核比较，缺少任何一项时 M13 都保留“条件通过”。[路径截断量](WXZ/Occupation.lean) · [条件系数定理](WXZ/BrownianMoments.lean) · [时间伸缩](WXZ/PhysicalSymmetricFourier.lean) · [阶乘级数](WXZ/FactorialRate.lean)

### 阶段 6　联合极限及两个特化

记 $S=t_{p,H}=(p-1)^{1/(2H+1)}t^{(2H+2)/(2H+1)}$，并令 $\mathsf K_H=(1+2H)\mathsf G_H^{(1+H)/(1+2H)}/[2(1+H)^{(2+2H)/(1+2H)}]$。

| 源点 | 前置 | 最终声明的验收条件 |
|---|---|---|
| M15 · 命题 5.1 | M05、M14 | 在同一实际解、同一变分常数上合并双边界。下界保留 $1/2$；每个 $\varepsilon>0$ 的上界常数先于 $p,t,x$ 选取，覆盖 $t=0$。 |
| M16 · 定理 1.2 | M01、M15、S14 | 从 `import WXZ` 可直接调用以 `MomentTheoremFor W` 为结论的定理。它覆盖该 $W$ 的任意全局解；$t\ge0$ 的有限矩和每个固定 $x$ 的联合极限共用同一个变分见证。极限只要求 $p\ge2,t>0,S\to\infty$，包括 $p\to\infty,t\downarrow0$ 但 $S\to\infty$ 的情形。 |
| M17 · 推论 1.3 | M16 | 将 M16 交给 `corollary_of_exactMoments`，得到固定 $p\ge2$ 时的常数 $\mathsf K_H(p-1)^{1/(2H+1)}$，以及固定 $t>0$ 时的常数 $\mathsf K_H t^{(2H+2)/(2H+1)}$。 |

M16 可用 $H=0$、$p=1+s^4$、$t=1/s$（$s\to\infty$）核对联合滤子的域。此时 $t\downarrow0$ 而 $t_{p,0}=s^2\to\infty$。M17 另查两种分母，固定 $p$ 时除以 $t^{(2H+2)/(2H+1)}$，固定 $t>0$ 时除以 $(p-1)^{1/(2H+1)}$。两种极限均使用 $\log\lVert u(t,x)\rVert_p$。[实际解的有限矩](WXZ/GlobalMomentBounds.lean) · [联合极限的现有推论](WXZ/MomentLimits.lean) · [根声明与推论](WXZ/Manuscript.lean)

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
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
```

每轮先构建本轮模块，再从 `import WXZ` 对拟验收的定理执行 `#check` 和 `#print axioms`，核对完整类型、量词、模型及输入。按现行规则复验全包，记录源点、前后状态、实际 Lean 声明、证明版本、仍需的数学输入及验证结果。子引理通过但源点尚缺条件时，登记子引理并保留整项为“部分完成”。条件定理列出尚未提供的参数。涉及论文编号条目时另行核对解、常数、参数区间和量词，更新覆盖台账及分类表。按分类表和论文编号覆盖表分别记录源点验收与论文覆盖。[逐轮回填规则](FORMALIZATION_PLAN.md#wxz-log) · [声明台账](claims.yaml) · [论文覆盖](coverage.yaml)

**每轮记录格式**　记录「源点 ID｜本轮证明的声明与源码版本｜旧状态 → 新状态｜仍缺的数学前提｜构建、内核及台账检查结果」。例如 M01 在 V09 为部分完成，当时一般弱剖面的 Fourier 导数关系尚缺。V10 证明该关系、乘积界、变分上确界及伸缩后，M01 升为已验收。

**论文编号的回填次序。** V11 的 26 个编号项中，11 项已按原假设证明，2 项仍带输入，13 项尚在覆盖外。预期的后续对应如下，每次以实际声明及其假设判定覆盖类别。

| 章 | 本计划需回填的编号项 |
|---|---|
| 第 1 章 | M16 → 定理 1.2，M17 → 推论 1.3；R01、R02、R03 → 备注 1.5、1.6、1.7。 |
| 第 2 章 | D13 → 引理 2.5。 |
| 第 3 章 | R05 → 备注 3.1，M10 → 命题 3.2，M07 → 引理 3.3，M09 → 引理 3.4，R06 → 引理 3.5。 |
| 第 4 章 | 本章已登记的引理 4.1、命题 4.2、备注 4.3 在全包回放中复核。 |
| 第 5 章 | M15（含 M05、M14）→ 命题 5.1；M13、M11、M12 → 引理 5.4、5.5、5.6。 |

M06、M08 的声明登记到使用它们的论文结果。R08、R09 对应未编号的光滑区间延拓。P03 单列作者签认。每次从公共入口核对所用定理的完整类型与公理依赖，并在回放清单中匹配本次冻结的源码模块。离线覆盖检查跳过的外部比较、注册或收据检查另列结果。[V11 验收记录](FORMALIZATION_PLAN.md#wxz-log) · [编号覆盖](coverage.yaml)

**全文验收**　逐项核对 67 个源点，再核对 26 个论文编号项。对定理 1.1、1.2 及推论 1.3 从公共入口检查完整类型和原假设；复核每个外部定理的模型、常数及剩余参数。P03 记录作者核对的 TeX 和 Lean 版本、签认的量词及正式依赖图。论文保留开放的临界指数矩端点和高维问题，随文记录在对应位置。
