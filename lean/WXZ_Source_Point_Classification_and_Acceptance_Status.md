# WXZ Source Point Classification and Acceptance Status / WXZ 源点分类与验收状态

All 67 source points are accepted for proof revision `5db5821`. Xiong Wang signed off on the five P03 manuscript comparisons. The eight frozen Lean interfaces match that revision, and the independently reviewed proof dependency graph passed strict validation.

证明版本 `5db5821` 的 67 个源点均已验收。Xiong Wang 已签认 P03 的五项论文对照。八个冻结的 Lean 接口与该版本一致，证明依赖图已通过独立复核和严格验证。

[Verification log / 逐轮记录](FORMALIZATION_PLAN.md#wxz-log) · [Detailed acceptance criteria (V29) / V29 详细验收条件](archive/WXZ_源点分类与验收状态_V29.md)

| Category<br>类别 | Source points<br>源点 | Accepted<br>已验收 | Conditionally accepted<br>条件通过 | Partially complete<br>部分完成 | Awaiting proof<br>待证明 | Awaiting review<br>待核对 |
|---|---|---:|---:|---:|---:|---:|
| A. Versions, formal statements, and correspondence with the manuscript<br>版本、声明与论文对应 | P01–P03 | 3 | 0 | 0 | 0 | 0 |
| B. Wave kernels, integrals, and deterministic estimates<br>波核、积分与确定性估计 | D01–D13 | 13 | 0 | 0 | 0 | 0 |
| C. Spectral spaces, Wiener–Itô chaos, and the definition of a solution<br>谱空间、混沌与解定义 | S01–S08 | 8 | 0 | 0 | 0 | 0 |
| D. Local nonexistence at and below the critical threshold<br>临界及以下的局部非存在性 | N01–N09 | 9 | 0 | 0 | 0 | 0 |
| E. Coefficients at all orders, construction of the solution, and the main solvability theorem<br>全阶系数、解构造与可解性主定理 | S09–S16 | 8 | 0 | 0 | 0 | 0 |
| F. The variational problem and lower moment bounds<br>变分问题与矩下界 | M01–M05 | 5 | 0 | 0 | 0 | 0 |
| G. Brownian occupation measures and upper moment bounds<br>Brownian 占用测度与矩上界 | M06–M14 | 9 | 0 | 0 | 0 | 0 |
| H. Two-sided moment bounds, the joint limit, and its corollary<br>双边矩界、联合极限与推论 | M15–M17 | 3 | 0 | 0 | 0 | 0 |
| I. Remarks, auxiliary lemmas, and extension to the smooth regime<br>备注、旁支引理与光滑区间延拓 | R01–R09 | 9 | 0 | 0 | 0 | 0 |
| **Total / 合计** | **67** | **67** | **0** | **0** | **0** | **0** |

The itemized tables link to the Lean declarations checked for each source point. P01 uses the toolchain and dependency lockfile as evidence. P03 links to the author’s sign-off and the dependency review. All 26 numbered manuscript items, identified by section and the shared counter in the TeX source, match their coverage entries one to one.

逐项表的链接定位到本轮实际检查的 Lean 声明。P01 依据工具链和依赖锁，P03 列出作者签认和证明依赖复核记录。编号项按 TeX 的章节和共用计数器提取，与覆盖表的 26 项逐一相符。

[Manuscript / 论文](../WXZ26_HAM_main.tex) · [Coverage of numbered items / 编号项覆盖表](coverage.yaml)

## A. Versions, formal statements, and correspondence with the manuscript / 版本、声明与论文对应

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| P01 | Pin the versions of Lean, Mathlib, and the reused upstream libraries<br>固定 Lean、Mathlib 与上游复用版本 | Accepted<br>已验收 | Lean 4.35.0 and all nine Lake dependencies match their pinned versions.<br>Lean 4.35.0 和 9 个 Lake 依赖均与固定版本相符。<br>[Toolchain / 工具链](lean-toolchain) · [Dependency lockfile / 依赖锁](lake-manifest.json) · [Upstream sources / 上游复用](SOURCE_AND_REUSE.md) |
| P02 | State the solution definition and both main theorems as precise Lean types<br>把解定义和两条主定理写成准确的 Lean 类型 | Accepted<br>已验收 | [IsSkorokhodSolutionOn](WXZ/RandomField.lean#L326) · [EqualOnHorizon](WXZ/RandomField.lean#L382) · [OptimalSolvability](WXZ/Manuscript.lean#L43) · [MomentTheoremFor](WXZ/Manuscript.lean#L62) · [ExactMomentAsymptotics](WXZ/Manuscript.lean#L55) |
| P03 | Match the core statements to the manuscript and verify the formal proof dependency graph<br>核对论文核心声明并验证正式证明依赖图 | Accepted<br>已验收 | Xiong Wang signed off on all five comparisons for `5db5821` on 2026-11-30. All eight frozen interfaces and the reviewed graph passed verification. The $1/2\le H<1$ result comes from Balan, Chen and Chen (BCC22), Theorem 1.6.<br>Xiong Wang 于 2026-11-30 签认 `5db5821` 的五项对照。八个根声明和正式依赖图已验收。$1/2\le H<1$ 的结论来自 Balan、Chen 和 Chen（BCC22）定理 1.6。<br>[Author sign-off / 作者签认](PHASED_FORMALIZATION_PLAN.md#p03-signoff) · [Frozen anchors and graph / 根声明与依赖图](p03/README.md) · [Independent review / 独立复核](p03/REVIEW.md) |

## B. Wave kernels, integrals, and deterministic estimates / 波核、积分与确定性估计

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| D01 | Fourier transform and Plancherel formula for the one-dimensional physical-space wave kernel<br>一维物理波核的 Fourier 变换与 Plancherel 公式 | Accepted<br>已验收 | [fourierPositive_waveKernel](WXZ/WaveFourier.lean#L38) · [fourierPositive_plancherel](WXZ/Plancherel.lean#L73) |
| D02 | Laplace transform of the wave kernel in the open right half-plane<br>波核在复右半平面的 Laplace 变换 | Accepted<br>已验收 | [fourierPositive_waveKernel_laplace](WXZ/WaveLaplace.lean#L131) |
| D03 | Fourier formula for the physical-space kernel on the time simplex at every order<br>任意阶物理时间单纯形核的 Fourier 公式 | Accepted<br>已验收 | [physicalOrderedKernel_eq_simplexIntegral](WXZ/PhysicalTimeSimplex.lean#L162) · [spatialFourier_physicalOrderedKernel](WXZ/PhysicalOrderedFourier.lean#L129) · [orderedSpectralKernel_zero_frequency](WXZ/OrderedKernelSpecializations.lean#L8) · [orderedSpectralKernel_two](WXZ/OrderedKernelSpecializations.lean#L24) |
| D04 | Laplace product formula and temporal Plancherel identity for the recursive frequency kernel<br>递归频率核的 Laplace 乘积和时间 Plancherel 公式 | Accepted<br>已验收 | [orderedWave_laplace](WXZ/OrderedKernel.lean#L88) · [orderedWave_plancherel](WXZ/KernelPlancherel.lean#L74) |
| D05 | Weighted scalar resolvent integral<br>标量带权预解式积分 | Accepted<br>已验收 | [scalarResolvent_integral_bound](WXZ/ScalarResolvent.lean#L76) |
| D06 | Change of frequency variables in higher dimensions, distribution of exponents, and a spatial integral bound<br>高维频率换元、幂次分配与空间积分界 | Accepted<br>已验收 | [cumulativeFrequency_measurePreserving](WXZ/CumulativeFrequency.lean#L33) · [FrequencySheets.expand](WXZ/FrequencySheets.lean#L42) · [spatial_resolvent_bound](WXZ/KernelWeight.lean#L55) |
| D07 | Time scaling of the kernels and their energies<br>核及其能量的时间伸缩 | Accepted<br>已验收 | [physicalOrderedEnergy_dilate](WXZ/PhysicalSymmetricFourier.lean#L141) · [physicalSymmetricEnergy_dilate](WXZ/PhysicalSymmetricFourier.lean#L153) |
| D08 | Full symmetrization and partial symmetrization with the last variable held fixed<br>全对称化与保留最后一个变量的部分对称化 | Accepted<br>已验收 | [symmetrizeKernel_norm_le](WXZ/Symmetrization.lean#L50) · [symmetrizeExceptLast_norm_le](WXZ/Symmetrization.lean#L58) |
| D09 | Deduce finite spectral energy for the physical kernel from frequency-by-frequency estimates<br>从逐频估计得到实际核的有限谱能量 | Accepted<br>已验收 | [physicalOrderedEnergy_damped_eq](WXZ/PhysicalKernelEnergy.lean#L36) · [physicalOrderedEnergy_damped_bound](WXZ/PhysicalKernelEnergy.lean#L41) · [physicalOrderedEnergy_time_zero](WXZ/PhysicalKernelEnergy.lean#L30) |
| D10 | Realize kernels of finite spectral energy as elements of $\mathcal H^{\otimes n}$<br>把有限谱能量的核实现为 $\mathcal H^{\otimes n}$ 元素 | Accepted<br>已验收 | [physicalOrderedTensor_ae](WXZ/PhysicalTensorPower.lean#L25) · [physicalSymmetricTensor_ae](WXZ/PhysicalTensorPower.lean#L29) · [physicalPartialTensor_ae](WXZ/PhysicalPartialTensor.lean#L17) · [physicalPartialTensor_norm_le](WXZ/PhysicalPartialTensor.lean#L25) |
| D11 | Damped time integrals and lower bounds involving the Gamma function and factorials<br>阻尼时间积分、Gamma 函数和阶乘下界 | Accepted<br>已验收 | [damped_kernel_mass](WXZ/KernelTime.lean#L17) · [gamma_factorial_lower](WXZ/KernelTime.lean#L53) |
| D12 | Uniform Gamma and factorial bounds for the physical kernels (Lemma 4.1)<br>引理 4.1：实际核的统一 Gamma 界和阶乘界 | Accepted<br>已验收 | [physicalTensor_gamma_factorial_bounds](WXZ/PhysicalTensorPower.lean#L51) |
| D13 | Exact asymptotics for the Gamma function and the factorial power series (Lemma 2.5)<br>引理 2.5：Gamma 与阶乘幂级数的精确渐近 | Accepted<br>已验收 | [gamma_factorial_asymptotic](WXZ/GammaAsymptotic.lean#L111) · [FactorialSeries.factorial_series_asymptotic](WXZ/FactorialSeriesAsymptotic.lean#L301) · [gamma_factorial_lower](WXZ/KernelTime.lean#L53) · [factorial_series_global_bound](WXZ/GammaAsymptotic.lean#L132) |

## C. Spectral spaces, Wiener–Itô chaos, and the definition of a solution / 谱空间、Wiener–Itô 混沌与解定义

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| S01 | Real spectral Hilbert space and covariance of the prescribed noise<br>给定噪声的实谱 Hilbert 空间与协方差 | Accepted<br>已验收 | [spectralSpace_norm_sq](WXZ/RandomField.lean#L171) · [SpatialGaussianField.test_covariance](WXZ/RandomField.lean#L215) |
| S02 | Formal definition of a Skorokhod random-field solution<br>本地 Skorokhod 随机场解的定义 | Accepted<br>已验收 | [IsSkorokhodSolutionOn](WXZ/RandomField.lean#L326) · [EqualOnHorizon](WXZ/RandomField.lean#L382) · [IsSkorokhodSolutionOn.restrictHorizon](WXZ/RandomField.lean#L351) |
| S03 | Totality of Gaussian polynomials and construction of the closed divergence operator<br>高斯多项式全备性与闭散度构造 | Accepted<br>已验收 | [SpatialGaussianField.polynomial_totality](WXZ/GaussianTotality.lean#L207) · [SpatialGaussianField.divergence](WXZ/GaussianTotality.lean#L218) · [GaussianDivergence.isClosed](WXZ/GaussianCore.lean#L134) |
| S04 | Wiener–Itô expansion at all orders on the prescribed noise<br>给定噪声上的全阶 Wiener–Itô 展开 | Accepted<br>已验收 | [exists_spectralWienerIto_expansion](WXZ/WienerItoDecomposition.lean#L96) · [spectralWienerIto_norm_sq](WXZ/SpectralTensorPower.lean#L208) · [vectorSpectralCoefficient_expansion](WXZ/VectorSpectralIntegral.lean#L186) |
| S05 | Characterize the domain of the divergence operator by the chaos series<br>用混沌级数刻画散度定义域 | Accepted<br>已验收 | [GaussianDivergence.domain_iff_chaosSummable](WXZ/ChaosDivergenceCriterion.lean#L103) · [GaussianDivergence.graph_iff_chaosSeries](WXZ/ChaosDivergenceCriterion.lean#L91) |
| S06 | Hypercontractivity of Wiener chaos for real orders $p\ge2$<br>实数阶 $p\ge2$ 的混沌超压缩 | Accepted<br>已验收 | [standardMehlerL2Bound_critical](WXZ/StandardMehlerBound.lean#L15) · [spectralWienerIto_hypercontractivity](WXZ/StandardMehlerBound.lean#L60) |
| S07 | Spectral duality for the fractional Laplacian and density of the test class<br>分数 Laplacian 的谱对偶及测试类稠密性 | Accepted<br>已验收 | [dualSpectralToFunctional](WXZ/WeightedSpectralDuality.lean#L240) · [dualSpectralToFunctional_physical](WXZ/WeightedSpectralDuality.lean#L561) · [closure_dualAwayFourierTests](WXZ/WeightedSpectralDuality.lean#L434) |
| S08 | Match the formal definition of a solution to Definition 2.3 of the manuscript<br>本地解定义与论文定义 2.3 的对应 | Accepted<br>已验收 | [PhysicalConvolutionConditions.representsConvolution_iff_bochnerFourier](WXZ/BochnerPhysicalConvolution.lean#L113) · [PhysicalConvolutionConditions.mild_iff_bochner_chaos](WXZ/BochnerPhysicalConvolution.lean#L147) |

## D. Local nonexistence for $H\le-1/4$ / $H\le-1/4$ 时的局部非存在性

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| N01 | Derive low-order test identities from the mild equation for any candidate solution<br>从任意候选解的温和方程推出低阶测试公式 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.expectation_eq_one](WXZ/SolutionTests.lean#L28) · [IsSkorokhodSolutionOn.secondWick_test](WXZ/SolutionTests.lean#L76) |
| N02 | Reduce the two first-order pairings to deterministic integrals<br>把两个一阶配对化为确定性积分 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.fourier_weighted_convolution](WXZ/ConvolutionFubini.lean#L84) · [IsSkorokhodSolutionOn.first_spectral_multiplier](WXZ/SecondWaveTransform.lean#L86) · [IsSkorokhodSolutionOn.secondWick_deterministic](WXZ/SpectralPairing.lean#L166) |
| N03 | Compute the transform of the second-order physical kernel at each frequency<br>计算物理二阶核的逐频变换 | Accepted<br>已验收 | [physicalSecondTransform_symm](WXZ/SecondWaveTransform.lean#L129) |
| N04 | Identify the candidate solution’s second-order kernel using real Schwartz test functions<br>在实 Schwartz 测试方向上识别候选解的二阶核 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.secondWick_schwartz_kernel](WXZ/WaveSpectralTests.lean#L360) |
| N05 | Bound the energy using the candidate solution and finite orthogonal families of Wick tests<br>候选解对有限正交 Wick 测试族给出的能量上界 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.schwartz_kernel_energy_bound](WXZ/WaveSpectralTests.lean#L386) · [spectralSpace_eq_schwartz_test_closure](WXZ/WaveSpectralTests.lean#L400) |
| N06 | Prove divergence of the spectral energy of the explicit symmetric second-order kernel<br>显式对称二阶核的谱能量发散 | Accepted<br>已验收 | [SecondChaos.symmetricCoefficient_energy_eq_top](WXZ/SecondChaos.lean#L257) · [SecondChaos.spectral_energy_eq_top](WXZ/SecondEnergyObstruction.lean#L13) |
| N07 | Second-order Wick isometry for the prescribed noise<br>实际噪声上的二阶 Wick 等距 | Accepted<br>已验收 | [wickPair_inner](WXZ/WickFourthMoment.lean#L103) · [secondWienerIto_norm_sq](WXZ/SecondWickIsometry.lean#L155) |
| N08 | Use the test pairings to show that the same explicit kernel would have finite energy<br>由测试配对推出同一显式核具有有限能量 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.second_tensor_representative](WXZ/SecondSpectralIdentification.lean#L159) · [IsSkorokhodSolutionOn.second_kernel_energy](WXZ/SecondSpectralIdentification.lean#L176) |
| N09 | Rule out a local solution on every positive time horizon<br>排除任意正时间窗上的局部解 | Accepted<br>已验收 | [no_local_solution_of_le_neg_quarter](WXZ/SecondSpectralIdentification.lean#L189) |

## E. Coefficients at all orders, construction of the solution, and the main solvability theorem / 全阶系数、解构造与可解性主定理

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| S09 | Identify the coefficients of every candidate solution at all orders and prove uniqueness<br>任意候选解的全阶系数识别与唯一性 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.equalOnHorizon](WXZ/WickDirectionalDuality.lean#L128) · [physicalChaosCharacterization](WXZ/ChaosSolvabilityCriterion.lean#L188) |
| S10 | Construct the candidate field from the physical chaos series<br>用实际混沌级数构造候选场 | Accepted<br>已验收 | [physicalChaos_uniform_Lp](WXZ/GlobalMomentBounds.lean#L28) · [physicalChaosLp_tail](WXZ/GlobalMomentBounds.lean#L58) |
| S11 | Obtain a jointly measurable version of the candidate field and prove local boundedness<br>候选场的联合可测版本与局部有界性 | Accepted<br>已验收 | [continuous_physicalChaosCandidate](WXZ/PhysicalChaosContinuity.lean#L147) · [physicalCandidateField_joint](WXZ/PhysicalCandidateField.lean#L28) · [physicalCandidateField_strip_bound](WXZ/PhysicalCandidateField.lean#L41) |
| S12 | Initial displacement and initial velocity in the weak sense<br>初位移和弱初速度 | Accepted<br>已验收 | [physicalChaosCandidate_initial](WXZ/PhysicalInitialTrace.lean#L43) · [physicalChaosCandidate_initial_limit](WXZ/PhysicalInitialTrace.lean#L97) · [physicalCandidateField_initial_velocity](WXZ/PhysicalInitialVelocity.lean#L197) |
| S13 | Show that the time convolution belongs to the domain of the divergence and verify the mild equation<br>时间卷积属于散度定义域并满足温和方程 | Accepted<br>已验收 | [physicalCandidateField_convolution_fourier](WXZ/GlobalSolvability.lean#L41) · [physicalVectorChaosCandidate_divergence](WXZ/PhysicalChaosDivergence.lean#L16) · [physicalCandidateField_global_solution](WXZ/GlobalSolvability.lean#L55) |
| S14 | Unique global solution and a coarse moment bound in the solvable rough regime (Proposition 4.2)<br>命题 4.2：正向区间的唯一全局解与粗矩界 | Accepted<br>已验收 | [physicalRoughMomentProposition](WXZ/GlobalMomentBounds.lean#L78) · [physicalRoughMomentBound_all_solutions](WXZ/GlobalMomentBounds.lean#L145) |
| S15 | Chaos criterion on finite or infinite time horizons (Proposition 1.4)<br>命题 1.4：有限或无限时间窗上的混沌判据 | Accepted<br>已验收 | [chaosSolvabilityCriterion](WXZ/ChaosSolvabilityCriterion.lean#L181) · [physicalChaosCharacterization](WXZ/ChaosSolvabilityCriterion.lean#L188) |
| S16 | Optimal solvability threshold (Theorem 1.1)<br>定理 1.1：最优可解性阈值 | Accepted<br>已验收 | [optimalSolvability](WXZ/GlobalSolvability.lean#L75) |

## F. The variational problem and lower moment bounds / 变分问题与矩下界

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| M01 | Sobolev product estimate and the variational constant $\mathsf G_H$<br>Sobolev 乘积估计与变分常数 $\mathsf G_H$ | Accepted<br>已验收 | [weakProfile_product_bound](WXZ/VariationalProfileTheorem.lean#L18) · [variationalConstant_positive_scaling](WXZ/VariationalProfileTheorem.lean#L34) |
| M02 | Growth of the deterministic wave equation with a real-valued potential<br>实势作用下确定性波方程的增长 | Accepted<br>已验收 | A variational argument proves the wave growth in Lemma 2.2. The full spectral identity `spec_bot` stated in the manuscript still lacks a separate Lean declaration.<br>引理 2.2 的波增长由变分法得到。文中另述的全谱恒等式 `spec_bot` 尚无独立 Lean 声明。<br>[hasPositivePotentialEigenfunction](WXZ/PotentialEigenfunction.lean#L37) · [potentialWaveGrowth](WXZ/PotentialMomentLower.lean#L83) |
| M03 | Test the stochastic solution against a Wick exponential to obtain a lower bound for a fixed potential<br>用 Wick 指数测试随机解，得到固定势的下界 | Accepted<br>已验收 | [SchwartzPotentialRep.expectation_wickExponential_eq_potentialPicard](WXZ/PhysicalPotentialPairing.lean#L120) · [IsSkorokhodSolutionOn.fixedPotential_log_lower](WXZ/PotentialMomentLower.lean#L174) |
| M04 | Optimize over test potentials to identify the exact constant $\mathsf K_H$<br>对测试势优化，识别精确常数 $\mathsf K_H$ | Accepted<br>已验收 | [potentialSphereValues_isLUB](WXZ/PotentialOptimization.lean#L139) · [common_C](WXZ/PotentialOptimization.lean#L145) |
| M05 | Sharp lower moment bound for the solution<br>实际解的精确矩下界 | Accepted<br>已验收 | [IsSkorokhodSolutionOn.sharpMoment_lower](WXZ/PotentialMomentLower.lean#L187) |

## G. Brownian occupation measures and upper moment bounds / Brownian 占用测度与矩上界

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| M06 | Two independent Brownian paths, exponential clocks, and cutoff quantities<br>两条独立 Brownian 路径、指数时钟及截断量 | Accepted<br>已验收 | [BrownianModel.path_isBrownian](WXZ/BrownianModel.lean#L39) · [BrownianModel.clock_law](WXZ/BrownianModel.lean#L46) · [BrownianModel.independent](WXZ/BrownianModel.lean#L53) · [BrownianModel.clock_survival](WXZ/BrownianTimeGaps.lean#L12) |
| M07 | Full-frequency limit and high-frequency tail bound for the two-path interaction<br>双路径相互作用的全频极限和高频尾界 | Accepted<br>已验收 | [BrownianModel.exists_measurable_interaction](WXZ/FixedInteractionLimit.lean#L90) · [BrownianModel.stoppedInteraction_exponential_tail](WXZ/BrownianStoppedExponential.lean#L48) |
| M08 | Signed moments of the interaction stopped at the exponential clocks<br>被指数时钟截停的相互作用的有符号矩 | Accepted<br>已验收 | [BrownianModel.full_permutation_moment](WXZ/FullBrownianMoments.lean#L14) · [BrownianModel.stoppedInteraction_moment_eq](WXZ/FullBrownianMoments.lean#L86) |
| M09 | Large-deviation bound for occupation measures on a fixed frequency band<br>固定频带的占用测度大偏差界 | Accepted<br>已验收 | [Occupation.has_orbit_decompositions](WXZ/OccupationOrbitExtraction.lean#L119) · [BrownianModel.occupation_superlevel](WXZ/ExactSolutionMoments.lean#L14) · [BrownianModel.fixed_band_laplace_limsup](WXZ/ExactSolutionMoments.lean#L32) · [BrownianModel.fixed_band_killed_integrable](WXZ/ExactSolutionMoments.lean#L44) |
| M10 | Exponential integrability of the Brownian interaction in the strictly subcritical regime<br>严格次临界的 Brownian 指数可积性 | Accepted<br>已验收 | [BrownianModel.stopped_subcritical_integrability](WXZ/ExactSolutionMoments.lean#L51) |
| M11 | Compare the permutation integral over all temporal frequencies with its zero-frequency value<br>全时间频率排列积分与零频值的比较 | Accepted<br>已验收 | [BrownianModel.frequency_moment_comparison](WXZ/FrequencyMomentComparison.lean#L19) |
| M12 | Bound the unit-time symmetric kernel using Brownian moments<br>用 Brownian 矩控制单位时间对称核 | Accepted<br>已验收 | [physicalSymmetricTensor_brownian_comparison](WXZ/PhysicalBrownianComparison.lean#L93) |
| M13 | Sharp factorial bound for the unit-time chaos coefficients (Lemma 5.4)<br>引理 5.4：单位时间混沌系数的精确阶乘界 | Accepted<br>已验收 | [sharp_unit_kernel_bound](WXZ/ExactSolutionMoments.lean#L60) |
| M14 | Sharp upper moment bound for the solution<br>实际解的精确矩上界 | Accepted<br>已验收 | [sharp_solution_moment_bounds](WXZ/ExactSolutionMoments.lean#L68) |

## H. Two-sided moment bounds, the joint limit, and its corollary / 双边矩界、联合极限与推论

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| M15 | Two-sided moment bounds for the solution (Proposition 5.1)<br>命题 5.1：实际解的双边矩界 | Accepted<br>已验收 | [sharp_solution_moment_bounds](WXZ/ExactSolutionMoments.lean#L68) |
| M16 | Exact joint moment asymptotics (Theorem 1.2)<br>定理 1.2：精确联合矩渐近 | Accepted<br>已验收 | [momentTheoremFor](WXZ/ExactSolutionMoments.lean#L94) · [physical_solution_exact_moments](WXZ/ExactSolutionMoments.lean#L98) · [leadingConstant_eq_paper](WXZ/ExactSolutionMoments.lean#L80) |
| M17 | Limits at fixed moment order and at fixed time (Corollary 1.3)<br>推论 1.3：固定矩阶与固定时间的两个极限 | Accepted<br>已验收 | [solution_moment_corollary](WXZ/ExactSolutionMoments.lean#L103) |

## I. Remarks, auxiliary lemmas, and extension to the smooth regime / 备注、旁支引理与光滑区间延拓

| Source point<br>源点 | Description<br>基本描述 | Review status<br>复核状态 | Verification evidence<br>本轮核验依据 |
|---|---|---|---|
| R01 | Spectral integrability criterion and solvability threshold (Remark 1.5)<br>备注 1.5：谱积分判据与可解性阈值 | Accepted<br>已验收 | [spectralThreshold_iff](WXZ/SpectralIntegrability.lean#L32) · [solvable_without_dalang](WXZ/SpectralThreshold.lean#L15) · [three_halves_finite_without_local_solution](WXZ/SpectralThreshold.lean#L23) · [nonnegative_covariance_requires_half](WXZ/CovarianceSign.lean#L129) |
| R02 | Moment scaling and the sign of the covariance for rough noise (Remark 1.6)<br>备注 1.6：粗糙噪声的尺度与符号 | Accepted<br>已验收 | [exists_negative_covariance_test](WXZ/CovarianceSign.lean#L85) · [no_nonnegative_covariance_square](WXZ/CovarianceSign.lean#L138) · [homogeneous_moment_scale](WXZ/CovarianceSign.lean#L150) · [frequency_loss_root](WXZ/CovarianceSign.lean#L157) |
| R03 | Critical parameter for the Brownian exponential moment (Remark 1.7)<br>备注 1.7：Brownian 指数矩的临界参数 | Accepted<br>已验收 | The result identifies the supremum of the parameters for which the exponential moment is finite. Integrability at the critical value remains open in the manuscript.<br>结论确定可积参数的上确界。临界等号处的可积性依原文保留开放。<br>[BrownianModel.stopped_exponential_critical_supremum](WXZ/CriticalBrownianMoment.lean#L285) · [BrownianModel.stopped_supercritical_not_integrable](WXZ/CriticalBrownianMoment.lean#L235) · [BrownianModel.solution_order_two_limsup_of_stopped_exponential](WXZ/CriticalBrownianMoment.lean#L184) |
| R04 | Order of time convolution and divergence (Remark 2.4)<br>备注 2.4：时间卷积与散度的次序 | Accepted<br>已验收 | [instantaneousWave_energy_eq_top](WXZ/InstantaneousWaveEnergy.lean#L137) · [IsSkorokhodSolutionOn.no_instantaneousWave_representative](WXZ/InstantaneousWaveObstruction.lean#L115) |
| R05 | Cutoff occupation quantities and their two-path interpretation (Remark 3.1)<br>备注 3.1：截断占用量及双路径解释 | Accepted<br>已验收 | [Occupation.multiplier_norm_le](WXZ/Occupation.lean#L32) · [BrownianModel.integrable_killedCutoff_abs_rpow](WXZ/ClockMoments.lean#L43) · [BrownianModel.exists_measurable_interaction](WXZ/FixedInteractionLimit.lean#L90) |
| R06 | Two-sided factorial growth of signed Brownian moments (Lemma 3.5)<br>引理 3.5：Brownian 有符号矩的双侧阶乘增长 | Accepted<br>已验收 | [BrownianModel.stopped_signed_factorial_bounds](WXZ/SignedFactorialMoments.lean#L161) |
| R07 | Parameter threshold for the pointwise initial velocity (Remark 4.3)<br>备注 4.3：点态初速度的参数分界 | Accepted<br>已验收 | [pointwiseVelocityNorm_uniform_zero](WXZ/PointwiseInitialVelocity.lean#L78) · [pointwiseVelocityNorm_critical](WXZ/PointwiseInitialVelocity.lean#L154) · [pointwiseVelocityNorm_tendsto_atTop_of_neg](WXZ/PointwiseInitialVelocity.lean#L136) |
| R08 | The two one-dimensional cases of BCC22 and their normalization<br>BCC22 在一维的两个分支与归一化 | Accepted<br>已验收 | The manuscript invokes BCC22, Theorem 1.6, for spatial white noise and Riesz covariance in one dimension at unit noise intensity.<br>论文引用 BCC22 定理 1.6，适用一维、单位噪声强度，涵盖空间白噪声与 Riesz 协方差。<br>[white_profile_energy](WXZ/SmoothVariational.lean#L121) · [Riesz.profile_energy](WXZ/RieszCovariance.lean#L225) · [BCC.physicalVariationalValue_eq](WXZ/SmoothExtension.lean#L57) · [BCC.solution_limit](WXZ/SmoothExtension.lean#L68) · [BCC.absolute_moment_limits](WXZ/SmoothExtension.lean#L97) |
| R09 | Extend solvability and exact moment asymptotics to $H<1$<br>向 $H<1$ 延拓可解性及精确矩渐近 | Accepted<br>已验收 | Uniqueness holds in $L^2$ at each point on every positive time horizon. The exact moment limits hold for all real orders $p\ge2$.<br>任意正时限、每点的平方可积唯一性，精确矩极限取实数阶 $p\ge2$。<br>[solutionOn_iff_lt_one](WXZ/SmoothExtension.lean#L20) · [uniqueSolutionOn_iff_lt_one](WXZ/GlobalSolvability.lean#L61) · [solution_exact_moments_lt_one](WXZ/SmoothExtension.lean#L31) · [solution_moment_corollary_lt_one](WXZ/SmoothExtension.lean#L37) |

In the full review preceding author sign-off, the local build completed all 3,795 jobs. The Lean kernel replayed declarations by name across 249 WXZ modules and 47 modules from four ported dependency packages. The axiom audit covered 3,775 project declarations. For all 461 registered declarations, the review checked the type, axioms, and defining module. Across 65 formalized source points, 150 individual declaration checks covered 144 distinct declarations. All 16 boundary and regression checks passed. The offline coverage check skipped five items involving external comparisons, registry receipts, and author sign-off.

作者签认前的全表复核中，本地构建通过 3795 项。Lean 内核逐名回放 WXZ 的 249 个模块和四个移植依赖包的 47 个模块。项目公理审计覆盖 3775 个声明。461 条登记声明核对了类型、公理和实际模块归属。65 个形式化源点另作 150 次逐项声明检验，共用到 144 个不同声明。16 项边界与回归调用通过。离线覆盖检查跳过的 5 项涉及外部比较、注册收据和作者签认。
