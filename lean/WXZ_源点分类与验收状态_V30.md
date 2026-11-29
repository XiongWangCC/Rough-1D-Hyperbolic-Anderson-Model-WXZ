# WXZ 全部源点复核（V30）

本轮在本地证明版本 `5db5821` 上重新核对 67 项。数学证明和声明采用 V29 的版本。66 项已验收，P03 待作者核对。[逐轮记录](FORMALIZATION_PLAN.md#wxz-log) · [V29 详细验收条件](archive/WXZ_源点分类与验收状态_V29.md)

| 类别 | 源点 | 已验收 | 条件通过 | 部分完成 | 待证明 | 待核对 |
|---|---|---:|---:|---:|---:|---:|
| A. 版本、声明与论文对应 | P01–P03 | 2 | 0 | 0 | 0 | 1 |
| B. 波核、积分与确定性估计 | D01–D13 | 13 | 0 | 0 | 0 | 0 |
| C. 谱空间、混沌与解定义 | S01–S08 | 8 | 0 | 0 | 0 | 0 |
| D. 临界及以下的局部非存在性 | N01–N09 | 9 | 0 | 0 | 0 | 0 |
| E. 全阶系数、解构造与可解性主定理 | S09–S16 | 8 | 0 | 0 | 0 | 0 |
| F. 变分问题与矩下界 | M01–M05 | 5 | 0 | 0 | 0 | 0 |
| G. Brownian 占用测度与矩上界 | M06–M14 | 9 | 0 | 0 | 0 | 0 |
| H. 双边矩界、联合极限与推论 | M15–M17 | 3 | 0 | 0 | 0 | 0 |
| I. 备注、旁支引理与光滑区间延拓 | R01–R09 | 9 | 0 | 0 | 0 | 0 |
| **合计** | **67 个** | **66** | **0** | **0** | **0** | **1** |

逐项表的链接定位到本轮实际检查的 Lean 声明。P01 依据工具链和依赖锁，P03 依据作者签认记录。编号项按 TeX 的章节和共用计数器提取，与覆盖表的 26 项逐一相符。[论文](../WXZ26_HAM_main.tex) · [编号项覆盖表](coverage.yaml)

## A. 版本、声明与论文对应

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| P01 | 固定 Lean、Mathlib 与上游复用版本 | 已验收 | Lean 4.35.0 和 9 个 Lake 依赖均与固定版本相符。[工具链](lean-toolchain) · [依赖锁](lake-manifest.json) · [上游复用](SOURCE_AND_REUSE.md) |
| P02 | 把解定义和两条主定理写成准确的 Lean 类型 | 已验收 | [IsSkorokhodSolutionOn](WXZ/RandomField.lean#L326) · [EqualOnHorizon](WXZ/RandomField.lean#L382) · [OptimalSolvability](WXZ/Manuscript.lean#L43) · [MomentTheoremFor](WXZ/Manuscript.lean#L62) · [ExactMomentAsymptotics](WXZ/Manuscript.lean#L55) |
| P03 | 作者核对核心声明与论文是否一致 | 待核对 | 作者需核对定义 2.3、定理 1.1 和定理 1.2 的量词、解的等价关系及共享常数，记录签认版本，再核验冻结的正式依赖图。[作者核对稿](PHASED_FORMALIZATION_PLAN.md#p03-v26) |

## B. 波核、积分与确定性估计

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| D01 | 一维物理波核的 Fourier 变换与 Plancherel 公式 | 已验收 | [fourierPositive_waveKernel](WXZ/WaveFourier.lean#L38) · [fourierPositive_plancherel](WXZ/Plancherel.lean#L73) |
| D02 | 波核在复右半平面的 Laplace 变换 | 已验收 | [fourierPositive_waveKernel_laplace](WXZ/WaveLaplace.lean#L131) |
| D03 | 任意阶物理时间单纯形核的 Fourier 公式 | 已验收 | [physicalOrderedKernel_eq_simplexIntegral](WXZ/PhysicalTimeSimplex.lean#L162) · [spatialFourier_physicalOrderedKernel](WXZ/PhysicalOrderedFourier.lean#L129) · [orderedSpectralKernel_zero_frequency](WXZ/OrderedKernelSpecializations.lean#L8) · [orderedSpectralKernel_two](WXZ/OrderedKernelSpecializations.lean#L24) |
| D04 | 递归频率核的 Laplace 乘积和时间 Plancherel 公式 | 已验收 | [orderedWave_laplace](WXZ/OrderedKernel.lean#L88) · [orderedWave_plancherel](WXZ/KernelPlancherel.lean#L74) |
| D05 | 标量带权预解式积分 | 已验收 | [scalarResolvent_integral_bound](WXZ/ScalarResolvent.lean#L76) |
| D06 | 高维频率换元、幂次分配与空间积分界 | 已验收 | [cumulativeFrequency_measurePreserving](WXZ/CumulativeFrequency.lean#L33) · [FrequencySheets.expand](WXZ/FrequencySheets.lean#L42) · [spatial_resolvent_bound](WXZ/KernelWeight.lean#L55) |
| D07 | 核及其能量的时间伸缩 | 已验收 | [physicalOrderedEnergy_dilate](WXZ/PhysicalSymmetricFourier.lean#L141) · [physicalSymmetricEnergy_dilate](WXZ/PhysicalSymmetricFourier.lean#L153) |
| D08 | 全对称化与保留最后一个变量的部分对称化 | 已验收 | [symmetrizeKernel_norm_le](WXZ/Symmetrization.lean#L50) · [symmetrizeExceptLast_norm_le](WXZ/Symmetrization.lean#L58) |
| D09 | 从逐频估计得到实际核的有限谱能量 | 已验收 | [physicalOrderedEnergy_damped_eq](WXZ/PhysicalKernelEnergy.lean#L36) · [physicalOrderedEnergy_damped_bound](WXZ/PhysicalKernelEnergy.lean#L41) · [physicalOrderedEnergy_time_zero](WXZ/PhysicalKernelEnergy.lean#L30) |
| D10 | 把有限谱能量的核实现为 $\mathcal H^{\otimes n}$ 元素 | 已验收 | [physicalOrderedTensor_ae](WXZ/PhysicalTensorPower.lean#L25) · [physicalSymmetricTensor_ae](WXZ/PhysicalTensorPower.lean#L29) · [physicalPartialTensor_ae](WXZ/PhysicalPartialTensor.lean#L17) · [physicalPartialTensor_norm_le](WXZ/PhysicalPartialTensor.lean#L25) |
| D11 | 阻尼时间积分、Gamma 函数和阶乘下界 | 已验收 | [damped_kernel_mass](WXZ/KernelTime.lean#L17) · [gamma_factorial_lower](WXZ/KernelTime.lean#L53) |
| D12 | 引理 4.1：实际核的统一 Gamma 界和阶乘界 | 已验收 | [physicalTensor_gamma_factorial_bounds](WXZ/PhysicalTensorPower.lean#L51) |
| D13 | 引理 2.5：Gamma 与阶乘幂级数的精确渐近 | 已验收 | [gamma_factorial_asymptotic](WXZ/GammaAsymptotic.lean#L111) · [FactorialSeries.factorial_series_asymptotic](WXZ/FactorialSeriesAsymptotic.lean#L301) · [gamma_factorial_lower](WXZ/KernelTime.lean#L53) · [factorial_series_global_bound](WXZ/GammaAsymptotic.lean#L132) |

## C. 谱空间、Wiener–Itô 混沌与解定义

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| S01 | 给定噪声的实谱 Hilbert 空间与协方差 | 已验收 | [spectralSpace_norm_sq](WXZ/RandomField.lean#L171) · [SpatialGaussianField.test_covariance](WXZ/RandomField.lean#L215) |
| S02 | 本地 Skorokhod 随机场解的定义 | 已验收 | [IsSkorokhodSolutionOn](WXZ/RandomField.lean#L326) · [EqualOnHorizon](WXZ/RandomField.lean#L382) · [IsSkorokhodSolutionOn.restrictHorizon](WXZ/RandomField.lean#L351) |
| S03 | 高斯多项式全备性与闭散度构造 | 已验收 | [SpatialGaussianField.polynomial_totality](WXZ/GaussianTotality.lean#L207) · [SpatialGaussianField.divergence](WXZ/GaussianTotality.lean#L218) · [GaussianDivergence.isClosed](WXZ/GaussianCore.lean#L134) |
| S04 | 给定噪声上的全阶 Wiener–Itô 展开 | 已验收 | [exists_spectralWienerIto_expansion](WXZ/WienerItoDecomposition.lean#L96) · [spectralWienerIto_norm_sq](WXZ/SpectralTensorPower.lean#L208) · [vectorSpectralCoefficient_expansion](WXZ/VectorSpectralIntegral.lean#L186) |
| S05 | 用混沌级数刻画散度定义域 | 已验收 | [GaussianDivergence.domain_iff_chaosSummable](WXZ/ChaosDivergenceCriterion.lean#L103) · [GaussianDivergence.graph_iff_chaosSeries](WXZ/ChaosDivergenceCriterion.lean#L91) |
| S06 | 实数阶 $p\ge2$ 的混沌超压缩 | 已验收 | [standardMehlerL2Bound_critical](WXZ/StandardMehlerBound.lean#L15) · [spectralWienerIto_hypercontractivity](WXZ/StandardMehlerBound.lean#L60) |
| S07 | 分数 Laplacian 的谱对偶及测试类稠密性 | 已验收 | [dualSpectralToFunctional](WXZ/WeightedSpectralDuality.lean#L240) · [dualSpectralToFunctional_physical](WXZ/WeightedSpectralDuality.lean#L561) · [closure_dualAwayFourierTests](WXZ/WeightedSpectralDuality.lean#L434) |
| S08 | 本地解定义与论文定义 2.3 的对应 | 已验收 | [PhysicalConvolutionConditions.representsConvolution_iff_bochnerFourier](WXZ/BochnerPhysicalConvolution.lean#L113) · [PhysicalConvolutionConditions.mild_iff_bochner_chaos](WXZ/BochnerPhysicalConvolution.lean#L147) |

## D. $H\le-1/4$ 时的局部非存在性

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| N01 | 从任意候选解的温和方程推出低阶测试公式 | 已验收 | [IsSkorokhodSolutionOn.expectation_eq_one](WXZ/SolutionTests.lean#L28) · [IsSkorokhodSolutionOn.secondWick_test](WXZ/SolutionTests.lean#L76) |
| N02 | 把两个一阶配对化为确定性积分 | 已验收 | [IsSkorokhodSolutionOn.fourier_weighted_convolution](WXZ/ConvolutionFubini.lean#L84) · [IsSkorokhodSolutionOn.first_spectral_multiplier](WXZ/SecondWaveTransform.lean#L86) · [IsSkorokhodSolutionOn.secondWick_deterministic](WXZ/SpectralPairing.lean#L166) |
| N03 | 计算物理二阶核的逐频变换 | 已验收 | [physicalSecondTransform_symm](WXZ/SecondWaveTransform.lean#L129) |
| N04 | 在实 Schwartz 测试方向上识别候选解的二阶核 | 已验收 | [IsSkorokhodSolutionOn.secondWick_schwartz_kernel](WXZ/WaveSpectralTests.lean#L360) |
| N05 | 候选解对有限正交 Wick 测试族给出的能量上界 | 已验收 | [IsSkorokhodSolutionOn.schwartz_kernel_energy_bound](WXZ/WaveSpectralTests.lean#L386) · [spectralSpace_eq_schwartz_test_closure](WXZ/WaveSpectralTests.lean#L400) |
| N06 | 显式对称二阶核的谱能量发散 | 已验收 | [SecondChaos.symmetricCoefficient_energy_eq_top](WXZ/SecondChaos.lean#L257) · [SecondChaos.spectral_energy_eq_top](WXZ/SecondEnergyObstruction.lean#L13) |
| N07 | 实际噪声上的二阶 Wick 等距 | 已验收 | [wickPair_inner](WXZ/WickFourthMoment.lean#L103) · [secondWienerIto_norm_sq](WXZ/SecondWickIsometry.lean#L155) |
| N08 | 由测试配对推出同一显式核具有有限能量 | 已验收 | [IsSkorokhodSolutionOn.second_tensor_representative](WXZ/SecondSpectralIdentification.lean#L159) · [IsSkorokhodSolutionOn.second_kernel_energy](WXZ/SecondSpectralIdentification.lean#L176) |
| N09 | 排除任意正时间窗上的局部解 | 已验收 | [no_local_solution_of_le_neg_quarter](WXZ/SecondSpectralIdentification.lean#L189) |

## E. 全阶系数、解构造与可解性主定理

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| S09 | 任意候选解的全阶系数识别与唯一性 | 已验收 | [IsSkorokhodSolutionOn.equalOnHorizon](WXZ/WickDirectionalDuality.lean#L128) · [physicalChaosCharacterization](WXZ/ChaosSolvabilityCriterion.lean#L188) |
| S10 | 用实际混沌级数构造候选场 | 已验收 | [physicalChaos_uniform_Lp](WXZ/GlobalMomentBounds.lean#L28) · [physicalChaosLp_tail](WXZ/GlobalMomentBounds.lean#L58) |
| S11 | 候选场的联合可测版本与局部有界性 | 已验收 | [continuous_physicalChaosCandidate](WXZ/PhysicalChaosContinuity.lean#L147) · [physicalCandidateField_joint](WXZ/PhysicalCandidateField.lean#L28) · [physicalCandidateField_strip_bound](WXZ/PhysicalCandidateField.lean#L41) |
| S12 | 初位移和弱初速度 | 已验收 | [physicalChaosCandidate_initial](WXZ/PhysicalInitialTrace.lean#L43) · [physicalChaosCandidate_initial_limit](WXZ/PhysicalInitialTrace.lean#L97) · [physicalCandidateField_initial_velocity](WXZ/PhysicalInitialVelocity.lean#L197) |
| S13 | 时间卷积属于散度定义域并满足温和方程 | 已验收 | [physicalCandidateField_convolution_fourier](WXZ/GlobalSolvability.lean#L41) · [physicalVectorChaosCandidate_divergence](WXZ/PhysicalChaosDivergence.lean#L16) · [physicalCandidateField_global_solution](WXZ/GlobalSolvability.lean#L55) |
| S14 | 命题 4.2：正向区间的唯一全局解与粗矩界 | 已验收 | [physicalRoughMomentProposition](WXZ/GlobalMomentBounds.lean#L78) · [physicalRoughMomentBound_all_solutions](WXZ/GlobalMomentBounds.lean#L145) |
| S15 | 命题 1.4：有限或无限时间窗上的混沌判据 | 已验收 | [chaosSolvabilityCriterion](WXZ/ChaosSolvabilityCriterion.lean#L181) · [physicalChaosCharacterization](WXZ/ChaosSolvabilityCriterion.lean#L188) |
| S16 | 定理 1.1：最优可解性阈值 | 已验收 | [optimalSolvability](WXZ/GlobalSolvability.lean#L75) |

## F. 变分问题与矩下界

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| M01 | Sobolev 乘积估计与变分常数 $\mathsf G_H$ | 已验收 | [weakProfile_product_bound](WXZ/VariationalProfileTheorem.lean#L18) · [variationalConstant_positive_scaling](WXZ/VariationalProfileTheorem.lean#L34) |
| M02 | 实势作用下确定性波方程的增长 | 已验收 | 引理 2.2 的波增长由变分法得到。文中另述的全谱恒等式 `spec_bot` 尚无独立 Lean 声明。 [hasPositivePotentialEigenfunction](WXZ/PotentialEigenfunction.lean#L37) · [potentialWaveGrowth](WXZ/PotentialMomentLower.lean#L83) |
| M03 | 用 Wick 指数测试随机解，得到固定势的下界 | 已验收 | [SchwartzPotentialRep.expectation_wickExponential_eq_potentialPicard](WXZ/PhysicalPotentialPairing.lean#L120) · [IsSkorokhodSolutionOn.fixedPotential_log_lower](WXZ/PotentialMomentLower.lean#L174) |
| M04 | 对测试势优化，识别精确常数 $\mathsf K_H$ | 已验收 | [potentialSphereValues_isLUB](WXZ/PotentialOptimization.lean#L139) · [common_C](WXZ/PotentialOptimization.lean#L145) |
| M05 | 实际解的精确矩下界 | 已验收 | [IsSkorokhodSolutionOn.sharpMoment_lower](WXZ/PotentialMomentLower.lean#L187) |

## G. Brownian 占用测度与矩上界

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| M06 | 两条独立 Brownian 路径、指数时钟及截断量 | 已验收 | [BrownianModel.path_isBrownian](WXZ/BrownianModel.lean#L39) · [BrownianModel.clock_law](WXZ/BrownianModel.lean#L46) · [BrownianModel.independent](WXZ/BrownianModel.lean#L53) · [BrownianModel.clock_survival](WXZ/BrownianTimeGaps.lean#L12) |
| M07 | 双路径相互作用的全频极限和高频尾界 | 已验收 | [BrownianModel.exists_measurable_interaction](WXZ/FixedInteractionLimit.lean#L90) · [BrownianModel.stoppedInteraction_exponential_tail](WXZ/BrownianStoppedExponential.lean#L48) |
| M08 | 被指数时钟截停的相互作用的有符号矩 | 已验收 | [BrownianModel.full_permutation_moment](WXZ/FullBrownianMoments.lean#L14) · [BrownianModel.stoppedInteraction_moment_eq](WXZ/FullBrownianMoments.lean#L86) |
| M09 | 固定频带的占用测度大偏差界 | 已验收 | [Occupation.has_orbit_decompositions](WXZ/OccupationOrbitExtraction.lean#L119) · [BrownianModel.occupation_superlevel](WXZ/ExactSolutionMoments.lean#L14) · [BrownianModel.fixed_band_laplace_limsup](WXZ/ExactSolutionMoments.lean#L32) · [BrownianModel.fixed_band_killed_integrable](WXZ/ExactSolutionMoments.lean#L44) |
| M10 | 严格次临界的 Brownian 指数可积性 | 已验收 | [BrownianModel.stopped_subcritical_integrability](WXZ/ExactSolutionMoments.lean#L51) |
| M11 | 全时间频率排列积分与零频值的比较 | 已验收 | [BrownianModel.frequency_moment_comparison](WXZ/FrequencyMomentComparison.lean#L19) |
| M12 | 用 Brownian 矩控制单位时间对称核 | 已验收 | [physicalSymmetricTensor_brownian_comparison](WXZ/PhysicalBrownianComparison.lean#L93) |
| M13 | 引理 5.4：单位时间混沌系数的精确阶乘界 | 已验收 | [sharp_unit_kernel_bound](WXZ/ExactSolutionMoments.lean#L60) |
| M14 | 实际解的精确矩上界 | 已验收 | [sharp_solution_moment_bounds](WXZ/ExactSolutionMoments.lean#L68) |

## H. 双边矩界、联合极限与推论

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| M15 | 命题 5.1：实际解的双边矩界 | 已验收 | [sharp_solution_moment_bounds](WXZ/ExactSolutionMoments.lean#L68) |
| M16 | 定理 1.2：精确联合矩渐近 | 已验收 | [momentTheoremFor](WXZ/ExactSolutionMoments.lean#L94) · [physical_solution_exact_moments](WXZ/ExactSolutionMoments.lean#L98) · [leadingConstant_eq_paper](WXZ/ExactSolutionMoments.lean#L80) |
| M17 | 推论 1.3：固定矩阶与固定时间的两个极限 | 已验收 | [solution_moment_corollary](WXZ/ExactSolutionMoments.lean#L103) |

## I. 备注、旁支引理与光滑区间延拓

| 源点 | 基本描述 | 复核状态 | 本轮核验依据 |
|---|---|---|---|
| R01 | 备注 1.5：谱积分判据与可解性阈值 | 已验收 | [spectralThreshold_iff](WXZ/SpectralIntegrability.lean#L32) · [solvable_without_dalang](WXZ/SpectralThreshold.lean#L15) · [three_halves_finite_without_local_solution](WXZ/SpectralThreshold.lean#L23) · [nonnegative_covariance_requires_half](WXZ/CovarianceSign.lean#L129) |
| R02 | 备注 1.6：粗糙噪声的尺度与符号 | 已验收 | [exists_negative_covariance_test](WXZ/CovarianceSign.lean#L85) · [no_nonnegative_covariance_square](WXZ/CovarianceSign.lean#L138) · [homogeneous_moment_scale](WXZ/CovarianceSign.lean#L150) · [frequency_loss_root](WXZ/CovarianceSign.lean#L157) |
| R03 | 备注 1.7：Brownian 指数矩的临界参数 | 已验收 | 结论确定可积参数的上确界。临界等号处的可积性依原文保留开放。 [BrownianModel.stopped_exponential_critical_supremum](WXZ/CriticalBrownianMoment.lean#L285) · [BrownianModel.stopped_supercritical_not_integrable](WXZ/CriticalBrownianMoment.lean#L235) · [BrownianModel.solution_order_two_limsup_of_stopped_exponential](WXZ/CriticalBrownianMoment.lean#L184) |
| R04 | 备注 2.4：时间卷积与散度的次序 | 已验收 | [instantaneousWave_energy_eq_top](WXZ/InstantaneousWaveEnergy.lean#L137) · [IsSkorokhodSolutionOn.no_instantaneousWave_representative](WXZ/InstantaneousWaveObstruction.lean#L115) |
| R05 | 备注 3.1：截断占用量及双路径解释 | 已验收 | [Occupation.multiplier_norm_le](WXZ/Occupation.lean#L32) · [BrownianModel.integrable_killedCutoff_abs_rpow](WXZ/ClockMoments.lean#L43) · [BrownianModel.exists_measurable_interaction](WXZ/FixedInteractionLimit.lean#L90) |
| R06 | 引理 3.5：Brownian 有符号矩的双侧阶乘增长 | 已验收 | [BrownianModel.stopped_signed_factorial_bounds](WXZ/SignedFactorialMoments.lean#L161) |
| R07 | 备注 4.3：点态初速度的参数分界 | 已验收 | [pointwiseVelocityNorm_uniform_zero](WXZ/PointwiseInitialVelocity.lean#L78) · [pointwiseVelocityNorm_critical](WXZ/PointwiseInitialVelocity.lean#L154) · [pointwiseVelocityNorm_tendsto_atTop_of_neg](WXZ/PointwiseInitialVelocity.lean#L136) |
| R08 | BCC22 在一维的两个分支与归一化 | 已验收 | 适用一维、单位噪声强度，涵盖白噪声与 Riesz 协方差。 [white_profile_energy](WXZ/SmoothVariational.lean#L121) · [Riesz.profile_energy](WXZ/RieszCovariance.lean#L225) · [BCC.physicalVariationalValue_eq](WXZ/SmoothExtension.lean#L57) · [BCC.solution_limit](WXZ/SmoothExtension.lean#L68) · [BCC.absolute_moment_limits](WXZ/SmoothExtension.lean#L97) |
| R09 | 向 $H<1$ 延拓可解性及精确矩渐近 | 已验收 | 任意正时限、每点的平方可积唯一性，精确矩极限取实数阶 $p\ge2$。 [solutionOn_iff_lt_one](WXZ/SmoothExtension.lean#L20) · [uniqueSolutionOn_iff_lt_one](WXZ/GlobalSolvability.lean#L61) · [solution_exact_moments_lt_one](WXZ/SmoothExtension.lean#L31) · [solution_moment_corollary_lt_one](WXZ/SmoothExtension.lean#L37) |

本地构建通过 3795 项。Lean 内核逐名回放 WXZ 的 249 个模块和四个移植依赖包的 47 个模块。项目公理审计覆盖 3775 个声明。461 条登记声明核对了类型、公理和实际模块归属。65 个形式化源点另作 150 次逐项声明检验，共用到 144 个不同声明。16 项边界与回归调用通过。离线覆盖检查跳过的 5 项涉及外部比较、注册收据和作者签认。
