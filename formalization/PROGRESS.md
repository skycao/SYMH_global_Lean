# Progress ledger

Lean proof status lives here, never in the dependency graph.

## Anchor status

| Anchor | Source | State | Lean status | Last audit |
|---|---|---|---|---|
| `YangMillsGlobal.gronwall` (`gronwall_v1`) | `lemma:gronwall` | SEALED (2026-11-10) | **PROVED** (two-key: seal audit PASS + full fresh kernel replay OK) | seal audit 2026-11-10 (`audits/2026-11-10-seal-gronwall.md`) |
| `YangMillsGlobal.supermartingale_Z_bound` (`supermartingale_Z_bound_v1`) | `prelim:lem-Z-supermartingale-bound` | SEALED (2026-11-11) | **PROVED** (two-key: seal audit PASS + full fresh kernel replay OK) | seal audit 2026-11-11 (`audits/2026-11-11-seal-supermartingale-Z.md`) |
| `YangMillsGlobal.existsUnique_isGaugeActionConn` (`existsUnique_isGaugeActionConn_v1`) | `intro:eq-gauge-transform`, L1073–1075 | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-connection-gauge-action.md) |
| `YangMillsGlobal.existsUnique_isGaugeActionHiggs` (`existsUnique_isGaugeActionHiggs_v1`) | L15678–15682 | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-higgs-gauge-action.md) |
| `YangMillsGlobal.existsUnique_isCovHeatKernel` (`existsUnique_isCovHeatKernel_v1`) | `kernel:def-kernels`, L1440–1465 (𝔭_B) | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-covariant-heat-kernels.md) |
| `YangMillsGlobal.existsUnique_isCovHeatKernelCurv` (`existsUnique_isCovHeatKernelCurv_v1`) | `kernel:def-kernels`, L1440–1465 (𝔮_B) | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-covariant-heat-kernels.md) |
| `YangMillsGlobal.existsUnique_isCovHeatPropagation` (`existsUnique_isCovHeatPropagation_v1`) | `notation:linear-propagation`, L6229–6243 (e^{sΔ_A}) | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-rough-heat-propagation.md) |
| `YangMillsGlobal.existsUnique_isCovHeatPropagationCurv` (`existsUnique_isCovHeatPropagationCurv_v1`) | `notation:linear-propagation`, L6229–6243 (e^{sΔ^F_A}) | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-rough-heat-propagation.md) |
| `YangMillsGlobal.isInitialClassFlow_unique` (`isInitialClassFlow_unique_v1`) | `lemma:ymgf-low-regularity-uniqueness`, L6325–6331 (ℐ_T flow) | SEALED (2026-11-22) | **PROVED** (independent seal audit and full landing gate) | [seal audit](audits/2026-11-22-seal-initial-class-flow-unique.md) |
| `YangMillsGlobal.existsUnique_isSmoothYMFlowFrom` (`existsUnique_isSmoothYMFlowFrom_v1`) | L1095–1099, L1976, L1997 (B⁺ from smooth data) | SEALED (2026-11-21) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-21-seal-smooth-ym-flow.md) |
| `YangMillsGlobal.gaugeInvNorm_wellDefined` (`gaugeInvNorm_wellDefined_v1`) | `lemma:invnorm-well-def`, L6622–6624 (with the remark L1662–1676) | SEALED (2026-11-23) | **PROVED** (independent seal audit and full landing gate) | [seal audit](audits/2026-11-23-seal-gauge-invariant-norm.md) |
| `YangMillsGlobal.mollifierClass_nonempty` (`mollifierClass_nonempty_v1`) | `main:eq-mcP`, L1679–1685 (𝒫 ≠ ∅, R-008 and R-027 (2)) | SEALED (2026-11-20) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-20-seal-mollifier.md) |
| `YangMillsGlobal.inner_bil` (`inner_bil_v1`) | `intro:eq-bil`, L1108–1110 (defining relation of 𝐁) | SEALED (2026-11-17) | **PROVED** (two-key: seal audit PASS WITH NOTES + full fresh kernel replay OK) | seal audit 2026-11-17 (`audits/2026-11-17-seal-renorm.md`) |
| `YangMillsGlobal.bil_unique` (`bil_unique_v1`) | `intro:eq-bil`, L1108–1110 (uniqueness of 𝐁) | SEALED (2026-11-17) | **PROVED** (two-key, as above; its provider uses the SEALED `inner_bil`, so the two stay sealed together, seal audit N2) | seal audit 2026-11-17 (`audits/2026-11-17-seal-renorm.md`) |
| `YangMillsGlobal.casimir_basis_indep` (`casimir_basis_indep_v1`) | `prelim:def-Casimir-induced`, L3303–3320 (basis independence; R-027 (4)) | SEALED (2026-11-17) | **PROVED** (two-key, as above) | seal audit 2026-11-17 (`audits/2026-11-17-seal-renorm.md`) |
| `YangMillsGlobal.isSYMHEpsSol_unique` (`isSYMHEpsSol_unique_v1`) | `main:eq-data-to-solution`, L1716 (uniqueness of SYMH-ε solutions, R-028 (7), (10)) | SEALED (2026-11-22) | **PROVED** (independent seal audit and full landing gate) | [seal audit](audits/2026-11-22-seal-symh-eps-uniqueness.md) |
| `YangMillsGlobal.global_soft` (`global_soft_v1`) | `thm:global_soft`, L1940–1954 (R-029) | SEALED (2026-11-27; frozen 2026-11-19) | **PROVED** (#104: pre-seal audit, seal audit and full gate) | [seal audits](audits/2026-11-27-seal-global-soft.md); delta re-audit 2026-11-19 (`audits/2026-11-19-delta-reaudit-main-soft-draft2.md`) |
| `YangMillsGlobal.timeScale2_eq` (`timeScale2_eq_v1`) | `main:eq-time-step-2`, L1994–1996 (T^{(2)} independent of the witness flow, R-030 (7)) | SEALED (2026-11-20) | **PROVED** (seal audit and full gate recorded in [PR #114](https://github.com/skycao/SYMH_global_Lean/pull/114)) | [seal audit](audits/2026-11-20-seal-time-scales.md) |
| `YangMillsGlobal.timeScale_pos` (`timeScale_pos_v1`) | `main:def-time-scales`, L1986–1998 (positive horizon for smooth A, R-030 (8)) | SEALED (2026-11-20) | **PROVED** (seal audit and full gate recorded in [PR #114](https://github.com/skycao/SYMH_global_Lean/pull/114)) | [seal audit](audits/2026-11-20-seal-time-scales.md) |
| `YangMillsGlobal.global_hard` (`global_hard_v1`) | `thm:global_hard`, L2229–2249 (R-031) | SEALED (2026-11-26; frozen 2026-11-19) | **PROVED** (#95: one independent audit per job, seal audit and full gate) | [seal audits](audits/2026-11-26-seal-global-hard.md); pre-approval audit 2026-11-19 (`audits/2026-11-19-preapproval-stream-f.md`) |
| `YangMillsGlobal.Section10Draft.remark_curl_square_expectation_smoothB` (`remark_curl_square_expectation_smoothB_v1`) | `remark:curl_square_expectation_smoothB#energy` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.curl_square_expectation_smoothB` (`curl_square_expectation_smoothB_v1`) | `le:curl_square_expectation_smoothB` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.uh_estimate_lem` (`uh_estimate_lem_v1`) | `e:uh_estimate_lem` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.uh_derivative_estimate1` (`uh_derivative_estimate1_v1`) | `e:uh_derivative_estimate1` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.uh_derivative_estimate2` (`uh_derivative_estimate2_v1`) | `e:uh_derivative_estimate2` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.cross_term_expansion` (`cross_term_expansion_v1`) | `le:cross_term_expansion` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.phi_cross_term_estimate` (`phi_cross_term_estimate_v1`) | `le:phi_cross_term_estimate` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.decay_mechanism_fluctuations` (`decay_mechanism_fluctuations_v1`) | `le:decay_mechanism_fluctuations` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.curl_square_fluctuations` (`curl_square_fluctuations_v1`) | `le:curl_square_fluctuations` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.Section10Draft.centered_curl_square_fluctuations` (`centered_curl_square_fluctuations_v1`) | `le:curl_square_fluctuations#centered-curl` | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section10-wave9.md) |
| `YangMillsGlobal.exists_deterministicSystemSol_with_estimates` (`exists_deterministicSystemSol_with_estimates_v1`) | `prop:Sdet-higgsdet-estimates`, L6726–6739 (R-041) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-section5-existence.md) |
| `YangMillsGlobal.deterministicSystemSol_eqOn_of_continuityNorm_lt_top` (`deterministicSystemSol_eqOn_of_continuityNorm_lt_top_v1`) | companion of `prop:Sdet-higgsdet-estimates`, L6706–6711, L6828–6835 (R-041 (a)) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-section5-uniqueness.md) |
| `YangMillsGlobal.paracontrolled_structure_localized` (`paracontrolled_structure_localized_v1`) | `local:eq-structure-frequency-localized`, L10313–10328 (R-042) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-section8-structure.md) |
| `YangMillsGlobal.paracontrolled_structure` (`paracontrolled_structure_v1`) | `local:eq-structure`, L10313–10321 (R-042) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-section8-structure.md) |
| `YangMillsGlobal.paracontrolled_estimate` (`paracontrolled_estimate_v1`) | `local:prop-paracontrolled`, L10078–10092 (R-042) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-section8-estimate.md) |
| `YangMillsGlobal.Section78Draft.trichotomy_one` (`trichotomy_one_v1`) | `local:eq-trichotomy-e1`, L10129–10137 (R-043) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-trichotomy-one.md) |
| `YangMillsGlobal.Section78Draft.deterministic_components_solution_norms` (`deterministic_components_solution_norms_v1`) | `local:prop-higgsdet-sdet`, L9360–9371 (R-043, R-044) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-deterministic-components.md) |
| `YangMillsGlobal.curvature_norm_factorial` (`curvature_norm_factorial_v1`) | `cor:curvature-higher-regularity-estimates`, L4447–4452 (R-045) | SEALED (2026-11-24) | **PROVED** (independent freeze audit and full gate) | [freeze audit](audits/2026-11-24-freeze-kernel-estimates-101.md) |
| `YangMillsGlobal.scalar_kernel_domination_posSource` (`scalar_kernel_domination_posSource_v1`) | `eq:zeroth-order-pB-ptwise-bd`, L4339–4342 (R-045) | SEALED (2026-11-24) | **PROVED** (independent freeze audit and full gate) | [freeze audit](audits/2026-11-24-freeze-kernel-estimates-101.md) |
| `YangMillsGlobal.scalar_kernel_terminal_gaussian_posSource` (`scalar_kernel_terminal_gaussian_posSource_v1`) | `eq:higher-order-pB-ptwise-bd`, L4343–4346 (R-045) | SEALED (2026-11-24) | **PROVED** (independent freeze audit and full gate) | [freeze audit](audits/2026-11-24-freeze-kernel-estimates-101.md) |
| `YangMillsGlobal.curved_kernel_terminal_gaussian_posSource` (`curved_kernel_terminal_gaussian_posSource_v1`) | `eq:qB-ptwise-bounds`, L4350–4354 (R-045) | SEALED (2026-11-24) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-24-seal-curved-kernel-terminal.md) |
| `YangMillsGlobal.curved_kernel_difference_gaussian_posSource` (`curved_kernel_difference_gaussian_posSource_v1`) | `eq:qB-pB-difference-pointwise-bounds`, L4355–4359 (R-045) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-kernel-estimates-101.md) |
| `YangMillsGlobal.mixed_spatial_kernel_gaussians_posSource` (`mixed_spatial_kernel_gaussians_posSource_v1`) | `prop:qB-mixed-derivatives-ptwise-bounds`, L4734–4743 (R-045) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-kernel-estimates-101.md) |
| `YangMillsGlobal.exists_largeHiggs` (`exists_largeHiggs_v1`) | `sec:higgsdet_estimates#smooth-remainder-split`, L6745–6749 (R-048 (3)) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.largeHiggs_eqOn` (`largeHiggs_eqOn_v1`) | companion of `e:shiggsdet_eq`, L6747–6749 (R-048 (2)) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.largeHiggs_drops_and_deterministicDecrease_le` (`largeHiggs_drops_and_deterministicDecrease_le_v1`) | `pr:shiggsdet_decrease`, L6763–6775, with `e:Dec_lower_bound`, L7280–7287 (R-048 (4)) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.largeHiggs_apriori_bounds` (`largeHiggs_apriori_bounds_v1`) | `lemma:shiggsdet-L-infty`, L7032–7042 | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.exists_deterministicHiggs_remainder_current_and_linear_bounds` (`exists_deterministicHiggs_remainder_current_and_linear_bounds_v1`) | `le:remhiggsdet_bound`, `lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet`, `lemma:shiggsdet-linear-approximation`, L6780–6824 (R-048 (6)) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.covHolderNorm_add_deterministicConnection_le` (`covHolderNorm_add_deterministicConnection_le_v1`) | `le:B_Sdet_heat_comparison`, L7180–7208 (R-048 (5)) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.deterministicHiggs_retains_norm_drop` (`deterministicHiggs_retains_norm_drop_v1`) | `le:iteration_deterministic_bounds_mid2`, `…_mid3`, L7413–7428, L7481–7488 | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-section5-large-higgs-103.md) |
| `YangMillsGlobal.admissible_timescale_general` (`admissible_timescale_general_v1`) | `pr:admissible_timescale_general`, L6286–6312 (R-050) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-rough-background-102.md) |
| `YangMillsGlobal.roughBackground_heat_comparison` (`roughBackground_heat_comparison_v1`) | `le:B-YMHFsmooth-heat-comparison`, L6343–6365, every orthogonal representation (R-050) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [seal audit](audits/2026-11-25-seal-rough-background-102.md) |
| `YangMillsGlobal.localPropMain` (`localPropMain_v1`) | `local:prop-main`, L9218–9235, every noise path, with the #106 inputs (R-046, R-049) | SEALED (2026-11-25) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-25-seal-local-prop-main-105.md) |
| `YangMillsGlobal.deterministicIterationEnergy` (`deterministicIterationEnergy_v1`) | `pr:iteration_detarministic_bounds`, L7235–7287 (R-051) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [freeze audits](audits/2026-11-25-freeze-section5-iteration-103.md) · [seal audit](audits/2026-11-25-seal-section5-iteration-103.md) |
| `YangMillsGlobal.deterministicIterationCurvatureDerivative` (`deterministicIterationCurvatureDerivative_v1`) | `le:D_BS_F_BS`, L7611–7619, with the energy bounds on the same path (R-051) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [freeze audits](audits/2026-11-25-freeze-section5-iteration-103.md) · [seal audit](audits/2026-11-25-seal-section5-iteration-103.md) |
| `YangMillsGlobal.covariant_local_wellposedness` (`covariant_local_wellposedness_v1`) | `main:thm-covariant-local`, L1795–1814 (R-043) | SEALED (2026-11-25) | **PROVED** (independent proof and seal audits and full gate) | [freeze checks](audits/2026-11-24-seal-trichotomy-one.md) · [seal audit](audits/2026-11-25-seal-covariant-local-wellposedness-105.md) |

| `YangMillsGlobal.Section7Draft.covariant_schauder_one` (`covariant_schauder_one_v1`) | `local:eq-covariant-Schauder-1`, L8383–8384 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.covariant_schauder_two` (`covariant_schauder_two_v1`) | `local:eq-covariant-Schauder-2`, L8385–8386 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.covariant_schauder_three` (`covariant_schauder_three_v1`) | `local:eq-covariant-Schauder-3`, L8388–8390 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.covariant_schauder_four` (`covariant_schauder_four_v1`) | `local:eq-covariant-Schauder-4`, L8392–8394 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_one` (`weighted_covariant_schauder_one_v1`) | `local:eq-weighted-covariant-Schauder-1`, L8625–8626 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_two` (`weighted_covariant_schauder_two_v1`) | `local:eq-weighted-covariant-Schauder-2`, L8627–8630 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_three` (`weighted_covariant_schauder_three_v1`) | `local:eq-weighted-covariant-Schauder-3`, L8634–8636 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |
| `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_four` (`weighted_covariant_schauder_four_v1`) | `local:eq-weighted-covariant-Schauder-4`, L8637–8641 | SEALED (2026-11-24) | **PROVED** (independent seal audit and full gate) | [seal audit](audits/2026-11-24-seal-section7-schauder.md) |

| `YangMillsGlobal.Section7Draft.curvature_pointwise_in_time_bound` (`curvature_pointwise_in_time_bound_v1`) | `lemma:curvature-pointwise-in-time-bound`, L8414–8432 | SEALED (A-019) | **PROVED** on landing (independent audit and full kernel replay) | [seal audit](audits/2026-11-23-seal-section7-curvature-pointwise.md) |

Frozen definitions (whole-file `SEALED` definition anchors; no proof obligation; approval A-003,
pre-approval audit `audits/2026-11-11-preapproval-layer1.md`):

| Anchor | Export | Source | Frozen |
|---|---|---|---|
| `torus2_v1` | `Torus2` (+ companion instance `fact_two_pi_pos`) | L985 | 2026-11-13 |
| `torusProj_v1` | `torusProj` | L985 | 2026-11-13 |
| `torusPartial_v1` | `torusPartial` | L1052–1056 | 2026-11-13 |
| `ymhSetting_v1` | `YMHSetting` | `intro:assumption-setup`, L965–974 | 2026-11-13 |
| `oneFormVal_v1` | `OneFormVal` | `notation:norms-forms`, L2598–2602 | 2026-11-13 |
| `covD_v1` | `covD` | `e:defDA`, L1050–1056 | 2026-11-13 |
| `curvature_v1` | `curvature` | L1057–1065 | 2026-11-13 |
| `covDivCurvature_v1` | `covDivCurvature` | `notation:covariant-divergence-two-form`, L2629–2634 | 2026-11-13 |
| `isYMFlowOn_v1` | `IsYMFlowOn` | `e:YMHF`, L1095–1099 | 2026-11-13 |

Layer 2 (approval A-004, pre-approval audit `audits/2026-11-13-preapproval-layer2.md`), all frozen
2026-11-13 under `Frozen/Analysis/` unless noted: `testFunctions`, `cNorm`, `TestDual`,
`IsDistribution`, `IsRepresentedBy`, `freqAngle`, `trigCos`, `trigSin`, `heatFlow`,
`negHolderNorm`, `negHolderSpace` (all `def:Holder-space`, L3413–3415); `IsContNegHolderOn` (L1943),
`IsRightLimitNegHolder` (L1944), `TendstoNegHolderUniformlyOn` (L1943), `IsLocBddNegHolder`
(L1941); `twoFormNorm` (`Frozen/Setting/`, L2603–2606).

Layer 3 (approval A-005, pre-approval audit `audits/2026-11-13-preapproval-layer3.md`), all frozen
2026-11-13 under `Frozen/Noise/`: `NoiseSpace` (L8214, `local:notation-Y-valued-objects`),
`IsCylindricalWiener` (L1016–1018, L1108, L9252–9259), `shiftNoise` (L13657–13662).

Layer 4a (approval A-006, pre-approval audit `audits/2026-11-13-preapproval-layer4a.md`;
requested renamings mechanically checked), frozen and merged 2026-11-14: `holderNormLtOne`,
`littleHolderSpaceLtOne` under `Frozen/Analysis/` (L3414–3415, 0 < α < 1), `gaugeMatrix`,
`IsSmoothGauge`, `IsHolderGauge` under `Frozen/Gauge/` (L1066–1067, gauge predicate for
1/2 < α < 1). All five are whole-file SEALED definition anchors; layer 4's α=1 endpoint,
Ad, rough action and gauge equivalence remain deferred. Landing gate and fresh full kernel
replay passed (details below); merged in PR #10 (`8386976`).

Layer 4b (approval A-007, pre-approval audit `audits/2026-11-14-preapproval-layer4b.md`), frozen
2026-11-16 under `Frozen/Gauge/`: `IsSmoothGaugeActionConn` (L1068–1072),
`IsGaugeActionConn` (L1068–1075), `IsGaugeActionHiggs` (L1071, L15678–15682), whole-file SEALED
definition anchors. Both ∃! theorems are sealed with their exact providers under
`Proofs/Gauge/`.

Heat layer (design items 6, 10; approval A-008, pre-approval audit
`audits/2026-11-16-preapproval-heat-layer.md`), frozen 2026-11-16 under `Frozen/Heat/`:
`covLap` (L1108), `covLapOneForm` (L1443), `curvAct` (L1448–1450), `covLapCurv` (L1443–1450),
`IsClassicalSolOn`, `IsFundamentalSolOn` (L1453–1465), `IsPropagationFrom` (L6229–6241),
`IsCovHeatKernel` (𝔭_B), `IsCovHeatKernelCurv` (𝔮_B), `IsCovHeatPropagation` (e^{sΔ_A}),
`IsCovHeatPropagationCurv` (e^{sΔ^F_A}), whole-file SEALED definition anchors. The four existence
and uniqueness theorems above are sealed through the providers under `Proofs/Heat/`.

Initial-class layer (design items 5, 7, 8; approval A-009, audits
`audits/2026-11-16-preapproval-initial-class.md`, `audits/2026-11-17-delta-reaudit-initial-class-draft3.md`),
frozen 2026-11-17 under `Frozen/Initial/`: `IsYMFlowFrom` (L1652–1653), `IsInitialClassFlow`
(L1652–1655), `covDOneForm`, `covHolderNormOf`, `covHolderNorm` (‖·‖_{𝒞^α_{A,T}}),
`covHolderNormCurv` (‖·‖_{𝒞^α_{A,F,T}}) (`defn:covariant_Holder`, L6249–6255), `InitialClass`
(ℐ_T, L1650–1658), whole-file SEALED definition anchors; the uniqueness theorem above is
`DRAFT_SORRY`, with an empty quarantined provider `Proofs/Initial/IsInitialClassFlowUnique.lean`.

Smooth-flow layer (Stream A's last layer; approval A-010, audit
`audits/2026-11-17-preapproval-smooth-flow.md`), frozen 2026-11-17 under `Frozen/Initial/`:
`IsSmoothYMFlowFrom` (B⁺ = Ψ(A⁺), L1976, L1997, L13367), a whole-file SEALED definition anchor;
the existence and uniqueness theorem is `SEALED` through the provider
`Proofs/Initial/ExistsUniqueSmoothYMFlowFrom.lean`. The
[seal audit](audits/2026-11-21-seal-smooth-ym-flow.md) records the exact checked export.
The global covariant Hölder norms moved to stream B (R-023).

Stream D, the gauge-invariant norm (design item 14; approval A-011, audits
`audits/2026-11-17-preapproval-gauge-inv-norm.md`, `audits/2026-11-17-delta-reaudit-gauge-inv-norm-draft2.md`),
frozen 2026-11-17 under `Frozen/InvNorm/`: `covDTwoForm`, `IsGaugeInvNormWitness`, `gaugeInvNormOf`,
`gaugeInvNorm` (‖·‖_{cov,−κ}, `main:def-invnorm`, L1928–1933), whole-file SEALED definition anchors;
the well-definedness theorem above is `DRAFT_SORRY`, with an empty quarantined provider
`Proofs/InvNorm/GaugeInvNormWellDefined.lean`. **Stream D's statements are complete.**

Stream C, constants and parameters (design items 11, 12, 17; ruling R-027; approval A-012, audits
`audits/2026-11-17-preapproval-renorm.md`, `audits/2026-11-17-delta-reaudit-renorm-draft2.md`;
orchestrator Bjoern Bringmann), frozen 2026-11-17 under `Frozen/Renorm/`: `mollifierClass` (𝒫,
`main:eq-mcP`, L1679–1685), `rhoEps` (ρ_ε, L1686–1690), `bil` (𝐁, `intro:eq-bil`, L1108–1110),
`casimirGG`, `casimirGV`, `casimirVG` (Cov^𝔤_𝔤, Cov^𝔤_V, Cov^V_𝔤, `prelim:def-Casimir-induced`,
L3303–3320), `sigmaSq`, `cRho` (σ²_{ρ,ε}, C_ρ, L1758–1763), `renormA`, `renormPhi` (C^A_ρ, C^Φ_{ρ,ε},
L1764–1769); under `Frozen/Params/`: `kappaOf` (κ = ϰ⁶⁴), `rOf` (r = ϰ^{−128}) (L2508–2509). All
whole-file SEALED definition anchors. The theorems `inner_bil`, `bil_unique`, `casimir_basis_indep`,
and `mollifierClass_nonempty` are sealed with providers under `Proofs/Renorm/`. **Stream C's
statements are complete.** R-027 (9) fixes the quantifier prefix of the main theorems.

Stream E, noise approximations and SYMH-ε (design items 11, 13; ruling R-028; approval A-013, audit
`audits/2026-11-18-preapproval-stream-e.md`; orchestrator: the lead orchestrator), frozen 2026-11-18
under `Frozen/SYMHEps/`: `pairKernel` (∫ K(y) u(y) dy for an operator-valued kernel), `noisePathIntegral`
(the pathwise integral over [r, t] by parts), `IsNoiseApprox` (ξ_{B,ε}, ζ_{B,ε} as improper limits
r ↓ 0, L1692–1701), `noiseConn`, `noiseHiggs` (components of the 𝒴-valued noise), `covCodiff`
(∇_A^* on one-forms), `symhEpsRhsConn`, `symhEpsRhsHiggs` (L1709–1711), `IsSYMHEpsSol` (SYMH-ε
solutions in the class of R-028 (7), L1705–1720). These are whole-file SEALED definition anchors.
The uniqueness theorem is sealed through its registered provider in
`Proofs/SYMHEps/IsSYMHEpsSolUnique.lean`. The proof uses the shifted positive-slab adjoint and
negative Hölder trace continuity at time zero. **Stream E's statements are complete.**

**Proof obligations owed by the main theorems (audit F4; not hypotheses):** for the random
background of each interval (𝓕_{t_m}-measurable, independent of the shifted noise): (1) almost
sure existence of the limits in `IsNoiseApprox` for all (t, x) at once (Wiener-integral
identification and a Kolmogorov-type argument; R-021 (6)); (2) smoothness of ξ_{B,ε}, ζ_{B,ε} on
(0, T) × 𝕋², needed for smooth SYMH-ε solutions; (3) existence of the ε-solutions on the whole
interval. A possible tool for (1)–(2) is a subcritical improvement of
`prop:qB-mixed-derivatives-ptwise-bounds` (`source-notes/stream-e.md`, answer to Q2).

Main theorems, part 1 (ruling R-029; approval A-014, audits
`audits/2026-11-19-preapproval-main-soft.md`, `audits/2026-11-19-delta-reaudit-main-soft-draft2.md`;
lead orchestrator), frozen 2026-11-19 under `Frozen/Main/`: `IsSYMHLimitOn` (item (i) on one
interval, L1943) and `IsGlobalSYMHSol` (items (i)–(ii), stopping times, adaptedness, path
regularity; L1940–1944, L1958–1960, L2229–2233; shared with `thm:global_hard`), whole-file SEALED
definition anchors; the theorem `global_soft` above is SEALED (2026-11-27, #104) through its
provider `Proofs/Main/GlobalSoft.lean`. The statement assumes a right-continuous and **complete**
filtration (R-029 (7)).

**Proof obligations of `global_soft` (audits F4, N3; not hypotheses; historical, since the sealed proof of
2026-11-27 discharges them):** (a) the null-set repair
that makes the every-ω clauses of `IsGlobalSYMHSol` hold: on the 𝓕₀-measurable exceptional set,
constant paths (A₀, Φ₀) and t_m = m (re-audit probes R1–R4: `Measurable.piecewise`,
`IsStoppingTime` of a piecewise time, `negHolderNorm α 0 = 0` for α < 0,
`AEMeasurable.congr`/`lintegral_congr_ae`); (b) continuity of uniform limits in `negHolderNorm`
(left-continuity on the good event); (c) progressive measurability from adaptedness plus
left-continuous paths (Mathlib has only the continuous-path version), if
`measurable_stoppedValue` is needed for A(t_m); (d) item (i) on the closed interval
(t_m, t_{m+1}] uses attainment of the sup in `defn:tau_L` (L13453), as the source; the forcings for
t ∈ (ε², 2ε²) rely on R-028 (2); (e) measurability in item (iii) via `gaugeInvNorm_wellDefined`
(the norm equals `gaugeInvNormOf` at any witness) and a measurable choice of witness (Sky Cao,
2026-11-19); plus the Stream E obligations (1)–(3) above. **For `thm:global_hard` (re-audit N4):**
reuse `IsGlobalSYMHSol` verbatim, with ρ before the ∃ and the same completeness hypothesis in the
same position.

Stream B, smooth-data quantities and global norms (design items 15, 16; ruling R-030; approval
A-015, audit `audits/2026-11-18-preapproval-stream-b.md`; orchestrator Bjoern Bringmann), frozen
2026-11-19 under `Frozen/SmoothData/`: `covEnergy` (𝖤, L1965–1967), `timeScale1` (T^{(1)},
L1988–1992, with the R-023 (1) drop-out branches), `timeScale2` (T^{(2)}, L1994–1996, infimum over
the smooth flows from A⁺), `globalCovHolderNormCurv`, `globalCovHolderNorm` (L13366–13372). All
whole-file SEALED definition anchors; `timeScale2_eq` and `timeScale_pos` above are `DRAFT_SORRY`
with empty quarantined providers under `Proofs/SmoothData/`. **Stream B's statements are
complete.**

**Owed by Stream B (audit F4, F6; not hypotheses):** (a) the energy identity
‖F_{B(t)}‖² + 2∫_0^t‖∇_B^*F_B‖² = ‖F_{B(0)}‖² along a smooth Yang–Mills flow (links the L1995
and L13283 forms of T^{(2)}; gives the uniform bound used for `timeScale_pos`); (b) for smooth A:
‖F_A‖_{L²} ≠ ⊤, and along a smooth flow B from A a bound ∫_𝕋²|∇_B^*F_{B(s)}|² ≤ C < ∞ for
s ∈ [0, 1] (the two elementary smoothness facts of the `timeScale_pos` proof, audit check 6); (c) optional (F6): companion theorems that the global norms equal
`covHolderNormCurv`/`covHolderNorm` at any smooth flow from A (witness independence, as
`timeScale2_eq`). **For `thm:global_hard` (F5, F7):** item (iv) must assert smoothness of the
smooth parts A⁺, Φ⁺ (for non-smooth A, `covEnergy` takes a finite junk value); parenthesize each
`⨆ m ≥ 1` in item (v); parameters as in R-027 (9) (γ₂ = 3, r = `rOf ϰ`, κ = `kappaOf ϰ`, α = −κ).

Stream F, the hard global theorem (ruling R-031; approval A-016, audit
`audits/2026-11-19-preapproval-stream-f.md`; orchestrator Bjoern Bringmann), frozen 2026-11-19
under `Frozen/Main/`: `IsSmoothRoughSplit` (item (iii): the parts Ã^±, Φ̃^± as processes in
L^∞_{t,loc}𝒞^{−κ}, 𝓕_{t̃_m}-measurable at t̃_m, splitting (A, Φ) at the t̃_m with smooth
representatives; L2229–2235, L13376–13389, L14190–14194), a whole-file SEALED definition anchor;
the theorem `global_hard` above is SEALED (2026-11-26, #95) through its provider
`Proofs/Main/GlobalHard.lean`. Same prefix, hypotheses and `IsGlobalSYMHSol` as `global_soft`
(re-audit N4); the Stream B items F5, F7 above are met (smooth representatives, parenthesized
sups). **All Phase 2 statements are now frozen.**

**Proof obligations of `global_hard` (audit F6; not hypotheses):** (a) a.e.-measurability of
𝖤(fA(ω, m), fΦ(ω, m)) and of the two global norms of the rough parts at t̃_m (infima over smooth
flows and suprema over propagations; possibly via `timeScale2_eq` and companion witness-independence
theorems, Stream B (c)); (b) the 𝓕_{t̃_m}-measurability of the tested parts at t̃_m in the
construction (L14194), kept through the null-set repair (the junk time `untopA ⊤` lies in a null
set, harmless by completeness, audit F4); (c) a measurable choice of the representatives fA, fΦ
(unique when they exist); plus the Stream B obligations (a)–(b) and the `global_soft` obligations
(a)–(e), shared. Note (audit F1): the zero split makes (iv) trivial; (v) carries the content.

## Integration log

### 2026-12-26 — Release: preparation for making the repository public (#700)

- **Decisions.** Sky Cao decided that this repository becomes public as it is, that the licence
  stays, and that the comparator check of 2026-12-02 replaces another full run
  ([record](https://github.com/skycao/SYMH_global_Lean/issues/700)). `RELEASE-CHECKLIST.md` lists
  how each step was settled.
- **Files.** New root `README.md`. Outdated text fixed in `ONBOARDING.md`, `CONTRIBUTING.md`,
  `mathlib_project/README.md`, `PLAN.md` and `HANDOFF.md`. Two personal paths removed.
- **Secret scan.** A pattern search for common tokens and private keys found nothing in any file
  version in the git history, or in the 699 issues and pull requests and their 1,441 comments.
- **Landing.** No Lean file is touched, and `scripts/check_all.sh` was not run.

### 2026-12-26 — revised source added; outcome of #697 recorded

- **Revised source.** `Yang-Mills_Global_revised.tex` (sha256
  `f72b120f713cf9e85da8a3992515d4a4793e22259ac397f1c8f37cf23e3c3911`) is the authors' revision in
  response to #697. It is added next to the pinned source and does not replace it.
- **Pin unchanged.** The formalization, all anchor source ranges and `DEPGRAPH.md` still refer to
  `Yang-Mills_Global.tex` (sha256 `ab21a814…`). The anchors have not been re-checked against the
  revised text. Moving the pin would need that check (`AGENTS.md`, "Pinned inputs").
- **Outcome.** The revision addresses 31 of the 44 items. The authors decided that the other 13 do
  not merit a change
  ([decision](https://github.com/skycao/SYMH_global_Lean/issues/697#issuecomment-8104651364)).
  `FINDINGS.md` lists the outcome of each item and what the revision leaves over.
- **Landing.** No Lean file is touched, and `scripts/check_all.sh` was not run.

### 2026-12-03 — source-revision findings recorded (#697); new lead orchestrator

- **Lead.** Sky Cao designated a Claude session lead orchestrator
  ([#96](https://github.com/skycao/SYMH_global_Lean/issues/96#issuecomment-7386305024)).
- **Source revision.** Issue #697 lists 44 passages of `Yang-Mills_Global.tex` to revise:
  - 17 printed errors (A1–A17);
  - 19 statements whose hypotheses or domain must change (B1–B19);
  - 8 missing arguments (C1–C8).
- **`FINDINGS.md`.**
  - An index maps each item to an entry or ruling.
  - 28 new entries are OPEN (source revision), awaiting author confirmation. Each says whether
    the lead checked it against the TeX or a review agent reported it.
  - None changes a frozen statement or needs Lean work.
- **F-§5-picard (C4).** The lead checked Wenhao Zhao's observation on L6611–6613, which
  `HANDOFF.md` had held back for an independent check.
- **Landing.** A records-only change, with no Lean file touched. Sky Cao decided that it needs no
  `scripts/check_all.sh` run.

### 2026-12-02 — `lake comparator --paranoid` passes for `global_soft` and `global_hard` (#695)

- **Result.** Lean's `lake comparator --paranoid` (v4.36.0-rc2) accepted `global_soft` and
  `global_hard` at `3331e73`:
  - the statements and every definition they use match a Challenge module that restates both
    frozen statements with `sorry`;
  - the proofs use only `propext`, `Classical.choice` and `Quot.sound`;
  - all six checkers accepted: the Lean paranoid kernel, lean4lean (92,203 declarations), nanoda,
    con-leche and con-ron (92,202 each, `--verified`), and the Lean default kernel.
- **From source.**
  - Fresh `git archive` with no `.lake`: the comparator cloned the dependencies at the
    `lake-manifest.json` revisions and compiled Mathlib and the project from source inside its
    bubblewrap sandbox (Slurm job 11521010, 5 h 57 min).
  - No `.olean` predates the run.
  - An earlier run that reused compiled files (job 11431781, 2026-12-01) also passed.
- **Scope.** This checks the proofs against the frozen Lean statements, not the statements against
  the paper. Fidelity rests on A-014 and A-016.
- **Inputs.** The Challenge, the Solution and `comparator.json` are recorded as text in the audit
  file. They are not library modules.
- **Landing.** A records-only change, with no Lean file touched. Sky Cao decided that it needs no
  `scripts/check_all.sh` run.

[Comparator record](audits/2026-12-02-comparator-global.md)

### 2026-11-27 — seal `global_soft` (#104): every frozen anchor is SEALED

- **`global_soft_v1` is SEALED.** The frozen statement (A-014, R-029) is unchanged. Its body is now
  `by exact YangMillsGlobal.Proofs.global_soft S`, and the root module imports the anchor. All 442
  anchors in the manifest are now SEALED.
- **Proof.** Sky Cao's #104 campaign, landed in #662–#681. The provider (PR #681) proves exactly
  the frozen type on one pasted solution of the modified scheme:
  - the solution and its stopping times come from the shared #95 adapter;
  - the uniform and limiting moment bounds come from the deterministic-time estimates, through
    the initial and later windows and the #98 random-start row;
  - for fixed-time measurability of the gauge norm, `Heat/MeasurableHiggsPropagation.lean` and
    `InvNorm/MeasurableGaugeInvNormWitness.lean` build a measurable time-one gauge
    representative.
- **Constants and hypotheses.** The constant `C` comes before the law, the data and ρ. The
  null-set premise of the frozen statement repairs the exceptional set at each fixed time. The
  recorded proof obligations (a)–(e) of `global_soft` (main theorems paragraph above) are
  discharged by the proof, which the kernel checks.
- **Checks.** An independent pre-seal audit (READY WITH NOTES) and a seal-diff audit (PASS WITH
  NOTES); the full gate and the graph lint on the combined state (recorded in the audit file).

[Audits](audits/2026-11-27-seal-global-soft.md)

### 2026-11-26 — seal `global_hard` (#95); #98 random-start provider

- **`global_hard_v1` is SEALED.** The frozen statement (A-016) is unchanged. Its body is now
  `by exact YangMillsGlobal.Proofs.global_hard S`. The provider applies
  `YangMillsGlobal.global_hard_internal` in the new `Global/HardAssembly.lean`, which has exactly the
  frozen type. The anchor is now imported by the root module.
- **Assembly.** One lawful run of the sealed #98 scheme carries every clause:
  - `IsGlobalSYMHSol`, through the shared same-run adapter (Job 5, `Global/ModifiedRestart.lean`),
    which is stated so that `global_soft` (#104) can use it too;
  - `IsSmoothRoughSplit`, through the four-part split with local bounds and stopped tests (Job 6,
    `Global/StoppedRepresentative.lean`);
  - the three a.e.-measurability clauses, through the endpoint transport (M5);
  - the sup, limsup and rough-sum moment bounds, through the packet from the sealed
    `modifiedIterationConsumerEstimates` (M4, `Global/HardMoments.lean`).

  The constants come in the frozen order: `C` and `C'` before Ω and ρ, with `C'` depending on
  `A₀ Φ₀` only through `L₀`. The audit F6 proof obligations (a)–(c) above are discharged by the
  measurability and representative clauses.
- **#98 internal provider.** `Global/ModifiedRandomStart.lean` adds `randomStartGoal_internal_thm`
  for #104's strong-Markov restart (L15610–15624): conditional inverse-length moments of the step
  durations after a stopping index, uniform over later steps, in the actual energy and level, with
  the constant chosen before the mollifier. It follows Sky's stopping-index request on #104; the
  𝓕₀-measurable random-start wording of R-059 decision 4 covers the same internal provider.
- **Remaining DRAFT_SORRY anchor:** only `global_soft_v1` (#104).

[Audits](audits/2026-11-26-seal-global-hard.md)

### 2026-11-26 — freeze and seal #98: the modified iteration (A-038)

- **49 anchors under `Frozen/Section11/`, all SEALED at once** (A-038, implementing R-059). Two are
  theorems:
  - `modifiedIterationConsumerEstimates`: the scheme `defn:time_steps_mod` with the uniform bounds
    of `prop:modified-iteration-uniform-bounds`, the ordinary C6/C7 rows, the step rows (L14335–14347,
    L14363–14370, L14468–14473, L14713–14719, L14990–14994) and the interior-time remainder row
    (L9230–9232), on every lawful run with the chosen maps;
  - `modifiedIterationUniformBounds`: the projection to `prop:modified-iteration-uniform-bounds`
    (L14299–14310) with the C6/C7 rows.

  Every constant comes before `∀ ρ ∈ mollifierClass`, as the frozen global theorems need.
- **Providers** under `Proofs/Section11/` prove both anchors from the mollifier-uniform internal
  theorems (`modifiedPacketGoal_internal_thm`, `uniformIterationGoal_internal_thm`, the construction
  `modifiedConstructionFrom_internal_thm`, `Modified.interiorRemainder_of_closedStep`), with an a.s.
  uniqueness transport to every lawful run.
  - `publicRun`, `modifiedTimeSteps_of_internal` and `modifiedIterationStatement_mono` are public
    internal lemmas for #95.
- **Definitions.** There are 47:
  - the statement and bound definitions;
  - the public run `ModifiedPublicRun` with fifteen accessors, plus `modifiedRunStepData` and
    `modifiedRunData`;
  - nineteen definitions moved unchanged from `Global/ModifiedIteration`,
    `Global/ModifiedLinearWindows`, `Global/OrdinaryPacketVocabulary`,
    `Gauge/GaugeActionApproximation`, `Heat/RoughPropagation`, `Global/UniformMomentBounds` and
    `Prelim/StoppingTimeMoments`.
- **Internal refactor.** Those seven modules now import the frozen copies.
  - The test-functional lemmas move to the internal `Gauge/TestFunctionIntegrability` and
    `Gauge/IntegralTestDualApply`.
  - Two frozen files import these modules: `TorusContinuousTestDual` publicly, because its exposed
    body uses one of the lemmas, and `IntegralTestDual` plainly. Through the public import, both
    modules lie in the public import closure of ten frozen files, including both theorem anchors.
    They hold only theorems, so the frozen meaning is fixed.
  - **Standing rule.** The two modules hold theorems only, with no definitions, instances or
    notation. Any change to them needs the lead's review, and afterwards the ABI hashes of the ten
    affected anchors are recomputed with `scripts/abi_hash.py`, since the guard would not catch a
    new instance there.
- **Not frozen** (R-059): the decay mechanism, `le:lollipop_difference`, and the random-start
  version for #104, which stays an internal provider.

[Audits](audits/2026-11-26-freeze-98.md)

### 2026-11-26 — wave 81: #95 first wave (internal); #98 interior lemma made public

Issue #95 (the hard global theorem `global_hard`) is claimed for Bjoern Bringmann. Two research scans
and an independent plan review came before this wave. Its three internal files are stated over the
frozen vocabulary only, so they do not depend on #98's pending freeze:

- `Global/ModifiedRestart.lean`:
  - the deterministic launch split `A₀⁺ = 0, A₀⁻ = A₀` at the real level (L15353–15357), with the
    norms of the zero carrier finite and admissibility at `⌈L₀⌉₊` (R-058);
  - tested slab adaptedness, in the shape the #407 assembly uses;
  - closed smooth-part traces on each slab (L13510–13512);
  - the generic endpoint total identity under the transfer (L14154–14156).
- `Global/StoppedRepresentative.lean`: measurability of the restart-state observables (plus-field
  points, distribution tests, energy, both rough norms), and measurability of the stopped tests under
  the stopped σ-algebra through null-set completeness at time 0.
- `Global/HardMoments.lean`:
  - the order −κ global norms are at most the linear norm plus the order-0 residual norm
    (unconditional);
  - conditional unconditioning helpers for the sup, limsup and rough-sum moment clauses. These are
    internal only, never source results.
- `Global/ModifiedInteriorRemainder.lean`: `interiorRemainder_of_closedStep` is made public, with
  statement and proof unchanged. The provider of #98's approved interior-remainder companion row uses
  it.

[Proof audits](audits/2026-11-26-proof-audits-wave81.md)

### 2026-11-26 — wave 80: #98 mollifier-uniform refactor (internal)

All #98 internal goals now choose their numeric bounds **before** `∀ ρ ∈ mollifierClass`. The frozen
`global_soft` and `global_hard` statements need this (`Frozen/Main/GlobalSoft.lean` L46–53,
`GlobalHard.lean` L60–68; R-029, R-031; TeX L14300). No new estimate was needed: the leaf constants
were already mollifier-uniform, and only the quantifier shape and some witness choices moved.

- **Sheet:** `ForModifiedRuns` (`Global/ModifiedContracts.lean`) now reads
  `∃ δ₀, ∃ B, ∀ ρ, ∀ δ`.
- **Assembly:** `WithModifiedRun` (`Global/ModifiedIteration.lean`) chooses `Krem`, the bound record
  and the ordinary constant `C` before ρ. Each goal is thereby strengthened, and its
  `…Goal_internal_thm` header is unchanged.
- **Ordinary helpers:**
  - New uniform versions `ordinaryAdjacentBasic_uniform_internal` (`Global/OrdinaryAdjacentBasic.lean`)
    and `restartEnergyAndReplacement_uniform_internal` (`Global/OrdinaryStepEnergy{,Two}.lean`).
  - The legacy declarations keep their exact types as specializations, because the sealed #100
    provider imports them.
- **Rare errors:** eight helpers in `Global/ModifiedRareErrors{,Two}.lean` move ρ after their numeric
  witness. `withModifiedRun_of_forModifiedRuns_internal` (`Global/ModifiedStepPacket.lean`) now
  concludes for one bound record.
- **Other files:** proof-only changes in the remaining 18 `Global/Modified*.lean` files of the plan.
  - `Global/ModifiedRareErrors.lean` is at the 1500-line cap.
  - `modifiedPacketGoal_internal_thm` and `uniformIterationGoal_internal_thm` hold in the uniform form.

[Proof audits](audits/2026-11-26-proof-audits-wave80.md)

### 2026-11-26 — wave 79: #98 interior-time remainder export for #104 (internal)

- `Global/ModifiedInteriorRemainder.lean`: `interiorRemainderGoal_internal_thm`, requested on #104
  (2026-11-26). On one a.e. event per step and for every `t ∈ (0, τ]`, it gives continuous
  representatives of `(u.state t).Aminus − u.U t` and `(u.state t).Hminus − u.Z t` with plain sup
  bounds `Crem·τ^((1−λ)/2 − γ₀⁻¹ − λ₂)`. This is TeX L9230–9232 at `T = τ`, for use at L15451–15454
  and L15513–15516.
  - `u` is the run's `D.base.path (R.runInput W m x)`, and `τ` the selected lifetime.
  - `Crem` is the constant of the sealed `localPropMain`, chosen before the mollifier and δ.

[Proof audit](audits/2026-11-26-proof-audits-wave79.md)

### 2026-11-26 — wave 78: #98 J, I, K, L and the full packet M (internal); #104 collaborator PR

With this wave every row of the #98 statement sheet is proved unconditionally (internal; no anchors yet).

- `Global/ModifiedSecondFluctuations{,Two}.lean`: `secondFluctuationGoal_internal_thm` (J, L15239–15300).
  - Centering is at `G j`, and the strict-subcap excess at `G (j−1)`.
  - The unsigned scale bounds shared with I are reproved locally.
- `Global/ModifiedNearYMExpectation{,Two,Three,Four}.lean`: `nearYMExpectationGoal_internal_thm`
  (I, `pr:itobjectsmod_expectation`, L14757–14879).
  - The uncentered curl-square step (L14857–14868) re-proves C7's five-term bound with its outgoing-cap
    hypothesis replaced by the growth inequality that the cap supplied. That inequality is discharged
    from the prepared slab.
  - The bound holds at every `C₀ ≥ 108‖bracket‖`, so it fits the order of `ForModifiedRuns`.
  - The deterministic trace is identified with the stochastic mean by the Wiener isometry on the same
    first-half noise.
  - The leading coefficient and the logarithmic exponent are chosen before δ.
- `Global/ModifiedMainIteration.lean`: `mainIterationGoal_internal_thm` (K, L14883–14952).
  - It covers the four drift branches and the initial step with R-058's `2^(4p)`.
  - The witness `Y = ΔX + 3·Cchange/T` gives `K = 0`. The content is the proved positive-part moment
    bound, which matches L14315–14331.
- `Global/ModifiedUniformMoments.lean`: `uniformIterationGoal_internal_thm` (L, L15298–15344, via #87).
- `Global/ModifiedPacket.lean`: `modifiedPacketGoal_internal_thm` (M). Every row is evaluated on one
  J0d run, with the coefficients chosen in the common ranges before ε and δ₀.
  - `Global/ModifiedStepPacket.lean` gains the universal form `stepEstimates_forModifiedRuns_internal`.
  - `modifiedStepEstimatesGoal_internal_thm` keeps its statement.
- Collaborator PR landed on the same combined state: #651 (#104, prepared-slab Higgs decomposition and
  heat bounds).

[Proof audits](audits/2026-11-26-proof-audits-wave78.md)

### 2026-11-26 — wave 77: #98 first fluctuations (internal); #104 and #108 collaborator PRs

- `Global/ModifiedFirstFluctuations{,Two,Three}.lean`: `firstFluctuationGoal_internal_thm` (H,
  `le:itobjectsmod_1_expectation` and its neighbours, L15096–15225).
  - One measurable forecast kernel is identified with the fixed-carrier rows under the fresh product
    law, for every moment order.
  - The rare part is bounded through F with conditional Jensen. The cutoff event is local and
    `H`-measurable.
  - The three connection rows use the sealed Section 10 lemmas.
  - The Higgs row uses the Gaussian chaos lemma and G's pointwise bound instead of the source's
    `phi_cross_term_estimate` with L⁶ interpolation. This needs `γ₁ − 2 ≤ γ₀(1 − 2κ)`, which the
    proof derives from the parameter regime. The √T window factor is kept.
- Collaborator PRs landed on the same combined state:
  - #640 (#104, shifted connection witnesses and inverse gauge-step bounds);
  - #648 (#104, selected-slab connection splitting and admissibility, in
    `InvNorm/GaugeInvNormSlabConnection.lean`);
  - #649 (#108, generic skew Mehler remainder regularity and zero trace).

[Proof audits](audits/2026-11-26-proof-audits-wave77.md)

### 2026-11-26 — wave 76: #98 rare errors (internal); #104 collaborator PR

- `Global/ModifiedRareErrors{,Two}.lean`: `rareErrorsGoal_internal_thm` (F; `le:Decmod_rare_event`
  L14956–14975, `le:taumod_rare_event` L14978–15054, `e:Lmod_expectation_bound`).
  - J12's three branches and E's crude forecast moments are used. The integer-cap event stays the
    literal `T (j+1) = (L j)⁻¹`.
  - The internal energy and first-group envelopes use coarser inverse powers than the source,
    absorbed by C3's moments of every order; the output is exactly the fixed rows.
  - The level-moment row uses a pointwise least-level bound plus the J9/J10 endpoint moments, an
    equivalent route to the source's rare-event split.
- Collaborator PR landed on the same combined state: #646 (#104, selected-slab Higgs heat value
  estimates, in the newly approved module `InvNorm/GaugeInvNormSlabHiggs.lean`).

[Proof audits](audits/2026-11-26-proof-audits-wave76.md)

### 2026-11-26 — wave 75: #98 step packet (internal); #104 and #108 collaborator PRs

- `Global/ModifiedStepPacket.lean`: `modifiedStepEstimatesGoal_internal_thm` (J13, the step
  packet over J5b–J12 and J0d on one common run).
  - The ordinary C6 midpoint bound transfers by monotonicity in the coefficients. Its absolute
    replacement bound is proved again at the selected coefficients.
  - The C6 constant is uniform in δ.
- Collaborator PRs landed on the same combined state:
  - #636 (#108, generic forced Mehler remainder equation);
  - #642 (#108, scalar source-zero derivative and generic inverse-transport and cutoff bounds;
    the existing exports keep their statements);
  - #638 (#104, short gauge witnesses continued to the unit horizon).

[Proof audits](audits/2026-11-26-proof-audits-wave75.md)

### 2026-11-26 — wave 74: #98 rare events, unrestricted forecast moments and the first-group mean (internal)

- `Global/ModifiedRareEvents.lean`: `modifiedRareGoal_internal_thm` (J12, L14643–14710 and
  L15019–15024). The three rare-event bounds (shortening, level excess, next-step shortening) have
  constants independent of δ. The level-excess bound is proved at `H j` before the tower to `G m`.
- `Global/ModifiedForecastMoments{,Two,Three,Four}.lean`: `unrestrictedForecastGoal_internal_thm`
  (E/J11, L15026–15028, L15141–15147, L15256–15262).
  - The active forecast energy at `G m` is bounded at scale T^{−10p}, and the first forecast at `H j`
    by an absolute 2p-moment at scale T₂^{−4p}.
  - The measurable first-forecast kernel is identified with the fixed-carrier rows under the fresh
    product law.
- `Global/ModifiedFirstMean{,Two}.lean`: `firstMeanGoal_internal_thm` (G).
  - The two first-group observables are identified with their forecasts on agreement, and the signed
    conditional mean is bounded at `H j` for both offsets.
  - The geometry constants are chosen before `Kmid`, ε, `Cchange` and ρ, so `CchangeMin` does not
    depend on them.
- Module order: E's first two files, then G, then E's last two (G uses two of E's lemmas, and E's
  last step uses G's adapters).

[Proof audits](audits/2026-11-26-proof-audits-wave74.md)

### 2026-11-26 — wave 73: #98 completed-step moments and the modified energy expansion (internal); #104 and #108 collaborator PRs

- `Global/ModifiedCompleted{Kernels,Bands,Moments}.lean`: `modifiedCompletedGoal_internal_thm` (J9, the
  completed-step contribution, L14709–14722, strengthened).
  - The point moments come from composing the kernels at lag R/2 (a Wiener integral with a
    Chapman–Kolmogorov heat majorant). The band supremum follows by heat-kernel smoothing and Fubini,
    with √p growth kept.
  - The constant is fixed before ρ, δ and the run.
  - The dominating event is the conull smoothness event (as at L14709), not a size-certified event.
- `Global/ModifiedEnergyExpansion.lean`: `modifiedExpansionGoal_internal_thm` (J8,
  `pr:expansion_iteration_mod`, L14514–14518). It applies the ordinary C6 to the modified split with
  J7 and J6 as inputs.
- Collaborator PRs landed on the same combined state: #632 and #635 (#104, internal gauge-moment and
  stopped-pasting steps) and #633 (#108, closed-source kernel and parametrix results; the existing
  exports keep their statement types).

[Proof audits](audits/2026-11-26-proof-audits-wave73.md)

### 2026-11-26 — wave 72: #98 shortened-step moments and the modified basic bounds (internal)

- `Global/ModifiedShortenedMoments.lean`: `modifiedShortenedGoal_internal_thm` (J10, the
  shortened-step contribution, L14723–14740).
  - It uses an equivalent route to the printed one: the deterministic certification threshold plus
    C3's restricted inverse moment, where the source uses the uniform 2p sup moment and Hölder.
  - The constant is uniform in δ.
- `Global/ModifiedAdjacentBasic.lean`: `modifiedBasicGoal_internal_thm` (J7,
  `le:iteration_basic_bounds_mod`, L14449–14489).
  - It uses J5b's crude bound on active completions and J6's remainder bound throughout.
  - It keeps R-055's √(2π) factor in `PreparedSlabBounds`.
  - Its constant depends on ε but not on `Cchange` or ρ.

[Proof audits](audits/2026-11-26-proof-audits-wave72.md)

### 2026-11-26 — wave 71: #98 construction of the modified scheme complete; wave-2 statement sheet, transfer expansion, modified remainder (internal)

- **Construction of the modified scheme (J0a–J0d) is complete.**
  - `Global/ModifiedIterationWindowMaps.lean` and `Global/ModifiedIterationMaps.lean`
    (`modifiedLargeHiggsFrom_internal_thm`, `modifiedMapsFrom_internal_thm`, J0a). These give the
    large-Higgs selection and the modified maps on a fixed ordinary base, as follows:
    - the decrease is measurable on the planned slab;
    - the transfer factors through the clipped connection tests;
    - one measurable Wiener-full event carries the window and transfer laws, through the per-slab
      `transferIdentity_internal`;
    - the endpoint is the least admissible index;
    - strict causality holds.
  - `Global/ModifiedIterationExists.lean` (`modifiedConstructionFrom_internal_thm`,
    `modifiedConstructionCandidate_internal_thm`, J0d): the existence of the modified scheme from
    ⌈L̃₀⌉ (R-058) on one ordinary base for every coefficient record, with the ordinary C3, C4, C6
    and C7 rows on that base.
- **Wave-2 statement sheet** `Global/ModifiedContracts.lean`. It states the main theorems of the
  remaining #98 jobs (J5b–J12, F–L, J13/M, D) over the vocabulary. An independent review returned
  READY WITH FIXES, with two docstring citations corrected; it found no false statement and checked
  that the main recursion follows from the rows.
- `Global/ModifiedTransferExpansion.lean`: `transferExpansionGoal_internal_thm` (J5b,
  `pr:expansion_iteration_mod`, the energy expansion under the midpoint transfer with the crude
  T⁻⁴ bound).
- `Global/ModifiedRemainder.lean`: `modifiedRemainderGoal_internal_thm` (J6,
  `le:remainder_estimate_mod`, through the sealed C2 projection estimate).

[Proof audits](audits/2026-11-26-proof-audits-wave71.md)

### 2026-11-26 — wave 70: #98 full-slab decay estimate and the measurable term selections (internal)

- `Stochastic/NearYMWholeSlabDecay.lean`: `wholeSlabDecay_internal` (decay plan job 6). The decay
  mechanism `main:prop-YM-connection-decay-mechanism` (L2205–2224) on the whole first-half slab. For
  a smooth YM flow on the closed slab with Assumption B, the Hilbert dissipation bound C₁/√T and the
  curvature lower bound C₂|log T|/T, there is a jointly measurable L² field Z with these properties:
  - it is the a.s. lower-cutoff limit of the direct kernel integral over (0, T/2];
  - on one a.s. event, it equals the propagation of every tested midpoint distribution for every
    propagation exponent κ′ ∈ (0, 2];
  - it satisfies E⟨F_B(T), [Z, Z]⟩ ≤ −b|log T|^{1+η}/T, with b, η and T₀ chosen before the data.

  This completes the six-job decay split. Whether it gets a source-facing anchor is an author
  question for the statement review.
- `Global/ModifiedIterationTerms.lean`: `modifiedTermsFrom_internal_thm` (J0c), the measurable
  selections:
  - the actual first-group terms Ĩ⁽¹⁾ at `G (j+1)`;
  - the forecast rows Ĩ⁽¹⁾⋆, factored through the partial history `H j`, the delayed connection
    window and the whole Higgs window.

[Proof audits](audits/2026-11-26-proof-audits-wave70.md)

### 2026-11-26 — wave 69: #98 scheme vocabulary, the modified chain, the bracket-trace comparison (internal)

- **Shared vocabulary of the modified scheme** (`Global/ModifiedIteration.lean`,
  `namespace YangMillsGlobal.Modified`). It defines `defn:time_steps_mod` (L14134–14258) and
  `defn:star_objects_mod` (L14601–14641) as data structures and construction laws:
  - `ModifiedData`, `ModifiedRun`, `OrdinaryMapData`, `ModifiedMapData`, `RunData`,
    `PartialData`, `TermData`, `IsModifiedRun`;
  - the four construction propositions J0a–J0d;
  - the packet wrapper `WithModifiedRun`;
  - small clock, crossing and energy lemmas.

  History:
  - It merges the two scans' drafts.
  - Two independent reviews: READY WITH FIXES, all eight fixes applied, and an audit: PASS once
    one line was fixed.
  - The lead fixed that line: in `ModifiedConstructionFrom`, δ ranges over (0, 1], the range of
    the uniform preparation provider, and `Krough` is chosen before ε.
  - The initial state uses ⌈L̃₀⌉ (R-058). `Cchange` is one common coefficient chosen before δ.
- `Global/ModifiedIterationChain.lean`: `modifiedChainFrom_internal_thm` (J0b). It builds the
  stopped chain with the ordinary duration and the modified next map, lifts both Wiener events at
  each stop, keeps the actual and planned midpoints distinct, and constructs the partial-history
  forecast.
- `Stochastic/NearYMWholeSlabComparison.lean` (decay plan job 5): `nearYMWholeSlab_bracketTrace` (the
  signed terminal bracket expectation in Itô-isometry form) and
  `nearYMWholeSlab_bracketTrace_compare` (the R-054 comparison of the whole-window and
  short-window traces, L12972–13025).

[Proof audits](audits/2026-11-26-proof-audits-wave69.md)

### 2026-11-26 — wave 68: #98 three more decay components (internal)

Three more components of the full-slab near-YM decay estimate (decay plan jobs 2, 3 and 6a; plan
review READY WITH FIXES):
- `Stochastic/NearYMWholeSlabWindow.lean`: `nearYMWholeSlab_exists_window`, the absolute-time
  short-window selection with R-054's ordering (L12850–12873). Its output matches the hypotheses
  of the landed short-window estimate literally.
- `Stochastic/NearYMWholeSlabSemisimple.lean`: `nearYMWholeSlab_adCurvature_lower`, the central
  exclusion and the semisimple L¹ lower bound (`le:semisimple_part`, L13025–13068), via the
  covariant Nash inequality.
- `Stochastic/NearYMWholeSlabScalar.lean`: `nearYMWholeSlab_jensen_sq_exp` (Jensen with the actual
  torus volume, which the display at L13088 omits) and `nearYMWholeSlab_scalar_asymptotics`.

[Proof audits](audits/2026-11-26-proof-audits-wave68.md)

### 2026-11-26 — wave 67: #98 lollipop difference and the first decay components (internal)

- `Stochastic/LollipopDifference.lean`: `lollipopDifference_internal` (`le:lollipop_difference`,
  L13102ff.). The stochastic convolution of the gauge-rotated rough-background kernel minus the
  smooth kernel over (0, T/2] is a jointly measurable a.s. limit, with the source's L² bound. Its
  #98 use at L14805 still needs the conditional version, with the law of Ad_g̃ ξ given 𝓕_{t_m}.
- Full-slab decay estimate (`main:prop-YM-connection-decay-mechanism`, now owned by #98 as internal
  work). An inventory and a six-job split (decay plan) are in the lead session's scratchpad. This
  wave lands two components:
  - `Stochastic/NearYMWholeSlabCurvatureJets.lean`: the shared dissipation norm
    `nearYMWholeSlab_dissipation` (L2209) and `nearYMWholeSlab_curvatureDerivativeJets`
    (positive-time smoothing of the curvature derivative, L12854–12873);
  - `Stochastic/NearYMWholeSlabComposition.lean`: `nearYMWholeSlab_midpointPropagation_eq`. The
    propagation of the tested midpoint distribution equals the direct same-noise kernel field at
    every spatial point on one a.s. event (L12983, L14787–14798). This is the composition bridge
    the plan review asked for.

[Proof audits](audits/2026-11-26-proof-audits-wave67.md)

### 2026-11-26 — wave 66: #98 first wave (internal)

- **#98 claimed for Bjoern.** Two research scans (L14119–14745, L14746–15344) and an independent
  review of both plans: READY WITH FIXES; the shared scheme interface is being merged. Author
  decision R-058: the modified scheme starts from ⌈L̃₀⌉ (finding F-§11-initial-level).
- `Global/UniformMomentBounds.lean`:
  - `inverseMoment_layerCake_internal` (conditional layer cake for the strict lifetime tail at a
    random planned horizon, L14335–14362; its tail hypothesis is the last clause of the frozen
    `LifetimeAtConclusion`);
  - `inverseTail_moments_internal` (full and shortened-only inverse moments, with `condMoment`);
  - `inverseCap_internal` (the inverse cap is at most 2/ε·E + δ⁻¹ + ε⁻¹ + L, L14363–14393).
- `Global/OneStepEstimates.lean`: `transferJet_internal` (the completed positive-lag jet of the
  midpoint transfer from the running test, L14394–14448) and `transferCurvatureIdentity_internal`
  (the exact six-term expansion of ‖F_{C+v}‖², L14490–14526).
- `Global/ModifiedLinearWindows.lean`: `transferIdentity_internal` (the cutoff-limit convolution
  splits at a positive midpoint into the propagated first half and the restarted second half,
  L14169–14258). The reviewed draft assumed only a YM flow on (0, T]; a worker counterexample on
  𝔰𝔬(3) (a spatially constant flow whose propagation grows like √(t/s)) showed that the noise
  window near time zero is then uncontrolled, so the statement assumes the initial-class property
  `IsInitialClassFlow`, which the ordinary preparation carries.
- `YMFlow/RoughBackgroundSameWitnessCurvature.lean`: `sameWitnessCurvature_internal`
  (‖F_B − Ad_g F_{B⁺}‖_∞ ≲ K t^{−κ/2}(t^{−1/2}+1) on the same frozen `RoughAdmissibleWitness`,
  from the proof of `le:pertrubted_YMHF_curvature`; used at L14820–14823 and L15277).

[Proof audits](audits/2026-11-26-proof-audits-wave66.md)

### 2026-11-26 — freeze and seal #100: C1 and C8 (A-037); #100 complete, #97 closed

- **Two theorem anchors under `Frozen/Section11/`, SEALED at once** (A-037):
  - `tau_smallness` (C1, `le:tau_smallness`);
  - `close_YM_connection` (C8, `le:close_YM_connection`).

  Each statement is the body of its landed internal definition, including `0 ≤ γ₁` in C8.
  The providers under `Proofs/Section11/` apply `tau_smallness_internal_thm` and
  `close_YM_connection_internal_thm`.
- **C5 stays internal** by author decision (`exists_measurable_ordinaryRestartChain`). This
  completes the source-facing statements of #100.
- **Record fix.** The A-036 file-set hash is corrected to the landed files. The `RestartState`
  instance was named during that landing.
- **#97 closed** with its internal results, by author decision.

[Freeze and seal audit](audits/2026-11-26-freeze-seal-100-c1c8.md)

### 2026-11-26 — freeze and seal #100: C2, C3 and the C3–C7 packet (A-036)

- **58 anchors under `Frozen/Section11/`, all SEALED at once** (A-036, implementing R-055, R-056,
  R-057). Three are theorems:
  - `tauTailAt` (C3: `defn:tau_L`, `le:tau_tail_bound`);
  - `ordinaryRestartAt` (the C3–C7 packet, L13451–13965);
  - `heatFlowNormSolNorm` (C2: `le:heat_flow_norm_sol_norm`).
- **Providers** under `Proofs/Section11/` apply the landed internal theorems
  `tauTailAt_internal_thm`, `ordinaryRestartAtWeak_internal_thm` and
  `heat_flow_norm_sol_norm_internal`.
- **Definitions.** There are 55: the statement bodies, the new packet vocabulary, and the
  supporting definitions moved unchanged from `Global/` and `Noise/StoppedWiener`, under the
  A-034/R-046 precedent. The changes from the landed text are all approved:
  - the renames of the internal clause names to the candidate names;
  - option A in the last clause of `PreparedSlabBounds` (R-055);
  - the σ-finiteness conjuncts in `SignedConditionalBound` and `LifetimeAtConclusion` (R-056);
  - `@[expose]` on the `RestartState` instance.
- **Internal refactor.** The 28 `Global/`/`Noise/` modules now import the frozen definitions.
  - The false exact `PreparedSlabBounds` and `ordinaryStepEstimatesAt_internal` are deleted.
  - `lifetimeAtConclusion_of_version_internal` gains `[IsFiniteMeasure P]`; its only caller has a
    probability measure.
- **Findings.** F-§11-slab-constant is AUTHOR_RULED (R-055). F-§11-dyadic-smooth (R-057) is new.
- **Not frozen:**
  - C1 and C8 are proved internally and their statement review is done, so the next author
    approval is pending;
  - C5, the ordinary chain, stays internal (`exists_measurable_ordinaryRestartChain`), as the
    statement review recommends.

[Freeze and seal audits](audits/2026-11-26-freeze-seal-100.md)

### 2026-11-26 — wave 65: #100 C5 interface and the unconditional option-A packet (internal)

- **C5 interface.** `ordinaryCloseAndSelect_internal_thm` (new `Global/OrdinaryCloseAndSelect.lean`
  through `…Five.lean`). For the prepared data it gives concrete measurable, causal restart maps:
  duration, path and next state. On a measurable full-Wiener event they give
  - the duration as the ordinary lifetime, with certification and the linear facts;
  - a closed step, and the endpoint split with its least admissible index.
- **Packet.** `ordinaryRestartAtWeak_internal_thm` (new `Global/OrdinaryPacketWeak.lean`). The
  source-facing packet `ordinaryRestartAt_candidates` holds in Lean, verbatim except for the
  option-A C6 clause (`PreparedSlabBoundsWeak`). This is evidence for the author review; nothing
  is frozen.

[Proof audits](audits/2026-11-26-proof-audits-wave65.md)

### 2026-11-26 — wave 64: #100 provability check of the stopping-time packet (internal, conditional on C5)

- `ordinaryRestartAtWeak_of_closeAndSelect_internal` (new `Global/OrdinaryPacketCheck.lean`). The
  source-facing packet candidate `ordinaryRestartAt_candidates` is copied token for token, except
  that its C6 clause uses `PreparedSlabBoundsWeak` (option A of F-§11-slab-constant).
  - It is proved from the C5 interface contract, with the candidate's exact quantifier order.
  - The C6 constant is uniform in δ and ρ.
  - One restart map family serves all clauses.
  This is evidence for the author review; nothing is frozen.

[Proof audits](audits/2026-11-26-proof-audits-wave64.md)

### 2026-11-26 — wave 63: #100 stopped clauses of the C3–C7 packet (internal, conditional on the C5 interface)

- **C4.** `remainderAt_of_closeAndSelect_internal` (new `Global/OrdinaryPacketC4C6.lean`). The packet
  clause `remainderAt` is copied verbatim and proved for every `M` satisfying the C5 interface
  conclusion.
- **C6.** The exact clause `ordinaryStepEstimatesAt` is false, because its first conjunct is the
  exact slab bound (F-§11-slab-constant). The option-A variant `ordinaryStepEstimatesAtWeak` is
  proved (`ordinaryStepEstimatesAtWeak_of_closeAndSelect_internal`).
- **C7 and endpoint.** `expectationOneStepAt_of_closeAndSelect_internal` (reading A of the signed
  conditional expectation) and `RestartEndpointAt_of_closeAndSelect_internal` (new
  `Global/OrdinaryPacketC7.lean`).
- These are conditional internal helpers. They become unconditional once the C5 interface
  `ordinaryCloseAndSelect_internal_thm` lands (in progress).

[Proof audits](audits/2026-11-26-proof-audits-wave63.md)

### 2026-11-26 — wave 62: #100 C7 forecast majorant (internal)

- **C7.** `ordinaryForecastMajorant_internal_thm` and `ordinaryForecastMomentControls_internal_thm`
  (new `Global/OrdinaryForecastMajorant.lean` through `…Five.lean`). This is the fixed-history
  `ForecastRowsBound` with mean ≤ `Cchange / τ★★` (TeX `pr:expectation_one_step`,
  L13958–14040). `Cchange` is chosen before δ, the law, the cap and the history.
- **Side results.**
  - `roughJumpForecastSquare_uniform_internal_thm`: the rough-jump bound in packet order. The C₀
    threshold depends only on S.
  - `selectPreparationForIteration_uniform_internal_thm`: the weak preparation selection with
    Krough before ε. H7 fixes the witness constant first.

[Proof audits](audits/2026-11-26-proof-audits-wave62.md)

### 2026-11-26 — wave 61: #100 C3 at a random stopped state, C6 core, C3 candidate check (internal)

- **C3.** `universalLifetimeAtSmallCap_internal_thm` and `ordinaryJointCheckpoints_internal_thm`
  (new `Global/OrdinaryLifetimeAt.lean`, `…Two.lean`, `…Three.lean`). They give the conditional
  lower tail (strong-Markov form of `le:tau_tail_bound`), positivity, certification at the
  supremum, and the absolute stopping property of the raw lifetime at a random stopped state. A
  jointly measurable full-Wiener checkpoint event carries pathwise identifications.
- **C6 core.** `restartEnergyAndReplacement_internal_thm` (new `Global/OrdinaryStepEnergy.lean`,
  `…Two.lean`). It gives the mid-step energy inequality and the absolute replacement (TeX
  L13801–13850), under the packet prefix with the weak slab bounds. The sealed §5 provider is
  applied at exponent 2a, which absorbs the √(2π) of F-§11-slab-constant (option A).
- **C3 candidate check.** `tauTailAt_internal_thm` (new `Global/OrdinaryTauTailCheck.lean`): the
  source-facing candidate `tauTailAt_candidate`, copied verbatim, is provable. This is evidence
  for the author review; the candidate itself is not frozen.

[Proof audits](audits/2026-11-26-proof-audits-wave61.md)

### 2026-11-26 — wave 60: #100 C7 rough-jump input and forecast rows (internal)

- **C7 quantitative input.** `roughJumpForecastSquare_internal_thm` and
  `ordinaryForecastDeterministicBounds_internal_thm` (new `Global/OrdinaryRoughJump.lean` through
  `…Seven.lean`). They give the integrated rough-to-smooth jump bound of TeX L13989–13993, with
  lag power −3/8−2κ, and the budgets L13997–13999. Only standing parameter ranges are needed. See
  F-§10-rough-jump-power for the §10 exponent.
- **C7 support.** `jointForecastWindowRows_internal_thm` (new `Global/OrdinaryForecastRows.lean`):
  jointly measurable forecast rows identified on one full-Wiener event. The research contract was
  false for a non-integrable forecast Higgs field (Lean-verified counterexample), so the proved
  version assumes smoothness of that field.

[Proof audits](audits/2026-11-26-proof-audits-wave60.md)

### 2026-11-26 — wave 59: #100 C6 incoming basic bounds (internal)

- **C6 support.** `ordinaryAdjacentBasic_internal_thm` (new `Global/OrdinaryAdjacentBasic.lean`):
  the ordinary incoming basic bounds (TeX `le:iteration_basic_bounds`, L13719–13752) for the
  second slab, from the first accepted step, both preparations and the order-zero remainder.
  - Stated under the packet prefix (χ first, then the eventual C₀, γ₀, a, ϰ, then ∃ ε₀). The
    fixed-parameter research contract is false (counterexample at a = 1/50, ϰ = 1/1024).
  - It takes the weak slab bounds; the √(2π) clause is never used.

[Proof audits](audits/2026-11-26-proof-audits-wave59.md)

### 2026-11-26 — wave 58: #100 C7 measurable iteration terms (internal)

- **C7 support.** `measurableOrdinaryIterationTerms_internal_thm` (new
  `Global/OrdinaryIterationTerms.lean`, `…Two.lean`). It gives an a.e.-measurable observable at
  the random restart times, equal to `iterationTerms` for every valid transfer row; rows exist
  a.s.
  - The research contract was false twice, both times with Lean-verified counterexamples. It is
    repaired with the standing Wiener hypothesis and an a.s. `IsYMFlowOn` premise for the second
    slab's smooth background (implied by `IsPrepared`), plus `κ < 1/2`.

[Proof audits](audits/2026-11-26-proof-audits-wave58.md)

### 2026-11-26 — wave 57: #100 H13 concrete, the measurable causal certificate (internal)

- **H13 concrete.** `exists_measurable_causal_ordinaryCertificate_internal` and
  `exists_measurable_causal_ordinarySize_internal` (new
  `Global/OrdinaryCertificateMeasurability.lean`, `…MeasurabilityTwo.lean`, `…Size.lean`,
  `…SizeTwo.lean`).
  - Measurable causal reconstructions of every certificate norm: the linear tests, the enhanced
    data size from bands, quadratic Duhamel blocks, derivative and paracontrolled fields, and
    Wick powers.
  - The rational sections `G q`, and a measurable causal lifetime with `D =ᵐ ordinaryLifetime`.
  - Adaptedness and the stopping-time property (H4's `hadapted`; F-§11-stop resolved).

[Proof audits](audits/2026-11-26-proof-audits-wave57.md)

### 2026-11-26 — wave 56: #100 packet vocabulary, weak preparation selection, C7 signed forecast (internal)

- **Vocabulary.** New `Global/OrdinaryPacketVocabulary.lean`: the reviewed vocabulary of the
  C3–C7 stopping-time packet, verbatim from the research draft, definitions only. The packet
  statements themselves await author approval.
- **Preparation selection.** `selectPreparationForIteration_weak_internal_thm` (new
  `Global/OrdinaryPreparationSelection.lean`). The requested exact version is false (finding
  F-§11-slab-constant); the proved version carries `√(2π)·T^{−a}` in one clause.
- **C7 support.** `signedRestartForecast_internal_thm` (new
  `Global/OrdinarySignedForecast.lean`): the generalized conditional-expectation bound from a
  fresh-law forecast, for any sub-σ-algebra, including #98's mixed history.

[Proof audits](audits/2026-11-26-proof-audits-wave56.md)

### 2026-11-26 — wave 55: #100 H12 forecast, C4 support (internal)

- **H12, deterministic half.** `measurableSmoothForecast_internal_thm` (new
  `Global/OrdinaryForecast.lean`). It gives the measurable smooth forecast, index L★, cap τ★★
  and decrease Dec★ (TeX `defn:star_objects`, L13911–13949; R-052). It assumes the source's
  `4 < γ₁`: without it the energy can be ⊤ and the least-index clause fails.
- **C4 support.**
  - `pathwiseLinearFacts_allHorizons_internal_thm` (new `Global/OrdinaryPathwiseFacts.lean`):
    one a.s. event giving H8's linear facts at every horizon up to the cap.
  - `closedRestart_eqOn_internal_thm` and `closedStepRemaindersAtThreshold_internal_thm` (new
    `Global/OrdinaryRemainderUniform.lean`): identification of closed steps, and the C4 core
    with a common ε ceiling and one step for all β.

[Proof audits](audits/2026-11-26-proof-audits-wave55.md)

### 2026-11-26 — wave 54: #100 H6, C4 core, C3 core (internal)

- **H6.** `normalized_rough_restart_moments_internal_thm` (new
  `Global/RoughRestartMoments.lean` and `Global/RoughRestartMomentsBox.lean`). It gives the
  uniform rough-start moments of the running linear tests. The constants come before the
  probability space: the joint law of the tested Wiener rows is the same for every cylindrical
  Wiener process.
- **C4 core.** `closedStep_remainderBounds_internal_thm` (new `Global/OrdinaryRemainder.lean`).
  It gives pathwise `RemainderBounds` for the closed step of H8 at the actual admissible cap
  (TeX L13525–13541).
- **C3 core.** `ordinaryLifetimeFixedInputTail_internal_thm` (new
  `Global/OrdinaryLifetimeTail.lean`): P(τ < K⁻¹) ≤ c⁻¹ exp(−c K^{λ₁}) for a fixed
  preparation (TeX L13468–13475). The cutoff quantifier comes first, because the sealed #106
  exports choose their thresholds per cutoff.

[Proof audits](audits/2026-11-26-proof-audits-wave54.md)

### 2026-11-26 — wave 53: #100 H7 assembly, H4 closure, H8 (internal)

- **H7 complete.** `measurable_deterministic_preparation_internal_thm` (new
  `Global/MeasurableOrdinaryPreparation.lean`). It gives a jointly measurable preparation
  `d`, `Bext` at the exact admissible cap for a measurable admissible state family, with
  `IsPrepared`, the initial-class continuation to twice the cap, and the loss bound.
- **H4 closure.** `certifiedAt_mono_and_closed_internal_thm` and
  `linearTests_tendsto_left_internal` (new `Global/OrdinaryCertificateClosure.lean`). The
  reviewed statement was false without `IsInitialClassFlow … (2 * cap) … Bext`
  (counterexample in F-§11-stop). The proved version adds that hypothesis, `cap ≤ 1/128`, and
  a finite-size bound in the Cauchy-only alternative.
- **H8.** `exists_closedOrdinaryStep_of_certificate_internal_thm` (new
  `Global/OrdinaryClosedStep.lean`), via the sealed `localPropMain` at the accepted duration.

[Proof audits](audits/2026-11-26-proof-audits-wave53.md)

### 2026-11-26 — wave 52: #100 H7 pieces, C2 candidate, H5, H13 (internal)

- **H7 restart and terminal gauge.** `measurable_terminalRoughBackground_internal`, in the new
  `Global/MeasurableRoughRestart.lean` and `Global/MeasurableTerminalGauge.lean`. It gives a
  jointly measurable rough background, linear comparison and terminal gauge on one admissible
  witness, with a measurable smooth extension to twice the cap.
- **H7 deterministic pair.** `measurable_deterministicSystem_internal`, in the new
  `Global/MeasurableDeterministicPair{,Graph}.lean`. The proof is a Lusin–Souslin graph argument
  with sealed uniqueness.
- **C2 (candidate).** `heat_flow_norm_sol_norm_internal` proves
  `heat_flow_norm_sol_norm_candidate` over the full range `2δ_loss ≤ β < ν ≤ 1`, with the
  𝔤-valued connection clause (new `Global/OrdinaryDyadicProjection.lean`; TeX L13557–13569).
- **H5.** `measurable_closed_restartResponse_internal_thm` (new
  `Global/OrdinaryRestartResponse.lean`). The review-corrected statement was false for arbitrary
  paths, so the lead accepted two path conditions (distribution-valued and time-continuous),
  which every cylindrical Wiener sample satisfies.
- **H13.** `measurable_causal_closedStep_internal_thm` (new
  `Global/OrdinaryRestartCausalKernel.lean`).
- **Vocabulary.** `Split` and `IsPrepared`, verbatim from the reviewed plan (new
  `Global/OrdinaryPreparation.lean`).

[Proof audits](audits/2026-11-26-proof-audits-wave52.md)

### 2026-11-25 — wave 51: #100 measurable kernels and H4 ordinary certificate (internal)

- **Kernels.** `measurable_preparationKernels_internal` (new `Global/MeasurableKernels.lean`).
  For a measurable family of YM backgrounds, the curvature, one-form and Higgs covariant heat
  kernels can be chosen jointly measurable. The proof is a Lusin–Souslin graph argument on the
  lifted mild paths, with mild-path uniqueness.
- **H4.** New `Global/OrdinaryCertificate.lean`:
  - the vocabulary `explicitLocalEvent` and `certifiedAt`;
  - `certifiedAt_downward_of_data_restrict_internal`, with removed blocks vanishing by lag
    support;
  - `windowSup_sizeAt_eq_of_data_restrict_internal`;
  - `ordinaryLifetime_attained_of_cap_internal_thm`, with dyadic-boundary handling and Fatou;
  - `ordinaryLifetime_isStoppingTime_of_data_restrict_internal`.

  This addresses F-§11-stop in substance. Two internal conditionals (`hTestLim`, `hadapted`)
  remain to be discharged.

[Proof audits](audits/2026-11-25-proof-audits-wave51.md)

### 2026-11-25 — wave 50: #100 H7 threading and identification (internal)

- **Threading.** Companions of the curvature-bounds and prescribed-horizon theorems carry the
  first-exit flat certificate, plus the represented trace W, for the same perturbation.
  - The companions are
    `YMHSetting.exists_rough_yangMills_with_curvature_bounds_on_prescribed_horizon_with_flatMildJet_internal`
    and `YMHSetting.exists_rough_yangMills_on_admissible_horizon_with_gauge_velocity_and_flatMildJet_internal`.
  - The files are `YMFlow/RoughBackgroundCurvatureBounds.lean` and
    `YMFlow/RoughBackgroundPrescribedHorizon.lean`.
  - All 18 existing statements in these files are unchanged; the originals now project from the
    companions.
- **Identification** (new `Global/MeasurableRoughIdentification.lean`):
  - `backgroundRoughFlatMild_eqOn_internal`: short-slab contraction plus continuation.
  - `backgroundClassical_eqOn_positiveSlab_internal`: positive-time uniqueness via the landed
    restart theorem.
  - `exists_measurable_backgroundDeturck_roughMild_identified_internal`: the measurable slab
    solution equals the first-exit witness on the measurable slab. It carries the witness's
    value, gradient and Hessian bounds, its `2Kv` bounds, its trace and its remainder formula.

[Proof audits](audits/2026-11-25-proof-audits-wave50.md)

### 2026-11-25 — wave 49: #100 measurable preparation H7, first pieces (internal)

These are internal steps toward the measurable deterministic preparation (F-§11-prep). The route
was reviewed and passed an identification gate.
- **Groundwork** (`Global/OrdinaryRestartMeasurability.lean`):
  - `exists_measurable_picard_fixedPoint_internal`, the measurable Picard fixed point with
    uniqueness;
  - `measurable_slabMildPath_of_lipschitz_internal`, the parametric slab mild path;
  - measurability of the first crossing, of `timeScale1` and `timeScale2`, and of `capOf`.
- **Measurable smooth YM flow** (`Global/MeasurableSmoothFlow.lean`):
  - `measurable_smoothYMFlow_internal`, by a Lusin–Souslin graph argument with sealed uniqueness;
  - `measurable_timeScale2_of_smooth_family_internal`.
- **Measurable initial rough slab** (`Global/MeasurableRoughSlab.lean`):
  - `measurable_roughFlatMild_internal`, with the slab length the least absolute dyadic that
    passes the tests;
  - `exists_measurable_backgroundDeturck_roughMild_internal`, for the actual background DeTurck
    force.
- **First-exit flat history** (`YMFlow/RoughBackgroundJetRecurrence.lean`):
  - `HasBackgroundRoughFlatMildJet_internal`;
  - `runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal`, which
    returns the same flat mild history alongside the existing outputs. The existing theorem
    is now its projection; its statement is unchanged.

[Proof audits](audits/2026-11-25-proof-audits-wave49.md)

### 2026-11-25 — wave 48: #100 first wave and #97 wave 2 (internal)

- **#100** (`Global/`):
  - `timeScale2_firstCrossing_internal` (first crossing and lower bound, L13284–13299),
    `ordinary_higgs_replacement_young_internal` (L13889–13904),
    `ordinary_endpoint_scale_internal` (L13747–13769), `capOf` (T^{(L)}, L13387), and
    `close_YM_connection_internal` (near-YM scale and endpoint curvature, L14055–14090). These are
    in `Admissibility.lean`.
  - `condExp_signed_forecast_internal` (`OrdinaryRestart.lean`, L14022–14028).
  - `measurable_leastRestartIndex_internal` (`MeasurableRestartState.lean`, L13671–13678).
  - `certifiedLifetime_attained_of_isClosed_internal` (`LifetimeBounds.lean`, L13452–13461).
  - `tau_smallness_internal` (new `OrdinarySmoothSmallness.lean`, L13302–13311).
- **#97** (`Prelim/`):
  - `exists_covariantGNSConstant` (gauge-covariant GNS, L3420–3426, in `CovariantSobolev.lean`);
  - `integral_inner_covariantCurl_eq_codiff` (L2842–2847, in `GeometricIdentities.lean`);
  - `Proofs.exists_classical_flatHeat_endpoint`, `Proofs.flatHeat_energy_decrease_eq_gradient`
    and `Proofs.exists_flatHeat_subsolution_endpoint_of_decrease` (L3430–3483, in
    `DiamagneticComparison.lean`).
- **New FINDINGS entries:** F-§11-log (typo), F-§11-prep (measurable preparation, OPEN) and
  F-§11-stop (stopping-time property, OPEN).

[Proof audits](audits/2026-11-25-proof-audits-wave48.md)

### 2026-11-25 — #97 wave 1: Hessian identities, curvature endpoint, covariant Nash (internal)

- `two_mul_integral_inner_curvature_bracket_eq` (`Prelim/GeometricIdentities.lean`) gives the two
  signed covariant Hessian identities of TeX L2859–2871 on 𝕋². #100 and #98 consume them. A
  source-facing anchor will be proposed separately for statement review.
- `Proofs.exists_curvature_endpoint_of_energy_decrease` (`Prelim/DiamagneticComparison.lean`)
  gives the squared form of L3481 for |F₀₁(B)| on a translated slab, with the energy drop
  (K = 312/(2π)²).
- `exists_covariantNashConstant` (new `Prelim/CovariantSobolev.lean`) gives
  ‖φ‖₂ ≲ ‖φ‖₁ + ‖φ‖₁^{1/2}‖∇_Bφ‖₂^{1/2} for skew actions. This is the GN/Nash step at
  L13063–13066.

[Proof audits](audits/2026-11-25-proof-audits-97-wave1.md)

### 2026-11-25 — local well-posedness sealed (A-029); wave 47: the end of the #106 size tail

- **Seal.** `covariant_local_wellposedness_v1` (`main:thm-covariant-local`, L1795–1814) is
  SEALED. Its provider `Proofs/Main/CovariantLocalWellposedness.lean` applies
  `Proofs.covariant_local_wellposedness_internal` (`LocalTheory/LocalAssemblyProviderTwo.lean`),
  which proves the frozen statement verbatim. Only two anchors remain `DRAFT_SORRY`:
  `global_soft_v1` and `global_hard_v1`.
- **#105 conditional provider.** `Proofs.covariant_local_wellposedness_of_enhancementEvent`
  (`LocalTheory/LocalAssemblyProvider.lean`) assembles the result from the #106 event:
  - it fixes one cutoff χ and builds the `Inputs` record from the frozen kernels;
  - it proves admissibility from the frozen loss smallness;
  - it intersects the event with the a.s. linear facts;
  - it applies the sealed `localPropMain`, recovers each cutoff solution, and transfers the
    closed convergence through `isSYMHLimitOn_of_canonicalFamily`.
- **#106 Job 13.** `Proofs.CutoffEnhancement.cutoffDerivativeContraction23_control`
  (`Stochastic/CutoffDerivativeLastContraction{Rows,,Two,Three,Four}.lean`) controls the
  subtracted contraction (23).
- **#106 Job 16, conditional.** `exists_cutoffEnhancedData_event_of_tail`
  (`Stochastic/CutoffEnhancedDataEvent.lean`) builds the measurable full-measure event and the
  high-probability size sublevel from the Job 15 tail.
- **Fixed theorems of Jobs 14, 15 and 16.** These are one-line applications:
  `cutoffDerivativeEntries_control`, `cutoffEnhancedData_size_tail_and_cauchy` and
  `exists_cutoffEnhancedData_event` (`Stochastic/CutoffDerivativeEntriesTwo.lean`,
  `CutoffEnhancedDataTailTwo.lean`, `CutoffEnhancedDataEventTwo.lean`). Each statement is
  the plan text verbatim.

[Proof audits](audits/2026-11-25-proof-audits-wave47.md) · [Seal audit](audits/2026-11-25-seal-covariant-local-wellposedness-105.md)

### 2026-11-25 — wave 46: #106 Jobs 9 and 10b; conditional assemblies of Jobs 14 and 15 (internal)

- **Job 9.** `Proofs.CutoffEnhancement.cutoffQuadraticSolNorms_control`
  (`Stochastic/CutoffQuadraticSolNorm{,Two,Three}.lean`, `CutoffQuadraticFieldsAssembly.lean`)
  gives `Control` of the three quadratic Duhamel fields in `solNorm … (1 − 2κ) 0` at chaos
  degree 2. The mean enters through `cutoffQuadraticWeightedMean_bound`.
- **Job 10b.** `Proofs.CutoffEnhancement.cutoffParacontrolled_control`
  (`Stochastic/CutoffParacontrolledTensor{,Two,Three}.lean`) gives `Control` of the
  paracontrolled tensors in `timeNorm (−θ)` at degree 2, with the mean from Job 10a.
- **Job 14, conditional.** `cutoffDerivativeEntries_control_of_contraction23`
  (`Stochastic/CutoffDerivativeEntries.lean`) gives the six frozen derivative entries. Its only
  extra hypothesis is the fixed Job 13 conclusion, verbatim.
- **Job 15, conditional.** `cutoffEnhancedData_size_tail_and_cauchy_of_components`
  (`Stochastic/CutoffEnhancedDataTail.lean`) gives the Gaussian size tail and the two-cutoff
  distance limit of the frozen enhanced data. Its only extra hypotheses are the fixed Job 9 and
  Job 14 conclusions, verbatim. All eight frozen size terms are covered.

These conditional helpers are internal and are not reported as the fixed theorems.

[Proof audits](audits/2026-11-25-proof-audits-wave46.md)

### 2026-11-25 — wave 45: #106 Jobs 8 and 12, and the weighted quadratic mean (internal)

- **Job 8.** `Proofs.CutoffEnhancement.cutoffPowerThree_control`
  (`Stochastic/CutoffPowerThree{,Two}.lean`) gives `Control` of the renormalized cubic power in
  `timeNorm (−3κ/2)` at chaos degree 3. The frozen power splits exactly into a centered
  third-chaos cubic and three variance-defect insertions. The varying defect multiplier is
  telescoped through Job 5, at the cost of one log T, which T^{−λ₁/2} absorbs.
- **Job 12.** `Proofs.CutoffEnhancement.cutoffDerivativeContractions12and13_control`
  (`Stochastic/CutoffDerivativeCrossContractionRows.lean`,
  `CutoffDerivativeFirstContractions{,Two,Three,Four,Five,Six}.lean`) gives `Control` of the
  slot contractions (12) and (13) at degree 1 and the cubic scale.
- **Weighted mean.** `Proofs.CutoffEnhancement.cutoffQuadraticWeightedMean_bound`
  (`Stochastic/CutoffQuadraticWeightedMean.lean`, with `CutoffQuadraticMean.lean`) is the
  logarithmic weighted bound of TeX L11248–11256 together with its regulator-free limit. Jobs 9
  and 12 use it.

[Proof audits](audits/2026-11-25-proof-audits-wave45.md)

### 2026-11-25 — wave 44: #106 Jobs 7 and 11 (internal)

- **Job 7.** `Proofs.CutoffEnhancement.cutoffPowerTwo_control` (`Stochastic/CutoffPowerTwo.lean`)
  gives `Control` of the renormalized quadratic power `powerTwo` in the negative temporal norm at
  chaos degree 2. Job 15 consumes it.
- **Job 11.** `Proofs.CutoffEnhancement.cutoffDerivativeWick_control`
  (`Stochastic/CutoffDerivativeWick{Rows,,Two,Three}.lean`) gives `Control` of the centered
  derivative cubic, minus its three slot contractions, at chaos degree 3. It uses the trace
  hypothesis of fix F3. Third-chaos membership is proved through the pairing identity. Job 14
  consumes it.
- **Job 9 helper.** `Stochastic/CutoffQuadraticWickJets.lean` (internal lemmas, imported by
  Job 11).

[Proof audits](audits/2026-11-25-proof-audits-wave44.md)

### 2026-11-25 — wave 43: #106 Job 10a, the paracontrolled mean defect (internal)

- `Proofs.CutoffEnhancement.cutoffParaMeanDefect_rate`
  (`Stochastic/CutoffPara{CovariantRows,MeanDefect,MeanDefectTwo,MeanDefectThree,MeanDefectFour,
  MeanDefectRate}.lean`). The renormalized paracontrolled mean defects are jointly measurable and
  bounded by C·T^{−3δ} in `L^{8/κ}_t L^∞_x`. They converge to a measurable limit with rate
  exponent κ/8 (plan §10a with audit fix F1). Jobs 10b and 13 consume it.

[Proof audits](audits/2026-11-25-proof-audits-wave43.md)

### 2026-11-25 — wave 42: #106 Job 6, the renormalized covariance defect (internal)

- `Proofs.CutoffEnhancement.cutoffVarianceDefect_control` and
  `cutoffVarianceDefect_covariantRemainder_control`
  (`Stochastic/CutoffVariance{CovariantRows,Defect,DefectTwo}.lean`). They control the renormalized
  covariance defect E[L⊗L] − σ·cov of the actual cutoff sum in `L^{8/κ}_t L^∞_x`, with the bound
  C·T^{−2δ} and a two-cutoff rate. They also export the pointwise integrability and
  measurability that Jobs 7 and 8 use.

[Proof audits](audits/2026-11-25-proof-audits-wave42.md)

### 2026-11-25 — wave 41: #106 Jobs 4 and 5, the linear norm and the multipliers (internal)

- **Job 4.** `Proofs.CutoffEnhancement.cutoffLinearModSolNorm_control`
  (`Stochastic/CutoffLinear{JetMoments,ModSolNorm,ModSolNormTwo}.lean`). It is the full `Control` of
  the frozen linear component of `enhancedDataSize`: the moment of the cutoff supremum,
  measurability at every cutoff, and the a.s. two-cutoff limit. It is the first size component
  completed.
- **Job 5.** `Proofs.CutoffEnhancement.cutoffLinearMultiplier_bounds` and the varying-pair version
  (`Stochastic/CutoffLinearMultiplier.lean`): deterministic multipliers of the linear response in
  `L^{8/κ}_t L^∞_x`, at both temporal exponents needed by Jobs 8 and 13.

[Proof audits](audits/2026-11-25-proof-audits-wave41.md)

### 2026-11-25 — wave 40: #106 linear realizations and entry algebra; #105 assembly glue (internal)

- **#106, size-tail plan.**
  - Job 1: `Proofs.CutoffEnhancement.ae_cutoffLinearRealizations`
    (`Stochastic/CutoffEnhancementRealizations.lean`). It gives jointly measurable versions of every
    actual linear block on one full-measure event, the jets as Wiener rows, and integrability
    exports.
  - Jobs 2–3: `ae_cutoffLinearEquationsAndQuadraticIdentity` and `ae_cutoffSoftLimit`
    (`Stochastic/CutoffEnhancement{Classical,SoftLimit}.lean`). On one event for every cutoff they
    give the classical equations, both noise approximations, the quadratic identity, early support,
    and the soft linear limit.
  - Job 14a: `Stochastic/CutoffDerivativeEntryAlgebra.lean`. It proves the decomposition and
    counterterm identities of the six frozen derivative entries, with trace, equivariance and the
    Wick split. There is **no sign or factor discrepancy** with the TeX.
- **#105, final assembly.** J3 `Proofs.localAssembly_exists_closedRemainders`
  (`LocalTheory/LocalAssemblyRemainders.lean`). J4 `Proofs.ae_cutoffLinearSum_eq_pathwiseResponse` and
  `Proofs.ae_cutoffLinearSum_closed_negHolderLimit` (`Stochastic/CutoffLinearLimit.lean`). J5
  `Proofs.isSYMHEpsSol_of_guardedCutoff_with_closedRemainder` (`LocalTheory/LocalCutoffRecovery.lean`).
  All six glue jobs are now landed.

[Proof audits](audits/2026-11-25-proof-audits-wave40.md)

### 2026-11-25 — wave 39: #106 enhancement interface and third chaos; #105 assembly glue (internal)

- **#106, size tail and Cauchy bound.** A 17-job plan exists (a research scan, then an independent
  review: READY WITH FIXES). Landed so far:
  - the shared interface `Stochastic/CutoffEnhancementDefs.lean`: `Inputs`, `Admissible` (source
    data only), `UniformBound`, `Moment`, `Control` (with per-cutoff measurability) and the defect
    and contraction objects;
  - the abstract tail lemma `Stochastic/CutoffEnhancedDataTailAbstract.lean`: a Gaussian tail for
    roots of finite sums of controlled components, and a.s. Cauchy convergence;
  - the third-chaos bound `Stochastic/CylindricalThirdChaosBounds.lean`:
    ‖U‖_p ≤ 192 p^{3/2} ‖U‖₂ on the closed span of cubic Wick products, closed under parameter
    integrals.
- **#105, final assembly of `covariant_local_wellposedness_v1`.** A research plan names six glue
  jobs and the provider. Landed: J1 `Proofs.localAssembly_detBlockSize_lt_top`, J2
  `Proofs.cutoffEnhancedAnsatz_vanishesEarly` and `Proofs.localAssembly_cappedLinear_eq`, and J6
  `Proofs.localAssembly_negHolder` (`LocalTheory/LocalAssembly{DetBlockFinite,NegHolder}.lean`,
  `LocalCutoffAnsatzSupport.lean`).

[Proof audits](audits/2026-11-25-proof-audits-wave39.md)

### 2026-11-25 — #103 §5.3 sealed; wave 38: the §5.3 assembly and the #106 linear equations

- **§5.3 sealed (A-035).** `deterministicIterationEnergy` and
  `deterministicIterationCurvatureDerivative` are SEALED. Their providers project the shared
  internal `Proofs.iterationStep_exists_witness_internal` (`Deterministic/IterationStep.lean`).
  - The witness is chosen once by the sealed `roughBackground_heat_comparison` at K = T^{−2a}.
  - `Proofs.iterationStep_bounds_internal` gives both bounds for every admissible witness.
  - It combines:
    - Job 2's path;
    - the energy assembly `Proofs.iterationEnergyBounds_of_path_internal`
      (`Deterministic/IterationEnergy.lean`);
    - the derivative bound `Proofs.iterationCurvatureDerivativeBound_of_path_internal`
      (`Deterministic/IterationCurvatureDerivative.lean`).
- **#106 (internal).** `Proofs.ae_cutoffLinearSum_classical_internal`
  (`Stochastic/CutoffLinearEquations.lean`). On one a.s. event, for every cutoff, the frozen linear
  input satisfies:
  - both `IsNoiseApprox` facts;
  - both classical heat equations, which are step 3b's premises;
  - early vanishing;
  - the continuity premise of the quadratic identity.

[Proof and seal audits](audits/2026-11-25-seal-section5-iteration-103.md)

### 2026-11-25 — wave 37: #106 almost-sure smooth limits; §5.3 mid1 and mid5 (internal)

- **#106.** `Proofs.ae_exists_smooth_limit_weightedNoisePathIntegral`
  (`Stochastic/CutoffPathwiseRegularity{,Two,Three,Four}.lean`). For a kernel with the composition
  identity and positive-gap bounds, and a smooth lag weight vanishing near 0, almost surely:
  - the truncated noise path integrals converge as the cutoff tends to 0;
  - every terminal jet converges uniformly on positive slabs;
  - the limit is smooth.
- **§5.3 mid1.** `Proofs.iteration_curvature_expansion_internal`
  (`Deterministic/IterationCurvatureExpansion.lean`), on the given path.
- **§5.3 mid5.** `Proofs.iteration_higgsPairing_transfer_internal` and the L⁴ contraction
  `Proofs.eLpNorm_four_referencePropagation_le_internal` (`Deterministic/IterationHiggsPairing.lean`),
  on the given path.

[Proof audits](audits/2026-11-25-proof-audits-wave37.md)

### 2026-11-25 — #103 §5.3 frozen (A-035, R-051); wave 36: first §5.3 steps and the #106 quadratic identity

- **Freeze (A-035).** Bjoern Bringmann approved the exact §5.3 text after a statement review and a
  pre-approval audit. Four anchors are added under `Frozen/Section5/`:
  - the two predicates `deterministicIterationEnergyBounds` and
    `deterministicIterationCurvatureDerivativeBound`, SEALED;
  - the theorems `deterministicIterationEnergy` (`pr:iteration_detarministic_bounds`) and
    `deterministicIterationCurvatureDerivative` (`le:D_BS_F_BS`, joint), `DRAFT_SORRY` with empty
    quarantined providers.

  Two findings are recorded: F-§5.3-dec and F-§5.3-crude.
- **§5.3 proof steps (internal).** In `Deterministic/`:
  - `IterationParameters.lean`: the scalar parameter bounds (Job 1a);
  - `IterationBackground.lean`: the background bounds for every admissible witness (Job 1b);
  - `IterationSystemBounds.lean`: the deterministic solution and its localized estimates (Job 2);
  - `IterationCurrentAbsorption.lean`: mid4, the current absorption (Job 4).
- **#106 (internal).** `LocalTheory/CutoffAnsatzQuadratic.lean` proves the quadratic identity for the
  frozen inputs. This discharges the quadratic premise of step 3a for every noise path, given
  continuity of the linear field on positive times.

[Freeze audits](audits/2026-11-25-freeze-section5-iteration-103.md) · [Proof audits](audits/2026-11-25-proof-audits-wave36.md)

### 2026-11-25 — #105: `local:prop-main` frozen and sealed (A-034, R-046, R-049)

Bjoern Bringmann approved the exact #105 text after three statement audits.
- **Definitions moved.** The 47 definitions of the local map vocabulary move from their landed
  homes into `Frozen/Section8/`:
  - `LocalTheory/LocalBall.lean`: the unknowns, their distance, the support predicate and the
    ball;
  - `LocalTheory/LocalMap.lean`: the sector and scale sets, the Duhamel sums, the early-support
    predicate, the deterministic blocks, the forcings and rows, `localYBlocks` and `localMap`;
  - `LocalTheory/LocalMainGuards.lean`: the two guard predicates.

  The homes keep their proofs and publicly import the frozen modules. Unqualified uses in
  `YangMillsGlobal.Proofs` resolve to the frozen declarations, so no consumer changes.
- **New definitions.** The nine definitions of the five #106 inputs, assembled by
  `cutoffEnhancedAnsatz`, are new anchors. They are built from one noise path `w`.
- **Theorem.** `localPropMain` is SEALED through `Proofs/Section8/LocalPropMain.lean`. The provider
  applies the landed blockwise theorem `Proofs.localMap_fixedPoints_tendsto_combined_blockwise` to
  the concrete inputs, using only their early support.

[Seal audit](audits/2026-11-25-seal-local-prop-main-105.md)

### 2026-11-25 — #105: recovery of the cutoff solution (internal; closes F-§8-rec internally)

- **(3a) Fixed point to mild identity.** `Proofs.cutoffMildIdentity_of_localMap_fixedPoint`, in
  `LocalTheory/LocalCutoffRecombination{,Two,Three}.lean`, with the shared vocabulary in
  `LocalTheory/LocalCutoffNonlinearity.lean`. A guarded fixed point of the local map satisfies the
  mild identity of the SYMH-ε cutoff solution, with a continuous first jet and a t^{−3/4}
  envelope.
- **(3b) Mild identity to classical solution.** `Proofs.isSYMHEpsSol_of_cutoffMildIdentity`, in
  `LocalTheory/LocalCutoffClassical{,Two}.lean`, turns the mild identity into the classical
  `IsSYMHEpsSol`.
- **Header cleanup.** An unapproved copyright header comment is removed from six worker files.

[Proof audits](audits/2026-11-25-proof-audits-wave35.md)

### 2026-11-25 — #102: the two source statements frozen and sealed (A-033, R-050)

Bjoern Bringmann approved the exact #102 text after three statement audits.
- **Definitions.** Nineteen definition anchors are moved from their landed homes into
  `Frozen/{Gauge,Initial,Section5,Heat,Setting}/`:
  - the matrix machinery and its named entrywise topology;
  - the two order-two norms;
  - `IsRoughAdjointOneFormAction`, `RoughAdmissibleWitness` and the three heat-bound packages;
  - `diagBlock`, `diagBlockLin`, `withRepresentation` and `componentSetting`.
- **Changes in landed code.** They follow the packet's list:
  - the `IsRepresentedBy` trace clause of the witness, with its producer and one consumer adapted;
  - the inline `diagBlockLin` proof fields;
  - the `attribute [local instance] gaugeMatrixTopology` line in `Gauge/MatrixGaugeAction.lean`;
  - namespace moves and two renames.
- **Theorems.** `admissible_timescale_general` and `roughBackground_heat_comparison` are SEALED
  through providers that carry the checked derivations from the landed internal theorems.
- **Also landed (internal).** `Proofs.lollipop_fixedPole_l2_bound`
  (`YMFlow/RoughBackgroundLollipopFixedPole.lean`, new). It is the fixed-pole L² bound in the
  proof of `le:lollipop_difference` (L13119–13128), from the positive-start comparison.

[Seal audit](audits/2026-11-25-seal-rough-background-102.md)

### 2026-11-25 — #105: assembly adapters (internal); finding F-§8-rec

- **Two adapters.** `Proofs.isDeterministicBackground_of_local_loss_smallness` and
  `Proofs.exists_deterministicSystemSol_with_strong_trace_of_local_data`
  (`LocalTheory/LocalAssemblyAdapters.lean`, new) take the frozen data premises of
  `covariant_local_wellposedness` to the inputs of T7 and of the block identification. These
  include the strong 𝒞^{−κ} Higgs trace.
- **Finding F-§8-rec.** `FINDINGS.md` now records that the source does not prove the
  regularized solution exists or recover it from the fixed point. Steps 3a and 3b close this
  internally and are in progress.

[Proof audit](audits/2026-11-25-proof-audits-wave33.md)

### 2026-11-25 — #105: the deterministic block sums (internal)

- **Main theorem.** `Proofs.hasSum_localDetY_deterministicBlocks`
  (`LocalTheory/LocalDeterministicReconstruction.lean`, new). At every positive time, the local
  map's deterministic blocks sum over the admissible dyadic scales to the §5 pair (L7896–7914).
- **Supporting lemmas.** It rests on rough-background variation of constants for the curved and
  scalar kernels, for fields with uniform zero initial trace
  (`LocalTheory/RoughVariationOfConstants.lean`, new).

[Proof audit](audits/2026-11-25-proof-audits-wave32.md)

### 2026-11-25 — #105: canonical-family transfer and closed-cylinder reconstruction (internal); guard fix

These are two internal steps toward a proof of the frozen `covariant_local_wellposedness_v1`.
- **Canonical-family transfer.** `Proofs.isSYMHLimitOn_of_canonicalFamily`
  (`LocalTheory/LocalLimitTransfer.lean`, new). One canonical family of cutoff solutions gives
  `IsSYMHLimitOn`, through the sealed uniqueness anchors.
- **Closed-cylinder reconstruction.** `Proofs.exists_closedCylinder_blockReconstruction`
  (`LocalTheory/LocalClosedReconstruction.lean`, new). Block families with convergent `solNorm`
  reconstruct to continuous fields on the closed cylinder, converging uniformly.
- **Guard fix.** `check_frozen_anchors.py` now counts `local` and `scoped` declarations in frozen
  files. This adds two mutation cases, for 71 in all.

[Proof audits](audits/2026-11-25-proof-audits-wave31.md)

### 2026-11-25 — #102: the curved Ad comparison from a positive start time (internal)

`Proofs.eventually_exists_roughCurvedSameGaugeComparison_on_positive_slab`
(`YMFlow/RoughBackgroundShiftedCurvedComparison.lean`, new) is the curved Ad clause of
`le:B-YMHFsmooth-heat-comparison` from a start time s > 0, on the original admissible witness, as
used at L13119–13128. The estimate holds for every p ≥ 1 with constants uniform in s. The proof
needs no new hypothesis. The consumer `le:lollipop_difference` is not yet formalized.

[Proof audit](audits/2026-11-25-proof-audits-wave30.md)

### 2026-11-25 — #103: the §5 packet frozen and sealed (A-032, R-048)

Bjoern Bringmann approved the S35-H103 packet with the recommended answers to Q1–Q7. The exact
candidate is pinned by SHA-256 in A-032.
- **Definitions.** Six definition anchors are added under `Frozen/Section5/`:
  - `HasLpInitialTrace`, `IsLargeHiggs`, `IsRegularLinearHiggs` and `higgsRemainderNorm` move from
    `Deterministic/System.lean`;
  - `higgsFourDissipation` and `deterministicDecrease` move from `Deterministic/HiggsDecrease.lean`.

  Both files now import the frozen definitions. Each ABI hash equals that of the landed
  definition, so no consumer changes.
- **Theorems.** Seven theorem anchors [S1]–[S7] are SEALED at once. Their thin providers under
  `Proofs/Section5/` apply the landed internal proofs, whose types equal the candidate.
- **Cleanup.** `Deterministic/RestartShortComparison.lean` is removed. It was the `NF`-only S6
  clause, superseded by `RestartShortComparisonTwo.lean`, and only the root imported it.
- **Records.** R-049 (#105 AQ1–AQ6) and R-050 (#102) record the author's decisions on the other
  two open packets. Their exact texts are still to be drafted and approved.

[Candidate and seal audits](audits/2026-11-25-seal-section5-large-higgs-103.md)

### 2026-11-25 — landing queue: #547 (#108) and #549 (#106)

Sky's PRs land after independent source reviews and the combined gate.
- **#547 (head `3d3e323`).** It adds the near–Yang–Mills initial-window expectation bound
  `exists_nearYM_terminalCurvature_expectation_logarithmic_le` (`pr:decay_mechanism_expectation`,
  L12677–12696), with 17 new exports.
- **#549 (head `ef293b5`).** It adds the Higgs cutoff limit (the Higgs part of
  `lemma:linear-object-convergence-soft`, L11553) and the zeroth-order lollipop box supremum
  (L11593–11659), with 81 new public declarations.

**Combined-state fix.** In the combined state, #549's newly public
`noisePathIntegral_congr_of_eqOn_Icc` clashed with an identical private copy in `main`'s
`Stochastic/WindowFieldChaos.lean`. The landing commit removes that copy. No statement or proof
step changes.

**Root module.** The 30 new modules are imported in the root.

**Axioms.** All 110 exports named in the authors' reports use only the standard axioms on the
combined build.

[Source reviews](audits/2026-11-25-landing-queue-547-549.md)

### 2026-11-25 — #102 refactor: the Ad curved difference theorems derived from the general ones

This is a refactor only; no statements change.

`YMFlow/RoughBackgroundCurvedDifference.lean` keeps its three definitions verbatim. Its five
public theorems are now proved as `adjointRepresentation` instances of the general difference
and Duhamel theorems, and its private helpers are removed. The file shrinks from 1198 to 144
lines.
- Statements and docstrings are unchanged, and so are the `pp.all` types.
- No import cycle is introduced, and the root module is still its only importer.

[Proof audit](audits/2026-11-25-proof-audits-wave29.md)

### 2026-11-25 — #102 refactor: the Ad curved comparison derived from the general one

This is a refactor only; no statement changes.

In `YMFlow/RoughBackgroundSameGaugeComparison.lean`, the theorem
`eventually_exists_roughCurvedSameGaugeComparison` is now proved by
`eventually_exists_roughCurvedSameGaugeComparison_of_adjointRepresentation`. Its 22 private
helpers are removed, and the file shrinks from 738 lines to 56. The checks:
- the statement and docstring are byte-identical, and so are the `pp.all` types;
- the import graph has no cycle;
- all four importers compile unchanged.

[Proof audit](audits/2026-11-25-proof-audits-wave28.md)

### 2026-11-25 — #102 refactor: the Ad curved Lᵖ bounds derived from the general ones

This is a refactor only; no statement changes.

`YMFlow/RoughBackgroundCurvedHeatLpBounds.lean` now obtains its five public theorems by
specializing the general `…_of_act` bounds to `S.bracket`. Its 16 private helpers are removed,
and the file shrinks from 977 lines to 127. The checks:
- the statements and docstrings are unchanged;
- the `pp.all` types are byte-identical, which the audit re-checked independently;
- the one downstream importer still compiles unchanged.

[Proof audit](audits/2026-11-25-proof-audits-wave27.md)

### 2026-11-25 — #102: the orthogonal adjoint representation as data (internal)

This entry is an internal step only. No anchor changes.

`YMFlow/RoughBackgroundAdjointRepresentation.lean` packages the adjoint representation of `S.G` on
`𝔤` for `YMHSetting.withRepresentation`:
- `adjointRepresentation`, with `ι(Ad g Y) = g ι(Y) g⁻¹` and isometry from `inner_Ad`;
- its continuity, from the Lipschitz estimate;
- `adjointRepresentationDeriv`, equal to `S.bracket`;
- `adjointRepresentation_exp`, in exactly the `hExp` shape.

Two corollaries follow from this package. First, the landed `Ad` curved clause follows from the
general theorem, and its type is syntactically equal. Second, the two gauge-action predicates
agree by `Iff.rfl`.

[Proof audit](audits/2026-11-25-proof-audits-wave26.md)

### 2026-11-25 — #102: the curved clause and the #102 proposition for every representation (internal)

These are internal steps; no anchor changes. They complete plan J116, Jobs 6 to 9.

- **Job 6.** `YMFlow/RoughBackgroundCurvedDuhamelGeneral.lean` proves the zero trace for a Hölder
  `g₀`. It also proves the Duhamel formula, with the raw forcing bounded by `O(t^{−1/2−κ})` and
  shown integrable before Duhamel is applied.
- **Job 7.** `YMFlow/RoughBackgroundCurvedRowsGeneral.lean` covers the coefficient estimates, the
  split into rows (row integrability is proved before the split) and the weighted slice
  inequality. The connection and representation norms are both bounded by their maximum.
- **Job 8.** `YMFlow/RoughBackgroundRepresentationCurvedComparison.lean` proves
  `eventually_exists_roughRepresentationCurvedSameGaugeComparison`. This is the curved clause of
  `le:B-YMHFsmooth-heat-comparison` (L6357–6365) for every orthogonal representation `W`, with
  `W²`-valued fields and the generator `Δ_B + 2F_B` acting by `dρ_W`.
  - The audit built the orthogonal `Ad` representation and obtained the landed `Ad` clause from
    this theorem. The type matched exactly, and the action predicates agree by `Iff.rfl`.
- **Job 9.** `YMFlow/RoughBackgroundHeatComparisonRepresentation.lean` proves
  `roughBackground_heat_comparison_representation_thm`. This is the internal #102 proposition
  together with the curvature-free and curved clauses for a fixed representation.
  - One producer call serves every clause, with the thresholds combined by minimum and the
    constants by maximum.
  - The landed internal theorem follows from it.

[Proof audits](audits/2026-11-25-proof-audits-wave25.md)

### 2026-11-25 — #102: the general difference equation and restart (internal)

This entry covers internal steps only; no anchor changes. It is Jobs 2 and 3 of plan J116.

**Job 2.** `YMFlow/RoughBackgroundCurvedDifferenceGeneral.lean` adds, for any orthogonal
representation:
- the general flux, lower-order and raw forcing. The connection bracket stays at `S`.
- the smooth gauge covariance at `componentSetting`, and the moving-gauge residual.
- the classical difference equation and its derivative within the slab.

Placement of the premises: the connection data and the witness are at `S`, the propagations at
`S.withRepresentation`, and the pullback at `componentSetting`.

The audit's hand derivation matches the forcing, and mutants that change a sign or a factor fail
to compile. At the `Ad` instance, the landed `roughCurvedDifference_classical` follows from the
general theorem.

**Job 3.** `YMFlow/RoughBackgroundCurvedRestartGeneral.lean` adds the positive-slice restart
identity, the weighted first-gradient estimate and the uniform midpoint factor bound, for any
skew action. In each case the landed `Ad` statement follows by specialisation.

[Proof audits](audits/2026-11-25-proof-audits-wave24.md)

### 2026-11-25 — #102: first steps toward the curved clause for every representation (internal)

These are internal steps, with no anchor change. They follow the scoping plan J116 for extending
the curved clause of `le:B-YMHFsmooth-heat-comparison` (L6357–6365) from `Ad` to an arbitrary
orthogonal representation `W`.

- **Job 1.** `YMFlow/RoughBackgroundComponentRepresentation.lean` defines `componentSetting`. It is
  the setting on `OneFormVal W` in which the representation acts componentwise and its derivative
  is the diagonal lift.
  - It satisfies `higgsAct (componentSetting R) = oneFormAct (higgsAct R)`.
  - Curvature, `curvNorm`, `gronwallPertLoss`, the order-two jet norm, `IsYMFlowOn` and
    `RoughAdmissibleWitness` agree with those of `R`, by `rfl`.
  - The file also instantiates two existing results there: existence and uniqueness of the rough
    gauge action, and the zero trace for the curved generators. The witness form of the zero
    trace discharges the gauge hypotheses from the construction.
- **Job 4.** `YMFlow/RoughBackgroundCurvedTerminalLpGeneral.lean` proves the terminal Lᵖ slice
  bound, the covariant-derivative integral identity and the Duhamel bound for any skew action
  satisfying the Lie identity.
- **Job 5.** `YMFlow/RoughBackgroundCurvedSourceLpGeneral.lean` proves the integration by parts,
  the slice bound, and the source and divergence Duhamel bounds for any such action.

The statements of Jobs 4 and 5 are the landed `Ad` statements with only the action and the fiber
changed. Specialisation probes recover the landed `Ad` statements exactly.

[Proof audits](audits/2026-11-25-proof-audits-wave23.md)

### 2026-11-25 — #102: the curvature-free comparison for every orthogonal representation (internal)

This is an internal step; no anchor changes.

`YMFlow/RoughBackgroundRepresentationComparison.lean` defines `YMHSetting.withRepresentation`. It
builds a setting from the connection data of `S` and an arbitrary orthogonal representation
`(W, ρ_W, dρ_W)` (L1052), with mass 0.
- The coincidence lemmas show that the following are the same at both settings, by `rfl`:
  curvature, `curvNorm`, `gronwallPertLoss`, the order-two norm, `IsYMFlowOn` and
  `RoughAdmissibleWitness`.
- `eventually_exists_roughRepresentationSameGaugeComparison` proves the curvature-free clause of
  `le:B-YMHFsmooth-heat-comparison` (L6343–6355) for every `W`. Its connection-side premises are
  stated at `S`.
- At `W := V` it recovers the landed Higgs clause exactly. The curved clause remains `Ad`-only.

[Proof audit](audits/2026-11-25-proof-audits-wave22.md)

### 2026-11-25 — #105: shared limit helpers, the "every limit" form, the wider uniqueness (internal)

Internal steps only; no anchor changes.

**Limit helpers.** `LocalTheory/LocalMainGuardsTwo.lean` makes two limit helpers public,
`enhancedData_quadraticLimits` and `local_remainder_limit_bounds`.
- `LocalMainCombined.lean` now uses them instead of a 435-line copy, and shrinks from 597 to 162
  lines. The statements of both main theorems are byte-identical to before.
- The new `localMap_limit_remainder_le_forEveryLimit_blockwise` states the two limit estimates for
  every triple of limits. Existence of the limits is a separate conjunct, so the statement is not
  vacuous. The existing limit theorem follows from it.

**Wider uniqueness.** `LocalTheory/DeterministicUniquenessWide.lean` proves
`deterministicSystemSol_eqOn_of_lossBound_wide`. This is uniqueness of §5 solutions with finite
`N_S` and finite `N_h(2κ)`, the wider class of R-044 (3). The landed `N_h(κ)` version follows from
it.

[Proof audits](audits/2026-11-25-proof-audits-wave21.md)

### 2026-11-25 — #105: one internal T7 covering every option of AQ2, AQ4 and AQ6

This entry records an internal step. No anchor changes.

`LocalTheory/LocalMainCombined.lean` proves `localMap_fixedPoints_tendsto_combined_blockwise`. It
keeps T7's premises verbatim and concludes the all-pairs form, extended in two ways:
- each fixed point also satisfies the guards;
- the remainder estimates hold for the limit as well.

The theorem has one `T₀` (a minimum) and one `K`. The guards are proved directly for every
solution pair. The quadratic limits depend only on the data.

The landed T7 and its all-pairs, guarded and limit variants all follow by projection; the audit
checked this with compiled probes. So every combination of the AQ2, AQ4 and AQ6 answers is
covered at no cost.

[Proof audit](audits/2026-11-25-proof-audits-wave20.md)

### 2026-11-25 — #105 AQ4 (b): the remainder estimates for the limit (internal)

This is an internal step, with no anchor change.

`LocalTheory/LocalMainGuardsTwo.lean` adds `localMap_limit_remainder_le_blockwise`. It is T7 (all
binders and premises verbatim) plus the two remainder estimates at L9230–9233 for the limit, with
the same `K` and `T₀`.
- **Limits.** The limits of the three quadratic objects are existential. Each converges in its
  native `solNorm`.
- **Passing to the limit.** The bounds pass to the limit in `ℝ≥0∞` through component sums. No
  real-valued conversions are involved.
- **Order of steps.** Summability is established before any dyadic sums are subtracted. The
  early-time vanishing of the limits is derived from ball membership.
- **Extra.** An internal lemma also gives the estimates for every limit triple.

[Proof audit](audits/2026-11-25-proof-audits-wave19.md)

### 2026-11-25 — #105 AQ6: guards at each fixed point; the scalar coefficients (internal)

These are internal steps, with no anchor change.

`LocalTheory/LocalMainGuards.lean` prepares the AQ6 option, which adds the R-039 guards as
conclusions of `local:prop-main`.
- **The guard predicates.** `localMapGuards` and `localMapPairGuards` cover every place in
  `localMap` where an integral or sum could take a junk value:
  - the X and Y Duhamel integrals, through finite nonlinear norms;
  - the five pair sums, through per-pair finiteness and absolute summability;
  - the resonant sums;
  - the block reconstructions of `W` and `Wd`.
- **On the ball.** `localMap_guards_on_ball_blockwise` proves the guards on the whole finite-radius
  ball from the T6 data. Each guard comes from the guard clause of a landed P-lemma.
- **Strengthened T7.** `localMap_fixedPoints_tendsto_guarded_blockwise` is T7 with the guards at
  each fixed point, with the same `K`. Its horizon is a minimum chosen before the data.

`LocalTheory/LocalMainScalars.lean` proves that the integrands of `sigmaSq` and `cRho` are
integrable for every mollifier and every `ε > 0`. Both scalars are therefore genuine integrals.

[Proof audits](audits/2026-11-25-proof-audits-wave18.md)

### 2026-11-25 — #105 AQ2 option (b): T7 for every solution pair (internal)

These are internal steps, with no anchor change.

`LocalTheory/LocalMainAllPairs.lean` prepares option (b) of author question AQ2: the
deterministic pair of `local:prop-main` read as "the" solution.
- `deterministicSystemSol_eqOn_of_lossBound` gives uniqueness of §5 solutions with finite `N_S`
  and finite `N_h(κ)` on `Ioc 0 T`, under the T7 premises.
  - Assumption B gives the background at weight `2κ`, and `N_h(κ)` controls `N_h(2κ)`.
  - The proof applies the landed short-prefix theorem and then the slab continuation.
- `detBlockSize_congr_Ioc` provides the needed congruence of the block sizes.
- `localMap_fixedPoints_tendsto_forAllPairs_blockwise` is T7 for every pair `(C, H)` with finite
  norms and every class-`2κ` propagation `v`. It keeps the existence of one pair and strictly
  implies the landed T7. Apart from the universal tail, the statement is verbatim.

With this, option (b) costs nothing. The wider `N_h(2κ)` uniqueness of R-044 (3) follows by the
same method, but it is not yet stated as its own declaration.

[Proof audit](audits/2026-11-25-proof-audits-wave17.md)

### 2026-11-25 — #103 S6 proved internally; #102 heat comparison (internal)

These are internal steps, with no anchor change.

**#103, S6 (`le:B_Sdet_heat_comparison`, L7180–7228).** It is proved internally with the packet
text, verbatim: `Proofs.covHolderNorm_add_deterministicConnection_le_internal`, in
`Deterministic/RestartShortComparisonTwo.lean`.
- **One pair.** A single A-026 solution `(C, H)` serves the three short clauses `NF`, `N` and `NV`,
  with a common `T₀` (the minimum) and `K` (the maximum). No uniqueness of A-026 solutions is used.
- **`N` and `NV`.** These use the Ad and Higgs comparisons at `α = κ`, `p = ∞`. Their second
  conjunct bounds both terms of the covariant Hölder norm.
- **Long clause.** It comes from `restartShortComparison` and the horizon extension.
- **Status.** S1–S7 are now all proved internally. Their frozen text awaits Q1–Q7.

**#102, scan Job 9.** `YMFlow/RoughBackgroundHeatComparisonInternal.lean` copies the draft
definitions verbatim as `RoughDeltaBoundsInternal` and `RoughSameGaugeHeatBoundsInternal`. It proves
`roughBackground_heat_comparison_internal_thm`, the draft proposition
`roughBackground_heat_comparison_internal` (L6343–6365 with the construction's gauge), verbatim up
to the renaming.
- **Proof.** One construction serves the three clauses. The threshold is the minimum and the
  constant the maximum. The witness is lifted by `roughAdmissibleWitness_mono_const`.
- **Scope.** The proof covers the Higgs and componentwise-Ad cases only, from start time 0.

[Proof audits](audits/2026-11-25-proof-audits-wave16.md)

### 2026-11-25 — #102 Job 6 complete (Ad and Higgs clauses); S6 NF short clause (internal)

These are internal steps, with no anchor change.

**#102, Job 6, clauses 2 and 3.** `YMFlow/RoughBackgroundSameGaugeComparisonTwo.lean` proves the
Ad curvature-free clause and the Higgs clause of the draft `RoughSameGaugeHeatBounds`
(L6357–6365), verbatim. In both, `RoughDeltaBounds` is unfolded: the difference bound with factor
`C'·Q·z`, and the value-plus-first-derivative bound with factor `C'·Q²(1+z)`.
- **Hölder `g₀`.** Both clauses hold for a Hölder `g₀`.
- **Same quantifiers as the curved clause.** An audit probe composes all three clauses with the
  producer under one witness, one constant and one threshold.
- **Proof.** The divergence-form Duhamel route is used, with row integrability proved before
  Duhamel is applied. Finiteness is seeded for every `α`, followed by absorption and midpoint
  smoothing.

**#103, S6, curved clause.** `Deterministic/RestartShortComparison.lean` proves
`eventually_restart_NF_short_le`. It gives the existence part and the `NF` short clause
`NF t₀ A ≤ K T^{−δ} NF t₀ Bshift`, with one `K` independent of the data.
- **Route.** The steps are: the restart datum; the producer, then the curved comparison, then R3;
  the identification; the `⊤` split; norm transport; the comparison at `α = κ`, `p = ∞`; and
  midpoint smoothing for the derivative part.
- **Constants.** R3's growing constant enters only through smallness. The single `T^{−δ}` comes
  from the shifted Grönwall loss.

**Docstrings.** Three docstrings were corrected after audits:
- in `RestartHorizonExtension.lean`, the S6 factor;
- in `LocalMainBlockwise.lean`, the AQ1 note;
- in `RestartComparisonAssembly.lean`, the description of the predicate.

[Proof audits](audits/2026-11-25-proof-audits-wave15.md)

### 2026-11-25 — #102 curved same-gauge comparison; S6 reduced to its short clause (internal)

These are internal steps, with no anchor change.

**#102, Job 6, curved clause.** `YMFlow/RoughBackgroundSameGaugeComparison.lean` proves
`eventually_exists_roughCurvedSameGaugeComparison`, the third clause of the draft
`RoughSameGaugeHeatBounds` (L6357–6365), verbatim:
`N(pull w − v) ≤ C' M_T(B_s,1) t₀^{(1−κ)/2} K · N v` on every prefix `t₀`, for every `α ∈ [0, 1/2]`
and every `p ≥ 1`.
- **Quantifiers.** The bound holds with one `C₀` for every κ. The witness constant is an input, so
  the result composes with the landed producer: an audit probe derives the draft shape with
  constant `max C C'` and threshold `min c₀ c₀'`.
- **Proof.**
  - It uses J91's Duhamel formula on a restricted witness.
  - It seeds finiteness for every `α` from the κ-weighted bound.
  - It absorbs with `R ≤ 1/2` and treats the `⊤` branch first.
- **Still open.** The Ad curvature-free and Higgs clauses are in progress.

**#103, S6.** `Deterministic/RestartComparisonAssembly.lean` defines the internal predicate
`restartShortComparison`, which is S6 without its long-horizon conjunct, and proves two results:
- `covHolderNorm_add_deterministicConnection_le_of_short`, which derives S6, verbatim as in the
  packet, from that predicate. The audit also proved the converse, so the reduction is lossless.
- `exists_deterministicSystemSol_of_restartPremises`, which proves the existence part of S6
  unconditionally from A-026 and R2.

What remains for S6 is its short comparison clause.

[Proof audits](audits/2026-11-25-proof-audits-wave14.md)

### 2026-11-25 — G7 for the blockwise map; T2–T7 without G7 hypotheses; #102 curved difference and Hölder adjoint action (internal)

These are internal steps, with no anchor change.

**#105, G7.** `LocalTheory/LocalRemainderRows.lean` proves the three remainder-row predicates
(self-map, contraction, data difference) for the landed blockwise map:
- **Self-map row.** It uses P6b, one application per component. This is the third term of
  `mainSelfMapBound` (L9830–9842).
- **Contraction row.** It uses the expansion `Q(W,∇W) − Q(W',∇W') = Q(Δ,∇W) + Q(W',∇Δ)` with P6a
  and A-019.
- **Data-difference row.** It uses whole-entry differences, as R-046 (4) requires.

`LocalTheory/LocalMainBlockwise.lean` restates T2, T4, T5, T6 and T7 without the G7 hypotheses,
as `…_blockwise`. These are internal results for the blockwise form, the recommended option of
AQ1, which is still open. They are not the source result.

**#102, Job 5.** `YMFlow/RoughBackgroundCurvedDifference.lean` (L6343–6365, L6655–6692) proves
the curved difference equation for `ψ = Ad(g⁻¹)w − v`. The forcing is the divergence term
`2∇ʲ(ad(U_j)·)` plus lower-order terms, among them the curvature difference
`2 rotBlock(ad(curl + [U₀,U₁]))`. The file also proves:
- the zero 𝒞^{−κ} trace for a Hölder `g₀`;
- the Duhamel formula, with integrability of the raw forcing proved from the bound `s^{−1/2−κ}`.

**#102, Hölder gauges.** `YMFlow/RoughBackgroundAdjointActionHolder.lean` gives existence,
uniqueness, inversion and transport of the adjoint one-form action for Hölder gauges. The smooth
versions follow as specialisations. The draft `RoughSameGaugeHeatBounds` can therefore keep its
Hölder `g₀ = g 0`.

[Proof audits](audits/2026-11-25-proof-audits-wave13.md)

### 2026-11-25 — #102 restart identification; #103 S6 long-horizon extension; T6/T7 refactor (internal)

These are internal steps, with no anchor change.

**#102 Job 7.** `YMFlow/RoughBackgroundRestartIdentification.lean` (L7220–7225) provides:
- **Identification.** `restart_identification_of_roughAdmissibleWitness`: the rough construction
  around the smooth background, applied to a continuous datum, is `g₀·A` on `Ioc 0 T` for a smooth
  `g₀`. Here `A` is the smooth flow from the ungauged datum, and both flows are in the initial
  class.
- **Intertwining.** A fixed smooth gauge intertwines the three propagations and their first jets.
- **Norm transport.** For gauge-related data, the S6 norms `NF`, `N` and `NV` are equal along `A`
  and along `g₀·A`.
- **Negative Hölder membership.** A finite norm gives membership of the datum in the little
  negative Hölder space.

**#103 S6.** `Deterministic/RestartHorizonExtension.lean` covers the long-horizon clause along a
single smooth flow. Under S6's Grönwall hypothesis on `[0, T']`, each of `NF`, `N` and `NV` at
horizon `T'` is at most `K T^{−κ/2}` times its value at horizon `T`. This is sharper than the
printed `T^{−κ/2}(T')^{−δ}`, because the Grönwall budget is absorbed into the terminal weight
(`δ ≤ κ/2`).

The S6 assembly must use the `…_without_additional_loss` form. Using the `T^{−κ/2−δ}` form
together with the short clause would give `T^{−κ/2−2δ}`.

**#105, refactor.** T7 (`LocalMainProposition.lean`) now uses T6's witness and exponent lemmas
from `LocalFixedPoint.lean`, which are made public as internal lemmas. This removes about 650
duplicated lines: the two files go from 1885 to 1238 lines. Both main statements are unchanged;
their `pp.all` types are byte-identical.

[Proof audits](audits/2026-11-25-proof-audits-wave12.md)

### 2026-11-25 — #103 S6 restart inputs; #102 adjoint one-form covariance (internal)

These are internal steps, with no anchor change.

**#103, S6.** `Deterministic/RestartComparisonInputs.lean` adds three internal inputs for S6
(`le:B_Sdet_heat_comparison`, L7180–7228):
- R1, the order-two restart jet estimate with one `C₀` for every κ;
- R2, the A-026 smallness hypotheses from S6's premises on a short horizon;
- R3, the restart amplitude `‖f‖ ≤ 2K T^{1/2−2/r−2/γ₀−δ}` (L7210) and the jet bound
  `K T^β` (L7216), with `K = max 1 (D T^β)`.

R3 takes A-026's conclusion as a hypothesis, so it is an internal helper only. The audit's probe
combines A-026, R2 and R3 under S6's binders. The packet's remark that `K = 1` suffices is wrong,
since β < 0. S6's text does not change.

**#102.** `YMFlow/RoughBackgroundAdjointCovariance.lean` adds:
- `IsRoughAdjointOneFormAction`, the scan draft verbatim: the componentwise Ad action of a Hölder
  gauge on 𝒞^{−κ} one-forms, after the frozen `IsGaugeActionHiggs` pattern;
- the temporal and spatial covariance identities for the pulled-back curvature-free and curved
  equations;
- existence, uniqueness, transport and inversion of the action for smooth gauges.

The trace results cover a smooth initial gauge only. That suffices for S6. A Hölder `g₀` would
need an extension, which is still open for #102's `RoughSameGaugeHeatBounds`.

[Proof audits](audits/2026-11-25-proof-audits-wave11.md)

### 2026-11-25 — T7 (conditional on G7); #102 Lᵖ heat bounds (internal)

These are internal steps, with no anchor change.

**#105, T7.** `LocalTheory/LocalMainProposition.lean` proves T7, the internal form of
`local:prop-main` (L9218–9235), verbatim with the sealed distance:
`Proofs.localMap_fixedPoints_tendsto_of_remainderRows`.
- It is conditional on the three G7 rows (self-map, contraction, data difference), which await
  AQ1. It is never reported as the source result.
- One §8.2 witness `(C, H)` serves every cutoff.
- The fixed points converge in the four printed coordinates.
- Both remainder estimates hold uniformly in the cutoff.
- The internal chain T2–T7 now depends only on G7.

**#102, for #103's S6.**
- `YMFlow/RoughBackgroundHeatLpBounds.lean`: curvature-free Lᵖ Duhamel bounds for a general skew
  representation, uniform in `0 ≤ α ≤ 1/2` and `1 ≤ q ≤ ∞`, plus the midpoint first-derivative
  bound.
- `YMFlow/RoughBackgroundCurvedHeatLpBounds.lean`: curved (Δ^F) Lᵖ Duhamel bounds with one factor
  `M_T(B,1)`.
  - The first audit failed it because the `C₀` threshold depended on κ. The statements were
    reordered so that `∀ᶠ C₀` comes first, and the fix was re-audited (PASS).

[Proof audits](audits/2026-11-25-proof-audits-wave10.md)

### 2026-11-25 — T5 paracontrolled rows and assembly (conditional on G7); #102 admissible package (internal)

These are internal steps, with no anchor change.

**#105 (T5).**
- `LocalTheory/LocalDataDifferencePara.lean` and `LocalDataDifferenceParaMain.lean` prove the
  two-packet paracontrolled rows G2: `Proofs.localMap_paraRows_dataDifference_le`. The cutoff
  constants `σ + cRho` sit inside the whole paracontrolled entries, so their difference appears only
  through `p − p'` (R-046 (4)).
- `LocalTheory/LocalDataDifference.lean` assembles T5 from all its rows,
  `Proofs.localMap_dataDifference_le_of_remainderRow`, with the sealed `enhancedDataDistance`.
  - It is conditional on one hypothesis, the G7 data-difference row
    `Proofs.localMapRemainderRowDataDifference`, which awaits AQ1.
  - It is never reported as the source result.
- T2, T4, T5 and T6 are now each proved conditional on G7 rows only.

**#102 (for the #103 statement S6).**
- `YMFlow/RoughBackgroundAdmissibleGeneral.lean` packages `pr:admissible_timescale_general`
  (L6286–6312) as one internal theorem, `Proofs.admissible_timescale_general_internal_thm`. It uses
  the witness definition `Proofs.RoughAdmissibleWitness`.
- Its `C₀` threshold is fixed before κ (review of scan J83), as S6 requires.
- The exact source-facing text needs author approval with the #102 packet.

[Proof audits](audits/2026-11-25-proof-audits-wave9.md)

### 2026-11-25 — T5 data, power and counterterm rows (internal)

This is an internal step for #105, with no anchor change. It adds the two-packet data-difference
rows G1, G8 and G9 under T5's premises, each bounded by `C·T^{−λ₁}·(1+ξ+ξ'+h+R)³` times the SEALED
`enhancedDataDistance`.
- **`LocalTheory/LocalDataDifferenceRowsTwo.lean`.**
  - G9 (counterterm): its map does not depend on the cutoff.
  - G1 (data row): P9 is applied to the whole derivative-entry difference, with joint
    integrability derived.
  - G8 (power row): the file supplies the whole-entry expansion and the case of zero distance.
- **`LocalTheory/LocalDataDifferencePower.lean`.** The G8 bound at positive distance.
  - σ enters only through the whole `powerTwo` and `powerThree` entries, so `σ_m − σ_{m'}` never
    appears (R-046 (4)).
  - P7b and P7c bound the stochastic, mixed and cubic terms.

The paracontrolled rows G2 are in progress; they and the T5 assembly remain.

[Proof audits](audits/2026-11-25-proof-audits-wave8.md)

### 2026-11-25 — T6 fixed point (conditional on G7); T5 X and pair rows (internal)

These are internal steps for #105, with no anchor change.

**T6: fixed point.** `LocalTheory/LocalFixedPoint.lean` proves the fixed-point theorem T6 verbatim:
`Proofs.localMap_existsUnique_fixedPoint_of_remainderRows`. It is conditional on the two G7
hypotheses, the self-map and contraction rows, which wait on AQ1. It is never reported as the source
result. The proof has four steps:
1. One §8.2 witness bounds all seven norm pairs, for every propagation `v` (review F2). The bound is
   `detBlockSize ≤ 14K·T^{−3δ}(A+R)`.
2. A remainder bound.
3. A joint exponent closure gives the self-map into the ball and a contraction ratio of `1/2`.
4. Banach on the ball, whose finite radius discharges T4's `R ≠ ⊤`.

**T5: data-difference rows.** `LocalTheory/LocalDataDifferenceRows.lean` proves the two-packet bounds
for the X rows and G3–G6 under T5's premises. They are stated with the SEALED `enhancedDataDistance`
and the factor `C·T^{−λ₁}·(1+ξ+ξ'+h+R)³`. Data differences are whole-entry differences (R-046 (4)).

[Proof audits](audits/2026-11-25-proof-audits-wave7.md)

### 2026-11-25 — T4 assembly (conditional on G7); #103 S1 (internal)

These are internal steps, with no anchor change.
- **#105.** `LocalTheory/LocalContraction.lean` assembles the contraction theorem T4, with the
  amendment `R ≠ ⊤`, from all the contraction rows: `Proofs.localMap_contraction_le_of_remainderRow`.
  - It is conditional on one hypothesis, the G7 contraction row
    `Proofs.localMapRemainderRowContraction`, which waits on AQ1. It is never reported as the source
    result.
  - The G1 difference vanishes by a proved identity. The output guard commutes with subtraction,
    which is also proved.
- **#103.** `Deterministic/LargeHiggsStartup.lean` proves S1 in its default form (a),
  `Proofs.exists_largeHiggs_internal`, with the exact packet text and no finite-norm premise. This
  settles the mathematics behind question Q3.
  - The proof cancels the derivatives of `C` in the expanded Higgs operator. It bounds `C` through
    its uniform zero trace and solves a short-time weighted fixed point.
  - It then restarts on a smooth closed slab and hands over to the landed continuation.
  - Uniqueness in the strong Lʳ-trace class identifies the two pieces.
  - All of S1–S5 and S7 are now proved internally with the packet text. Only S6 is open, and it is
    blocked on #102.

[Proof audits](audits/2026-11-25-proof-audits-wave6.md)

### 2026-11-25 — §8.5 contraction rows; #103 S5 (internal)

These are internal steps, with no anchor change.

**#105 (scan S34-T), contraction T4.** Each row theorem bounds the difference of one row of the map
at two unknowns `u, u'` by `C · contractionFactor · localUnknownsDist u u'`. They use T4's premises
with one internal amendment, `R ≠ ⊤`:
- `LocalTheory/LocalContractionLinear.lean`: the X rows, G2 (paracontrolled), G3–G6 (pairs) and G9
  (counterterm);
- `LocalTheory/LocalContractionPower.lean`: G8 (power), through an exact multilinear expansion of
  the Wick cubic.

Workers found two counterexamples on the way, and the statements were corrected accordingly.
- **Too small a bound per row.** A singular deterministic block breaks the row's linearity through
  junk Bochner zeros. Each row is therefore bounded by the full contraction factor, which is `⊤` in
  that case.
- **Infinite radius.** At ball radius `⊤`, two unknowns with cancelling singular components break
  T4 itself. The source ball has the finite radius `T^{−1/γ₀−λ₂}`, so T4 gets the premise
  `R ≠ ⊤`. T6 and T7 use only that finite radius.

**#103 (internal; the statement awaits approval).** `Deterministic/HiggsRemainderCurrentLinear.lean`
proves S5 with the packet's exact text: the remainder, current and linear-approximation bounds
(L6780–6824). The L6822 clause is new: the proof shows that h − Lreg solves the expected PDE, applies
Duhamel on `[a, t]`, and passes to the limit a → 0⁺ through the L⁴ trace.

[Proof audits](audits/2026-11-25-proof-audits-wave5.md)

### 2026-11-25 — §8.5 self-map rows; #103 S3 and S7 (internal)

These are internal steps, with no anchor change.

**#105 (scan S34-T).** These are the self-map row bounds of the §8.5 map. Each takes the premises of
the planned self-map theorem T2 verbatim and bounds its row by one printed term of
`mainSelfMapBound` (L10611–10625):
- `LocalTheory/LocalSelfMapY.lean`: G1 data row (P9), G2 paracontrolled rows (B1–B4), G3
  high–high pairs (P2). G1 derives the integrability of the data entries that P9 requires.
- `LocalTheory/LocalSelfMapYTwo.lean`: G4 total derivatives (P3), G5 stochastic-low (P4), G6
  non-resonant (P5).
- `LocalTheory/LocalSelfMapPower.lean`: G8 power row, through the Wick identity
  `Proofs.localPowerRow_eq_wickCubic` and P7. It confirms the four printed counterterm
  contractions (review F6). G9 is the counterterm row (P8).

With the X rows (landed earlier), only G7 is missing. G7 is the remainder rows, and it waits for
the author's question AQ1. `LocalTheory/LocalSelfMap.lean` assembles all of them:
`Proofs.localMap_selfMap_le_of_remainderRow` is T2 verbatim under one extra hypothesis, the G7 row
bound `Proofs.localMapRemainderRowBound`. It is a conditional internal helper and is never reported
as the source result.

**#103 (internal; the statements await approval).**
- `Deterministic/HiggsDecrease.lean` contains the two packet definitions `higgsFourDissipation` and
  `deterministicDecrease`. They are in namespace `YangMillsGlobal`, so they can move unchanged to a
  frozen file. The file also has S3 in both forms: the default text and the stronger Q4 option, in
  which the constant is uniform in C₀ and ϰ. The proof needs neither the printed threshold nor the
  data-split premise.
- `Deterministic/HiggsNormRetention.lean` proves S7, norm retention (L7413–7428, L7481–7488).

[Proof audits](audits/2026-11-25-proof-audits-wave4.md)

### 2026-11-25 — #101 complete; landing queue #529, #528, #530; §8.5 rows; #103 S4 (internal)

**#101 (scan S34-S).** The last two #101 anchors are now SEALED, so all six A-031 anchors are proved:
- `curved_kernel_difference_gaussian_posSource_v1` (L4355–4359), through
  `Proofs.curved_kernel_difference_gaussian_posSource_internal` (B4,
  `Heat/CurvedKernelDifferenceGaussianInternal.lean`);
- `mixed_spatial_kernel_gaussians_posSource_v1` (L4734–4743), through
  `Proofs.mixed_spatial_kernel_gaussians_posSource_internal` (M5,
  `Heat/MixedSpatialKernelGaussiansInternal.lean`).

The other new internal steps are B3 (`Heat/CurvatureDifferenceAllOrders.lean`, the difference bound
at all orders when the curvature norm is at most 1) and M4 (`Heat/MixedSpatialKernelScalarInternal.lean`,
the scalar mixed clause). Each provider is a thin proof, and each internal theorem has its anchor's
type.

**Landing queue.** Three proof PRs by Sky Cao land at their submitted heads. Each had an independent
source review, and all three passed with notes:
- #529 `54ae6ef` (#106): actual curvature cutoff limit and uniform curvature lollipop moment;
- #528 `1a9b596` (#100): joint restart-window process and its spatial jets;
- #530 `3838d05` (#108): scaled Mehler interior bounds, comparison, integrated quadratic error and
  cutoff trace.

The root imports their leaf modules.

**#105 (scan S34-T, internal).**
- `LocalTheory/LocalMapRows.lean`: the split lemma, the row identities in the exact forcing shape of
  P2–P6b, and the G4 map `totalDerivativeMap`.
- `LocalTheory/LocalSelfMapX.lean`: the X-row bound `Proofs.localMap_xRows_le`, under T2's premises.

**#103 (internal; the statement awaits approval).** `Deterministic/LargeHiggsAprioriBounds.lean`
proves `Proofs.largeHiggs_apriori_bounds_internal`, which has the packet's exact S4 text.

[Proof audits](audits/2026-11-25-proof-audits-kernel-wave3.md) ·
[seal audit](audits/2026-11-25-seal-kernel-estimates-101.md) ·
[landing-queue reviews](audits/2026-11-25-landing-queue-529-528-530.md)

### 2026-11-24 — #101 wave 2: curved-kernel terminal Gaussian sealed; §8.5 map definitions

This entry covers two streams.

**#101 (scan S34-S).** The anchor `curved_kernel_terminal_gaussian_posSource_v1` (L4350–4354
with L4333–4335; A-031, R-045) is now SEALED. Its registered provider applies the new internal
theorem `Proofs.curved_kernel_terminal_gaussian_posSource_internal`
(`Heat/CurvedKernelTerminalGaussianInternal.lean`), which has the anchor's type. The internal steps
are:
- A1 (in place, `Heat/HigherCurvatureKernelComparison.lean`): terminal words of 𝔮_B for a general
  skew action with the local curvature norm on `[s, t]`
  (`Proofs.exists_isCovHeatKernelCurv_terminalWord_gaussian_local`). The two landed bracket
  theorems keep their statements and are now derived from it.
- M2 (in place, `Heat/HigherBackwardKernelWords.lean`): Gronwall-free scalar source words
  (`Proofs.exists_isCovHeatKernel_sourceWord_gaussian_noGronwall`).
- M3 (in place, `Heat/BackwardWordEnergy.lean`): curved source words for a general skew action
  (`Proofs.exists_isCovHeatKernelCurv_sourceWord_gaussian_of_act`); the bracket theorem is its
  specialization.
- B2 (`Heat/CurvatureDifferencePairEnergy.lean`): the scaled pair energy of `(q − p, scl·p)` at
  every order (`Proofs.exists_pairWordEnergy_curvatureDifference_le_flat`), a conditional internal
  helper for anchor 4b.

No landed public statement changed. The two other #101 anchors stay `DRAFT_SORRY`.

**#105 (scan S34-T, internal, no anchor change).**
- `LocalTheory/LocalMap.lean`: the definitions of the §8.5 map (blocks, pair forcings, the map,
  the norms and the contraction factor) as reviewed, its block support (T1), and carrier lemmas
  (guard invisibility, block-diagonal projections, early vanishing of the §8.2 blocks).
- `LocalTheory/NonlinearDataRows.lean`: P9 `Proofs.nlDataRow_le`, the data row through A-021.

The root imports the sealed anchor and the new modules.
[Proof audits](audits/2026-11-24-proof-audits-kernel-wave2.md) ·
[seal audit](audits/2026-11-24-seal-curved-kernel-terminal.md)

### 2026-11-24 — §8.5: specific maps public (internal)

An internal step for #105, with no anchor change. Every row of the §8.5 map uses the equivariant
maps of `LocalTheory/ParacontrolledSpecific.lean` (scan S34-T, job J0), so they are now public and
`@[expose]`, each with an `Internal` docstring. This covers `specificWhite`, `specificBlack`,
`specificPhi`, `specificOutputOne`…`Four`, `specificWB`, their slot and bilinear maps, their
`*_apply` lemmas, `specific_equivariant` and `specificWB_equivariant`. No statement, body or proof
changed. An independent audit checked that reversing the visibility edits reproduces the previous
file byte for byte.

### 2026-11-24 — #101 kernel estimates, wave 1 (internal)

Internal steps toward the three #101 `DRAFT_SORRY` anchors, with no anchor change. Scan S34-S
planned them.
- `Heat/KernelCurvGeneralExistence.lean` proves
  `Proofs.exists_isCovHeatKernelCurv_and_unique_on_of_smooth_skewAction`. It gives existence and
  uniqueness on 0 < s < t ≤ T of the curvature kernel 𝔮_B for a general skew action and a smooth B.
  This is the owed lemma of R-045 D5, and it makes the q-clauses of the #101 anchors non-vacuous.
- `Heat/OneFormComponentKernel.lean` treats the componentwise one-form kernel:
  - `Proofs.isCovHeatKernel_oneFormHeatKernel` shows it is an `IsCovHeatKernel (oneFormAct act)`;
  - `Proofs.eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct` identifies such kernels with it by
    uniqueness.
- `Heat/MixedKernelExactFactors.lean` proves `Proofs.norm_mixedKernelRow_le_of_midpoint_factors`, a
  midpoint composition with free one-sided factors. It is a conditional internal helper. The file
  also has three public helpers.

The modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-kernel-wave1.md)

### 2026-11-24 — §8.5 power estimate (internal)

Internal steps for #105, with no anchor change. Scan S33-R drafted the statements, and an
independent review checked them; the polarised and two-packet forms come from that review. Together
with the parts in #554, these complete `local:lem-nl-power` (L9904–9929).
- `LocalTheory/NonlinearPowerStochastic.lean` covers the stochastic terms p2–p5. They are proved in
  `Proofs.nlPowerStochastic_diff_le`, a two-packet version that differences whole
  `powerTwo`/`powerThree` entries (R-046 item 4). `Proofs.nlPowerStochastic_le` is its case with the
  zero second packet.
- `LocalTheory/NonlinearPowerRemainder.lean` covers the remainder terms p6 and p7. It contains the
  polarised `Proofs.nlPowerMixed_trilinear_le` and `Proofs.nlPowerCubic_trilinear_le`, and
  `Proofs.nlPowerRemainder_le`, which follows from them through www − sss = dww + sdw + ssd.
- `LocalTheory/NonlinearPower.lean` gives the assembly `Proofs.nlPower_trilinear_le`. Its shape is
  C·T^{(1−λ₁)/2}·(Ξ + T^{1/2}‖Wr‖)(Ξ + Wn)², with no ‖Wd‖³ term (L9922–9929).

The modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-power-estimate.md)

### 2026-11-24 — §8.5: remainder difference, power algebra, counterterm (internal)

Internal steps for #105, with no anchor change. Scans S33-Q and S33-R drafted the statements, and
independent reviews checked them.
- `LocalTheory/NonlinearRemainders.lean` proves `Proofs.nlRemainders_bilinear_le` (L9830–9846). It is
  a per-pair difference estimate with the same right side as the cross terms. The case Wr = 0 is
  proved directly. The other cases split the Duhamel blocks and the sum only under the guards of
  the cross-term estimate.
- `LocalTheory/NonlinearPowerAlgebra.lean` proves the algebra and Hölder steps of the power estimate
  (L9904–9929):
  - `Proofs.wickCubic_expand`, the exact Wick expansion against the frozen `makeEnhancedData`
    entries;
  - `Proofs.exists_norm_tensorCubic_sub_le`;
  - `Proofs.timeRegLrENorm_weighted_tsum_le`.
- `LocalTheory/NonlinearCounterterm.lean` proves `Proofs.nlCounterterm_linear_le` (L10053–10070), the
  8π and mass counterterm rows. It uses A-021 (2) for the linear part and A-021 (1) for the rest. The
  printed C_t^{−κ}L^r factor is read through `modSolBlockNorm` at a = −2κ. The module also exports two
  internal helpers for the power estimates.

The modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-nonlinear-estimates-3.md)

### 2026-11-24 — #101 kernel estimates frozen; three sealed

This entry records the author's approval A-031 and his decisions D1–D9, recorded as R-045. Six
theorem anchors are added under `Frozen/Heat/`.
- **Sealed (proved).** These three providers carry the checked proofs from landed internal lemmas:
  - `curvature_norm_factorial_v1`, L4447–4452;
  - `scalar_kernel_domination_posSource_v1`, L4339–4342;
  - `scalar_kernel_terminal_gaussian_posSource_v1`, L4343–4346. Its provider includes a private
    bridge from the internal kernel word to the frozen `spaceTimeDerivativeWord`.
- **Frozen as `DRAFT_SORRY`, with empty quarantined providers.** Their proofs are open, and they
  need the owed general-act existence lemma for the curvature kernel (R-045 D5):
  - `curved_kernel_terminal_gaussian_posSource_v1`;
  - `curved_kernel_difference_gaussian_posSource_v1`;
  - `mixed_spatial_kernel_gaussians_posSource_v1`.

The root imports the three sealed anchors. The draft anchors stay outside the root.
[Freeze audit](audits/2026-11-24-freeze-kernel-estimates-101.md)

### 2026-11-24 — §8.2 sealed: `local:prop-higgsdet-sdet` proved; rulings R-044–R-047

This entry covers the author's approval (A-030) and the readings in R-044.
- `deterministic_components_solution_norms_v1` (`local:prop-higgsdet-sdet`, L9360–9371) is frozen in
  `Frozen/Section8/DeterministicComponents.lean` and SEALED at once. Its thin provider re-exports
  `Proofs.deterministic_components_solution_norms_internal` (#548). §8.2 is now PROVED under
  Assumption B as printed. This completes R-043 option (a) for F-78a.
- R-045 records the author's #101 decisions D1–D9, R-046 the four readings of the §8.5 map, and
  R-047 the F-78a R2 decision (σ-threading on demand).

[Seal audit](audits/2026-11-24-seal-deterministic-components.md)

### 2026-11-24 — §8.5 nonlinear estimates: X-terms, nonresonant, remainder cross terms (internal)

These are internal steps for #105, with no anchor change. They continue the pattern of #550 (scans
S33-P and S33-Q, both independently reviewed). Each lemma treats one equivariant Q and one
direction, and splits the remainder as W = Wd + Wr.
- `LocalTheory/NonlinearXTerms.lean` gives `Proofs.nlXterms_bilinear_le` (L9536–9547). Its forcing
  is the A-028 X-forcing. The proof combines:
  - the covariant product rule, applied only on slices with finite norms;
  - the A-024 negative product and high–low estimates;
  - A-019;
  - a passage from the capped post-Duhamel sums to `nlNorm` under the per-pair integrability guards.
- `LocalTheory/NonlinearNonresonant.lean` gives `Proofs.nlNonres_bilinear_le` (L9781–9825). It uses
  A-024 low–high e2 and high–low on the two sectors. These sectors are disjoint at admissible
  scales, and the sum is split only where it is summable.
- `LocalTheory/NonlinearRemainderTerms.lean` gives `Proofs.nlRemainderTerms_bilinear_le`, the three
  cross terms of L9851–9890. It uses three A-024 product-estimate instances and A-019. As
  `local:rem-nl-remainders` requires, there is no ‖Wd‖² term.

The modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-nonlinear-estimates-2.md)

### 2026-11-24 — §8.5 nonlinear estimates: Y high–high, total derivative, stochastic low (internal)

Internal steps for #105, with no anchor change. Scan S33-P drafted the statements and an
independent review checked them. Each statement covers one equivariant Q and one direction. The
second input is split as W = Wd + Wr: Wd uses norms that §8.2 controls, and Wr uses the remainder
norm of the ball. The premises are only Assumption B as printed, the kernel predicates and the
A-024 support conditions.
- `LocalTheory/NonlinearYHighHigh.lean`: `Proofs.nlYHighHigh_bilinear_le` (L9640–9655), proved by one
  A-024 high–high e1 instance together with a weight shift.
- `LocalTheory/NonlinearTotalDerivative.lean`: `Proofs.nlTotalDerivative_bilinear_le` (L9697–9711),
  proved by A-024 high–high e2, with A-019 for Wr.
- `LocalTheory/NonlinearStochasticLow.lean`: `Proofs.nlStochasticLow_bilinear_le` (L9737–9752),
  proved by A-024 low–high e1 together with the η-shift.

In each estimate the Wd coefficient is a constant and the Wr coefficient is `T^{(1−λ₁)/2}`. Both are
at least as strong as the source. The modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-nonlinear-estimates.md)

### 2026-11-24 — §8.2 deterministic blocks proved internally

This is an internal step for #105, with no anchor change.
`LocalTheory/DeterministicSolutionNorms.lean` proves
`Proofs.deterministic_components_solution_norms_internal`. Its statement is the exact text of
`local:prop-higgsdet-sdet` (L9360–9371) proposed in scan S32-M. An independent review found that
text READY FOR AUTHOR, but it is not yet approved. The proof combines the four inputs N-L1 to N-L4
and absorbs the T-powers with one parameter filter. Once the author approves the text, it can be
frozen and sealed at once with this theorem as provider. The module is imported by the root.
[Proof audit](audits/2026-11-24-proof-audit-deterministic-solution-norms.md)

### 2026-11-24 — §8.2 deterministic blocks: the four inputs (internal)

Internal steps for #105, with no anchor change. Scan S32-N splits the proof of the §8.2 statement
`local:prop-higgsdet-sdet` (L9360–9371) into lemmas, and an independent review checked them. That
statement's exact text awaits author approval. This change lands the four input lemmas; the
assembly follows separately.
- `LocalTheory/DeterministicLinearBlock.lean` (N-L1, N-L1★) bounds the cut-off linear blocks for
  every class-2κ propagation v of H₀, using the R-037 reading of L7913, the split
  v = (v − v⁻) + v⁻, and A-020. It also proves that such a propagation exists.
- `LocalTheory/DeterministicHiggsBlocks.lean` (N-L2) and
  `LocalTheory/DeterministicConnectionBlocks.lean` (N-L3) give the Duhamel parts of the Higgs and
  connection blocks (L9384–9506). They go through A-019 and the weighted Schauder estimate A-021,
  in terms of the §5 continuity norms.
- `LocalTheory/DeterministicWitness.lean` (N-L4) gives the §5 witness under Assumption B as printed,
  with its size bounds. It combines N1, A2 and the weighted existence at σ = 2κ.

The modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-deterministic-blocks.md)

### 2026-11-24 — §8.4 projected estimates and propagation linearity (internal)

These are internal steps for #105, with no anchor change:
- `LocalTheory/ParacontrolledSpecific.lean` proves `Proofs.paracontrolled_specific_one` through
  `_four` (B1–B4, scan S31-L, independently reviewed). They are the four printed terms of
  `local:cor-paracontrolled-specific` (L10487–10565), each bounded by the right side of the sealed
  A-028 estimate. The counterterms come from the identities of `ParacontrolledForcing.lean`.
- `Heat/CovHeatPropagationLinear.lean` shows that `IsCovHeatPropagation` is linear.
  - The zero datum propagates to the zero solution, and scaling works on any background
    (`isCovHeatPropagation_zero`, `IsCovHeatPropagation.smul`).
  - Sums and differences of propagations are propagations on a background with smooth
    positive-time slices (`IsCovHeatPropagation.add`, `.sub`).
  - Each statement needs its hypotheses: the worker found counterexamples without `0 < κ`, and
    without smoothness of the background.

Both modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-specific-linearity.md)

### 2026-11-24 — §8.4 tensor projections and §8.5 fixed-point ball (internal)

Internal steps for #105 (scan S31-L Jobs B and C, independently reviewed), with no anchor change:
- `LocalTheory/ParacontrolledForcing.lean` covers the projections of the sealed A-028 tensor
  estimate for `local:cor-paracontrolled-specific` (L10487–10565):
  - B0 bounds any equivariant projection by the tensor seminorm;
  - B0′ is the A-028 estimate composed with one projection;
  - Bx1–Bx4 are the covariances of an orthonormal basis of 𝒴;
  - Bk1–Bk3 are the three counterterm identities −Cov^𝔤_𝔤, −Cov^𝔤_V and −Cov^V_𝔤;
  - Bz1–Bz3 are the zero cross-covariances.

  The four projected estimates B1–B4 follow separately.
- `LocalTheory/LocalBall.lean` holds the typed five-component carrier of `local:eq-ball`
  (L10575–10588), with internal definitions `LocalUnknowns`, `localUnknownsDist` (the printed
  maximum of five norms), `IsLocalBlockSupported` and `localBall`. On top of these it proves:
  - the pseudometric facts, and separation, which uses the normalisation at inadmissible scales;
  - completeness;
  - a Banach fixed point with genuine uniqueness;
  - the Cauchy property from uniform defects, and the limit bound;
  - uniform reconstruction in S^{1−λ,0} (C7a) and in L^∞ (C7), as L10647–10665 needs.

Both modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-paracontrolled-ball.md)

### 2026-11-24 — F-78a: §5 existence on a 2κ background; §8 smallness (internal)

Internal steps for #105 and #103, with no anchor change:
- `Deterministic/WeightedBackgroundExistence.lean`:
  `Proofs.exists_deterministicSystemSol_with_estimates_of_weightedBackground`. This is the sealed
  §5 existence with estimates (L6704–6712) for deterministic backgrounds of any curvature weight
  `σ ∈ [κ, 1/2)`, chosen after ϰ. At `σ = κ` it specializes to the sealed anchor. The Higgs trace
  and the three estimates are the κ-weighted ones. G4 at `τ = σ` raises the Higgs weight from σ to
  κ on each prefix. With N1 (2κ background from finite loss factor), this completes the §5 side
  of R-043 option (a).
- `LocalTheory/NonlinearEstimates.lean` adds two results:
  - `Proofs.deterministicSmallness_le_of_assumptions` is the display L9206–9209;
  - `Proofs.eventually_deterministicSmallness_le_of_assumptions` is L9211. For γ₀ > 2, eventually in
    ϰ and for every threshold c₁, it gives a horizon T₀ ∈ (0, 1/128] such that Assumptions B and
    higgs-initial imply the §5 smallness condition.

The new module is imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-weighted-existence.md)

### 2026-11-24 — F-78a: §5 estimates on a 2κ background (internal)

Internal steps toward R-043 option (a) for #105 and #103, with no anchor change. The §5 results
are being extended to backgrounds whose curvature weight `σ ≥ κ` is decoupled from the Higgs
exponent `κ`. The landed theorems are unchanged, and the new versions specialize to them at
`σ = κ`.
- `Deterministic/WeightedBackground.lean` holds three results:
  - `isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top` shows that a flow with finite
    loss factor (Assumption B, L9184–9190) is a deterministic background of weight 2κ (the L10669
    footnote);
  - `deterministicContinuityNorm_mono_weight` is weight monotonicity of the continuity norm;
  - `exists_regularLinearHiggs_with_covHeatPropagation_of_weight` gives the class-κ linear Higgs
    evolution of Lʳ data on a weight-σ background.
- `Deterministic/WeightedBackgroundEstimates.lean` gives σ-versions of the rough and regular
  linear-Higgs norm estimates (`…_of_weight`). It also gives
  `exists_regularHiggsContinuityNorm_le_of_weight`, which takes a τ-weighted Higgs input,
  `κ ≤ τ ≤ σ`.

Both modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-weighted-background.md)

### 2026-11-24 — §5 large-Higgs existence (internal)

Internal steps for #103, with no anchor change:
- `Deterministic/LargeHiggsExistence.lean` covers the startup. It contains the short-time large-Higgs
  solution with the strong Lʳ trace and a finite weighted norm on a prefix, uniqueness on positive
  restart overlaps, and a value bound away from zero that is uniform in the horizon (L7033–7035).
- `Deterministic/LargeHiggsContinuation.lean` contains
  `Proofs.exists_largeHiggs_of_finite_connectionContinuityNorm` (L6748–6749). It is the large Higgs
  field driven by a given connection correction, on the full horizon, with finite weighted
  continuity norm. The proof combines a uniform first-jet bound on positive slabs, a uniform scalar
  restart and gluing by overlap uniqueness.

Both modules are imported by the root. FINDINGS F-78a is refreshed for the R-043 option (a) plan.
[Proof audits](audits/2026-11-24-proof-audits-large-higgs-existence.md)

### 2026-11-24 — §8.4 e1 sealed; covariant local well-posedness frozen

Following the author's approvals (A-029, R-043):
- **e1.** `trichotomy_one_v1` (`local:eq-trichotomy-e1`, L10129–10137) is frozen in
  `Frozen/Section8/TrichotomyOne.lean`, next to e2 and e3 in `Section78Draft`, under their split
  group `local:lem-trichotomy` (R-037). It is SEALED at once: its thin provider
  `Proofs/Section8/TrichotomyOne.lean` re-exports `Proofs.trichotomy_one_internal` (#539, audited).
  All three trichotomy estimates of `local:lem-trichotomy` are now PROVED.
- **Local well-posedness.** `covariant_local_wellposedness_v1` (`main:thm-covariant-local`,
  L1795–1814) is frozen as `DRAFT_SORRY` in `Frozen/Main/CovariantLocalWellposedness.lean`, with an
  empty quarantined provider. Its proof needs §8.5 (#105) and the stochastic enhancement (#106).
- **§8.2.** The author chose option (a) for F-78a: keep Assumption B and extend the §5 results
  internally to 2κ curvature weights. Its exact text comes separately.

[Seal and freeze audit](audits/2026-11-24-seal-trichotomy-one.md)

### 2026-11-24 — §8.4 trichotomy e1 (internal, statement not yet approved)

`LocalTheory/TrichotomyOne.lean` proves `Proofs.trichotomy_one_internal`, the e1 estimate of
`local:lem-trichotomy` (TeX L10129–10137, proof L10151–10175), in both Duhamel forms. The
statement is the draft `trichotomy_one` of scan S30-I. An independent statement review passed it
as ready for the author, but the author has **not** approved it yet. This is therefore an
internal theorem, not the source result, and it is not frozen.
- Like the SEALED e3, it omits the auxiliary M and W_M, so it is stronger than the printed lemma.
- The proof uses the SEALED §7 Schauder estimates (`covariant_schauder_one` and `_two`) and the
  q0 exponent closure of the e2/e3 proofs.

Once the author approves the exact text, the freeze adds a thin provider and seals the anchor.
[Proof audit](audits/2026-11-24-proof-audit-trichotomy-one.md)

### 2026-11-24 — §5 remainder closing and large-Higgs uniqueness (internal)

Internal steps for #103, with no anchor change. They serve the consumers that follow
`prop:Sdet-higgsdet-estimates` (L6748 onward, L6994 onward, L7310, L7524):
- `Deterministic/HiggsRemainderClosing.lean`:
  `Proofs.exists_higgsRemainderNorm_le_of_system_bounds`, the closing estimate of the Higgs
  remainder for the actual witnesses (L7059–7113). It combines finite-jet startup decay, the
  order-one terminal forcing bound on each positive prefix, and the scalar continuity argument.
  The case `R = 0` vanishes genuinely.
- `Deterministic/LargeHiggsUniqueness.lean`: `Proofs.largeHiggs_eqOn`, uniqueness of the large
  Higgs field in the strong-trace class (L6747–6749). The proof is an L² energy argument, using
  the skew action, monotonicity of `u ↦ |u|²u` and the two Lʳ traces. The S30-H statement review
  found it is needed to apply the existential witnesses on prefixes.
Both modules are imported by the root.
[Proof audits](audits/2026-11-24-proof-audits-wave31.md)

### 2026-11-24 — Section 5 existence sealed: `prop:Sdet-higgsdet-estimates` proved

The A-026 anchor `exists_deterministicSystemSol_with_estimates_v1` (`prop:Sdet-higgsdet-estimates`,
L6726–6739, R-041) is SEALED through its registered provider
`Proofs/Section5/DeterministicSystemExistence.lean`. With the uniqueness companion (#533), both
§5 anchors are PROVED.

New internal steps:
- `Deterministic/SystemShortTime.lean`, `SystemShortTimeRegularity.lean` and
  `SystemShortTimeForcing.lean`: the short coupled solution at the rough initial face (L6921,
  "small adaptations" in the source). Its ingredients are the weighted flat fixed point,
  positive-slab regularity, the half-window second-jet bound and the uniform coupled-forcing
  bound.
- `SystemEstimates.lean` (appended): the uniform zero trace of the affine remainder.

The provider fixes `C₀`, then `ϰ`, then `c₁` and `K = max` of the bootstrap and energy constants,
before `T` and the data. From the smallness it builds the rough and regular linear propagations.
It starts with the short-time branch and continues to `T` under the bootstrap's prefix bound. It
then reads off the three estimates and the little-𝒞^{−κ} trace. The rough data are handled
directly: no limiting argument over nonlinear solutions (L6742) is needed (FINDINGS F-§5).

Audit notes:
- The frozen hypothesis `IsDistribution Hrough₀` is unused, because the propagation implies it.
- The finiteness of the total Higgs current norm, which the energy lemma also proves, is not
  part of the frozen conclusion. The energy estimate is still not vacuous: its right side is
  finite for the constructed pair.

[Proof audits](audits/2026-11-24-proof-audits-section5-existence.md) ·
[Seal audit](audits/2026-11-24-seal-section5-existence.md)

### 2026-11-24 — Section 8 paracontrolled estimate sealed

The A-028 anchor `paracontrolled_estimate_v1` (`local:prop-paracontrolled`, L10078–10092, R-042)
is SEALED through a thin provider. It is proved by the internal theorem
`Proofs.paracontrolled_estimate_internal`, which rests on the SEALED summed X-structure
(`Proofs.paracontrolled_structure_internal`).
- Eighteen reviewed internal statements of scan S28-F support it, in three new #105 files:
  `LocalTheory/ParacontrolledTensors.lean` (resonant cap, tensor split, contraction, zero cases,
  seminorm triangle), `LocalTheory/ParacontrolledReconstruction.lean` (weighted reconstruction
  of `W`, regularity of both products) and `LocalTheory/ParacontrolledEstimate.lean` (p1
  majorant, weighted Schauder inputs, assembly). All three are imported by the root.
- The zero-data case vanishes through the renormalized tensor entry, also when the
  reconstruction norm is infinite. The standing premise `ρ ∈ mollifierClass` is not needed by
  the proof: the counterterm coefficient cancels through the contraction.
All three §8 theorems of A-028 are now PROVED.
[Proof audit](audits/2026-11-24-proof-audits-section8-estimate.md) ·
[Seal audit](audits/2026-11-24-seal-section8-estimate.md)

### 2026-11-24 — Section 8 X-structure sealed

The A-028 anchors `paracontrolled_structure_localized_v1` (`local:eq-structure-frequency-localized`,
L10313–10328) and `paracontrolled_structure_v1` (`local:eq-structure`, L10313–10321) are SEALED
through thin providers under `Proofs/Section8/`. The proofs are the internal theorems
`Proofs.paracontrolled_structure_localized_internal` and `Proofs.paracontrolled_structure_internal`
in `LocalTheory/ParacontrolledStructure.lean`. Downstream proofs use these internal theorems or the
sealed exports, never a provider.
- The localized estimate splits on the scales. Far scales use the SEALED `trichotomy_two` with the
  non-comparable comparator; near scales use the three-piece bound.
- The summed estimate treats zero norms first, by genuine vanishing of the blocks. It obtains
  `Wsum` as a genuine sum from the finite norm and expands the capped sectors by an exact
  `HasSum` identity, with a constant uniform in the cap `J`.
- Nine reviewed internal statements of scan S28-F support the two assemblies.
`paracontrolled_estimate_v1` remains `DRAFT_SORRY`; its internal steps are in progress on #105
(the three files allocated there have not landed yet).
[Proof audit](audits/2026-11-24-proof-audits-section8-structure.md) ·
[Seal audit](audits/2026-11-24-seal-section8-structure.md)

### 2026-11-24 — Section 5 uniqueness companion sealed

The A-026 anchor `deterministicSystemSol_eqOn_of_continuityNorm_lt_top_v1` (R-041 option (a):
uniqueness of the §5 pair in the class of finite continuity norms, L6706–6711, L6828–6835) is
SEALED through its registered provider `Proofs/Section5/DeterministicSystemUniqueness.lean`.
The short-prefix contraction `Proofs.exists_deterministicSystem_eqOn_short_prefix`
(`Deterministic/SystemUniqueness.lean`) gives equality on a prefix `(0, t₀]`. It uses the
difference bound `exists_deterministicSystem_difference_firstJet_prefix_le`, with every
difference norm finite before `toReal`. Positive-slab uniqueness
(`deterministicSystem_eqOn_of_eq_left`, `Deterministic/SystemPositiveSlab.lean`) carries the
equality through `T`. FINDINGS F-§5: the uniqueness obligation is discharged; the construction
and continuation remain for the existence anchor.
[Proof audit](audits/2026-11-24-proof-audits-wave29.md) ·
[Seal audit](audits/2026-11-24-seal-section5-uniqueness.md)

### 2026-11-24 — §5 bootstrap, restart, continuation and difference bound (internal)

Internal steps for #103; no anchor change. Toward `exists_deterministicSystemSol_with_estimates_v1`
and the uniqueness companion (A-026):
- `Deterministic/SystemRestriction.lean`: horizon monotonicity of covariant heat propagation and of
  the covariant Hölder norm.
- `SystemBootstrap.lean`: the prefix bootstrap of the running norms (L6923–6965).
- `SystemFlatTrace.lean`: the flat first-jet estimate from a weak zero trace (L6921, L7054–7057).
- `HiggsRemainderEstimates.lean`: first-jet decay of the remainder from finite jets (L7054–7063).
- `RegularLinearHiggs.lean`: the regular linear Higgs with strong Lʳ trace (L6815–6816, L6894).
- `SystemPositiveSlab.lean`: C¹ paths of smooth fields, positive-slab uniqueness from one slice,
  and the uniform restart window (L6921).
- `SystemExistence.lean`: continuation to the full horizon under a common prefix bound (L6921).
- `SystemUniqueness.lean`: the short-prefix difference bound for the uniqueness companion.
The short-time construction at the rough initial face (L6921) remains, in
`SystemShortTime.lean` (in progress).
[Proof audits](audits/2026-11-24-proof-audits-wave28.md)

### 2026-11-24 — Section 8 enhanced data and X-structure frozen

The lead orchestrator froze the A-028 packet for #105 (R-042) under `Frozen/Section8/`. The ten
definitions of `local:def-enhanced-data-set` (TeX L9252–9349) and `local:prop-paracontrolled`
(L10078–10082) are SEALED and imported by the root module: the enhanced ansatz, derivative and
data carriers, the linear blocks, the covariance tensor, the constructor at `ε = 2^{-m}`, the
equivariant tensor projections with their seminorm, and the size and distance. The theorems
`paracontrolled_structure_localized_v1` and `paracontrolled_structure_v1`
(`local:lem-X-structure`, L10313–10328) and `paracontrolled_estimate_v1`
(`local:prop-paracontrolled`, L10078–10092) are `DRAFT_SORRY`, with empty quarantined providers
under `Proofs/Section8/`. The interface is shared with #106, whose consumer check found no change
needed. The internal steps continue on #105 (`LocalTheory/ParacontrolledMap.lean`,
`LocalTheory/ParacontrolledStructure.lean`).
[Freeze audit](audits/2026-11-24-freeze-section8.md)

### 2026-11-24 — Section 5 existence and uniqueness frozen

The lead orchestrator froze the two A-026 anchors for `prop:Sdet-higgsdet-estimates` (TeX
L6726–6739, R-041) and the eighteen A-027 definitions they use under `Frozen/Section5/`.
`exists_deterministicSystemSol_with_estimates_v1` and the companion uniqueness theorem
`deterministicSystemSol_eqOn_of_continuityNorm_lt_top_v1` are `DRAFT_SORRY`, with empty
quarantined providers under `Proofs/Section5/`. The eighteen definitions are SEALED and imported
by the root module. Their declaration texts moved unchanged, with narrower `variable` contexts, from `Deterministic/System.lean`,
`Deterministic/ConnectionCorrection.lean` and `YMFlow/RoughBackground.lean`, which now import
them publicly (A-017 precedent). The construction, continuation and uniqueness are proof
obligations (`FINDINGS.md` F-§5); the internal steps continue on #103.
[Freeze audit](audits/2026-11-24-freeze-section5.md)

### 2026-11-24 — §5 budget, linear norms, energy lift, large Higgs and remainder (internal)

Internal steps for #103, no anchor change.
- `Deterministic/SystemEstimates.lean`: the finite background losses, the rough and regular
  linear-norm comparisons (L6837–6844, L6898–6901) and their additivity, continuity of the
  scaled running norms, and the conditional energy lift (L6735–6736, L6967–6991).
- `LargeHiggsTraceEstimates.lean`: the large-Higgs bounds and norm drops from the strong Lʳ trace
  (L6994–7045).
- `HiggsRemainderEstimates.lean`: the remainder equation with its weak zero trace (L7054–7057)
  and the current replacement (L7115–7135). The current replacement is a CONDITIONAL internal
  lemma whose hypotheses are estimates of the §5 proposition, not the source result.

Normalization remark from the E2 audit: `Torus2` has volume 4π², so the TeX step
‖h₀‖ᵣ^{−2} ≤ ‖h₀‖ₚ^{−2} (normalized measure) carries a factor (4π²)^{1/p−1/r}. The Lean statement
absorbs it into its budget Λ.
[Proof audits](audits/2026-11-24-proof-audits-wave27.md)

### 2026-11-24 — §5 system estimates and §8 X-structure pieces (internal)

Internal steps for #103 and #105, no anchor change.
- #103, §5: the comparison of the continuity norm with pointwise jets
  (`Deterministic/SystemNormTransfer.lean`); the L6852 connection bound and the L6880 regular
  Higgs estimate (`SystemEstimates.lean`); uniform decay from a weak zero trace and the
  little-`𝒞^{−κ}` Higgs trace from the linear traces (`SystemInitialTrace.lean`); the
  zero-trace scalar terminal words (`RestartEstimates.lean`); and the horizon-restriction
  lemmas that let consumers reapply the §5 result on `[0,t]` (`SystemRestriction.lean`).
- #105, §8: the r1–r3 sector sums and the near-scale absorption (`ParacontrolledMap.lean`), and
  the comparable-scale pieces and the non-comparable comparator of `local:lem-X-structure`
  (`ParacontrolledStructure.lean`).
[Proof audits](audits/2026-11-24-proof-audits-wave26.md)

### 2026-11-24 — Section 7 integral Duhamel commutator sealed

The A-025 anchor `weighted_dyadicDuhamel_bilinear_commutator_le_v1`
(`kernel:lem-commutator-integral`, TeX L8736–8742) is SEALED through its registered provider.
The provider derives the frozen Y form from the internal generic core with an explicit
`0 ≤ C₀` in `LocalTheory/DuhamelBilinearCommutator.lean`. The core uses the frozen-cutoff
value and gradient bounds and the a priori bound `‖G(s)‖ ≤ K s^{η/2}`
(`LocalTheory/FrozenCutoffDuhamel.lean`), the integral identity and trace, the
finite-regularity Duhamel representation (`YMFlow/RoughBackgroundScalarDuhamel.lean`), the
public smooth slab approximation (`Heat/SlabSmoothApproximation.lean`), and the cutoff-heat
exports and integrable-majorant iterated integral of `LocalTheory/DuhamelCommutator.lean`.
[Proof audits](audits/2026-11-24-proof-audits-section7-integral-commutator.md) ·
[Seal audit](audits/2026-11-24-seal-section7-integral-commutator.md)

### 2026-11-24 — Section 7.3 products and Section 7 Duhamel commutators frozen

The lead orchestrator (Bjoern Bringmann's session, from the #513 handoff) froze the seven
A-024 §7.3 anchors (TeX L8842–9180, R-039) and the two A-025 commutator anchors (L8736–8742,
L8793–8798, R-040) under `Frozen/Section7/`. The seven §7.3 anchors and the derivative
commutator are SEALED. Their thin providers under `Proofs/Section7/` use the
`LocalTheory/ProductEstimates.lean` proofs from #509 and the derivative-commutator proof with
the A7 case analysis. The integral commutator `weighted_dyadicDuhamel_bilinear_commutator_le_v1`
is `DRAFT_SORRY`, with an empty quarantined provider. Its internal steps are in progress on #105:
the a priori bound, the frozen-cutoff bounds, the finite-regularity Duhamel representation and
the smooth slab approximation, then the integral identity and the core.
[Seal audit](audits/2026-11-24-seal-section7-products-commutators.md)

### 2026-11-24 — Admissible time scale and explicit flat covariance integrals

A-022 registers the periodized circle and flat torus kernel definitions and
`explicit_integrals` from TeX L11808–11818. The existing flat heat modules
re-export the same definitions. The proof uses the fourfold covariance
reduction and the flat estimate for the dyadic mollifier scales.

A-023 registers `admissible_timescale` from TeX L13392–13396. Its provider
combines the prescribed rough background and aligned gauge, the Higgs size
bounds, and the deterministic smallness and initial-class conclusions on the
same horizon. Both theorem providers are registered for the combined replay.

### 2026-11-24 — Section 8.4 trichotomy estimates

[PR #482](https://github.com/skycao/SYMH_global_Lean/pull/482) supplies both
registered providers for the A-020 trichotomy estimates. The seals give the
Section 8 nonlinear analysis the e2 estimate with both kernel choices and
the e3 estimate for the curvature-free operator.
[Seal audit](audits/2026-11-24-seal-section8-trichotomy.md)

### 2026-11-24 — Section 7.2 Schauder estimates

[PR #476](https://github.com/skycao/SYMH_global_Lean/pull/476) supplies all
eight registered A-021 providers through the combined
[landing #478](https://github.com/skycao/SYMH_global_Lean/pull/478). The
unweighted and weighted estimates cover both kernel choices, the time bounds,
and both bilinear forms. The frozen imports give the local-theory proofs
access to these estimates.
[Seal audit](audits/2026-11-24-seal-section7-schauder.md)

### 2026-11-24 — Section 7 mixed heat-kernel derivatives

[PR #474](https://github.com/skycao/SYMH_global_Lean/pull/474) supplied the
two registered A-020 proofs for TeX L8441–8449 and L8451–8458. The seals
make both mixed estimates available through the root import. The proofs cover
unlocalized, dyadic, and mollified kernels, with the extra source time letter
in the second estimate.
[Seal audit](audits/2026-11-24-seal-section7-mixed-kernels.md)

### 2026-11-24 — Section 8 curvature-free Duhamel approximation

[PR #470](https://github.com/skycao/SYMH_global_Lean/pull/470) supplies the
registered proof of the A-020 curvature-free Duhamel approximation. The
seal uses that provider and adds the frozen theorem to the root import
closure. The short-lag curvature bounds also support the curvature-weighted
comparison.
[Seal audit](audits/2026-11-24-seal-duhamel-approximation-no-f.md)

### 2026-11-24 — Section 10 stochastic estimates and Section 6 restart support

[PR #436](https://github.com/skycao/SYMH_global_Lean/pull/436) supplies the
ten registered A-018 proofs for the forced response, smooth curl expectation,
cross terms, and fluctuations. The seals preserve the frozen statements and
make the estimates available to the downstream stochastic and global proofs.
[Seal audit](audits/2026-11-24-seal-section10-wave9.md)

[PR #437](https://github.com/skycao/SYMH_global_Lean/pull/437) supplies the
deterministic restart, forcing, and energy-decrease support for #103. The
connection correction jets can use its Higgs current and weighted time norms.

### 2026-11-24 — Section 7 linear evolution and solution norms

The registered providers in [PR #433](https://github.com/skycao/SYMH_global_Lean/pull/433)
supply the proofs for the A-019 solution-space Hölder and weight-shift anchors and
the two A-020 linear-evolution anchors. The four seals use the existing approved
types and enter the root import closure. The shorter-horizon dyadic floors and
time-letter estimates support the pending Schauder and trichotomy proofs.
[Seal audit](audits/2026-11-24-seal-section7-wave6.md)

### 2026-11-23 — Local estimate statements in §§7–8

A-020 and R-037 record the seven exact #105 theorem types for the two mixed
kernel displays, the two revised linear-evolution displays, trichotomy e2
and e3, and the curvature-free Duhamel comparison. Each is
**FROZEN_UNPROVED** with a quarantined provider. The proof work includes
the finite-loss curvature weights (F-78a) and the shorter-horizon dyadic
scale step (F-8c).
[Exact statement audit](audits/2026-11-23-sec78-exact-frozen-statement-audit.md)

### 2026-11-23 — Restart, covariance, and Mehler inputs

[PR #344](https://github.com/skycao/SYMH_global_Lean/pull/344) integrated the
conjugated curvature-kernel equation (#108), the flat variance subtraction and
torus-to-plane defect (#106), and measurable representatives of the prescribed
smooth curvature fields (#104 and #105). The exact landing passed the focused
checks, axiom checks, and full kernel replay.

[PR #348](https://github.com/skycao/SYMH_global_Lean/pull/348) integrated the
conditional probability bound for early restart endpoints (#104), the full
finite-time \(L^p\) limit of the flat variance after subtraction (#106), and the
cutoff equation for a forced profile minus the time-shifted stationary Mehler
model (#108). The combined tree passed the full landing gate. The next uses are
the short-time inverse restart maximum, the covariance comparison with the
covariant rows, and the estimate of the actual Mehler forcing.

[PR #354](https://github.com/skycao/SYMH_global_Lean/pull/354) integrated the
singular-start scalar Duhamel, jump moment, curl split, and common-event
window-field identities (#107), together with the solution-norm limits and
series on the one-sided terminal interval (#105). The batch passed the full
landing gate. The Section 10 providers can use the singular-start transfers
and field identity, and the local fixed-point assembly can use the norm limit
and series results.

[Integration audit](audits/2026-11-23-restart-covariance-mehler-landings.md)

### 2026-11-23 — Section 7 approved theorem statements

A-019 and R-034 record the approved Section 7 statements for #105. The three
anchors cover solution-space Hölder regularity, comparison of regularities
and weights, and the pointwise curvature estimate for every derivative
order. Each anchor has one manifest-authorized proof body and a quarantined
provider. Their Lean status is **FROZEN_UNPROVED**. The two linear evolution
statements await revised types after the §8 Assumption B scope finding.

[Exact statement audit](audits/2026-11-23-sec7-exact-frozen-statement-audit.md)

### 2026-11-22 — Shared norms and parameters for local theory

Bjoern Bringmann's revision 3 defines 47 whole-file `SEALED` anchors under
`Frozen/Params/` (9), `Frozen/CurvNorm/` (9), and `Frozen/Local/` (29). The split
preserves the approved declaration blocks byte for byte. The manifest records
the native ABI hashes, transitive definition closures, and pinned source ranges
under A-017. The two derivative-word definitions retain their existing public
import path through `Heat/IteratedCovariantKernelGradients.lean`.
[Author approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7084245436)

The definitions supply a common interface for the covariant heat estimates
(#101), the dyadic local construction (#105), cutoff convergence (#106), and the
refined stochastic estimates (#107). Each campaign still tracks its proof obligations.
[Freeze audit](audits/2026-11-22-shared-norms-freeze.md)

### 2026-11-21 — Parallel Lean proof batches (UTC)

The little negative Hölder completion and both A-007 gauge-action seals landed in
[PR #147](https://github.com/skycao/SYMH_global_Lean/pull/147). The Higgs action extends
the given compact matrix-group representation. The connection action extends the
affine matrix formula on the prescribed one-form carrier. Both converge along every
pair of smooth approximations in the approved norms.

The two approved rough-data propagators are sealed in [#89](https://github.com/skycao/SYMH_global_Lean/issues/89).
They give existence and uniqueness with the frozen trace, positive-time equation and weighted
supremum bound on every `T > 0`. The [seal audit](audits/2026-11-21-seal-rough-heat-propagation.md)
records the unchanged statement interfaces and independent reviews.

Wenhao's global smooth Yang–Mills flow provider landed in [PR #144](https://github.com/skycao/SYMH_global_Lean/pull/144).
[PR #149](https://github.com/skycao/SYMH_global_Lean/pull/149) fixed the combined import with the
covariant heat kernel by sharing the torus spatial derivative. [PR #142](https://github.com/skycao/SYMH_global_Lean/pull/142)
seals A-010 and delivers [#43](https://github.com/skycao/SYMH_global_Lean/issues/43).

The flat heat semigroup, its Fourier representation and Duhamel formula landed in [PR #115](https://github.com/skycao/SYMH_global_Lean/pull/115).
The smooth Yang–Mills continuation bound landed in [PR #116](https://github.com/skycao/SYMH_global_Lean/pull/116).
The reviewed proof map and source inventory landed in [PR #111](https://github.com/skycao/SYMH_global_Lean/pull/111).
The [campaign index](https://github.com/skycao/SYMH_global_Lean/issues/96) defines the scope of each batch.

For each row, the targeted builds, exact-type checks, and standard-axiom checks passed
on the recorded PR head. `scripts/check_all.sh` and kernel replay passed against
the current base before merging. Fresh replays covered 124 project modules in the
root closure through #141 and 157 in #146. The PR descriptions record the independent
reviews and full verification reports.

| Campaign | Delivery | UTC merge | Merge commit | Exact checks | Gate seconds | Individual replays | Report |
| --- | --- | --- | --- | ---: | ---: | ---: | --- |
| #97 | Covariant commutators and continuous-input temporal estimates | 04:35:38 | `af71bb8f1572` | 27 | 638.12 | 43 | [PR #118](https://github.com/skycao/SYMH_global_Lean/pull/118) |
| #112 | Joint stopped and partially conditioned cylindrical Wiener laws | 04:51:44 | `e1ed10cb66c8` | 57 | 628.05 | 45 | [PR #119](https://github.com/skycao/SYMH_global_Lean/pull/119) |
| #88 | Coefficient expansions and continuous mild Volterra evolution | 05:04:57 | `ed334cd41f48` | 43 | 576.45 | 47 | [PR #120](https://github.com/skycao/SYMH_global_Lean/pull/120) |
| #99 | Represented distributions and fixed-gauge isometries | 05:19:09 | `3a08893d37ce` | 39 | 593.07 | 49 | [PR #121](https://github.com/skycao/SYMH_global_Lean/pull/121) |
| #100 | Stopped-slab gluing, relative stopping times and restart conditioning | 05:32:49 | `b2b9d417a1d0` | 40 | 590.80 | 51 | [PR #122](https://github.com/skycao/SYMH_global_Lean/pull/122) |
| #97 | Bochner and covariance identities, Casimir maps and integrable cutoff increments | 05:47:00 | `d6a74b91156c` | 17 | 602.65 | 51 | [PR #123](https://github.com/skycao/SYMH_global_Lean/pull/123) |
| #88 | Continuous-to-C¹ propagation, mild uniqueness and provable restart | 06:01:07 | `0e1f7fe82dd0` | 30 | 639.38 | 52 | [PR #124](https://github.com/skycao/SYMH_global_Lean/pull/124) |
| #106 | Finite-interval Gaussian law and deterministic interval-step isometry | 06:15:15 | `afc202313568` | 32 | 661.07 | 54 | [PR #125](https://github.com/skycao/SYMH_global_Lean/pull/125) |
| #99 | Distributional Fourier heat summability and estimates in the extended negative norm | 06:29:31 | `c1168fa27fab` | 20 | 658.61 | 54 | [PR #126](https://github.com/skycao/SYMH_global_Lean/pull/126) |
| #97 | Integrable-input cutoff estimates and bounds with an explicit Hölder primitive | 06:43:10 | `bfaeb2768621` | 9 | 637.50 | 54 | [PR #127](https://github.com/skycao/SYMH_global_Lean/pull/127) |
| #88 | Differentiated mild evolution, interior classical derivatives, reversed-adjoint duality and fixed-slab L¹ stability | 06:58:01 | `c7856c2d01d1` | 55 | 675.24 | 58 | [PR #128](https://github.com/skycao/SYMH_global_Lean/pull/128) |
| #106 | Closed scalar cylindrical L² extension and smooth finite-window pathwise comparisons | 07:11:59 | `5eeff3b5ed54` | 33 | 674.09 | 61 | [PR #129](https://github.com/skycao/SYMH_global_Lean/pull/129) |
| #100 | Capped certificate lifetime, strict lower-tail union bound and adapted stopping criterion | 07:28:32 | `98355f0b61cd` | 10 | 677.71 | 62 | [PR #130](https://github.com/skycao/SYMH_global_Lean/pull/130) |
| #99 | Fourier coefficient recovery and rapid decay for smooth tests | 07:43:22 | `07bd7419d068` | 22 | 669.29 | 63 | [PR #132](https://github.com/skycao/SYMH_global_Lean/pull/132) |
| #88 | Short-slab L¹ smoothing, actual continuous kernels, fixed-gap uniqueness and composition | 07:58:17 | `df52816c8f09` | 47 | 689.02 | 67 | [PR #133](https://github.com/skycao/SYMH_global_Lean/pull/133) |
| #106 | Initial-face L² limits, vector covariance and jointly measurable continuous versions | 08:14:39 | `1c0e941ba085` | 59 | 827.56 | 73 | [PR #134](https://github.com/skycao/SYMH_global_Lean/pull/134) |
| #101 | Backward-weighted p=2 energy, positive time powers, divergence forcing, and real-power formulas off zeros | 08:29:19 | `50f4be319db5` | 21 | 691.41 | 74 | [PR #135](https://github.com/skycao/SYMH_global_Lean/pull/135) |
| #100 | Admissible restart timescale, perturbation exponents, and joint measurability of capped certificate lifetimes under adapted downward rational sections | 08:46:02 | `6186ae7f6b4c` | 17 | 822.75 | 75 | [PR #136](https://github.com/skycao/SYMH_global_Lean/pull/136) |
| #97 | Distributional diamagnetism, weak gradient including zeros, and flat heat comparison with forcing | 09:01:40 | `9f69fe1930e0` | 9 | 731.06 | 76 | [PR #137](https://github.com/skycao/SYMH_global_Lean/pull/137) |
| #99 | Fourier density in every finite-order test seminorm, negative norm separation, and uniform order-six test pairing | 09:18:38 | `a26e3ba2884a` | 30 | 849.88 | 76 | [PR #139](https://github.com/skycao/SYMH_global_Lean/pull/139) |
| #88 | Canonical kernel joint C¹ through both time faces, arbitrary spatial order and joint smoothness for actual mild paths | 09:35:32 | `21826122143b` | 61 | 787.06 | 82 | [PR #140](https://github.com/skycao/SYMH_global_Lean/pull/140) |
| #106 | Varying cutoffs and lower-cutoff power envelope, exact Gaussian moments, and joint continuous modifications with a row-increment bound | 09:52:16 | `1d652d01aada` | 41 | 801.61 | 89 | [PR #141](https://github.com/skycao/SYMH_global_Lean/pull/141) |
| #88 | Joint kernel smoothness and both sealed scalar and curved existence and uniqueness theorems | 10:12:23 | `6ac3b132cf6f` | 10 | 720.88 | 58 | [PR #146](https://github.com/skycao/SYMH_global_Lean/pull/146) |

The A-008 exports `existsUnique_isCovHeatKernel` and `existsUnique_isCovHeatKernelCurv`
are `PROVED`. Both imported exact types and ABI hashes matched their approved entries,
and the [independent seal audit](audits/2026-11-21-seal-covariant-heat-kernels.md)
passed with notes. The fresh replay included both exported anchors.

#112 is complete. The other rows record partial proof support and keep their campaigns open.
For #88, joint time-space smoothness and the positive-tail classical representation remain
for the two frozen kernel anchors. For #99, density in the finite-order test norms and varying-gauge
multiplication are separate obligations. For #100 and #106, the actual local-event construction,
uniform source-kernel row estimates, and pathwise initial-face limits remain in progress.

### 2026-11-20 — Mollifier class nonemptiness

- [PR #110](https://github.com/skycao/SYMH_global_Lean/pull/110) landed the quantitative cutoff witness.
- The [independent seal audit](audits/2026-11-20-seal-mollifier.md) accepted the exact proof routing
  and source fidelity for the exported A-012 theorem.

### 2026-11-20 — Smooth Yang–Mills energy and time scales

- [PR #113](https://github.com/skycao/SYMH_global_Lean/pull/113) landed the curvature energy identity
  and both exact providers at `f79590a7b9621906b8fe4904e793ced7a5ccfd17`.
- [PR #114](https://github.com/skycao/SYMH_global_Lean/pull/114) seals both A-015 statements together
  for [#92](https://github.com/skycao/SYMH_global_Lean/issues/92). The independent
  [seal audit](audits/2026-11-20-seal-time-scales.md) passed with notes on the approved docstrings.

### 2026-11-19 — Stream F: records only (Stream F released, #51 closed; branch `formalization/records-stream-f-release`)

- PR #54 merged as `a3dbf5a`; landing lock released on #11 (next free numbers R-032, A-017).
- Bjoern Bringmann released Stream F on #51
  ([comment](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7026773368), R-026 (4))
  after a [note on the remaining proof](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7026772948);
  closed #51 (unassigned; status section updated) and updated #11's description (Stream F row,
  `thm:global_hard` row, next free numbers, claiming line).
- `HANDOFF.md`: Stream F section marked closed. No Lean, manifest or ruling changes.
- For the lead orchestrator (not edited here): the `HANDOFF.md` header and main line, `ROADMAP.md`
  L53, L95, `CONTRIBUTING.md` §1 (the Stream F claim) and #11's "Proofs" paragraph (the deferral
  "until both theorem statements are frozen" has now ended; the count of `DRAFT_SORRY` theorems is
  15).

### 2026-11-19 — Stream F (orchestrator Bjoern Bringmann, R-026): ruling R-031, `thm:global_hard` approved (A-016) and frozen (branch `formalization/stream-f-source-notes`, PR #54)

- Claimed on [#51](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7020928176).
  Source notes `formalization/source-notes/main-hard.md` (L2229–2249, L2227, L2251, L13376–13389,
  L14134–14215, L14299–14310, L15366–15367) with questions Q1–Q10; Bjoern Bringmann's answers are
  ruling R-031 (reserved on #11 with A-016;
  [trace on PR #54](https://github.com/skycao/SYMH_global_Lean/pull/54#issuecomment-7026377579)).
- Candidate `formalization/candidates/StreamF.lean.txt` (git-ignored). Draft 1 (`1970f04e…1f0d`):
  independent Opus pre-approval audit PASS WITH NOTES (F1–F10; no BLOCKING or FIX REQUIRED; EXCESS
  0; `global_hard` plausibly TRUE). Draft 2 (`d2274195…3a3e`): F2, F3, F7 (docstrings), F5 (parts
  renamed `Asmooth`, `Arough`, `Φsmooth`, `Φrough`); equal to draft 1 by `rfl`. Bjoern Bringmann:
  "I looked through the draft. I approve it." (A-016); PR #54 description holds the exact candidate
  (round-trip hash verified);
  [approval trace](https://github.com/skycao/SYMH_global_Lean/pull/54#issuecomment-7026378056)
  posted as `bbringmann`; landing lock on
  [#11](https://github.com/skycao/SYMH_global_Lean/issues/11#issuecomment-7026401577).
- Frozen under `Frozen/Main/` (audit F8): `IsSmoothRoughSplit` (whole-file SEALED, re-exported by the
  root; imports the candidate's for the predicate plus `Frozen.Setting.OneFormVal`) and
  `global_hard` (`DRAFT_SORRY`, pilot marker layout, empty quarantined provider
  `Proofs/Main/GlobalHard.lean`; imports the candidate's other modules plus the predicate). Scratch
  checks: both declaration blocks equal the candidate's (theorem body aside) — REDUCTION OK; the
  candidate's predicate elaborated in a scratch namespace equals the frozen one by `rfl`. ABI hashes
  computed twice (identical); manifest entries `isSmoothRoughSplit_v1` (contract
  `thm:global_hard#item-iii`), `global_hard_v1` (contract `thm:global_hard`) with transitive
  `definition_closure` (scratch script; reproduces all 106 existing closures as sets, 100 also in
  order), inserted with Edit. `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `98cabf36…1ee5`.
- Gate (`scripts/check_all.sh`, `formalization/tools/lint_graph.sh --reviewed --check`) on the final
  commit: results in the gate comment on PR #54.
- Not changed (lead orchestrator's files): the `HANDOFF.md` header and main line and `ROADMAP.md`
  (L53, L95) still describe `thm:global_hard` as unblocked and not started.

### 2026-11-19 — Lead orchestrator: records after Stream B, and the Yang–Mills flow stage-1 review (branches `formalization/records-ymflow-batch1`, PR #49; `formalization/records-after-stream-b`)

- Stage-1 proof plans of #43 and #44 (Wenhao Zhao; branches `work/43-smooth-ym-flow` `e4219e1`,
  `work/44-initial-class-flow-unique` `fb7a7e7`, no PRs yet) reviewed and accepted in outline
  (comments on #43, #44); #44's scope reduced to the uniqueness the anchor asserts. Stage 2,
  batch 1 posted as #48 (sub-issue of #43): fixed statements for `YMFlow/{Bracket, TorusCalculus,
  Curvature2d, CovariantIntegral, SmoothUniqueness}.lean`, ending in the shared
  `isYMFlowOn_Icc_unique`, elaborated against `main` `3f502f4` with `nice -n 5 lake env lean` on a
  scratch file (Stream B's later merges touch none of their imports). #42's description updated.
  `HANDOFF.md` session-11 section recorded in PR #49 (merged as `8a9f231`, branch deleted).
- After Stream B's landing and release (PRs #46, #47): the lead orchestrator's files brought up to
  date as noted in the entry below: `ROADMAP.md` (L50 state, dependency rows 15–16, Stream B and
  final-step bullets, proof-task paragraph), `CONTRIBUTING.md` §1 (no stream open to claim),
  `HANDOFF.md` (Stream B lines, `thm:global_hard` unblocked, next free numbers R-031, A-016).
  Records only; no Lean, manifest or ruling changes.

### 2026-11-19 — Stream B: records only (Stream B released, #17 closed; branch `formalization/records-stream-b-release`)

- PR #46 merged as `2d178d7` (re-verified: orchestrator PR, CHECK-ALL OK recorded for its final
  commit `f2a7319`, `main` unchanged); branch deleted; landing lock released on #11.
- Bjoern Bringmann released Stream B on #17
  ([comment](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-7019831896),
  R-026 (4)) after a
  [note on the remaining proofs](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-7019831043);
  closed #17 (unassigned; status section updated) and updated the Stream B, `thm:global_hard`,
  next-free-numbers and open-to-claim lines of #11. `HANDOFF.md` updated (no stream orchestrators at
  present, R-026 (3)). No Lean, manifest or ruling changes. Not changed (lead orchestrator's
  files): `ROADMAP.md` L50 and `CONTRIBUTING.md` L45 still describe Stream B as open to claim.

### 2026-11-19 — Stream B (orchestrator Bjoern Bringmann, R-026): ruling R-030, layer approved (A-015) and frozen (branch `formalization/stream-b-source-notes`, PR #46)

- Claimed on [#17](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-6997731196)
  on 2026-11-18. Source notes `formalization/source-notes/stream-b.md` (L1965–1967, L1986–1998,
  L13265–13305, L13363–13373) with questions Q1–Q9; Bjoern Bringmann's answers are ruling R-030
  (planned as R-029, which PR #40 took; reserved on #11;
  [trace on PR #46](https://github.com/skycao/SYMH_global_Lean/pull/46#issuecomment-7019152934)).
- Candidate `formalization/candidates/StreamB.lean.txt` (git-ignored). Draft 1 (`a24dc027…257d`):
  independent Opus pre-approval audit PASS WITH NOTES (no BLOCKING finding; EXCESS 0; definitions
  equal fully bracketed transcriptions by `rfl`; both theorems TRUE, proved conditionally).
  Draft 2 (`c69c6dcf…ef1c`): F1 (docstring line breaks). Draft 3 (`5f4d1106…7bb0`): R-029 → R-030
  in the docstrings. Bjoern Bringmann: "I approve draft 3" (A-015); PR #46 description holds the
  exact candidate (round-trip hash verified);
  [approval trace](https://github.com/skycao/SYMH_global_Lean/pull/46#issuecomment-7019153647)
  posted as `bbringmann`; landing lock on #11.
- Frozen under `Frozen/SmoothData/`: `covEnergy`, `timeScale1`, `timeScale2`,
  `globalCovHolderNormCurv`, `globalCovHolderNorm` (whole-file SEALED, re-exported by the root) and
  `timeScale2_eq`, `timeScale_pos` (`DRAFT_SORRY`, pilot marker layout, empty quarantined providers
  `Proofs/SmoothData/TimeScale2Eq.lean`, `Proofs/SmoothData/TimeScalePos.lean`). Imports: the
  candidate's, split per declaration, plus `Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic`
  in the three base modules (the measure-space instances on ℝ and 𝕋², which the candidate reached
  through the frozen Hölder-norm modules); `open scoped ENNReal` where `ℝ≥0∞` is used. Scratch
  checks: the seven declaration blocks equal the candidate's (theorem bodies aside) — REDUCTION OK;
  the candidate elaborated in a scratch namespace equals each frozen definition by `rfl`. ABI
  hashes computed twice (identical); manifest entries with transitive `definition_closure`
  (scratch script; reproduces all 99 existing closures), inserted with Edit (`diff`-checked).
  `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `5d86a099…9fbb`; `lint_graph.sh --reviewed
  --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (140 files), module check PASS (131 + 9
  new files), FROZEN-ANCHOR GUARD OK, build OK, AXIOM-AUDIT OK (fourteen drafts → FROZEN_UNPROVED,
  the two new ones on the standard axioms plus `sorryAx`), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 110
  project modules, all 92 SEALED anchors inside).
- Not changed (lead orchestrator's files): `ROADMAP.md` still calls Stream B unclaimed (L50).

      DRAFT_ANCHORS: 14
      SEALED_THIS_TURN: 5 (definitions)

### 2026-11-19 — session 10 (lead orchestrator): `thm:global_soft` — ruling R-029, approved (A-014) and frozen (branch `formalization/main-theorems-source-notes`, PR #40)

- Source notes `formalization/source-notes/main-theorems.md` (L1940–1954, L1958–1960, L2229–2233,
  proof L15366–15369) with questions Q1–Q12; Sky Cao's answers and the completeness decision are
  ruling R-029 (reserved on #11; [trace on PR #40](https://github.com/skycao/SYMH_global_Lean/pull/40#issuecomment-7014512667)).
- Candidate `formalization/candidates/MainSoft.lean.txt` (git-ignored). Draft 1 (`c921d249…1648`):
  independent Opus pre-approval audit FIX REQUIRED (F1: every-ω left-continuity/right limits not
  reachable on the null event where the t_m accumulate, without a complete filtration; otherwise
  PASS, EXCESS 0, quantifier structure by `rfl`/`Iff.rfl`). Sky Cao: "Let's go with completeness."
  Draft 2 (`43356332…c5d5`): completeness hypothesis, F2, F3, F5; delta re-audit PASS WITH NOTES.
  Draft 3 (`9e67e68a…e90c`): N2 (one docstring line break). After a walkthrough, Sky Cao: "Ok, I
  approve the draft." (A-014); PR #40 description holds the exact candidate (round-trip hash
  verified); [approval trace](https://github.com/skycao/SYMH_global_Lean/pull/40#issuecomment-7014513156)
  posted as `skycao` with authorization ("Please do 1-3."); landing lock on #11.
- Frozen under `Frozen/Main/`: `IsSYMHLimitOn`, `IsGlobalSYMHSol` (whole-file SEALED, re-exported by
  the root) and `global_soft` (`DRAFT_SORRY`, pilot marker layout, empty quarantined provider
  `Proofs/Main/GlobalSoft.lean`). Imports from `#min_imports in` per declaration plus the
  in-campaign predicates; `open` lines and `universe u` only where used. Scratch reduction check:
  the declaration blocks equal the candidate's declaration region except the theorem body —
  REDUCTION OK. ABI hashes computed twice (identical); manifest entries with transitive
  `definition_closure` (scratch script; closure sets match all existing entries, order
  case-insensitive), inserted with Edit; the DRAFT suffix hash equals the other drafts'.
  `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `8db7ff4c…b6df`; `lint_graph.sh --reviewed
  --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (131 files), module check PASS (127
  files), FROZEN-ANCHOR GUARD OK, AXIOM-AUDIT OK (twelve drafts → FROZEN_UNPROVED, `global_soft`
  on the standard axioms plus `sorryAx`), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 105 project modules,
  all 87 SEALED anchors inside).

      DRAFT_ANCHORS: 12
      SEALED_THIS_TURN: 2 (definitions)

### 2026-11-18 — session 9: records only (Stream E released, #20 closed; branch `formalization/records-stream-e-release`)

- At Sky Cao's request the lead orchestrator released Stream E on #20
  ([comment](https://github.com/skycao/SYMH_global_Lean/issues/20#issuecomment-6993342866),
  R-026 (4)), closed #20 and updated the descriptions of #20 and #11. Copied into the
  `CONTRIBUTING.md` §1 table (no current stream orchestrators) and `HANDOFF.md` (R-026 (3)).
  No Lean, manifest or ruling changes.

### 2026-11-18 — Stream E (the lead orchestrator): ruling R-028, layer approved (A-013) and frozen (branch `formalization/stream-e-source-notes`, PR #38)

- Source notes `formalization/source-notes/stream-e.md` (L1692–1720, coordinate form L7670–7703)
  with questions Q1–Q10; Sky Cao's answers are ruling R-028 (reserved on #11; trace on PR #38).
  Main outcomes: one layer; noise integrals as improper pathwise limits r ↓ 0 (option A, after
  the discussion of the source-derivative loss of `prop:qB-mixed-derivatives-ptwise-bounds`);
  ξ_{B,ε}, ζ_{B,ε} as a predicate, existence in the main theorems; kernels and background as
  arguments; solution class with sup t^{κ/2}‖Φ‖_∞ < ∞ and sup ‖A − B‖_∞ < ∞; no solution map.
- Candidate `formalization/candidates/StreamE.lean.txt` (git-ignored). Draft 1 (`1b580c34…51b6`):
  independent Opus pre-approval audit PASS WITH NOTES (EXCESS 0; `rfl` bracket checks; coordinate
  form proved; `pairKernel` characterization proved in a probe; junk values unreachable for
  ρ ∈ 𝒫; uniqueness plausibly true, no source proof). Draft 2 (`523334ad…d46d`) applies F2, F5
  (docstrings). F1 not adopted. Sky Cao: "Ok, I approve this layer." (A-013); PR #38 description
  holds the exact candidate (round-trip hash verified); approval trace posted as `skycao` with
  authorization; A-013 reserved and landing lock taken on #11.
- Frozen under `Frozen/SYMHEps/`: 9 whole-file SEALED definitions (re-exported by the root) and
  `isSYMHEpsSol_unique` (`DRAFT_SORRY`, pilot marker layout, empty quarantined provider). Imports
  from `#min_imports in` per declaration plus the Stream E modules each uses; `open` lines and the
  `variable` block only where used. Scratch reduction check: the declaration blocks, concatenated
  in order, equal the candidate's declaration region except the theorem body (`:= by sorry` in the
  marker layout) — REDUCTION OK. ABI hashes computed twice (identical); manifest entries with
  transitive `definition_closure` (the closure script reproduces the existing `bil_v1`,
  `casimir_basis_indep_v1` entries), inserted with Edit; the DRAFT suffix hash equals the other
  drafts'. `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `37c8efd5…c2de`;
  `lint_graph.sh --reviewed --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (127 files), FROZEN-ANCHOR GUARD OK,
  AXIOM-AUDIT OK (eleven drafts → FROZEN_UNPROVED; SEALED theorems and providers on the standard
  axioms only), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 103 project modules, all 85 SEALED anchors
  inside).

      DRAFT_ANCHORS: 11
      UNREGISTERED_SORRIES: 0
      DRAFT_IMPORT_VIOLATIONS: 0
      SEALED_THIS_TURN: 9 (definitions)

### 2026-11-18 — session 9: records only (Stream C released, Stream E claimed; branch `formalization/records-stream-e-claim`)

- Bjoern Bringmann released Stream C on #18 after PR #36 (R-026 (4)); #18 closed. At Sky Cao's
  request the lead orchestrator claimed Stream E on #20
  ([claim](https://github.com/skycao/SYMH_global_Lean/issues/20#issuecomment-6981630624), R-026 (1));
  #20 assigned to `skycao`. Copied into the `CONTRIBUTING.md` §1 table, `HANDOFF.md` and #11
  (R-026 (3)); #20's status section and `ROADMAP.md` (state, dependency table, streams) updated.
  No Lean, manifest or ruling changes.

### 2026-11-17 — Stream C (orchestrator Bjoern Bringmann, R-025): ruling R-027, layer approved (A-012), frozen and three theorems sealed (branch `formalization/stream-c-source-notes`, PR #36)

- Source notes `formalization/source-notes/stream-c.md` (𝒫, ρ_ε, 𝐁, Casimir maps, σ², C_ρ, C^A_ρ,
  C^Φ_{ρ,ε}; parameter hierarchy) with questions Q1–Q10; Bjoern Bringmann's answers are ruling
  R-027 (reserved on #11; trace on PR #36 from `bbringmann`). Main outcomes: 𝐁 as
  `V ⊗[ℝ] V →ₗ[ℝ] 𝔤`; Casimir maps with an explicit orthonormal basis; order γ₀, γ₁, ϰ; ε₀
  existential; nested `∀ᶠ … in 𝓝[>] a` prefix; frozen `kappaOf`, `rOf`.
- Candidate `formalization/candidates/Renorm.lean.txt` (git-ignored). Draft 1 (`c0d82110…68ef`):
  independent Opus pre-approval audit PASS WITH NOTES (EXCESS 0; every formula equals the fully
  bracketed source formula by `rfl`; 𝐁's relation and uniqueness, `casimir_basis_indep` and the
  ε-independence of C_ρ proved in probes; `mollifierClass_nonempty` judged true, derivative bounds
  ≤ 2.7·10⁴¹ vs 1000!). Draft 2 (`de924ae6…38dd`) adds F1's `inner_bil`, `bil_unique`; delta
  re-audit PASS. Bjoern Bringmann: "Ok, I approve draft 2. Please continue." (A-012). PR #36
  description updated with the exact candidate (round-trip hash verified); A-012 trace posted as
  `bbringmann` on PR #36; A-012 reserved and landing lock taken on #11.
- Frozen under `Frozen/Renorm/` and `Frozen/Params/`: 12 whole-file SEALED definitions (re-exported
  by the root), theorem anchors in the pilot marker layout: `mollifierClass_nonempty` `DRAFT_SORRY`
  (empty quarantined provider), `inner_bil`, `bil_unique`, `casimir_basis_indep` SEALED with
  providers under `Proofs/Renorm/` (proofs from the pre-approval audit; helper
  `casimirBasisIndep_sum_onb`). Imports from `#min_imports in` per declaration plus the new modules
  each uses; `Bil` keeps the candidate's full import list (F8); the `variable` block omitted where
  unused. Scratch reduction check: the 16 declaration blocks (theorem bodies mapped back) occur
  verbatim and in order in the candidate, the remainder being its header and section comments —
  REDUCTION OK. ABI hashes computed twice (identical); manifest entries generated by a scratch
  script (transitive closure from the frozen import graph; DRAFT suffix hash equals the earlier
  drafts'), inserted with Edit and compared with the generated JSON (identical). `DEPGRAPH.md`
  `FROZEN_MANIFEST` hash updated to `20ae3a3a…2b6c`; `lint_graph.sh --reviewed --check` rc 0.
- Independent Opus seal audit PASS WITH NOTES (`audits/2026-11-17-seal-renorm.md`): freeze
  byte-identical and `pp.all`-identical to the candidate; seal bodies within limits; statements of
  frozen and provider theorems identical; standard axioms only; quarantine and import graph OK.
  Notes: redundant direct imports (N1, harmless), `bil_unique` relies on the SEALED `inner_bil` (N2).
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (116 files), FROZEN-ANCHOR GUARD OK,
  AXIOM-AUDIT OK (ten drafts `sorryAx` → FROZEN_UNPROVED), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 94
  project modules, all 76 SEALED anchors inside).

    DRAFT_ANCHORS: 10
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 15 (12 definitions, 3 theorems)

### 2026-11-17 — session 8 (cont.): Stream D, gauge-invariant norm approved (A-011) and frozen (branch `formalization/stream-d-invnorm`)

- Stream D taken by the orchestrator at Sky Cao's request (issue #19 assigned to `skycao`, status
  updated; index #11 updated). Source reading of `main:def-invnorm`, `lemma:invnorm-well-def`,
  `remark:initial-class-time`; Sky Cao's answers are ruling R-024 (literal sum for ∇_B F_B with
  two-form norms; witnesses directly in ℐ_1; well-definedness in form (a); the remark not frozen
  separately, resolving R-022 (8); κ restricted only in the theorem).
- Candidate `formalization/candidates/GaugeInvNorm.lean.txt` (git-ignored). Draft 1
  (`a97937c1…406b0d`): independent Opus pre-approval audit **BLOCKING F1** — in `gaugeInvNormOf`
  the `⨆ x, …` bodies absorbed the following `+` terms, so the definition computed
  s^{κ/2}(s^{1/2}‖F‖ + s^{3/2}Σ‖∇_iF‖ + 2s^{3/2}‖Ψ‖); everything else PASS (EXCESS 0, theorem
  true). Draft 2 (`1679d022…5dc7`): the auditor's parenthesized fix verbatim plus F2 (citations);
  delta re-audit PASS (the bracketed source formula equals the definition by `rfl`). A scan of all
  frozen ⨆/⨅/∑/∫ uses found no instance of the F1 pattern. Sky Cao: "Ok, I approve the draft."
  (A-011). With authorization ("Please do 1, 2, 3, and update github"): committed and pushed, PR
  #32 opened with the exact candidate (round-trip hash verified), R-024 and A-011 traces posted
  as `skycao` on PR #32, PR merged, branch deleted, Stream D tracking issue #19 closed, index #11
  updated.
- Frozen under `Frozen/InvNorm/`: 4 SEALED definitions (re-exported by the root) and
  `gaugeInvNorm_wellDefined` (`DRAFT_SORRY`, pilot marker layout, empty quarantined provider under
  `Proofs/InvNorm/`). Imports from `#min_imports in` plus the new modules each declaration uses.
  Scratch reduction check reproduces sha256 `1679d022…5dc7` — REDUCTION OK. ABI hashes computed
  twice (identical); manifest entries generated by a scratch script and inserted with Edit,
  compared with the generated JSON (identical). `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to
  `6a25cb23…b057`; `lint_graph.sh --reviewed --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (96 files), FROZEN-ANCHOR GUARD OK,
  AXIOM-AUDIT OK (nine drafts `sorryAx` → FROZEN_UNPROVED), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 76
  project modules, all 61 SEALED anchors inside).

    DRAFT_ANCHORS: 9
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 4 (definitions)

### 2026-11-17 — session 8 (cont.): Stream A closed; smooth-flow layer approved (A-010) and frozen (branch `formalization/stream-a-global-norms`)

- Source reading of `defn:covariant_Holder_global` (L13363–13373) showed that the global
  covariant Hölder norms need T^{(1)} ∧ T^{(2)} (stream B) — the "needs item 6" in
  `PHASE2-DESIGN.md`/`ROADMAP.md` was wrong. Sky Cao's answers are ruling R-023 (Φ⁺ = 0 by
  default; the ‖Φ⁺‖_{L^r} and, for flat A⁺, the ‖F_{A⁺}‖_{L²}^{−1} terms drop out of the minimum
  in T^{(1)}; Ψ_s(A⁺) = B⁺(s); B⁺ smooth on [0, ∞); the global norms move to stream B; stream A
  closes with the smooth flow). GitHub tracking issues #11, #16, #17 updated at Sky Cao's request;
  `ROADMAP.md`, `PHASE2-DESIGN.md` corrected.
- Candidate `formalization/candidates/SmoothFlow.lean.txt` (git-ignored): draft 1
  (`5a99ebdb…156d`) audited by an independent Opus agent: PASS WITH NOTES, EXCESS 0, theorem judged
  true, probes P1–P8 (non-vacuity, non-triviality, `hA` necessary, `hB` of the propagator theorems
  derivable). Draft 2 (`cce09fa6…e493`) applies F1 (line citations) and F5 (unused `open`).
  Sky Cao: "Ok, I approve this layer." (A-010). With authorization ("Please do 1 2 3, and update
  the github if it needs to be updated."): committed and pushed, PR #31 opened with the exact
  candidate (round-trip hash verified), R-023 and A-010 traces posted as `skycao` on PR #31, PR
  merged, branch deleted, Stream A tracking issue #16 closed; #11 and #17 updated.
- Frozen under `Frozen/Initial/`: `IsSmoothYMFlowFrom` (SEALED, re-exported by the root) and
  `existsUnique_isSmoothYMFlowFrom` (`DRAFT_SORRY`, pilot marker layout, empty quarantined provider
  under `Proofs/Initial/`). Imports from `#min_imports in` (plus the new definition module for the
  theorem). Scratch reduction check reproduces sha256 `cce09fa6…e493` — REDUCTION OK. ABI hashes
  computed twice (identical); manifest entries generated by a scratch script and inserted with
  Edit, compared with the generated JSON (identical). `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated
  to `9356b43f…6847`; `lint_graph.sh --reviewed --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (90 files), FROZEN-ANCHOR GUARD OK,
  AXIOM-AUDIT OK (eight drafts `sorryAx` → FROZEN_UNPROVED), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 72
  project modules, all 57 SEALED anchors inside).

    DRAFT_ANCHORS: 8
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 1 (definition)

### 2026-11-17 — session 8 (cont.): PR #29 merged (branch `formalization/post-merge-initial-class`)

- With Sky Cao's go-ahead ("Please merge delete and close"): PR #29 marked ready and merged into
  `main` (merge commit `6f3b159`; branch up to date with `main`, final commit with CHECK-ALL OK
  for all Lean content, later edits records only); branch `formalization/stream-a-initial-class`
  deleted on GitHub and locally; #27 and #28 closed with comments.
- Post-merge records ("Please complete the two small follow-ups and merge"): `HANDOFF.md`,
  this entry, `ROADMAP.md` (items 5, 7, 8 frozen; stream D unblocked); Stream A tracking issue
  #16 status updated.

### 2026-11-17 — session 8 (Claude orchestrator): initial-class layer approved (A-009) and frozen (branch `formalization/stream-a-initial-class`)

- During the walkthrough Sky Cao asked for two cosmetic edits to `covHolderNormOf` (rename the
  type variable `F` → `E`; drop the unused `[NormedSpace ℝ F]`). Draft 3, sha256
  `8e4271fb0c2014cdc0f239f66c0f36d418ef53f648aa1ca56290f4b9b6c15461`, elaborates (only the intended
  `sorry`). Independent Opus delta re-audit PASS (`audits/2026-11-17-delta-reaudit-initial-class-draft3.md`:
  diff exactly the two edits; dependents equal to draft 2 by `rfl`). Sky Cao: "Ok, I finished
  reading, and approve after the aforementioned edits." (A-009). With authorization ("Please do 1
  2 and 3 of your previous message"): PR #29 description updated to draft 3 (round-trip hash
  verified); R-022 and A-009 traces posted as `skycao` on PR #29; freeze committed and pushed.
- Frozen under `Frozen/Initial/`: 7 whole-file SEALED definition anchors and 1 `DRAFT_SORRY`
  theorem anchor (pilot marker layout) with an empty quarantined provider under `Proofs/Initial/`.
  Imports from `#min_imports in` per declaration (scratch copy, `#print` separators) plus the new
  initial-class modules each declaration uses; `covHolderNormOf` omits the unused `variable` block.
  Scratch reduction check: the 8 declaration blocks (theorem body mapped back), rejoined with the
  candidate header, reproduce sha256 `8e4271fb…5461` — REDUCTION OK (byte-identical); the shared
  `variable` block is identical in the 7 files that carry it. ABI hashes computed twice (identical);
  manifest entries generated by a scratch script (transitive closure from the frozen import graph;
  DRAFT suffix hash equals the earlier drafts') and inserted with Edit, then compared with the
  generated JSON (identical). Root module re-exports the 7 definition modules only.
  `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `298cebe0…70b7b`; `lint_graph.sh --reviewed
  --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (87 files), FROZEN-ANCHOR GUARD OK,
  AXIOM-AUDIT OK (the seven drafts `sorryAx` as expected → FROZEN_UNPROVED; everything else standard
  axioms only), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 71 project modules, all 56 SEALED anchors inside;
  one `--fresh` replay of the root closure plus per-module replays of the drafts and providers).

    DRAFT_ANCHORS: 7
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 7 (definitions)

### 2026-11-16 — session 7 (cont.): Stream A #27/#28, items 5, 7, 8 drafted and audited (branch `formalization/stream-a-initial-class`)

- PR #26 (deferral of the `DRAFT_SORRY` proofs) merged as `170d76a`, branch deleted. Task issues
  #27 (A3) and #28 (A4) opened as `skycao` at Sky Cao's request and nested under #16.
- #27: source reading by an Opus research agent (edited nothing); orchestrator spot-checked
  L1650–1676, L1692, L2540–2545, L6255–6262, L13363–13373 and wrote
  `formalization/source-notes/stream-a-initial-class.md`. Sky Cao's answers: ruling R-022
  (GitHub trace pending).
- #28: candidate `formalization/candidates/InitialClass.lean.txt` (git-ignored). Draft 1
  (`796b8fcb…1da6`) audited: one FIX REQUIRED (F1, degenerate for T ≤ 0), EXCESS 0, uniqueness
  theorem true, safeguard re-check of propagator uniqueness: no gap. Draft 2
  (`89aba040…2b5d`) adds `0 < T` to `IsYMFlowFrom` and docstrings; delta re-audit PASS
  (`audits/2026-11-16-preapproval-initial-class.md`). Walkthrough given; awaiting approval (A-009).
  The exact candidate is in the draft PR from this branch.

### 2026-11-16 — session 7 (cont.): heat layer approved (A-008) and frozen (branch `formalization/stream-a-heat-draft`)

- After the walkthrough, Sky Cao: "Ok, I approve of all the statements" (A-008, candidate draft 4,
  sha256 `7b749540…5243`, verified before freezing). With authorization ("Yes, please do all
  three."), [approval trace posted as `skycao` on PR #25](https://github.com/skycao/SYMH_global_Lean/pull/25#issuecomment-6931672877);
  freeze committed, PR #25 marked ready and merged, branch deleted, #22 closed.
- Frozen under `Frozen/Heat/`: 11 whole-file SEALED definition anchors and 4 `DRAFT_SORRY` theorem
  anchors (pilot marker layout, `:= by\n  sorry` → `:=` + marked body `  by sorry`), with empty
  quarantined providers under `Proofs/Heat/`. Imports from `#min_imports in` per declaration (run
  on a scratch copy with `#print` separators) plus the new heat modules each declaration uses; the
  three generic predicates (`IsClassicalSolOn`, `IsFundamentalSolOn`, `IsPropagationFrom`) omit
  the unused `variable` block; the theorem anchors import only frozen modules and their provider.
  Scratch reduction check: the 15 declaration blocks (theorem bodies mapped back), rejoined with
  the candidate header, reproduce sha256 `7b749540…5243` — REDUCTION OK (byte-identical); the
  shared `variable` block is identical in all 12 files that carry it. ABI hashes computed twice
  (identical); manifest entries generated by a scratch script (transitive closure from the frozen
  import graph; DRAFT suffix hash equals the earlier drafts') and inserted with Edit, then compared
  with the generated JSON (identical). Root module re-exports the 11 definition modules only.
  `nice -n 5 lake build YangMillsGlobal`: OK (only the 4 intended `sorry` warnings and the
  copyright-header style warnings that every frozen file carries). `DEPGRAPH.md`
  `FROZEN_MANIFEST` hash updated to `8af3d8a4…11b8`; `lint_graph.sh --reviewed --check` rc 0.
- `scripts/check_all.sh` → CHECK-ALL OK: FORBIDDEN-LINT OK (78 files), FROZEN-ANCHOR GUARD OK,
  AXIOM-AUDIT OK (the six drafts `sorryAx` as expected → FROZEN_UNPROVED; everything else standard
  axioms only), KERNEL-REPLAY OK (ROOT-CLOSURE OK: 64 project modules, all 49 SEALED anchors inside;
  one `--fresh` replay of the root closure plus 12 per-module replays of the drafts and providers).

    DRAFT_ANCHORS: 6
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 11 (definitions)

### 2026-11-16 — session 7 (cont.): Stream A task #22 drafted and audited (branch `formalization/stream-a-heat-draft`)

- Candidate `formalization/candidates/HeatLayer.lean.txt` (git-ignored, UNAPPROVED), draft 2,
  sha256 `ab57488bd50ab94321e9efb0170092a6f2d7a1ec8ca53b5ee3f9772c5acb3ee5`; elaborates against the
  frozen layers (only the 4 intended `sorry` warnings). Declarations (design items 6, 10; R-021):
  `covLap` (Δ_A, L1108), `covLapOneForm`, `curvAct` (F_A on E², L1450), `IsClassicalSolOn`,
  `IsFundamentalSolOn`, `IsPropagationFrom`, `IsCovHeatKernel` (𝔭_B), `IsCovHeatKernelCurv` (𝔮_B),
  `IsCovHeatPropagation` (e^{sΔ_A}), `IsCovHeatPropagationCurv` (e^{sΔ^F_A}); theorems
  `existsUnique_isCovHeatKernel` (ρ_*), `existsUnique_isCovHeatKernelCurv` (ad),
  `existsUnique_isCovHeatPropagation` (ρ_*), `existsUnique_isCovHeatPropagationCurv` (ad), each
  "existence ∧ uniqueness on the domain" (R-021 (4)); propagator theorems assume the ℐ_T conditions
  on B (L1650–1658, L6243) and 0 < κ < 1/2.
- Independent Opus pre-approval audit of draft 1 (`0c6fc2e3…3aff`): no BLOCKING or FIX REQUIRED
  findings, EXCESS = 0 for all four theorems, proof routes sketched for all four
  (`audits/2026-11-16-preapproval-heat-layer.md`). Draft 2 applies F6 (docstring only, checked by
  `diff`). Author choices (Sky Cao): F1 "keep" (`hBcont` stays); F3 keep `IsYMFlowOn` in the
  kernel theorems ("for F3 please keep then", after the orchestrator noted that the pointwise
  kernel bounds of §4 (from L4281, L4331) use the YM equation, while the ∃! statements need only
  smoothness). Candidate unchanged. Proof load (F5): a hand-built parabolic theory; plan as a
  major proof stream.
- Sky Cao: "Please commit the records and open a draft PR." Records committed on this branch; the
  draft PR description holds the exact candidate (four-backtick `lean` fence) and its sha256.
- During the walkthrough Sky Cao asked for the operator Δ_A + 2F_A on one-forms to be named
  ("it will probably appear frequently later on"): draft 3 adds `covLapCurv` (11 definitions) and
  uses it in `IsCovHeatKernelCurv` and `IsCovHeatPropagationCurv` (definitionally equal to the
  draft-2 bodies). Independent delta re-audit PASS (docstring note F1 applied in draft 4). **Current
  candidate: draft 4, sha256 `7b749540928f938e16d8647658333aefb33d6be4fa9101ec4cd4269a9d485243`**
  (supersedes the draft-2 hash above).
- Next: walk an author through the exact text and ask for approval (A-008); then freeze.

### 2026-11-16 — session 7 (cont.): Stream A task #21 (branch `formalization/stream-a-heat`)

- PR #23 merged as `1f1c4b6`; merged branch deleted (standard process).
- #21: source reading by an Opus research agent and Mathlib search by a Sonnet research agent
  (both briefed with the HARD RULES; neither edited the repository); orchestrator spot-checked
  L1108, L1693, L6243, L6325–6331, L6334–6338 and wrote
  `formalization/source-notes/stream-a-heat.md`. Findings: the paper proves no existence or
  uniqueness for 𝔭_B, 𝔮_B, e^{sΔ_A}, e^{sΔ^F_A}; L6230 assumes a uniqueness of the YM flow that
  the paper leaves open; the kernels are used with backgrounds rough at t = 0 (L1693); d = 2
  throughout; Mathlib has the integration/operator/smoothness API but no heat-equation theory.
- Sky Cao answered Q1–Q8 (ruling R-021). Orchestrator check for Q5: s = 0 is not needed in the
  definitional closure. At "Yes, please go ahead": committed `b499bad`, PR #24 (closes #21), R-021
  trace [comment as `skycao`](https://github.com/skycao/SYMH_global_Lean/pull/24#issuecomment-6928663488),
  merged, branch deleted.
### 2026-11-16 — session 7 (cont.): PR #15 merged; GitHub coordination by stream (branch `formalization/stream-a-heat`)

- PR #15 merged as `f5ee94b`; merged branch `formalization/roadmap-update` deleted. Sky Cao made
  deleting merged branches standard process ("yes, I would like to make it standard process");
  recorded in `CONTRIBUTING.md` §4.
- At "Yes, please go ahead with all of this": labels `stream:A`…`stream:E` and `tracking`;
  tracking issues A #16, B #17, C #18, D #19, E #20 (scope, source ranges, dependencies, status),
  nested under #11 as sub-issues; #11 retitled and rewritten as the index (its roadmap text is in
  its edit history and in `ROADMAP.md`); Stream A task issues #21 (source notes and Mathlib
  search, full brief with HARD RULES) and #22 (draft of the heat-kernel/propagator layer),
  assigned to `skycao` and nested under #16. All posted as `skycao`. `CONTRIBUTING.md` §2
  (where tasks live), `ROADMAP.md` and `HANDOFF.md` updated.
### 2026-11-16 — session 7 (cont.): PR #14 merged; roadmap and release checklist (branch `formalization/roadmap-update`)

- PR #14 (R-019) merged as `e2328c8` (merge of `55fcc5a`); local `main` fast-forwarded and
  identical to `55fcc5a`. At "Yes, please delete", the merged branch
  `formalization/replay-policy` was deleted (remote and local).
- At "Can you update the roadmap and release checklist": `formalization/ROADMAP.md` state
  updated (layer 4b frozen and merged, its ∃! theorems DRAFT_SORRY, R-019 consequences for
  contributors); new `formalization/RELEASE-CHECKLIST.md` (release contract, scrub, selective
  sync, Lean integrity including the R-019 provenance check — rebuild Mathlib from its pinned
  official commit in a fresh checkout — reader-facing files, CI, independent review and
  approval gate). Documentation only; no Lean or script change.
- Ruling R-020 (Sky Cao: "Just one author's approval."): a public release needs one author's
  approval, not all four; recorded in `RULINGS.md` and the checklist. At "Yes, please do 1 and
  2.": committed `ca38354`, opened PR #15, posted the R-020 trace
  [comment as `skycao`](https://github.com/skycao/SYMH_global_Lean/pull/15#issuecomment-6925039267),
  merged, and refreshed issue #11's description from the updated `ROADMAP.md`.
### 2026-11-16 — session 7 (cont.): PR #13 merged; replay policy R-019 (branch `formalization/replay-policy`)

- With Sky Cao's go-ahead ("Please merge and delete the temporary probe"), PR #13 merged as
  `a6fcc04` (merge of `7cb418d`, the tree that passed CHECK-ALL OK and the full replay); local
  `main` fast-forwarded and byte-identical to `7cb418d`. At "Please delete all four", deleted the
  merged branches `formalization/layer3-noise`, `layer4-gauge`, `parallel-roadmap`,
  `layer4b-gauge` (remote and local).
- Replay cost: the layer-4b `--full` took over 10 min (5 `--fresh` runs, 4 of them for the
  DRAFT anchors and providers outside the root closure). After a discussion of options (a),
  (a′), (b), (c), Sky Cao approved (a′)+(b) with two guard rules; the first implementation
  (hash of the dependency `.olean`s, per-machine record) was measured and audited.
  Measurements: one per-module `leanchecker` run ≈ 5 s (it reloads the whole Mathlib
  environment); several modules in one process segfault (rc 139, prefix or explicit list);
  parallel processes gave no speed-up (system-time bound); one fresh root replay ≈ 4 min. So
  (b)'s fallback (per-module replay of all root-closure modules) was slower than the fresh
  replay. Independent audit of the first implementation: FAIL (2 blocking, 3 should-fix,
  `audits/2026-11-16-replay-policy.md`). Sky Cao then approved (a′) without (b).
- Implemented (R-019): `scripts/kernel_replay.sh` runs the guard, requires a current build
  (`lake build --no-build`), takes the root closure from Lean (`scripts/root_closure.py`,
  `header.moduleNames`; 53 project + 4966 external modules, matching an independent check),
  runs ONE `leanchecker --fresh YangMillsGlobal` and per-module replays of the modules outside
  the closure; `--full` is an alias. Guard (`check_frozen_anchors.py`): every SEALED anchor in
  the root closure; DRAFT anchors import only their provider (plain `import`), root-closure
  project modules and external modules the closure imports directly; one import per line in
  every project file; root module holds only `module`/imports/comments.
  `scripts/test_guards.py` → GUARD-TESTS OK (44 cases; draft baseline now adds the draft's
  Mathlib imports to the root, per the new freeze recipe). Docs: `AGENTS.md` landing gate,
  `ONBOARDING.md`, `HANDOFF.md` playbook.
- Re-audit (same auditor): PASS WITH NOTES. Fixed its should-fix: `root_closure.py` also fails
  unless every SEALED anchor is in Lean's closure (a crafted raw string could fool the guard's
  lexical import reading); negative test with a manifest copy → exit 1. Notes addressed
  (leftover `.kernel-replay/` deleted, HANDOFF, audit record). Final gate: `check_all.sh` →
  CHECK-ALL OK in 4 min 8 s (`ROOT-CLOSURE OK 53 project modules, 4966 external; all 38 SEALED
  anchors inside`; 1 fresh + 4 per-module replays). GUARD-TESTS OK (44 cases).
- At "Yes, please do 1, 2, and 3": committed `4ec5aa9`, opened PR #14, posted the R-019 trace
  [comment as `skycao`](https://github.com/skycao/SYMH_global_Lean/pull/14#issuecomment-6924893169),
  recorded it (records-only follow-up commit; the Lean tree and scripts are identical to the
  tree that passed CHECK-ALL OK), and merged.
### 2026-11-16 — session 7 (Claude orchestrator, work machine): layer 4b approved (A-007) and frozen

- Work machine (16 cores / 64 GB). Recovered the candidate from the PR #13 description:
  sha256 `3e2c2b7f…5a43` (matches audited draft 2). Built the layer-4a frozen modules (not yet
  built on this machine) and re-elaborated the candidate: only the two intended `sorry` warnings.
- Walkthrough with Sky Cao (𝒢_1 unused by the source's statements: all 35 uses of the gauge
  group with a subscript are 𝒢_{1−κ}; g⁻¹ from the subgroup structure; why the smooth relation
  assumes nothing on A, B; `∀ …, … → …` syntax; parse of the ∃! theorem; `namespace`). Sky Cao:
  "Ok, I approve Layer 4b" (A-007). With authorization ("Yes, please go ahead"), approval
  comment posted as `skycao` on [PR #13](https://github.com/skycao/SYMH_global_Lean/pull/13#issuecomment-6920178051).
- Frozen under `Frozen/Gauge/`: definition anchors `IsSmoothGaugeActionConn`,
  `IsGaugeActionConn`, `IsGaugeActionHiggs` (whole-file SEALED; imports from `#min_imports in`;
  the candidate's `open scoped Topology ENNReal Matrix.Norms.Elementwise` line kept in all three);
  theorem anchors `ExistsUniqueGaugeActionConn.lean`, `ExistsUniqueGaugeActionHiggs.lean`
  (`DRAFT_SORRY`, pilot marker layout, `:= by\n  sorry` → `:=` + marked body `  by sorry`, no
  `open` line needed) with empty quarantined providers under `Proofs/Gauge/`. Scratch reduction
  check: the five declaration blocks (theorem bodies mapped back), rejoined into the candidate
  header, reproduce sha256 `3e2c2b7f…5a43` — REDUCTION OK; the shared `variable` block is
  byte-identical in all five files. ABI hashes computed twice (identical); manifest entries
  generated by a scratch script (transitive closure from the frozen import graph), inserted with
  Edit; DRAFT suffix hash equals the pilot anchors' suffix hash. Root module re-exports the three
  definition modules only. Gates: guard OK; `check_all.sh` → CHECK-ALL OK (axiom audit: the
  definitions use only standard axioms, the two drafts `sorryAx` as expected → FROZEN_UNPROVED;
  56 module replays); `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `664f49b1…38b7`,
  `lint_graph.sh --reviewed --check` rc 0. `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK
  (5 `--fresh` runs: the root closure, plus the two DRAFT anchors and their two providers, which
  are outside the root by quarantine; >10 min wall, most of it re-checking the Mathlib closure
  once per out-of-root module). Sky Cao raised the growing cost; proposals (per-module replay for
  quarantined drafts, one fresh Mathlib check per pinned Mathlib/olean hash) await a ruling.

    DRAFT_ANCHORS: 2
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 3 (definitions)

### 2026-11-14 — session 6 (Claude orchestrator): layer 4b drafted

- Took over as orchestrator per the session-5 handover. Branch `formalization/layer4b-gauge`
  from `main` at `8386976`, carrying the uncommitted session-5 handover edits.
- Drafted layer 4b (the gauge action): candidate `formalization/candidates/Layer4b.lean.txt`
  (git-ignored, UNAPPROVED), sha256
  `605d4ea272dd07d76d1e5ba7e96447f87e9a839e4f0c7253e921adf70ae52cac`. Three definitions
  (`IsSmoothGaugeActionConn`, `IsGaugeActionConn`, `IsGaugeActionHiggs`) and two ∃! theorem
  statements (`existsUnique_isGaugeActionConn`, `existsUnique_isGaugeActionHiggs`); design in
  `source-notes/layer4-gauge.md`. Elaborates with `nice -n 5 lake env lean` (only the two
  intended `sorry` warnings). Scratch probes: identity gauge fixes every one-form in the
  smooth relation; the rough predicate forces 0 < κ < 1/2; axioms of `IsGaugeActionConn`
  `propext`, `Classical.choice`, `Quot.sound`.
- Independent Opus pre-approval audit (`audits/2026-11-14-preapproval-layer4b.md`): draft 1
  no blocking findings; applied findings 1 (line numbers), 2 (`IsSmoothGauge S g` conjunct in
  the smooth relation), 5 (docstrings). Draft 2 sha256
  `3e2c2b7fc0cef7a81297df3b4c352252f2995305a85b6edf280dfae187fc5a43`; re-audit: all PASS,
  Higgs ∃! PASS WITH NOTES (its proof needs ρ Lipschitz on G, a Cartan-type local argument).
  Next: author walkthrough and exact-text approval.
- 2026-11-15: at Sky Cao's request ("push something to github discussing the parts that can be
  parallelized"), posted the roadmap [issue #11](https://github.com/skycao/SYMH_global_Lean/issues/11)
  as `skycao`: dependencies of the remaining items (checked against the source), five work
  streams, and the tasks open to collaborators.
- Same content committed as `formalization/ROADMAP.md` on branch `formalization/parallel-roadmap`
  (commit `c83d090`, at Sky Cao's request "can you put this on a separate branch?"), then, at
  "I would like it on main", merged via [PR #12](https://github.com/skycao/SYMH_global_Lean/pull/12)
  as `d5e827e`. Documentation only: verified that the diff against `main` (`8386976`) is the
  one new file and that `mathlib_project/`, `scripts/`, `lakefile.toml` are byte-identical to
  the tree that passed CHECK-ALL OK and KERNEL-REPLAY OK (PR #10), so the Lean gate was not
  repeated. `formalization/layer4b-gauge` fast-forwarded to `d5e827e` (still no commits).

### 2026-11-14 — session 5 handover: layer 4a merged; Claude designated next orchestrator

- [PR #10](https://github.com/skycao/SYMH_global_Lean/pull/10) merged into `main` as
  `8386976f9b7ad52dbb0abc83e7c1411dc7c0fb2c`, landing source commit
  `2190e609428759995839cd1726add988f96321f7`. Verified exact reviewed head, unchanged
  base, matching 15-file scope, clean mergeability, and approval/validation report before
  merging. GitHub reported `merged: true`; local `main` was fast-forwarded and matched
  `origin/main`, with no tree differences from the verified source commit.
- No repeat of the expensive Lean checks was needed: the merged production sources and
  manifest are identical to the files that passed `CHECK-ALL OK` and fresh
  `KERNEL-REPLAY OK`; only records changed afterward.
- Sky Cao: "For the next phase I will have claude be the orchestrator". Recorded ownership
  transfer in `HANDOFF.md`. Claude owns the next phase; outgoing Codex stops orchestrator
  work after this handover. Next mathematical work is Ad and the rough gauge action.
- This handover entry and the corresponding handoff update are local documentation changes,
  uncommitted; no further commit/push authorization inferred from the ownership transfer.

### 2026-11-14 — session 5 (cont.): layer-4a landing authorized

- Sky Cao requested "can you merge?", authorizing commit, push, PR and merge of the verified
  layer-4a work on `formalization/layer4-gauge`. Remote `main` still matches the branch base
  `0d89be6`; no intervening integration changes.
- The production Lean files and manifest are unchanged from the successful `CHECK-ALL OK`
  and fresh `KERNEL-REPLAY OK` runs recorded below. Only records have been updated afterward.
  The final PR records these results and the exact source commit. Merge outcome is recorded
  in the next session under `CONTRIBUTING.md` §4.

### 2026-11-14 — session 5 (cont.): A-006 GitHub trace posted; layer 4a frozen

- With explicit authorization ("Yes, please go ahead"), created
  [issue #9](https://github.com/skycao/SYMH_global_Lean/issues/9) containing the exact candidate
  and posted [the approval comment](https://github.com/skycao/SYMH_global_Lean/issues/9#issuecomment-6878581154).
  API responses confirm both authors `skycao`; the issue's extracted candidate matches the local
  candidate byte-for-byte. A-006 now satisfies R-017 and `CONTRIBUTING.md` §1.1.
- Froze five definition anchors, one module each, with declaration blocks and shared variables
  verbatim from the approved candidate. Reduction check reproduces sha256
  `6c38d6ab7135f145220eee49334fa6c240fc050e5068ad4cbcdba0c49fb58f4e`.
  Imports narrowed using `#min_imports in` and targeted builds; selected the explicit
  `Matrix.Norms.Elementwise` scope in the two regularity predicates that need a matrix norm.
- All five targeted modules build. ABI hashes computed twice, identical. MacOS sandbox
  `nice` priority warning enters the hasher's captured output and changes its hash; confirmed
  on existing `NoiseSpace` (sandbox hash differs, outside-sandbox hash matches the manifest).
  Used approved outside-sandbox hashing and landing gate; no checker changes or hash rebasing.
- Manifest adds five whole-file SEALED definition anchors with transitive frozen dependency
  closures. Root re-exports all five. Updated graph manifest hash to
  `d4a5a1a831cd3dfab86c1f0545fe4833456265c1594f947254158d847bedb813`;
  `formalization/tools/lint_graph.sh --reviewed --check`: exit 0.
- Full landing gate → CHECK-ALL OK: FORBIDDEN-LINT OK (52 files); module check PASS
  (47 tracked + 5 untracked Lean files); FROZEN-ANCHOR GUARD OK; library build successful;
  AXIOM-AUDIT OK (standard axioms only, including all five new definitions);
  KERNEL-REPLAY OK (49 per-module runs). `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK:
  one fresh replay of `YangMillsGlobal` covers all 50 project modules.
- No commit or push authorized or performed. Existing frozen declarations unchanged.
- Runtime context from Sky Cao: "the long run time has to do with my home machine vs my
  office machine, my home machine is a 2017 mac with 16gb ram". Updated handoff machine
  notes; office-machine runtime estimates do not apply to this run.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 5

### 2026-11-14 — session 5 (cont.): layer-4a chat approval received; GitHub trace pending

- After the exact-text walkthrough and requested renaming, Sky Cao: "Ok, I approve".
  Rechecked authenticated account `skycao` and candidate sha256
  `6c38d6ab7135f145220eee49334fa6c240fc050e5068ad4cbcdba0c49fb58f4e`.
- Recorded receipt of chat approval and reserved A-006 in `RULINGS.md`. R-017 and
  `CONTRIBUTING.md` §1.1 still require a GitHub trace from the approver's account before
  completing the approval record and freezing. No open PR or existing issue is available.
- Prepared a concrete issue body containing the exact candidate and a separate comment
  quoting the approval, in git-ignored `candidates/Layer4a-approval-issue.txt` and
  `candidates/Layer4a-approval-comment.txt`. Awaiting explicit authorization to post them.
- No freeze, manifest edit, production Lean change, external message, commit or push.

### 2026-11-14 — session 5 (cont.): layer-4a names clarified

- At Sky Cao's request ("please do the renaming"), renamed the UNAPPROVED candidate's
  `posHolderNorm` to `holderNormLtOne` and `posHolderSpace` to `littleHolderSpaceLtOne`,
  including all candidate references. A mechanical comparison verified these two identifier
  substitutions are the only changes to the candidate text.
- New candidate sha256:
  `6c38d6ab7135f145220eee49334fa6c240fc050e5068ad4cbcdba0c49fb58f4e`.
  Renamed candidate elaborated with `nice -n 5 lake env lean <scratch file>` (exit 0).
  Updated current records and added an orchestrator addendum to the original independent audit;
  its original hash/report remains intact. No new independent audit claimed.
- This is a naming request, not exact-text approval. Frozen files, manifest and production
  Lean files remain unchanged; no freeze, commit or push performed.

### 2026-11-13 — session 5: layer 3 landing confirmed; layer 4a drafted and audited

- Sky Cao designated this session orchestrator and asked it to continue. Verified authenticated
  GitHub account `skycao`. Started from clean `main` at `0d89be6`: layer 3 is already merged
  through PR #8 (freeze commit `bdf1203`). Updated the handoff's stale pending-merge note.
- Work branch: `formalization/layer4-gauge`. No commit, push or external message authorized
  or performed this session. Frozen files and manifest unchanged.
- Pinned source sha256 matches `AGENTS.md`. Source inspection and proposed layer-4 split
  recorded in `source-notes/layer4-gauge.md`.
- UNAPPROVED candidate `formalization/candidates/Layer4a.lean.txt` (git-ignored), sha256
  `d147f1281fa8aec93fc1a28dc14f30bbb2ef02e5e4308a6011a9775c8971401f`:
  `posHolderNorm`, `posHolderSpace`, `gaugeMatrix`, `IsSmoothGauge`, `IsHolderGauge`.
  Scope: 0 < α < 1 for the norm/space; 1/2 < α < 1 for the gauge group. This covers
  α=1−κ for the two target theorems with 0 < κ < 1/2. The α=1 endpoint, Ad, rough action
  and gauge equivalence are deferred. No new ruling or exact-text approval recorded.
- Candidate elaborated with `nice -n 5 lake env lean <scratch file>` (exit 0). Explicit
  `Mathlib.Analysis.Matrix.Normed` import and `Matrix.Norms.Elementwise` scope provide the
  matrix norm instance. Independent frontier audit: PASS WITH NOTES, no blocking findings
  (`audits/2026-11-13-preapproval-layer4a.md`). Auditor independently elaborated unchanged
  text and checked guards, genuine Hölder finiteness, constants/nonemptiness, n=0, implicit
  parameters, and standard axioms only for all five declarations.
- Additional scratch feasibility check: conjugation preserves `LinearMap.range S.ι`, derived
  from `mem_range_ι` and matrix-exponential conjugacy; elaboration exit 0 and standard axioms
  only. No production helper added; proof route recorded in `source-notes/layer4-gauge.md`.
- Changes are records and a git-ignored review candidate; no production Lean changes.
  Full landing/seal gates have not been rerun for this draft. Next: obtain exact-text approval
  before freezing layer 4a, then continue Ad and the rough gauge action.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-10 — session 1: infrastructure + pilot proposal (no landing)

- Repository had no policy, ledgers, or manifest; created `AGENTS.md`,
  `CLAUDE.md`, `formalization/*`, and `mathlib_project/scripts/*`
  (vendored `check_frozen_anchors.py`, `check_lean_modules.py`; new
  `lint_forbidden.py`, `axiom_audit.py`, `kernel_replay.sh`, `check_all.sh`).
- `lakefile.toml`: added `lean_lib YangMillsGlobal` (globs `YangMillsGlobal.*`).
  Ported template `MathlibProject.lean`, `MathlibProject/Basic.lean` to modules
  (semantics-neutral). `lake build YangMillsGlobal MathlibProject`: OK.
- Forbidden lint: OK on tree; mutation fixture (one-line `elab`,
  `native_decide`, `maxHeartbeats`, `implemented_by`) caught 4/4.
- Nothing frozen, nothing committed.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-10 — session 1 (cont.): freeze `gronwall_v1` (not committed)

- Author chose the `EReal.exp` form (v2); fresh independent re-audit PASS
  (`audits/2026-11-10-preapproval-gronwall-v2.md`); author approved (A-001).
- Wrote `YangMillsGlobal/Frozen/Prelim/Gronwall.lean` (body `by sorry`),
  provider stub `YangMillsGlobal/Proofs/Prelim/Gronwall.lean` (no declarations),
  `frozen-anchors.json` (state `DRAFT_SORRY`).
- Byte check: frozen file minus markers/provider import/body layout has sha256
  `8be2cfa5…a723` = audited candidate.
- Hashes: ABI `ad70d845…5366` (`scripts/abi_hash.py`, deterministic over 2 runs),
  prefix `28ece6ba…78cb`, suffix `169ad007…b164`.
- `scripts/check_all.sh`: CHECK-ALL OK — forbidden lint OK (5 files); module
  check PASS (tracked 2 + untracked 3); FROZEN-ANCHOR GUARD OK; `lake build
  YangMillsGlobal` OK (warning: `sorry` at the anchor only); axiom audit OK
  (`YangMillsGlobal.gronwall`: propext, Classical.choice, Quot.sound, sorryAx →
  FROZEN_UNPROVED); kernel replay OK (3 modules).
- Gate fixes: module-check marker (`PASS`), untracked files covered, root module
  replayed with `--fresh` (prefix-mode `leanchecker YangMillsGlobal` segfaults,
  rc 139). `--full` mode (`--fresh` everywhere, ~3 min/module) required before
  any seal.
- Guard mutation test (temp copy): 4/4 caught — statement edit (prefix drift),
  draft imported elsewhere, unregistered `sorry` in provider, fake seal.
- Known cosmetic: Mathlib header-style lint wants a module docstring in the
  frozen file; not fixed (would change approved bytes). Future anchors include one.

    DRAFT_ANCHORS: 1 (YangMillsGlobal/Frozen/Prelim/Gronwall.lean)
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-10 — session 1 (cont.): Item 1 in progress (not committed)

Lean track (helpers below the anchor; NOT source nodes, NOT the anchor):
- `YangMillsGlobal/Analysis/RunningEssSup.lean` (Sonnet worker): theorems
  `YangMillsGlobal.eLpNorm_top_restrict_Icc_mono`,
  `YangMillsGlobal.ae_enorm_le_eLpNorm_top_restrict_Icc`, auxiliary
  `YangMillsGlobal.volume_running_ess_sup_bad_null`. Orchestrator re-verified:
  build OK (no warnings), axioms [propext, Classical.choice, Quot.sound] for all
  three, FORBIDDEN-LINT OK. Status: helper proved (not an anchor).
- `YangMillsGlobal/Analysis/IntegralGronwall.lean` (Opus worker):
  `YangMillsGlobal.le_mul_exp_lintegral_of_le_add_lintegral` (fixed interface) +
  `add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral` (real integral
  Gronwall via FTC for absolutely continuous functions) +
  `intervalIntegral_toReal_eq_toReal_setLIntegral_Icc`. Orchestrator re-verified:
  build OK (no warnings), axioms [propext, Classical.choice, Quot.sound] for all
  three, FORBIDDEN-LINT OK. Status: helper proved (not an anchor).
- Assembly in provider `YangMillsGlobal/Proofs/Prelim/Gronwall.lean`: Sonnet
  worker running.
- Seal-rule defect found: a theorem with binders before the colon cannot be
  sealed by bare `by exact P` (tested: Lean type mismatch). Patched vendored
  `scripts/check_frozen_anchors.py` to also accept `by exact P x1 … xn` with
  x1…xn exactly the anchor's explicit binder names in order (nothing else).
  New `scripts/test_guards.py` (18 mutation cases, records the catching layer):
  GUARD-TESTS OK.

Graph track:
- `formalization/DEPGRAPH.md` (root `lemma:gronwall` → step
  `lemma:gronwall#omitted-proof`, SOURCE_GAP: proof omitted, no citation),
  `formalization/DEPGRAPH_COVERAGE.md` (2 items). Linter vendored to
  `formalization/tools/proof_depgraph.py` with one patch (`--frozen-root`:
  FROZEN_FILE resolved against `mathlib_project/`, matching the manifest);
  wrapper `formalization/tools/lint_graph.sh`. Lint OK (without
  `--require-reviewed`).
- Slice review (`slice-review/opus-1`): 2 nodes + 2 items PASS; optional fixes 1–4
  applied (`audits/2026-11-10-topology-slice-gronwall.md`).
- Global review (`global-review/opus-2`): GLOBAL_REVIEW PASS; SCOPE paragraph,
  interpretive-L^inf note, wording fixes applied
  (`audits/2026-11-10-topology-global-gronwall.md`).
- Publication gate `formalization/tools/lint_graph.sh --reviewed --check`: OK.
  Graph PUBLISHED for root `lemma:gronwall` (topology only; no proof status).

### 2026-11-10 — session 1 (cont.): `gronwall_v1` SEALED and PROVED (not committed)

Declarations checked:
- `YangMillsGlobal.gronwall` (frozen anchor, `YangMillsGlobal/Frozen/Prelim/Gronwall.lean`):
  body sealed to `by exact YangMillsGlobal.Proofs.gronwall T f a b hf_nonneg ha_nonneg hb_nonneg ha hf hb h`
  (1 line, 92 B); prefix/suffix/ABI hashes unchanged (`28ece6ba…`, `169ad007…`, `ad70d845…`).
- `YangMillsGlobal.Proofs.gronwall` (provider, Sonnet worker; orchestrator cosmetic
  edits: docstring, one long line split).
- Helpers: `YangMillsGlobal.eLpNorm_top_restrict_Icc_mono`,
  `…ae_enorm_le_eLpNorm_top_restrict_Icc`, `…volume_running_ess_sup_bad_null`
  (RunningEssSup.lean, Sonnet); `…le_mul_exp_lintegral_of_le_add_lintegral`,
  `…add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral`,
  `…intervalIntegral_toReal_eq_toReal_setLIntegral_Icc` (IntegralGronwall.lean, Opus).

Build/axiom/kernel:
- `scripts/check_all.sh`: CHECK-ALL OK (lint, modules, guard, build, axiom audit,
  per-module replay). Build warnings: provider unused binders (`hf_nonneg`,
  `ha_nonneg`, `hb_nonneg`, `hb` — source premises not needed by the proof);
  frozen-file module-docstring style lint (approved bytes, left as is).
- Axioms: `YangMillsGlobal.gronwall`, `YangMillsGlobal.Proofs.gronwall`, all six
  helpers: [propext, Classical.choice, Quot.sound]. No sorryAx.
- `scripts/kernel_replay.sh --full` (old per-module `--fresh` form): 5 modules,
  KERNEL-REPLAY OK, 13 min 56 s. Import closure: 4,519 modules, 423,892 constants.

Audit: independent seal audit (fresh Opus) — DECLARATION_FIDELITY, SEAL_INTEGRITY,
HYPOTHESIS_DISCHARGE, AXIOM_CLOSURE all PASS; PROOF_STATUS PROVED
(`audits/2026-11-10-seal-gronwall.md`). EXCESS binders: 0.

Integration after PROVED:
- Root `YangMillsGlobal.lean` now `public import`s the sealed anchor.
- `kernel_replay.sh`: `--full` now one `--fresh` replay of the root closure (+ any
  module outside it); per-module mode skips the declaration-free root (fails if
  the root ever gains a declaration).
- Graph header FROZEN_MANIFEST hash updated to `3efaf034…` after the state change;
  `lint_graph.sh --reviewed --check` OK.
- `scripts/test_guards.py`: draft baseline rebuilt in copies; new case "draft
  imported by root module"; GUARD-TESTS OK (19 cases + sealed tree as-is).

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 1 (YangMillsGlobal.gronwall)

Remaining obligations: none for `gronwall_v1`. Pilot: Z-supermartingale awaiting
author decision (statement approval, R-001, optional `0 < C`); commit permission.
- New single-pass `scripts/kernel_replay.sh --full` validated: one `--fresh` replay
  of the root closure covering all 5 project modules, KERNEL-REPLAY OK, 3 min 27 s
  (was 13 min 56 s).

### 2026-11-10 — session 1 (cont.): freeze `supermartingale_Z_bound_v1` (branch `formalization/z-supermartingale`, not committed)

- PR #1 merged into `main` (`cc4079b`); work continues on branch `formalization/z-supermartingale`.
- Author approved the Z-supermartingale statement as written (A-002): literal
  `∃ C : ℝ`, binder names as shown, `condLExp` for this anchor. Campaign-wide
  R-001 still PROPOSED.
- Frozen file generated mechanically from the approved candidate bytes; reverse
  check reduces it to sha256 `ffe161aa…bb3` = approved candidate. Candidate copy deleted.
- Hashes: ABI `8ee78150…97e3` (deterministic over 2 runs), prefix `4edb60e9…0c39`,
  suffix `169ad007…b164`. Provider stub `YangMillsGlobal/Proofs/Prelim/SupermartingaleZ.lean`
  (no declarations), export `YangMillsGlobal.Proofs.supermartingale_Z_bound`.
  Seal-rule binder list: c K p hc hK hp r α hr₀ hr hα₀ hα.
- `scripts/check_all.sh`: CHECK-ALL OK (lint 9 files; modules; guard; build;
  axiom audit: `YangMillsGlobal.supermartingale_Z_bound` has sorryAx → FROZEN_UNPROVED;
  per-module replay 6 runs). GUARD-TESTS OK (19). Graph manifest hash updated;
  graph gate OK (the Z anchor is not yet a graph root).

    DRAFT_ANCHORS: 1 (YangMillsGlobal/Frozen/Prelim/SupermartingaleZ.lean)
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

Next: source dependency graph for root `prelim:lem-Z-supermartingale-bound`
(five proof steps; external inputs: conditional Jensen/Hölder, tower, pull-out,
optional stopping), then the `condLExp` infrastructure layer and proofs.

- R-001 APPROVED by the author (2026-11-10): `condLExp` is the paper-wide default
  reading of conditional expectations of nonnegative random variables.

### 2026-11-11 — session 1 (cont.): Z-lemma graph extraction + condLExp layer (branch `formalization/z-graph`, not committed)

Graph (topology only):
- Root `prelim:lem-Z-supermartingale-bound` added to DEPGRAPH.md: 13 source nodes
  (Step 1 SOURCE_GAP `#step1-asymptotics`; displays eq-Z-bound-large/small-values,
  eq-supermartingale, eq-supermartingale-simpler, eq-supermartingale-application,
  eq-single-excursion, eq-excursion-starting-below; steps H-properties,
  concavity-inequality, H-lower-bound, time-shifted application, step5) + 4 uncited
  standard externals (conditional Jensen, conditional Hölder, tower, pull-out).
  EXTERNAL_POLICY extended to `external:standard#…` for uncited standard facts.
  Coverage: 12 new items (2 EXCLUDED: nu-footnote, remarks 3656–3666).
  `lint_graph.sh --check` OK; TOPOLOGY_STATUS PROPOSED (reviews pending).

Lean infrastructure (started off-frontier; reason: tower/pull-out/Jensen are used by
several Z-lemma nodes and by both later §3.5 propositions):
- `YangMillsGlobal/Probability/CondLExp.lean` (Opus worker, stopped by the author
  after its build passed): `YangMillsGlobal.condLExp_condLExp_of_le` (tower),
  `YangMillsGlobal.condLExp_mul_of_measurable_left` (pull-out), auxiliary
  `setLIntegral_mul_condLExp_of_measurable_left`.
- `YangMillsGlobal/Probability/CondLExpJensen.lean` (Sonnet worker):
  `YangMillsGlobal.condLExp_comp_le_of_eq_iInf_affine` (conditional Jensen for
  countable infima of affine maps), auxiliary `condLExp_const_add_mul_ae_eq`.
- Orchestrator verification: both modules build with no warnings; exact-type checks
  of all three fixed interfaces OK; axioms [propext, Classical.choice, Quot.sound];
  FORBIDDEN-LINT OK (11 files). Status: helpers proved (not anchors).
- `YangMillsGlobal/Prelim/ZLemma/Step1.lean` (Opus worker): `YangMillsGlobal.zLemma_exists_R_A`
  (Step 1, the graph's SOURCE_GAP node `#step1-asymptotics`, supplied by the
  formalization) + auxiliaries `zLemma_one_sub_rpow_le`, `zLemma_rpow_le_sub`.
  Orchestrator verification: build OK (no warnings), exact-type check OK, axioms
  [propext, Classical.choice, Quot.sound], no sorry. Status: helper proved.
- `YangMillsGlobal/Probability/CondLExpRpow.lean` (Sonnet worker):
  `YangMillsGlobal.rpow_eq_iInf_affine`, `YangMillsGlobal.condLExp_rpow_le`
  (conditional power/Hölder inequality, R-001 setting) + 2 auxiliaries.
  Orchestrator verification: build OK, exact-type checks OK, axioms standard, no sorry.
- `YangMillsGlobal/Probability/CondLExpIter.lean` (Sonnet): `condLExp_le_of_condLExp_succ_le`
  (iterating one-step supermartingale inequalities). Verified: exact type, axioms standard.
- `YangMillsGlobal/Prelim/ZLemma/Defs.lean` (orchestrator, shared API): `zAbove`
  (event "Z above R at times j..j+n", replaces stopped processes) + `mem_zAbove_iff`.
- `YangMillsGlobal/Prelim/ZLemma/HFunction.lean` (Opus): `zH` (internal def, body as
  fixed) and `zH_zero`, `zH_monotone`, `zH_eq_iInf_affine`, `zH_succ_ofReal_le`,
  `zH_ofReal_rpow_ge` + 4 auxiliaries. Verified: build OK, exact types, axioms standard.
- Steps 3–5 interfaces fixed by the orchestrator (Steps 4/5 are internal conditional
  helpers whose hypotheses are literally the Step 3/4 conclusions, to be discharged in
  the provider). Running: Step 5 (Opus), Step 3 (Opus). Queued: Step 4 (Sonnet).
- Slice review of the Z graph (Opus): FAIL on 9/18 nodes + 6 coverage items
  (false concavity record at z = 0; "(stopping time)" smuggled into hypotheses;
  dropped r/alpha premises; missing externals mono/add/hitting-time; Jensen ill-formed
  at +inf; Step 3 not generic in the process; missing series-bound node; coverage gaps).
  All fragments applied (24 nodes); lint OK; re-review requested from the same reviewer.
- `YangMillsGlobal/Prelim/ZLemma/Step5.lean` (Opus): `zLemma_step5` (conditional helper;
  hypotheses = Step 3/4 conclusions) + `zLemma_step5_cover`,
  `zLemma_summable_one_div_add_one_rpow`. Its `measurableSet_zAbove` helper was moved
  by the orchestrator into the shared `Defs.lean` (avoids a name clash with Step 3;
  Defs now publicly imports the Borel structure on ℝ). Verified: Defs + Step 5 build,
  exact type, axioms standard, no sorry. (Cosmetic: one >100-char line in the fixed
  statement.)
- Slice re-review of the Z graph: PASS 22/22 nodes, 14/14 Z coverage items; marked
  REVIEWED (`audits/2026-11-11-topology-slice-Z.md`). Global review running.
- Step 4 (Sonnet) launched; Step 3 (Opus) running (told about the shared lemma).
- `YangMillsGlobal/Prelim/ZLemma/Step4.lean` (Sonnet): `zLemma_excursion_from_below`
  (conditional helper). Verified: exact type, axioms standard, no sorry.
- `YangMillsGlobal/Prelim/ZLemma/Step3.lean` (Opus): `zLemma_single_excursion`
  (conditional on the Step 1 large-value bound; generic start time j) +
  `zLemma_step3_*` auxiliaries (one private: `zLemma_step3_zH_iter`). B = max 1 ((2/β)^γ).
  Verified: exact type, axioms standard, no sorry.
- All Z-lemma pieces proved. Provider assembly (Sonnet) launched.
- Provider `YangMillsGlobal.Proofs.supermartingale_Z_bound` (Sonnet): assembles Step 1,
  Steps 3–5; private `le_ofReal_max_rpow` (E^(1/p) ≤ ofReal g ⇒ E ≤ ofReal (max g 0 ^ p)).
- Global graph review (`global-review/opus-4`): PASS both roots; tidy-ups applied;
  graph published (`lint_graph.sh --reviewed --check` OK;
  `audits/2026-11-11-topology-global-Z.md`).
- SEALED `supermartingale_Z_bound_v1`: body `by exact YangMillsGlobal.Proofs.supermartingale_Z_bound
  c K p hc hK hp r α hr₀ hr hα₀ hα` (1 line, 98 B); ABI unchanged (`8ee78150…`);
  `check_all.sh` CHECK-ALL OK; axioms of anchor + provider [propext, Classical.choice,
  Quot.sound]; GUARD-TESTS OK. Root module now imports the sealed Z anchor.
  Pending for PROVED: full fresh kernel replay (running) + independent seal audit (running).
- Full fresh kernel replay (`kernel_replay.sh --full`): one `--fresh` run of the root
  closure covering all 17 project modules, KERNEL-REPLAY OK, 4 min 20 s (root olean
  written 09:57:25, replay started 09:57:33, so the new root was replayed).
- Independent seal audit (fresh Opus): all PASS, PROOF_STATUS PROVED, EXCESS 0
  (`audits/2026-11-11-seal-supermartingale-Z.md`).
- **`YangMillsGlobal.supermartingale_Z_bound` is PROVED.**

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 1 (YangMillsGlobal.supermartingale_Z_bound)

Open author questions (non-blocking): K real (not dyadic)?; p > 3/2 only for r ≥ 1 in the
next proposition?; Step 1 SOURCE_GAP filled by the formalization acceptable?; Gronwall:
range of T, L^∞ as essential supremum; R-002 (pilot split policy) still PROPOSED.

- Author rulings 2026-11-11: R-003 (K real), R-004 (keep p > 3/2), R-005 (Step 1 closed
  by the formalization's proof), R-006 (Gronwall: T any real; L^∞ = essential supremum).
  All reviewer questions on both pilot anchors are resolved. R-002 APPROVED 2026-11-11.

### 2026-11-11 — end of session 1: hand-off (branch `formalization/session-handoff`)

- PR #3 merged (`45aff60`); Phase 0 complete.
- Permissions: shared `.claude/settings.json` (`Bash(shasum -a 256 *)`); machine-local,
  git-ignored `.claude/settings.local.json` allowlisting the exact Lean/check command
  forms (author-approved "option 2"); tool-use rule added as AGENTS.md hard rule 9.
- `HANDOFF.md` rewritten as the entry point for a fresh session (state, next step =
  Phase 1 §3.5 propositions, playbook, housekeeping); `PLAN.md` phases updated;
  AGENTS.md points new sessions to HANDOFF.md.

### 2026-11-11 — session 2: Phase 2 design for the §2.3 global theorems (branch `formalization/section2-design`)

- Author redirected the campaign from Phase 1 (§3.5) to the §2 main results, then to the two
  global theorems `thm:global_soft` / `thm:global_hard` (R-007).
- New records: `source-notes/section2-main-results.md` (inventory of all §2 statements, with
  classes and watch items); `PHASE2-DESIGN.md` (17-layer definitional closure of the two
  theorems; decisions G1–G8 and their status).
- Author rulings R-007…R-015 (scope; meaning of item (i) incl. every ρ and a.s. convergence;
  any probability space; nested parameter reading; `∫⁻` + measurability; G ≤ O(n) closed
  connected; 𝕋² as its own type; predicates + ∃! for "the unique solution" objects; pathwise
  noise).
- Layer 1 (torus, `YMHSetting`, ∇_A, F_A, ∇_A^*F_A, `IsYMFlowOn`) drafted transiently and
  elaborated; independent Opus pre-approval audit + re-audit: PASS / PASS-WITH-NOTES
  (`audits/2026-11-11-preapproval-layer1.md`); the isonormal white-noise draft was withdrawn
  (finding 1) in favour of R-015. Candidate `candidates/Layer1.lean.txt` (git-ignored, sha256
  `3839a14d…c25b`) shown to the author; walkthrough in progress; **not yet approved**.
- Nothing frozen; no Lean files added to the library; no build of `YangMillsGlobal` needed.

### 2026-11-13 — session 3: Layer 1 approved (A-003) and frozen (branch `formalization/section2-design`, not committed)

- Walkthrough completed (ρ, `continuous_ρ`, `ρStar`/`ρ_exp`, `mass*`, `OneFormVal`/`WithLp.toLp`,
  `covD`, `curvature`, `covDivCurvature`, `IsYMFlowOn`, `WithTop`/`ℕ∞ω` smoothness orders). The
  author's collaborator asked about Mathlib's Lie group API: checked in the pinned Mathlib
  (`LieGroup`, `GroupLieAlgebra`; no exp, Ad, closed-subgroup theorem, or O(n) `LieGroup`
  instance; `LieRing` extends `AddCommGroup`, clashing with `NormedAddCommGroup` on an abstract
  𝔤). Author kept the current encoding and approved the exact candidate (A-003), with
  `fact_two_pi_pos` frozen together with `Torus2`.
- Frozen: 9 whole-file `SEALED` definition anchors under `YangMillsGlobal/Frozen/Setting/`
  (`Torus2`, `TorusProj`, `TorusPartial`, `YMHSetting`, `OneFormVal`, `CovD`, `Curvature`,
  `CovDivCurvature`, `IsYMFlowOn`). Each file: comment line, `module`, narrowed `public import`s
  (computed with `#min_imports in`, plus `FiniteDimensional.Defs` for the `variable` line in
  `CovD`), module docstring, `@[expose] public section`, namespace, then the candidate's blocks
  **verbatim** (scratch reduction check: every declaration block and `variable` block occurs
  verbatim in the candidate of sha256 `3839a14d…c25b`, and every candidate declaration block is
  frozen — REDUCTION OK). Manifest: transitive `definition_closure`, ABI hashes computed twice
  (identical), contract ids = source labels where they exist.
- Guard patch (`scripts/check_frozen_anchors.py`, YangMillsGlobal patch 2026-11-13): a definition
  anchor's single primary declaration may be `def`, `abbrev` or `structure` (was: literal `def`
  only); optional manifest field `companion_instances` (definition anchors only; nonempty, unique,
  each a named non-private `instance` declared exactly once; registered as exports). Nothing else
  may appear in the file. `scripts/axiom_audit.py` also audits companion instances.
  `scripts/test_guards.py`: 12 new definition-anchor mutation cases (byte mutations are re-hashed
  into the manifest so the kind/companion rules themselves are exercised) → `GUARD-TESTS OK (31 cases)`.
- Root module `YangMillsGlobal.lean` re-exports the 9 frozen definition modules.
- Gates: `scripts/check_all.sh` → CHECK-ALL OK (new modules build warning-free; axiom audit:
  all 10 new exports use only `propext`, `Classical.choice`, `Quot.sound`);
  `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (root closure covers all 26 project modules).
- `DEPGRAPH.md`: `FROZEN_MANIFEST` hash updated to the new manifest (`c1ba09a4…0937`); no graph
  nodes changed (definitions are not graph roots). `lint_graph.sh --reviewed --check` rc 0.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 9 (definition anchors)

- Landed as commit `8eab5f1`; PR #5 opened (`formalization/section2-design` → `main`).
- Layer 2 drafted (distributions as finite-order linear functionals on smooth test functions;
  𝒞^α_x for α < 0 as the closure of C^∞ in the heat-flow form of the Besov–Hölder norm; C⁰_t,
  right limits, uniform convergence, L^∞_loc (pointwise); two-form norm). Independent Opus audit:
  draft 1 HOLD (junk-zero norm on non-distributions, α < 0 only, missing L^∞_loc); draft 2 fixes
  them (norm = ∞ unless α < 0 and u is a distribution), re-audit: no blocking findings
  (`audits/2026-11-13-preapproval-layer2.md`). Candidate draft 2 sha256 `b44b2b51…58b6`, shown to
  the author with a line-by-line walkthrough.
- Layer 2 approved (A-004) and frozen: 16 whole-file `SEALED` definition anchors
  (`Frozen/Analysis/*`, `Frozen/Setting/TwoFormNorm.lean`). Imports from `#min_imports in`
  minus incidental modules (`Batteries.Data.BinaryHeap.WF`, `ModuleCat.Topology.Basic`,
  `Order.CompletePartialOrder`, which only happened to contain lemmas used; the build confirms
  they are not needed). Scratch reduction check: every declaration block and the
  `open scoped Topology ENNReal` line verbatim from the approved candidate, each block frozen once
  — REDUCTION OK. ABI hashes computed twice (identical); manifest entries generated by a scratch
  script (transitive closure from the frozen import graph) and inserted with Edit. One accepted
  style warning: `HeatFlow.lean:31` is 101 characters (approved bytes). Root module re-exports the
  16 modules. Gates: guard OK; `check_all.sh` → CHECK-ALL OK (axiom audit: standard axioms only;
  41 module replays); `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (root closure covers
  all 42 project modules); `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to `ec412cde…c379`,
  `lint_graph.sh --reviewed --check` rc 0.
- Layer 2 landed via PR #6 (PR #5 had been merged before the layer-2 push); merged branches deleted.

### 2026-11-13 — session 3 (cont.): collaborator onboarding (branch `docs/collaborator-onboarding`)

- New `ONBOARDING.md` (one-time: setup guide, untested on a fresh machine, then project
  orientation), `CONTRIBUTING.md` (ongoing workflow: roles, issues, branches/PRs, merging, rules
  digest, sub-agent briefs). Both are written for Claude and non-Claude agents, which all reach
  them through `AGENTS.md` (a Claude-only onboarding skill was drafted and then dropped as
  redundant).
- `AGENTS.md`: a "Collaborators" note pointing to `CONTRIBUTING.md` and (once, when joining)
  `ONBOARDING.md`, outside the per-session instructions; HARD RULE 7 amended (R-016): sub-agents
  never commit; a top-level session commits only to its own work branch, with its human's
  go-ahead, only files its role allows; anyone may merge into `main` after re-verification
  (`CONTRIBUTING.md` §4).
- R-017: any of the paper's authors (Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao) may
  approve statements and make rulings (humans only; recorded with the approver's name); Sky Cao
  designates the orchestrator. Approvers act through their GitHub accounts (`bbringmann`,
  `skycao`, `hairer`, `zhaowenhao0205`); each approval needs a trace from the approver's own
  account, and mergers check it (`CONTRIBUTING.md` §1.1, §4). `RULINGS.md` header, `AGENTS.md` records
  line, `ONBOARDING.md` and `CONTRIBUTING.md` updated accordingly.
- No Lean changes. Layer 3 design (D1–D6) waits on branch `formalization/layer3-noise`.

### 2026-11-13 — session 3 (cont.): layer 3 drafted and audited (branch `formalization/layer3-noise`)

- Design note D1–D6 shown to Sky Cao; D2 refined to D2′ (right-continuous filtration, because
  the paper's τ^{(L)} at L13453 is a supremum-type time); strong Markov confirmed to survive D2′
  and D5. Decisions recorded as R-018.
- Candidate `NoiseSpace`, `IsCylindricalWiener`, `shiftNoise` drafted; independent Opus audit:
  draft 1 no blocking findings (finding 1: make the distribution bound locally uniform in t;
  finding 3: `[FiniteDimensional ℝ Y]`; finding 5: document negative times); draft 2 re-audit
  no blocking findings (`audits/2026-11-13-preapproval-layer3.md`). Final candidate (draft 2,
  docstring rewrapped to ≤ 100 characters) sha256 `927d1ea2…ffec`; exact text in the draft PR.
  Approved later on 2026-11-13 (A-005, below); nothing frozen yet.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 0

### 2026-11-13 — Layer 3 exact-text approval (A-005)

- Sky Cao: "Can you read the onboarding.md document? I approve the layer 3 text".
  Candidate sha256 rechecked:
  `927d1ea2ec6ac3c343bfde35b01126be81346575d28339fd40d4adeec65dffec`.
- Verified authenticated GitHub account `skycao`. With explicit authorization ("Yes"),
  posted [the approval and exact hash on PR #8](https://github.com/skycao/SYMH_global_Lean/pull/8#issuecomment-6870665245);
  response confirms comment author `skycao`. A-005 now satisfies R-017's trace requirement.
- No Lean files or manifest entries changed; Layer 3 is approved and awaits mechanical
  freezing and the required gates. No commit or push authorized. Documentation changes
  checked with `git diff --check`.

### 2026-11-13 — session 4: new machine set up; A-005 record audited; layer 3 frozen

- New machine (macOS 13, 8 cores): elan, `lake exe cache get` (by Sky Cao), `gh`, Python 3.12
  (the gate scripts need ≥ 3.10; run with `/usr/local/opt/python@3.12/libexec/bin` first on
  `PATH`). Baseline `check_all.sh` → CHECK-ALL OK before any change.
- Audit of the A-005 record written by another agent session (Codex): trace comment
  `6870665245` is by `skycao` and unedited; the PR #8 description is unedited since creation and
  still yields sha256 `927d1ea2…ffec`; no Lean, frozen or manifest files touched. Fixes at Sky
  Cao's request: A-005 moved from a free-standing section into the approvals table (anchor ids,
  audit, R-018 added; Codex's quoted words kept); HANDOFF rewrapped; PR #8 retitled.
- Layer 3 frozen: 3 whole-file `SEALED` definition anchors under `Frozen/Noise/`
  (`noiseSpace_v1`, `isCylindricalWiener_v1`, `shiftNoise_v1`). Imports from `#min_imports in`
  minus incidental modules (`Batteries.Data.BinaryHeap.WF`, `Order.CompletePartialOrder`), plus
  two additions the build showed necessary or the docstring promises:
  `MeasureTheory.Integral.IntervalIntegral.Periodic` and `Frozen.Setting.Torus2` for
  `MeasureSpace Torus2` in `gaussian` (missed by `#min_imports`; same imports as
  `IsRepresentedBy`), and `InnerProductSpace.ProdL2` in `NoiseSpace` so that the orthogonal-sum
  inner product is in scope wherever 𝒴 is. The candidate's `open MeasureTheory ProbabilityTheory`
  line is kept only in `IsCylindricalWiener.lean` (the namespaces do not exist under the narrower
  imports of the other two; not part of any approved declaration block). Scratch reduction check:
  the three declaration blocks, rejoined into the candidate, reproduce sha256 `927d1ea2…ffec`
  — REDUCTION OK. ABI hashes computed twice (identical); manifest entries generated by a scratch
  script (transitive closure from the frozen import graph) and inserted with Edit. Root module
  re-exports the 3 modules. Gates: guard OK; `check_all.sh` → CHECK-ALL OK (axiom audit standard
  axioms only; 44 module replays); `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (root
  closure covers all 45 project modules); `DEPGRAPH.md` `FROZEN_MANIFEST` hash updated to
  `33e7de71…7cad`, `lint_graph.sh --reviewed --check` rc 0.

    DRAFT_ANCHORS: 0
    UNREGISTERED_SORRIES: 0
    DRAFT_IMPORT_VIOLATIONS: 0
    SEALED_THIS_TURN: 3
