# Capital-constrained bank P/TBV: hoarding Bellman ladder, growth kink, ROTCE inversion (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of deterministic N-period fundamental equity valuation for a capital-constrained bank under a hard CET1 ratio floor `cBar`, proportional external equity issuance friction `lambda > 0`, excess-capital carry yield `r0 in [0, r)`, and a self-funding perpetual terminal franchise. Proves headroom reduction, degree-1 homogeneity, and weak-duality complementary slackness (Propositions 1-2); the 2-piece self-funding value function (Proposition 3); for growth `g > R*`, where `R* = rho / cBar`, the exact `(k* + 2)`-piece concave min-affine Bellman envelope, geometric shadow-price ladder, discrete hoarding horizon `k*`, uniqueness and realized tie optimal policy interval, and, when also `k* >= 1`, above-par shadow premium (Theorems 4-5 and Corollary 6); the exact negative growth-kink slope discontinuity at `g = R*`, exhaustive 4-regime phase diagram for `N >= 2` plus `N = 1` boundary, and, for `N >= 2` and `r < R* < R_crit = r + lambda * (r - g_T)`, exact reverse P/TBV preimage classification (Theorems 7-9); and applications to the dual CET1/leverage risk-density valuation kink built on the Basel III CARW threshold (Proposition 10), the exact opening-proxy ROTCE distortion and two-bank ranking-inversion cone (Theorem 11, where `reportedRotce` is the opening pre-payout return proxy), and charge-off shock amplification (Corollary 12).

Companion write-up and archive: <https://mathdiscoveries.org/results/capital-constrained-bank-pbv>.

## Compared Declarations (12 of 12 Compared Results Exact: 6 Main Theorems, 4 Propositions, 2 Corollaries)

All 12 declarations listed in `comparator.json` (6 main theorems: Theorems 4-5, 7-9, 11; 4 propositions: Propositions 1-3, 10; 2 corollaries: Corollaries 6, 12) are specified in `Challenge.lean` and proved unconditionally in `CapitalConstrainedBankPbv` (re-exported by `Solution.lean`):

1. `CapitalConstrainedBankPbv.headroom_reduction_and_homogeneity` *(Proposition 1)*
2. `CapitalConstrainedBankPbv.weak_duality_and_complementary_slackness` *(Proposition 2)*
3. `CapitalConstrainedBankPbv.self_funding_regime` *(Proposition 3)*
4. `CapitalConstrainedBankPbv.hoarding_horizon_phase_transition` *(Theorem 4, main)*
5. `CapitalConstrainedBankPbv.bellman_envelope_and_shadow_ladder` *(Theorem 5, main)*
6. `CapitalConstrainedBankPbv.hoarding_horizon_monotonicity_and_shadow_premium` *(Corollary 6)*
7. `CapitalConstrainedBankPbv.growth_kink_slope_discontinuity` *(Theorem 7, main)*
8. `CapitalConstrainedBankPbv.growth_kink_four_regime_phase_diagram` *(Theorem 8, main)*
9. `CapitalConstrainedBankPbv.reverse_ptbv_two_branch_noninjectivity` *(Theorem 9, main)*
10. `CapitalConstrainedBankPbv.dual_constraint_risk_density_valuation_kink` *(Proposition 10)*
11. `CapitalConstrainedBankPbv.rotce_distortion_and_ranking_inversion_cone` *(Theorem 11, main)*
12. `CapitalConstrainedBankPbv.charge_off_shock_amplification` *(Corollary 12)*

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 31 specification definitions and all 12 compared results (6 main theorems, 4 propositions, 2 corollaries).
- `Solution.lean`: Re-exports `CapitalConstrainedBankPbv` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 12 compared declarations under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `CapitalConstrainedBankPbv/Sanity.lean`: 73 named theorems: 31 affirmative and 31 negative definition checks covering all 31 specification definitions, plus 11 hypothesis-satisfiability witnesses covering all 11 binder-bearing compared declarations (Corollary 6 is a closed 0-binder statement). In `CapitalConstrainedBankPbv/fidelity.json`, `scope.specification_definitions` counts standalone `structure`/`inductive` type blocks (0 here because all 31 specification definitions in `Defs.lean` and `Challenge.lean` are direct `def` functions and predicates: real-valued valuation formulas, `Prop`-valued predicates, the natural-valued horizon `kStar`, and the set-valued domain `selfFundingRiskDomain` ($\Omega(g_T)$), each checked individually in the `domain_model_checks` of `fidelity.json` and in `Sanity.lean`; `comparator.json` selects the 12 theorems and lists no definition).
- `CapitalConstrainedBankPbv/Verify.lean` and `CapitalConstrainedBankPbv/axioms.out`: `#print axioms` reports for all 65 explicitly listed public theorems and lemmas (12 compared + 53 supporting lemmas, excluding the 73 `Sanity.lean` declarations).
- `CapitalConstrainedBankPbv/receipt.json` and `CapitalConstrainedBankPbv/fidelity.json`: Kernel verification receipt and automated statement-fidelity assessment (`12 of 12` compared declarations exact, `0` blocking issues, `31 of 31` domain-model checks exact, and `58 of 58` automated static and kernel-level checks for Lean specification edge cases, such as division-by-zero totalization, truncating natural-number subtraction, and totalized math APIs, verified safe).

Before the Lean formalization, a separate session of another AI model family (`automated AI system`), without access to the first verification program, examined all 12 results of the first written version, partly with its own exact rational programs. It passed ten and asked for corrections in two: the common domain in what is now Proposition 10 (the risk-density valuation kink), and the lower end of the inversion interval in Theorem 11 (ROTCE inversion) when terminal growth `g_T` is negative; both were corrected before the statements were frozen. This was a review by an AI system, not by a person, and no Lean proof depends on it.

## Build and Comparator Replay

```sh
lake build CapitalConstrainedBankPbv Challenge Solution CapitalConstrainedBankPbv.Sanity
lake env lean CapitalConstrainedBankPbv/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work

Key motivating and related works cited in the companion preprint and formalization metadata (all 23 bibliography entries verified live via Crossref, arXiv, OpenAlex, and official institutional publication pages):

- J. Abad and A. Garcia Pascual, *Usability of Bank Capital Buffers: The Role of Market Expectations*, IMF Working Papers 2022/021 (2022), `doi:10.5089/9781616358938.001` (numerical bank valuation model linking CET1 buffer usability to market P/B expectations).
- J. Acosta-Smith, M. Grill, and J. H. Lang, *The leverage ratio, risk-taking and bank stability*, Journal of Financial Stability 74 (2024), 100833, `doi:10.1016/j.jfs.2020.100833` (empirical and analytical study of the Basel III leverage ratio and CARW threshold).
- R. K. Ahuja and D. S. Hochbaum, *Technical Note: Solving Linear Cost Dynamic Lot-Sizing Problems in O(n log n) Time*, Operations Research 56(1) (2008), 255-261, `doi:10.1287/opre.1070.0508` (deterministic linear-cost dynamic lot-sizing context after carry-discounting headroom).
- E. Bayraktar, E. Chevalier, V. Ly Vath, and Y. Wang, *Tractable bank capital structure: optimal control under Basel III constraints* (2026), `arXiv:2603.14557` (continuous-time stochastic singular-control PDE in the 1D asset-to-deposit ratio under Basel III constraints).
- F. Beltrame and D. Previtali, *Valuation in Banking: Issues and Models*, in *Valuing Banks: A New Corporate Finance Approach*, Palgrave Macmillan (2016), 7-40, `doi:10.1057/978-1-137-56142-8_2` (excess-capital add-backs and ROE limitations in bank P/B valuation).
- P. Bolton, H. Chen, and N. Wang, *A Unified Theory of Tobin's q, Corporate Investment, Financing, and Risk Management*, The Journal of Finance 66(5) (2011), 1545-1578, `doi:10.1111/j.1540-6261.2011.01681.x` (continuous-time dynamic corporate liquidity and proportional equity issuance costs).
- P. Bolton, H. Chen, and N. Wang, *The Marginal Value of Cash: Corporate Savings, Investment, and Financing*, Annual Review of Financial Economics 16 (2024), 295-324, `doi:10.1146/annurev-financial-111021-103759` (survey of continuous-time corporate liquidity and marginal value of cash under costly external equity financing).
- J.-P. Décamps, T. Mariotti, J.-C. Rochet, and S. Villeneuve, *Free Cash Flow, Issuance Costs, and Stock Prices*, The Journal of Finance 66(5) (2011), 1501-1544, `doi:10.1111/j.1540-6261.2011.01680.x` (continuous-time stochastic equity valuation under cash carry drag and proportional issuance costs).
- G. D. Eppen and E. F. Fama, *Solutions for Cash-Balance and Simple Dynamic-Portfolio Problems*, The Journal of Business 41(1) (1968), 94-112, `doi:10.1086/295050`, *Cash Balance and Simple Dynamic Portfolio Problems with Proportional Costs*, International Economic Review 10(2) (1969), 119-133, `doi:10.2307/2525547`, and *Three Asset Cash Balance and Dynamic Portfolio Problems*, Management Science 17(5) (1971), 311-319, `doi:10.1287/mnsc.17.5.311` (stochastic multi-period cash-balance LP/DP control with proportional transaction costs and three-asset portfolio dynamics).
- G. A. Feltham and J. A. Ohlson, *Valuation and Clean Surplus Accounting for Operating and Financial Activities*, Contemporary Accounting Research 11(2) (1995), 689-731, `doi:10.1111/j.1911-3846.1995.tb00462.x` (clean-surplus book-value equity valuation foundation).
- I. Fender and U. Lewrick, *Calibrating the leverage ratio*, BIS Quarterly Review (December 2015), 43-58, <https://www.bis.org/publ/qtrpdf/r_qt1512f.htm> (OpenAlex W2289806873; primary prior-art calibration of the Basel III leverage ratio and critical average risk weight threshold credited directly in Proposition 10).
- M. J. Gordon, *Dividends, Earnings, and Stock Prices*, The Review of Economics and Statistics 41(2) (1959), 99-105, `doi:10.2307/1927792` (constant-growth dividend capitalization benchmark).
- J. Keppo, A. M. Reppen, and H. M. Soner, *Discrete Dividend Payments in Continuous Time*, Mathematics of Operations Research 46(3) (2021), 895-911, `doi:10.1287/moor.2020.1081`, `arXiv:1805.05077` (periodic discrete dividends under continuous-time diffusion dynamics).
- I. Kiema and E. Jokivuolle, *Does a leverage ratio requirement increase bank stability?*, Journal of Banking & Finance 39 (2014), 240-254, `doi:10.1016/j.jbankfin.2013.11.009` (analyzes Basel III risk-weighted capital vs. leverage-ratio requirements; Proposition 10 explicitly credits the established Basel III critical average risk weight threshold `CARW = l_bar / c_bar` to prior literature and builds an exact affine-ROA return-on-required-capital slope jump and fixed-`g_T` steady-state P/TBV domain characterization on top of it).
- A. Løkka and M. Zervos, *Optimal dividend and issuance of equity policies in the presence of proportional costs*, Insurance: Mathematics and Economics 42(3) (2008), 954-961, `doi:10.1016/j.insmatheco.2007.10.013` (continuous-time Brownian singular control for optimal dividends and proportional-cost equity issuance).
- S. Moreno-Bromberg and J.-C. Rochet, *Market frictions and corporate finance: an overview paper*, Mathematics and Financial Economics 8(4) (2014), 355-381, `doi:10.1007/s11579-014-0121-5` (survey of continuous-time diffusion corporate-finance models).
- S. Peura and J. Keppo, *Optimal Bank Capital with Costly Recapitalization*, The Journal of Business 79(4) (2006), 2163-2201, `doi:10.1086/503660` (continuous-time stochastic bank capital buffers with recapitalization delay and issuance costs).
- L. Pfeifer, L. Holub, Z. Pikhart, and M. Hodula, *Leverage Ratio and its Impact on the Resilience of the Banking Sector and Efficiency of Macroprudential Policy*, Czech Journal of Economics and Finance (Finance a úvěr) 67(4) (2017), 277-299, <https://journal.fsv.cuni.cz/mag/article/show/id/1388> (OpenAlex W2759006636; primary prior-art definition and Basel III analysis of the critical average risk weight threshold credited directly in Proposition 10).
- L. Pfeifer and Z. Pikhart, *Leverage Ratio and its Potential For Enhancing the Effectiveness of Capital Regulation*, Journal of Central Banking Theory and Practice 8(2) (2019), 129-146, `doi:10.2478/jcbtp-2019-0017` (follow-up analysis of the Basel III CARW boundary credited directly in Proposition 10).
- M. Schechter, *Polyhedral functions and multiparametric linear programming*, Journal of Optimization Theory and Applications 53(2) (1987), 269-280, `doi:10.1007/BF00939219` (multiparametric linear-programming context for polyhedral piecewise-linear value functions).
- Y. Wu, J. Guo, and L. Tang, *Optimal dividend strategies in discrete risk model with capital injections*, Applied Stochastic Models in Business and Industry 27(5) (2011), 557-566, `doi:10.1002/asmb.871` (stochastic discrete-time actuarial dividend and capital-injection model).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
