/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`CapitalConstrainedBankPbv.Sanity`)

Affirmative and negative unit tests for all 31 public definitions in `Challenge.lean`,
plus explicit hypothesis-satisfiability (non-vacuity) witnesses for all 11 binder-bearing
compared theorems in `Challenge.lean`.
-/

@[expose] public section

namespace CapitalConstrainedBankPbv.Sanity

open CapitalConstrainedBankPbv

/-! ### 1. `ValidOperatingParams` affirmative & negative tests -/

theorem validOperatingParams_pos :
    ValidOperatingParams 2 100 (1 / 10) (12 / 1000) (3 / 100) (1 / 10) (1 / 4) (5 / 100) (3 / 100) := by
  unfold ValidOperatingParams
  norm_num

theorem validOperatingParams_neg_r0_ge_r :
    ¬ ValidOperatingParams 2 100 (1 / 10) (12 / 1000) (1 / 10) (1 / 10) (1 / 4) (5 / 100) (3 / 100) := by
  unfold ValidOperatingParams
  norm_num

/-! ### 2. `rwa`, `terminalMultiple`, `coreFranchiseValue`, `headroomSurplus` -/

theorem rwa_step_pos : rwa 100 (1 / 10) 2 = 121 := by
  unfold rwa; norm_num

theorem rwa_step_ne_base : rwa 100 (1 / 10) 2 ≠ 100 := by
  rw [rwa_step_pos]; norm_num

theorem terminalMultiple_pos : terminalMultiple (12 / 100) (1 / 10) (3 / 100) = 9 / 7 := by
  unfold terminalMultiple; norm_num

theorem terminalMultiple_ne_one : terminalMultiple (12 / 100) (1 / 10) (3 / 100) ≠ 1 := by
  rw [terminalMultiple_pos]; norm_num

theorem coreFranchiseValue_pos :
    coreFranchiseValue 1 100 (1 / 10) (1 / 100) (1 / 10) (1 / 10) 0 = 10 := by
  unfold coreFranchiseValue rwa terminalMultiple; norm_num

theorem coreFranchiseValue_ne_zero :
    coreFranchiseValue 1 100 (1 / 10) (1 / 100) (1 / 10) (1 / 10) 0 ≠ 0 := by
  rw [coreFranchiseValue_pos]; norm_num

theorem headroomSurplus_zero_and_one :
    headroomSurplus 15 100 (1 / 10) (12 / 1000) (5 / 100) 0 = 5 ∧
    headroomSurplus 15 100 (1 / 10) (12 / 1000) (5 / 100) 1 = 7 / 10 := by
  unfold headroomSurplus rwa; norm_num

theorem headroomSurplus_deficit_neg :
    headroomSurplus 15 100 (1 / 10) (12 / 1000) (2 / 10) 1 ≠ 0 := by
  unfold headroomSurplus rwa; norm_num

/-! ### 3. `IsRawFeasiblePlan`, `IsFeasiblePlan`, `planValue`, `optValue` -/

theorem isRawFeasiblePlan_pos :
    IsRawFeasiblePlan (N := 1) 10 100 (1 / 10) (1 / 100) 0 (1 / 10)
      (fun t => if t = 0 then 10 else 11) (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; fin_cases t <;> simp [rwa] <;> norm_num
  · simp
  · intro t; fin_cases t; simp [rwa]; norm_num

theorem isRawFeasiblePlan_neg_floor_breach :
    ¬ IsRawFeasiblePlan (N := 1) 10 100 (1 / 10) (1 / 100) 0 (1 / 10)
      (fun _ => 0) (fun t => if t = 0 then 10 else 1) (fun _ => 0) := by
  rintro ⟨hBnd, _, _⟩
  have h0 := (hBnd 0).1
  simp [rwa] at h0
  norm_num at h0

theorem isFeasiblePlan_pos :
    IsFeasiblePlan (N := 1) 10 100 (1 / 10) (1 / 100) 0 (1 / 10)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => ⟨le_rfl, le_rfl, le_rfl⟩, ?_, ?_⟩
  · simp [headroomSurplus]; norm_num
  · intro t; fin_cases t; simp [headroomSurplus, rwa]; norm_num

theorem isFeasiblePlan_neg_bad_balance :
    ¬ IsFeasiblePlan (N := 1) 15 100 (1 / 10) (1 / 100) 0 (1 / 10)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  rintro ⟨_, h0, _⟩
  simp [headroomSurplus] at h0
  norm_num at h0

theorem planValue_pos :
    planValue (N := 1) 100 (1 / 10) (1 / 100) (1 / 10) (1 / 5) (1 / 10) 0
      (fun _ => 0) (fun _ => 0) (fun _ => 0) = 10 := by
  unfold planValue coreFranchiseValue rwa terminalMultiple
  simp
  norm_num

theorem planValue_ne_zero :
    planValue (N := 1) 100 (1 / 10) (1 / 100) (1 / 10) (1 / 5) (1 / 10) 0
      (fun _ => 0) (fun _ => 0) (fun _ => 0) ≠ 0 := by
  rw [planValue_pos]; norm_num

theorem optValue_par_bank :
    optValue 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 = 10 := by
  have hP : ValidOperatingParams 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 := by
    unfold ValidOperatingParams; norm_num
  rw [(selfFunding_optValue_isGreatest (K₀ := 10) hP (by norm_num)).2]
  unfold vMinus; norm_num

theorem optValue_par_bank_ne_zero :
    optValue 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 ≠ 0 := by
  rw [optValue_par_bank]; norm_num

/-! ### 4. `dualBound`, `IsDualFeasible`, `vMinus`, `vPlus` -/

theorem dualBound_pos :
    dualBound (N := 1) 10 100 (1 / 10) (1 / 100) (1 / 10) (1 / 10) 0 (fun _ => 1) = 10 := by
  unfold dualBound headroomSurplus coreFranchiseValue rwa terminalMultiple
  simp [Fin.sum_univ_two]
  norm_num

theorem dualBound_ne_zero :
    dualBound (N := 1) 10 100 (1 / 10) (1 / 100) (1 / 10) (1 / 10) 0 (fun _ => 1) ≠ 0 := by
  rw [dualBound_pos]; norm_num

theorem isDualFeasible_pos :
    IsDualFeasible (N := 1) 0 (1 / 10) (1 / 5) (fun _ => 1) := by
  refine ⟨fun _ => ⟨le_rfl, by norm_num⟩, fun _ => by norm_num⟩

theorem isDualFeasible_neg_below_one :
    ¬ IsDualFeasible (N := 1) 0 (1 / 10) (1 / 5) (fun _ => 1 / 2) := by
  rintro ⟨hBox, _⟩
  have h0 := (hBox 0).1
  norm_num at h0

theorem vMinus_par : vMinus 2 (1 / 10) (1 / 10) 0 (1 / 10) = 1 := by
  unfold vMinus; norm_num

theorem vMinus_above_par_ne_one : vMinus 1 (1 / 5) (1 / 10) 0 0 ≠ 1 := by
  unfold vMinus; norm_num

theorem vPlus_at_par : vPlus 1 (1 / 10) (1 / 10) (1 / 5) 0 (1 / 10) = 1 := by
  unfold vPlus terminalMultiple; norm_num

theorem vPlus_dilutive_ne_one : vPlus 1 (1 / 10) (1 / 10) (1 / 5) 0 (1 / 5) ≠ 1 := by
  unfold vPlus terminalMultiple; norm_num

/-! ### 5. `shadowLadder`, `kStar`, `headroomKnot`, `tailDeficitPV`, `bellmanPiece` -/

theorem shadowLadder_step : shadowLadder 0 (1 / 10) (21 / 100) 2 = 1 := by
  unfold shadowLadder; norm_num

theorem shadowLadder_zero_ne_one : shadowLadder 0 (1 / 10) (21 / 100) 0 ≠ 1 := by
  unfold shadowLadder; norm_num

theorem kStar_exact_tie_eq_one : kStar 4 0 (1 / 10) (21 / 100) = 1 := by
  have h1 : 1 ≤ kStar 4 0 (1 / 10) (21 / 100) := by
    refine (one_lt_shadowLadder_iff_le_kStar 4 (by norm_num) (by norm_num) (by norm_num) (by omega)).mp ?_
    unfold shadowLadder; norm_num
  have h2 : ¬ 2 ≤ kStar 4 0 (1 / 10) (21 / 100) := by
    intro hle
    have hlt := (one_lt_shadowLadder_iff_le_kStar 4 (by norm_num) (by norm_num) (by norm_num) (by omega)).mpr hle
    unfold shadowLadder at hlt; norm_num at hlt
  omega

theorem kStar_exact_tie_ne_two : kStar 4 0 (1 / 10) (21 / 100) ≠ 2 := by
  rw [kStar_exact_tie_eq_one]; omega

theorem headroomKnot_one : headroomKnot 100 (1 / 10) (1 / 100) 0 (2 / 10) 1 = 1 := by
  unfold headroomKnot; simp; norm_num

theorem headroomKnot_one_ne_zero : headroomKnot 100 (1 / 10) (1 / 100) 0 (2 / 10) 1 ≠ 0 := by
  rw [headroomKnot_one]; norm_num

theorem tailDeficitPV_one : tailDeficitPV 1 100 (1 / 10) (1 / 100) (1 / 10) (2 / 10) 0 = 10 / 11 := by
  unfold tailDeficitPV; simp; norm_num

theorem tailDeficitPV_one_ne_zero : tailDeficitPV 1 100 (1 / 10) (1 / 100) (1 / 10) (2 / 10) 0 ≠ 0 := by
  rw [tailDeficitPV_one]; norm_num

theorem bellmanPiece_zero_at_zero :
    bellmanPiece 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (2 / 10) 0 0 = -(12 / 11) := by
  unfold bellmanPiece headroomKnot tailDeficitPV
  simp; norm_num

theorem bellmanPiece_zero_ne_zero :
    bellmanPiece 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (2 / 10) 0 0 ≠ 0 := by
  rw [bellmanPiece_zero_at_zero]; norm_num

/-! ### 6. `vGrowth`, `rCrit`, `smoothPeakQ` -/

theorem vGrowth_par : vGrowth 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) 0 (1 / 10) = 1 := by
  unfold vGrowth
  have h10 : (1 / 10 : ℝ) * 100 = 10 := by norm_num
  rw [h10, optValue_par_bank]
  norm_num

theorem vGrowth_par_ne_zero : vGrowth 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) 0 (1 / 10) ≠ 0 := by
  rw [vGrowth_par]; norm_num

theorem rCrit_eval : rCrit (1 / 10) (1 / 5) 0 = 12 / 100 := by
  unfold rCrit; norm_num

theorem rCrit_ne_r : rCrit (1 / 10) (1 / 5) 0 ≠ 1 / 10 := by
  rw [rCrit_eval]; norm_num

theorem smoothPeakQ_eval : smoothPeakQ 2 (11 / 100) (1 / 10) (1 / 5) 0 1 = -(52 / 275) := by
  unfold smoothPeakQ terminalMultiple
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco]; simp; norm_num

theorem smoothPeakQ_ne_zero : smoothPeakQ 2 (11 / 100) (1 / 10) (1 / 5) 0 1 ≠ 0 := by
  rw [smoothPeakQ_eval]; norm_num

/-! ### 7. `carw`, `returnOnReqCapital`, `selfFundingRiskDomain`, `steadyStateMultiple` -/

theorem carw_eval : carw (1 / 10) (5 / 100) = 1 / 2 := by
  unfold carw; norm_num

theorem carw_ne_one : carw (1 / 10) (5 / 100) ≠ 1 := by
  rw [carw_eval]; norm_num

theorem returnOnReqCapital_peak : returnOnReqCapital 1 1 1 1 1 = 2 := by
  unfold returnOnReqCapital; norm_num

theorem returnOnReqCapital_off_peak_ne_peak : returnOnReqCapital 1 1 1 1 10 ≠ 2 := by
  unfold returnOnReqCapital; norm_num

theorem selfFundingRiskDomain_mem : (1 : ℝ) ∈ selfFundingRiskDomain 1 1 1 1 (3 / 2) := by
  unfold selfFundingRiskDomain returnOnReqCapital; norm_num

theorem selfFundingRiskDomain_not_mem : (10 : ℝ) ∉ selfFundingRiskDomain 1 1 1 1 (3 / 2) := by
  unfold selfFundingRiskDomain returnOnReqCapital; norm_num

theorem steadyStateMultiple_eval : steadyStateMultiple 1 1 1 1 3 (3 / 2) 1 = 1 / 3 := by
  unfold steadyStateMultiple returnOnReqCapital; norm_num

theorem steadyStateMultiple_ne_one : steadyStateMultiple 1 1 1 1 3 (3 / 2) 1 ≠ 1 := by
  rw [steadyStateMultiple_eval]; norm_num

/-! ### 8. `trueMultiple`, `reportedRotce`, `naiveMultiple` -/

theorem trueMultiple_eval : trueMultiple (1 / 10) (1 / 10) 0 (2 / 10) (12 / 100) = 11 / 10 := by
  unfold trueMultiple; norm_num

theorem trueMultiple_ne_one : trueMultiple (1 / 10) (1 / 10) 0 (2 / 10) (12 / 100) ≠ 1 := by
  rw [trueMultiple_eval]; norm_num

theorem reportedRotce_eval : reportedRotce (1 / 10) 0 (2 / 10) (12 / 100) = 6 / 100 := by
  unfold reportedRotce; norm_num

theorem reportedRotce_ne_core : reportedRotce (1 / 10) 0 (2 / 10) (12 / 100) ≠ 12 / 100 := by
  rw [reportedRotce_eval]; norm_num

theorem naiveMultiple_eval : naiveMultiple (1 / 10) 0 (1 / 10) 0 (2 / 10) (12 / 100) = 6 / 10 := by
  unfold naiveMultiple reportedRotce; norm_num

theorem naiveMultiple_ne_true :
    naiveMultiple (1 / 10) 0 (1 / 10) 0 (2 / 10) (12 / 100) ≠
    trueMultiple (1 / 10) (1 / 10) 0 (2 / 10) (12 / 100) := by
  rw [naiveMultiple_eval, trueMultiple_eval]; norm_num

/-! ### 9. `shockLoss`, `hoardingCap`, `avgShockAmplification` -/

theorem shockLoss_zero :
    shockLoss 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 0 = 0 := by
  unfold shockLoss; simp

theorem shockLoss_pos_ne_zero :
    shockLoss 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 (1 / 100) ≠ 0 := by
  have hP : ValidOperatingParams 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 := by
    unfold ValidOperatingParams; norm_num
  have hT12 := (charge_off_shock_amplification (K₀ := 10) hP).1
  have hgt : shockLoss 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 0 <
      shockLoss 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 (1 / 100) :=
    hT12.2.2.1 le_rfl (by norm_num) (by norm_num)
  rw [shockLoss_zero] at hgt
  exact ne_of_gt hgt

theorem hoardingCap_selfFunding_zero :
    hoardingCap 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) = 0 := by
  unfold hoardingCap; norm_num

theorem hoardingCap_deficit_ne_zero :
    hoardingCap 4 100 (1 / 10) (1 / 100) 0 (1 / 10) (21 / 100) (2 / 10) ≠ 0 := by
  unfold hoardingCap
  have hgt : ¬ (2 / 10 : ℝ) ≤ (1 / 100 : ℝ) / (1 / 10 : ℝ) := by norm_num
  simp only [hgt, ↓reduceIte]
  rw [kStar_exact_tie_eq_one, headroomKnot_one]
  norm_num

theorem avgShockAmplification_below_floor :
    avgShockAmplification 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 (1 / 100) = 6 / 5 := by
  have hP : ValidOperatingParams 1 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 := by
    unfold ValidOperatingParams; norm_num
  have hEq := ((charge_off_shock_amplification (K₀ := 10) hP).2.2.2 (1 / 100) (by norm_num)).2.2.2.1.mpr (by norm_num)
  linarith

theorem avgShockAmplification_below_floor_ne_one :
    avgShockAmplification 1 10 100 (1 / 10) (1 / 100) 0 (1 / 10) (1 / 5) (1 / 10) 0 (1 / 100) ≠ 1 := by
  rw [avgShockAmplification_below_floor]; norm_num

/-! ### 10. Non-vacuity (hypothesis-satisfiability) witnesses for all 11 binder-bearing compared theorems -/

theorem headroom_reduction_and_homogeneity_nonvacuous :
    ∃ (N : ℕ) (_K₀ A₀ cBar rho r0 r lam g gT : ℝ)
      (_ : ValidOperatingParams N A₀ cBar rho r0 r lam g gT), True :=
  ⟨2, 12, 100, 1 / 10, 12 / 1000, 3 / 100, 1 / 10, 1 / 4, 5 / 100, 3 / 100,
    validOperatingParams_pos, trivial⟩

theorem weak_duality_and_complementary_slackness_nonvacuous :
    ∃ (N : ℕ) (K₀ A₀ cBar rho r0 r _lam g _gT : ℝ) (_ : -1 < r)
      (H d e _q : Fin (N + 1) → ℝ) (_ : IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e), True :=
  ⟨1, 10, 100, 1 / 10, 1 / 100, 0, 1 / 10, 1 / 5, 1 / 10, 0, by norm_num,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, isFeasiblePlan_pos, trivial⟩

theorem self_funding_regime_nonvacuous :
    ∃ (N : ℕ) (_K₀ A₀ cBar rho r0 r lam g gT : ℝ)
      (_ : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) (_ : g ≤ rho / cBar), True :=
  ⟨2, 12, 100, 1 / 10, 12 / 1000, 3 / 100, 1 / 10, 1 / 4, 5 / 100, 3 / 100,
    validOperatingParams_pos, by norm_num, trivial⟩

theorem hoarding_horizon_phase_transition_nonvacuous :
    ∃ (N : ℕ) (_K₀ A₀ cBar rho r0 r lam g gT : ℝ)
      (_ : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) (_ : rho / cBar < g), True :=
  ⟨4, 15, 100, 1 / 10, 12 / 1000, 0, 1 / 10, 21 / 100, 2 / 10, 3 / 100,
    by unfold ValidOperatingParams; norm_num, by norm_num, trivial⟩

theorem bellman_envelope_and_shadow_ladder_nonvacuous :
    ∃ (N : ℕ) (A₀ cBar rho r0 r lam g gT : ℝ)
      (_ : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) (_ : rho / cBar < g), True :=
  ⟨4, 100, 1 / 10, 12 / 1000, 0, 1 / 10, 21 / 100, 2 / 10, 3 / 100,
    by unfold ValidOperatingParams; norm_num, by norm_num, trivial⟩

theorem growth_kink_slope_discontinuity_nonvacuous :
    ∃ (N : ℕ) (A₀ cBar rho r0 r lam gT : ℝ)
      (_ : 1 ≤ N) (_ : 0 < A₀) (_ : 0 < cBar) (_ : 0 < rho)
      (_ : 0 < r) (_ : 0 ≤ r0) (_ : r0 < r) (_ : 0 < lam)
      (_ : -1 < gT) (_ : gT < min r (rho / cBar)), True :=
  ⟨2, 100, 1 / 10, 12 / 1000, 3 / 100, 1 / 10, 1 / 4, 3 / 100,
    by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem growth_kink_four_regime_phase_diagram_nonvacuous :
    ∃ (N : ℕ) (A₀ cBar rho r0 r lam gT : ℝ)
      (_ : 1 ≤ N) (_ : 0 < A₀) (_ : 0 < cBar) (_ : 0 < rho)
      (_ : 0 < r) (_ : 0 ≤ r0) (_ : r0 < r) (_ : 0 < lam)
      (_ : -1 < gT) (_ : gT < min r (rho / cBar)), True :=
  ⟨2, 100, 1 / 10, 12 / 1000, 3 / 100, 1 / 10, 1 / 4, 3 / 100,
    by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem reverse_ptbv_two_branch_noninjectivity_nonvacuous :
    ∃ (N : ℕ) (A₀ cBar rho r0 r lam gT : ℝ)
      (_ : 2 ≤ N) (_ : 0 < A₀) (_ : 0 < cBar) (_ : 0 < rho)
      (_ : 0 < r) (_ : 0 ≤ r0) (_ : r0 < r) (_ : 0 < lam)
      (_ : -1 < gT) (_ : gT < min r (rho / cBar))
      (_ : r < rho / cBar) (_ : rho / cBar < rCrit r lam gT), True :=
  ⟨2, 100, 1 / 10, 11 / 1000, 0, 1 / 10, 1 / 5, 0,
    by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by unfold rCrit; norm_num, trivial⟩

theorem dual_constraint_risk_density_valuation_kink_nonvacuous :
    ∃ (L a0 a1 cBar lBar : ℝ)
      (_ : 0 < L) (_ : 0 < cBar) (_ : 0 < lBar) (_ : 0 < a0) (_ : 0 < a1), True :=
  ⟨1000, 1 / 100, 2 / 100, 1 / 10, 5 / 100,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem rotce_distortion_and_ranking_inversion_cone_nonvacuous :
    ∃ (N : ℕ) (A₀ cBar r0 r lam gT : ℝ)
      (_ : 1 ≤ N) (_ : 0 < A₀) (_ : 0 < cBar)
      (_ : 0 < r) (_ : 0 ≤ r0) (_ : r0 < r) (_ : 0 < lam)
      (_ : -1 < gT) (_ : gT < r), True :=
  ⟨2, 100, 1 / 10, 3 / 100, 1 / 10, 1 / 4, 3 / 100,
    by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, trivial⟩

theorem charge_off_shock_amplification_nonvacuous :
    ∃ (N : ℕ) (_K₀ A₀ cBar rho r0 r lam g gT : ℝ)
      (_ : ValidOperatingParams N A₀ cBar rho r0 r lam g gT), True :=
  ⟨2, 12, 100, 1 / 10, 12 / 1000, 3 / 100, 1 / 10, 1 / 4, 5 / 100, 3 / 100,
    validOperatingParams_pos, trivial⟩

end CapitalConstrainedBankPbv.Sanity
