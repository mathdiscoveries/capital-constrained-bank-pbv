/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.GrowthKink
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Constraint Risk-Density Kink, ROTCE Ranking Inversion, and Charge-Off Amplification (`CapitalConstrainedBankPbv.ValuationApplications`)

Proves:
- Proposition 10 (`dual_constraint_risk_density_valuation_kink`): built on the Basel III critical
  average risk weight (CARW) threshold `w̄* = ℓ̄ / c̄` (Kiema & Jokivuolle 2014; Fender & Lewrick
  2015; Pfeifer et al. 2017), establishes the exact affine-ROA return-on-required-capital peak,
  strict convexity on `[w̄*, ∞)`, exact derivative jump `-R_req(w̄*) / w̄*`, fixed-`g_T`
  steady-state P/TBV peak on the open interval `Ω(g_T)`, and the exact global self-funding
  characterization `Ω(g_T) = (0, ∞) ↔ g_T ≤ min(a_0 / ℓ̄, a_1 / c̄)`.
- Theorem 11 (`rotce_distortion_and_ranking_inversion_cone`): exact opening-proxy ROTCE Gordon
  distortion formula `((c_0 - c̄)/c_0)((r - r_0)/(r - g_T))` and exact necessary-and-sufficient
  two-bank ranking-inversion cone `c_B > c_A` and `R_B* ∈ (max(0, g_T, L), U_B)` with exact
  full-width criterion `L ≥ max(0, g_T)`.
- Corollary 12 (`charge_off_shock_amplification`): continuity, convexity, strict monotonicity,
  exact marginal loss ladder, for `ξ > 0`, non-decreasing average amplification ratio `Λ(ξ) ∈ [1, 1 + λ]`,
  exact boundary characterizations for `Λ = 1` and `Λ = 1 + λ`, and pre-floor amplification
  on `0 ≤ h_0 - ξ < J / A₀`.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-! ### 1. Proposition 10: Dual-Constraint CET1 vs. Leverage Ratio Risk-Density Valuation Kink -/

/-- Proposition 10 (Dual-Constraint CET1 vs. Leverage Ratio Risk-Density Valuation Kink):
built on the Basel III critical average risk weight (CARW) threshold `w̄* = ℓ̄ / c̄`, proves
scale invariance in total assets `L > 0`, continuity, piecewise linear/hyperbolic behavior and
strict convexity on `[w̄*, ∞)`, unique global peak and tail limits of `R_req`, exact derivative
jump `-R_req(w̄*)/w̄* < 0`, and for any fixed `-1 < g_T < min(r, R_req(w̄*))` the open-interval
valuation peak on `Ω(g_T)` and exact global equivalence
`Ω(g_T) = (0, ∞) ↔ g_T ≤ min(a_0 / ℓ̄, a_1 / c̄)`. -/
theorem dual_constraint_risk_density_valuation_kink
    {L a0 a1 cBar lBar : ℝ}
    (hL : 0 < L) (hc : 0 < cBar) (hl : 0 < lBar) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    let wStar := carw cBar lBar
    let Rreq := returnOnReqCapital a0 a1 cBar lBar
    -- (0) Scale invariance in total assets L > 0
    (∀ w > 0, ((a0 + a1 * w) * L) / (max (cBar * w) lBar * L) = Rreq w) ∧
    -- (1) Continuity, left linear branch, right hyperbolic strictly convex branch
    ContinuousOn Rreq (Set.Ioi 0) ∧
    (∀ w ∈ Set.Ioc 0 wStar, Rreq w = (a0 + a1 * w) / lBar) ∧
    StrictMonoOn Rreq (Set.Ioc 0 wStar) ∧
    (∀ w ∈ Set.Ioo 0 wStar, HasDerivAt Rreq (a1 / lBar) w ∧ 0 < a1 / lBar) ∧
    HasDerivWithinAt Rreq (a1 / lBar) (Set.Iic wStar) wStar ∧
    (∀ w ≥ wStar, Rreq w = a0 / (cBar * w) + a1 / cBar) ∧
    StrictAntiOn Rreq (Set.Ici wStar) ∧
    StrictConvexOn ℝ (Set.Ici wStar) Rreq ∧
    (∀ w > wStar,
      HasDerivAt Rreq (-a0 / (cBar * w ^ 2)) w ∧ -a0 / (cBar * w ^ 2) < 0 ∧
      HasDerivAt (fun u => -a0 / (cBar * u ^ 2)) (2 * a0 / (cBar * w ^ 3)) w ∧
      0 < 2 * a0 / (cBar * w ^ 3)) ∧
    HasDerivWithinAt Rreq (-a0 / (cBar * wStar ^ 2)) (Set.Ici wStar) wStar ∧
    -- (2) Unique global maximum and tail limits
    Rreq wStar = a0 / lBar + a1 / cBar ∧
    (∀ w > 0, w ≠ wStar → Rreq w < Rreq wStar) ∧
    Filter.Tendsto Rreq (nhdsWithin 0 (Set.Ioi 0)) (nhds (a0 / lBar)) ∧
    Filter.Tendsto Rreq Filter.atTop (nhds (a1 / cBar)) ∧
    -- (3) Exact discontinuous slope jump at w̄*
    ((-a0 / (cBar * wStar ^ 2)) - (a1 / lBar) = -(a0 * cBar + a1 * lBar) / lBar ^ 2 ∧
      -(a0 * cBar + a1 * lBar) / lBar ^ 2 = -Rreq wStar / wStar ∧
      -Rreq wStar / wStar < 0) ∧
    -- (4) Fixed-g_T valuation kink on Ω(g_T) and exact global self-funding equivalence
    (∀ r gT : ℝ, 0 < r → -1 < gT → gT < min r (Rreq wStar) →
      let Ω := selfFundingRiskDomain a0 a1 cBar lBar gT
      let MT := steadyStateMultiple a0 a1 cBar lBar r gT
      wStar ∈ Ω ∧
      IsOpen Ω ∧
      Set.OrdConnected Ω ∧
      (∀ w ∈ Ω, w ≠ wStar → MT w < MT wStar) ∧
      HasDerivWithinAt MT ((a1 / lBar) / (r - gT)) (Set.Iic wStar) wStar ∧
      HasDerivWithinAt MT ((-a0 / (cBar * wStar ^ 2)) / (r - gT)) (Set.Ici wStar) wStar ∧
      ((-a0 / (cBar * wStar ^ 2)) / (r - gT)) - ((a1 / lBar) / (r - gT)) =
        -Rreq wStar / (wStar * (r - gT)) ∧
      (Ω = Set.Ioi 0 ↔ gT ≤ min (a0 / lBar) (a1 / cBar))) := by
  set wStar := carw cBar lBar
  set Rreq := returnOnReqCapital a0 a1 cBar lBar
  have hwStarPos : 0 < wStar := div_pos hl hc
  have hLne : L ≠ 0 := ne_of_gt hL
  have hcne : cBar ≠ 0 := ne_of_gt hc
  have hlne : lBar ≠ 0 := ne_of_gt hl
  have hScale : ∀ w > 0, ((a0 + a1 * w) * L) / (max (cBar * w) lBar * L) = Rreq w := by
    intro w _
    unfold Rreq returnOnReqCapital
    exact mul_div_mul_right _ _ hLne
  have hLeftEq : ∀ w : ℝ, w ≤ wStar → Rreq w = (a0 + a1 * w) / lBar := by
    intro w hw
    have hcw : cBar * w ≤ lBar := by
      have := (le_div_iff₀' hc).mp hw
      linarith
    unfold Rreq returnOnReqCapital
    rw [max_eq_right hcw]
  have hRightEq : ∀ w : ℝ, wStar ≤ w → Rreq w = a0 / (cBar * w) + a1 / cBar := by
    intro w hw
    have hwPos : 0 < w := lt_of_lt_of_le hwStarPos hw
    have hcw : lBar ≤ cBar * w := by
      have := (div_le_iff₀' hc).mp hw
      linarith
    unfold Rreq returnOnReqCapital
    rw [max_eq_left hcw]
    field_simp [hcne, ne_of_gt hwPos]
  have hPeakVal : Rreq wStar = a0 / lBar + a1 / cBar := by
    rw [hLeftEq wStar le_rfl]
    unfold wStar carw
    field_simp [hcne, hlne]
  have hContOn : ContinuousOn Rreq (Set.Ioi 0) := by
    unfold Rreq returnOnReqCapital
    refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (((continuous_const.mul continuous_id).max continuous_const).continuousOn) ?_
    intro w _
    exact ne_of_gt (lt_of_lt_of_le hl (le_max_right _ _))
  have hMonoL : StrictMonoOn Rreq (Set.Ioc 0 wStar) := by
    intro x hx y hy hxy
    rw [hLeftEq x hx.2, hLeftEq y hy.2]
    exact div_lt_div_of_pos_right (by nlinarith) hl
  have hLeftDeriv : ∀ w : ℝ, HasDerivAt (fun u => (a0 + a1 * u) / lBar) (a1 / lBar) w := by
    intro w
    have h1 : HasDerivAt (fun u : ℝ => a0 + a1 * u) a1 w := by
      simpa using ((hasDerivAt_id w).const_mul a1).const_add a0
    exact h1.div_const lBar
  have hDerivL : ∀ w ∈ Set.Ioo 0 wStar, HasDerivAt Rreq (a1 / lBar) w ∧ 0 < a1 / lBar := by
    intro w hw
    refine ⟨(hLeftDeriv w).congr_of_eventuallyEq ?_, div_pos ha1 hl⟩
    filter_upwards [gt_mem_nhds hw.2] with u hu
    exact hLeftEq u hu.le
  have hDerivWithinL : HasDerivWithinAt Rreq (a1 / lBar) (Set.Iic wStar) wStar := by
    refine (hLeftDeriv wStar).hasDerivWithinAt.congr ?_ (hLeftEq wStar le_rfl)
    intro u hu
    exact hLeftEq u hu
  have hAntiR : StrictAntiOn Rreq (Set.Ici wStar) := by
    intro x hx y hy hxy
    have hxPos : 0 < x := lt_of_lt_of_le hwStarPos hx
    rw [hRightEq x hx, hRightEq y hy]
    have hInv : a0 / (cBar * y) < a0 / (cBar * x) :=
      div_lt_div_of_pos_left ha0 (mul_pos hc hxPos) (mul_lt_mul_of_pos_left hxy hc)
    linarith
  have hRightDeriv1 : ∀ {w : ℝ}, 0 < w →
      HasDerivAt (fun u => a0 / (cBar * u) + a1 / cBar) (-a0 / (cBar * w ^ 2)) w := by
    intro w hw
    have hinv := hasDerivAt_inv (ne_of_gt hw)
    have hscaled : HasDerivAt (fun u : ℝ => (a0 / cBar) * u⁻¹ + a1 / cBar)
        ((a0 / cBar) * (-(w ^ 2)⁻¹)) w :=
      (hinv.const_mul (a0 / cBar)).add_const (a1 / cBar)
    have hFunEq : (fun u : ℝ => (a0 / cBar) * u⁻¹ + a1 / cBar) =
        (fun u : ℝ => a0 / (cBar * u) + a1 / cBar) := by
      funext u; ring
    rw [hFunEq] at hscaled
    convert hscaled using 1
    field_simp [hcne, ne_of_gt hw]
  have hRightDeriv2 : ∀ {w : ℝ}, 0 < w →
      HasDerivAt (fun u => -a0 / (cBar * u ^ 2)) (2 * a0 / (cBar * w ^ 3)) w := by
    intro w hw
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * w) w := by
      simpa using hasDerivAt_pow 2 w
    have hinv : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 * w) / (w ^ 2) ^ 2) w :=
      hpow.inv (pow_ne_zero 2 (ne_of_gt hw))
    have hscaled := hinv.const_mul (-a0 / cBar)
    have hFunEq : (fun u : ℝ => (-a0 / cBar) * (u ^ 2)⁻¹) =
        (fun u : ℝ => -a0 / (cBar * u ^ 2)) := by
      funext u; ring
    rw [hFunEq] at hscaled
    convert hscaled using 1
    field_simp [hcne, ne_of_gt hw]
  have hDerivR : ∀ w > wStar,
      HasDerivAt Rreq (-a0 / (cBar * w ^ 2)) w ∧ -a0 / (cBar * w ^ 2) < 0 ∧
      HasDerivAt (fun u => -a0 / (cBar * u ^ 2)) (2 * a0 / (cBar * w ^ 3)) w ∧
      0 < 2 * a0 / (cBar * w ^ 3) := by
    intro w hw
    have hwPos : 0 < w := lt_trans hwStarPos hw
    have hD1 : HasDerivAt Rreq (-a0 / (cBar * w ^ 2)) w := by
      refine (hRightDeriv1 hwPos).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hw] with u hu
      exact hRightEq u hu.le
    have hD1Neg : -a0 / (cBar * w ^ 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hD2 := hRightDeriv2 hwPos
    have hD2Pos : 0 < 2 * a0 / (cBar * w ^ 3) := by positivity
    exact ⟨hD1, hD1Neg, hD2, hD2Pos⟩
  have hDerivWithinR : HasDerivWithinAt Rreq (-a0 / (cBar * wStar ^ 2)) (Set.Ici wStar) wStar := by
    refine (hRightDeriv1 hwStarPos).hasDerivWithinAt.congr ?_ (hRightEq wStar le_rfl)
    intro u hu
    exact hRightEq u hu
  have hStrictConvexR : StrictConvexOn ℝ (Set.Ici wStar) Rreq := by
    refine strictConvexOn_of_deriv2_pos (convex_Ici wStar)
      (hContOn.mono fun w hw => lt_of_lt_of_le hwStarPos hw) ?_
    intro w hw
    rw [interior_Ici] at hw
    have hEqDeriv : deriv Rreq =ᶠ[nhds w] fun u => -a0 / (cBar * u ^ 2) := by
      filter_upwards [lt_mem_nhds hw] with u hu
      exact (hDerivR u hu).1.deriv
    have hD2 : HasDerivAt (deriv Rreq) (2 * a0 / (cBar * w ^ 3)) w :=
      (hDerivR w hw).2.2.1.congr_of_eventuallyEq hEqDeriv
    change 0 < deriv (deriv Rreq) w
    rw [hD2.deriv]
    exact (hDerivR w hw).2.2.2
  have hGlobalMax : ∀ w > 0, w ≠ wStar → Rreq w < Rreq wStar := by
    intro w hw hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hMonoL ⟨hw, hlt.le⟩ ⟨hwStarPos, le_rfl⟩ hlt
    · exact hAntiR le_rfl hgt.le hgt
  have hLim0 : Filter.Tendsto Rreq (nhdsWithin 0 (Set.Ioi 0)) (nhds (a0 / lBar)) := by
    have hT : Filter.Tendsto (fun w : ℝ => (a0 + a1 * w) / lBar)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a0 / lBar)) := by
      have h0 : (a0 + a1 * 0) / lBar = a0 / lBar := by ring
      rw [← h0]
      exact (((continuous_const.add (continuous_const.mul continuous_id)).div_const lBar).continuousWithinAt)
    refine hT.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hwStarPos] with w hw
    exact (hLeftEq w hw.2.le).symm
  have hLimInf : Filter.Tendsto Rreq Filter.atTop (nhds (a1 / cBar)) := by
    have hInv : Filter.Tendsto (fun w : ℝ => a0 / (cBar * w) + a1 / cBar)
        Filter.atTop (nhds (a1 / cBar)) := by
      have h0 : Filter.Tendsto (fun w : ℝ => a0 / (cBar * w)) Filter.atTop (nhds 0) := by
        have hmul : Filter.Tendsto (fun w : ℝ => cBar * w) Filter.atTop Filter.atTop :=
          Filter.tendsto_id.const_mul_atTop hc
        have h0inv : Filter.Tendsto (fun w : ℝ => a0 * (cBar * w)⁻¹) Filter.atTop (nhds (a0 * 0)) :=
          (tendsto_const_nhds (x := a0)).mul (tendsto_inv_atTop_zero.comp hmul)
        simpa [div_eq_mul_inv] using h0inv
      simpa using h0.add tendsto_const_nhds
    refine hInv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop wStar] with w hw
    exact (hRightEq w hw).symm
  have hJump1 : (-a0 / (cBar * wStar ^ 2)) - (a1 / lBar) = -(a0 * cBar + a1 * lBar) / lBar ^ 2 := by
    unfold wStar carw
    field_simp [hcne, hlne]
    ring
  have hJump2 : -(a0 * cBar + a1 * lBar) / lBar ^ 2 = -Rreq wStar / wStar := by
    rw [hPeakVal]
    unfold wStar carw
    field_simp [hcne, hlne]
  have hJumpNeg : -Rreq wStar / wStar < 0 := by
    rw [hPeakVal]
    have hPeakPos : 0 < a0 / lBar + a1 / cBar := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hwStarPos
  -- Part 4: fixed g_T valuation kink and Ω(g_T)
  have hPart4 : ∀ r gT : ℝ, 0 < r → -1 < gT → gT < min r (Rreq wStar) →
      let Ω := selfFundingRiskDomain a0 a1 cBar lBar gT
      let MT := steadyStateMultiple a0 a1 cBar lBar r gT
      wStar ∈ Ω ∧
      IsOpen Ω ∧
      Set.OrdConnected Ω ∧
      (∀ w ∈ Ω, w ≠ wStar → MT w < MT wStar) ∧
      HasDerivWithinAt MT ((a1 / lBar) / (r - gT)) (Set.Iic wStar) wStar ∧
      HasDerivWithinAt MT ((-a0 / (cBar * wStar ^ 2)) / (r - gT)) (Set.Ici wStar) wStar ∧
      ((-a0 / (cBar * wStar ^ 2)) / (r - gT)) - ((a1 / lBar) / (r - gT)) =
        -Rreq wStar / (wStar * (r - gT)) ∧
      (Ω = Set.Ioi 0 ↔ gT ≤ min (a0 / lBar) (a1 / cBar)) := by
    intro r gT _ _ hgT
    have hrgT : 0 < r - gT := by linarith [lt_min_iff.mp hgT]
    have hgTPeak : gT < Rreq wStar := (lt_min_iff.mp hgT).2
    set Ω := selfFundingRiskDomain a0 a1 cBar lBar gT
    set MT := steadyStateMultiple a0 a1 cBar lBar r gT
    have hwMem : wStar ∈ Ω := ⟨hwStarPos, hgTPeak⟩
    have hOpen : IsOpen Ω := by
      have hEq : Ω = Set.Ioi (0 : ℝ) ∩ Rreq ⁻¹' Set.Ioi gT := by
        ext w; rfl
      rw [hEq]
      exact hContOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hOrd : Set.OrdConnected Ω := by
      refine ⟨fun x hx y hy z hz => ?_⟩
      have hzPos : 0 < z := lt_of_lt_of_le hx.1 hz.1
      refine ⟨hzPos, ?_⟩
      rcases le_or_gt z wStar with hzw | hzw
      · rcases eq_or_lt_of_le hz.1 with rfl | hxz
        · exact hx.2
        · exact lt_trans hx.2 (hMonoL ⟨hx.1, le_trans hxz.le hzw⟩ ⟨hzPos, hzw⟩ hxz)
      · rcases eq_or_lt_of_le hz.2 with rfl | hzy
        · exact hy.2
        · exact lt_trans hy.2 (hAntiR hzw.le (le_trans hzw.le hzy.le) hzy)
    have hMTMax : ∀ w ∈ Ω, w ≠ wStar → MT w < MT wStar := by
      intro w hw hne
      unfold MT steadyStateMultiple
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hGlobalMax w hw.1 hne) gT) hrgT
    have hMTL : HasDerivWithinAt MT ((a1 / lBar) / (r - gT)) (Set.Iic wStar) wStar :=
      (hDerivWithinL.sub_const gT).div_const (r - gT)
    have hMTR : HasDerivWithinAt MT ((-a0 / (cBar * wStar ^ 2)) / (r - gT)) (Set.Ici wStar) wStar :=
      (hDerivWithinR.sub_const gT).div_const (r - gT)
    have hMTJump :
        ((-a0 / (cBar * wStar ^ 2)) / (r - gT)) - ((a1 / lBar) / (r - gT)) =
        -Rreq wStar / (wStar * (r - gT)) := by
      rw [← sub_div, hJump1, hJump2, div_div]
    have hGlobalIff : Ω = Set.Ioi 0 ↔ gT ≤ min (a0 / lBar) (a1 / cBar) := by
      constructor
      · intro hEq
        have hAll : ∀ w > 0, gT < Rreq w := fun w hw => by
          have hmem : w ∈ Ω := by rw [hEq]; exact hw
          exact hmem.2
        refine le_min ?_ ?_
        · exact ge_of_tendsto hLim0 (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hAll w hw).le)
        · exact ge_of_tendsto hLimInf (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw; exact (hAll w hw).le)
      · intro hLe
        have h1 : gT ≤ a0 / lBar := le_trans hLe (min_le_left _ _)
        have h2 : gT ≤ a1 / cBar := le_trans hLe (min_le_right _ _)
        ext w; simp only [Ω, selfFundingRiskDomain, Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
        intro hw
        change gT < Rreq w
        rcases le_or_gt w wStar with hle | hgt
        · rw [hLeftEq w hle]
          have hPos : 0 < a1 * w / lBar := by positivity
          have : (a0 + a1 * w) / lBar = a0 / lBar + a1 * w / lBar := by ring
          linarith
        · rw [hRightEq w hgt.le]
          have hPos : 0 < a0 / (cBar * w) := by positivity
          linarith
    exact ⟨hwMem, hOpen, hOrd, hMTMax, hMTL, hMTR, hMTJump, hGlobalIff⟩
  exact ⟨hScale, hContOn, fun w hw => hLeftEq w hw.2, hMonoL, hDerivL, hDerivWithinL,
    hRightEq, hAntiR, hStrictConvexR, hDerivR, hDerivWithinR, hPeakVal, hGlobalMax,
    hLim0, hLimInf, ⟨hJump1, hJump2, hJumpNeg⟩, hPart4⟩

/-! ### 2. Theorem 11: Exact Opening-Proxy ROTCE Valuation Distortion and Ranking-Inversion Cone -/

lemma vMinus_at_gT (N : ℕ) {RStar r gT : ℝ} (h1r : 1 + r ≠ 0) (hrgT : r - gT ≠ 0) :
    vMinus N RStar r gT gT = terminalMultiple RStar r gT := by
  rw [vMinus_eq_surplus_sum N h1r hrgT]
  set x := (1 + gT) / (1 + r)
  have hSumEq :
      (∑ t : Fin N, (1 + gT) ^ (t : ℕ) / (1 + r) ^ ((t : ℕ) + 1)) =
      (1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 + gT) ^ k / (1 + r) ^ (k + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [x, div_pow, pow_succ]
    field_simp [h1r]
  have h1mx : 1 - x = (r - gT) / (1 + r) := by
    simp only [x]; field_simp [h1r]; ring
  have hGeom : ((r - gT) / (1 + r)) * (∑ k ∈ Finset.range N, x ^ k) = 1 - x ^ N := by
    rw [← h1mx]
    linarith [geom_sum_mul_neg x N]
  rw [hSumEq]
  unfold terminalMultiple
  have hFactor :
      (RStar - gT) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) =
      ((RStar - gT) / (r - gT)) * (((r - gT) / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) := by
    field_simp [hrgT, h1r]
  rw [hFactor, hGeom]
  ring

/-- Theorem 11 (Exact Opening-Proxy ROTCE Valuation Distortion and Ranking-Inversion Cone):
at the self-funding benchmark `g = g_T`, establishes:
1. `V_N^*(c_0 A₀, A₀) / (c_0 A₀) = M_true(c_0, R*)`, exact distortion
   `M_true - M_naive = ((c_0 - c̄)/c_0)((r - r_0)/(r - g_T))`, strict positivity iff `c_0 > c̄`,
   and equality iff `c_0 = c̄`.
2. For any two banks `(c_A, R_A*)` and `(c_B, R_B*)` with `c_A, c_B ≥ c̄` and
   `R_A*, R_B* > max(0, g_T)`:
   - `ROTCE_0(B) < ROTCE_0(A) ↔ M_naive(B) < M_naive(A)`;
   - simultaneous ranking inversion `M_true(B) > M_true(A) ∧ ROTCE_0(B) < ROTCE_0(A)` holds
     iff `c_B > c_A` and `R_B* ∈ (max(0, g_T, L), U_B)`;
   - impossibility when `c_B ≤ c_A` (`U_B ≤ L`);
   - non-emptiness iff `U_B > max(0, g_T)` (automatic when `R_A* ≥ r_0`), and full width
     `(θ - 1)(r - r_0) > 0` iff `L ≥ max(0, g_T)` (automatic when `R_A* ≥ r`). -/
theorem rotce_distortion_and_ranking_inversion_cone
    {N : ℕ} {A₀ cBar r0 r lam gT : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hgTlo : -1 < gT) (hgTr : gT < r) :
    -- (1) Exact true multiple, distortion formula, strict sign & equality iff
    (∀ c0 RStar : ℝ, cBar ≤ c0 → max 0 gT < RStar →
      optValue N (c0 * A₀) A₀ cBar (cBar * RStar) r0 r lam gT gT / (c0 * A₀) =
        trueMultiple cBar r gT c0 RStar ∧
      trueMultiple cBar r gT c0 RStar - naiveMultiple cBar r0 r gT c0 RStar =
        ((c0 - cBar) / c0) * ((r - r0) / (r - gT)) ∧
      (naiveMultiple cBar r0 r gT c0 RStar < trueMultiple cBar r gT c0 RStar ↔ cBar < c0) ∧
      (trueMultiple cBar r gT c0 RStar = naiveMultiple cBar r0 r gT c0 RStar ↔ c0 = cBar)) ∧
    -- (2) Exact ranking-inversion cone
    (∀ cA cB RA RB : ℝ,
      cBar ≤ cA → cBar ≤ cB → max 0 gT < RA → max 0 gT < RB →
      let θ := cB / cA
      let L := r + θ * (RA - r)
      let UB := r0 + θ * (RA - r0)
      (reportedRotce cBar r0 cB RB < reportedRotce cBar r0 cA RA ↔
        naiveMultiple cBar r0 r gT cB RB < naiveMultiple cBar r0 r gT cA RA) ∧
      ((trueMultiple cBar r gT cA RA < trueMultiple cBar r gT cB RB ∧
          reportedRotce cBar r0 cB RB < reportedRotce cBar r0 cA RA) ↔
        (cA < cB ∧ max (max 0 gT) L < RB ∧ RB < UB)) ∧
      (cB ≤ cA → UB ≤ L) ∧
      (cA < cB →
        0 < (θ - 1) * (r - r0) ∧
        ((∃ RB' : ℝ, max (max 0 gT) L < RB' ∧ RB' < UB) ↔ max 0 gT < UB) ∧
        (r0 ≤ RA → max 0 gT < UB) ∧
        (UB - max (max 0 gT) L = (θ - 1) * (r - r0) ↔ max 0 gT ≤ L) ∧
        (r ≤ RA → max 0 gT ≤ L))) := by
  have hrgT : 0 < r - gT := sub_pos.mpr hgTr
  have hrr0 : 0 < r - r0 := sub_pos.mpr hr0r
  have h1r : 1 + r ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · -- Part 1
    intro c0 RStar hc0 hR
    have hc0Pos : 0 < c0 := lt_of_lt_of_le hc hc0
    have hRPos : 0 < RStar := lt_of_le_of_lt (le_max_left _ _) hR
    have hgTR : gT < RStar := lt_of_le_of_lt (le_max_right _ _) hR
    have hRhoPos : 0 < cBar * RStar := mul_pos hc hRPos
    have hDiv : (cBar * RStar) / cBar = RStar := mul_div_cancel_left₀ RStar (ne_of_gt hc)
    have hP : ValidOperatingParams N A₀ cBar (cBar * RStar) r0 r lam gT gT :=
      ⟨hN, hA, hc, hRhoPos, hr, hr0, hr0r, hlam, hgTlo, hgTlo, lt_min hgTr (by rw [hDiv]; exact hgTR)⟩
    have hOpt := (selfFunding_optValue_isGreatest (K₀ := c0 * A₀) hP (by rw [hDiv]; exact hgTR.le)).2
    have hHeadNN : 0 ≤ c0 * A₀ - cBar * A₀ := by nlinarith
    have hOptVal : optValue N (c0 * A₀) A₀ cBar (cBar * RStar) r0 r lam gT gT / (c0 * A₀) =
        trueMultiple cBar r gT c0 RStar := by
      rw [hOpt, hDiv]
      simp only [hHeadNN, ↓reduceIte]
      rw [vMinus_at_gT N h1r (ne_of_gt hrgT)]
      unfold trueMultiple terminalMultiple
      field_simp [ne_of_gt hc0Pos, ne_of_gt hA, ne_of_gt hrgT]
      ring
    have hDist :
        trueMultiple cBar r gT c0 RStar - naiveMultiple cBar r0 r gT c0 RStar =
        ((c0 - cBar) / c0) * ((r - r0) / (r - gT)) := by
      unfold trueMultiple naiveMultiple reportedRotce
      field_simp [ne_of_gt hc0Pos, ne_of_gt hrgT]
      ring
    have hFacPos : 0 < (r - r0) / (r - gT) := div_pos hrr0 hrgT
    have hStrictIff : naiveMultiple cBar r0 r gT c0 RStar < trueMultiple cBar r gT c0 RStar ↔ cBar < c0 := by
      rw [← sub_pos, hDist]
      constructor
      · intro h
        have h1 : 0 < (c0 - cBar) / c0 := pos_of_mul_pos_left h hFacPos.le
        have h2 : 0 < c0 - cBar := (div_pos_iff_of_pos_right hc0Pos).mp h1
        linarith
      · intro h
        exact mul_pos (div_pos (sub_pos.mpr h) hc0Pos) hFacPos
    have hEqIff : trueMultiple cBar r gT c0 RStar = naiveMultiple cBar r0 r gT c0 RStar ↔ c0 = cBar := by
      rw [← sub_eq_zero, hDist]
      constructor
      · intro h
        have h1 : (c0 - cBar) / c0 = 0 := (mul_eq_zero.mp h).resolve_right (ne_of_gt hFacPos)
        have h2 : c0 - cBar = 0 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hc0Pos)
        linarith
      · intro h; rw [h]; simp
    exact ⟨hOptVal, hDist, hStrictIff, hEqIff⟩
  · -- Part 2
    intro cA cB RA RB hcA hcB hRA hRB
    have hcAPos : 0 < cA := lt_of_lt_of_le hc hcA
    have hcBPos : 0 < cB := lt_of_lt_of_le hc hcB
    set θ := cB / cA
    set L := r + θ * (RA - r)
    set UB := r0 + θ * (RA - r0)
    have hRotceNaive :
        reportedRotce cBar r0 cB RB < reportedRotce cBar r0 cA RA ↔
        naiveMultiple cBar r0 r gT cB RB < naiveMultiple cBar r0 r gT cA RA := by
      unfold naiveMultiple
      rw [div_lt_div_iff_of_pos_right hrgT, sub_lt_sub_iff_right]
    have hTrueIff : trueMultiple cBar r gT cA RA < trueMultiple cBar r gT cB RB ↔ L < RB := by
      unfold trueMultiple L θ
      constructor
      · intro h
        have h1 : (cBar / cA) * ((RA - r) / (r - gT)) < (cBar / cB) * ((RB - r) / (r - gT)) := by
          linarith
        have h2 : (RA - r) / cA < (RB - r) / cB := by
          have hPos : 0 < cBar / (r - gT) := div_pos hc hrgT
          have hEqA : (cBar / cA) * ((RA - r) / (r - gT)) = (cBar / (r - gT)) * ((RA - r) / cA) := by ring
          have hEqB : (cBar / cB) * ((RB - r) / (r - gT)) = (cBar / (r - gT)) * ((RB - r) / cB) := by ring
          rw [hEqA, hEqB] at h1
          exact lt_of_mul_lt_mul_left h1 hPos.le
        have h3 := mul_lt_mul_of_pos_right h2 hcBPos
        rw [div_mul_cancel₀ _ (ne_of_gt hcBPos)] at h3
        have hEq : (RA - r) / cA * cB = cB / cA * (RA - r) := by ring
        linarith
      · intro h
        have h1 : (cB / cA) * (RA - r) < RB - r := by linarith
        have h2 : (RA - r) / cA < (RB - r) / cB := by
          rw [div_lt_div_iff₀ hcAPos hcBPos]
          have := mul_lt_mul_of_pos_right h1 hcAPos
          have hEq : cB / cA * (RA - r) * cA = (RA - r) * cB := by field_simp [ne_of_gt hcAPos]
          linarith
        have hPos : 0 < cBar / (r - gT) := div_pos hc hrgT
        have h3 := mul_lt_mul_of_pos_left h2 hPos
        have hEqA : (cBar / (r - gT)) * ((RA - r) / cA) = (cBar / cA) * ((RA - r) / (r - gT)) := by ring
        have hEqB : (cBar / (r - gT)) * ((RB - r) / cB) = (cBar / cB) * ((RB - r) / (r - gT)) := by ring
        linarith
    have hRotceIff : reportedRotce cBar r0 cB RB < reportedRotce cBar r0 cA RA ↔ RB < UB := by
      unfold reportedRotce UB θ
      have hSimpA : (cBar * RA + r0 * (cA - cBar)) / cA = r0 + cBar * ((RA - r0) / cA) := by
        field_simp [ne_of_gt hcAPos]; ring
      have hSimpB : (cBar * RB + r0 * (cB - cBar)) / cB = r0 + cBar * ((RB - r0) / cB) := by
        field_simp [ne_of_gt hcBPos]; ring
      rw [hSimpA, hSimpB]
      constructor
      · intro h
        have h1 : (RB - r0) / cB < (RA - r0) / cA := lt_of_mul_lt_mul_left (by linarith) hc.le
        have h2 := mul_lt_mul_of_pos_right h1 hcBPos
        rw [div_mul_cancel₀ _ (ne_of_gt hcBPos)] at h2
        have hEq : (RA - r0) / cA * cB = cB / cA * (RA - r0) := by ring
        linarith
      · intro h
        have h1 : RB - r0 < (cB / cA) * (RA - r0) := by linarith
        have h2 : (RB - r0) / cB < (RA - r0) / cA := by
          rw [div_lt_div_iff₀ hcBPos hcAPos]
          have := mul_lt_mul_of_pos_right h1 hcAPos
          have hEq : cB / cA * (RA - r0) * cA = (RA - r0) * cB := by field_simp [ne_of_gt hcAPos]
          linarith
        have := mul_lt_mul_of_pos_left h2 hc
        linarith
    have hWidth : UB - L = (θ - 1) * (r - r0) := by
      dsimp [UB, L]; ring
    have hConeIff :
        (trueMultiple cBar r gT cA RA < trueMultiple cBar r gT cB RB ∧
          reportedRotce cBar r0 cB RB < reportedRotce cBar r0 cA RA) ↔
        (cA < cB ∧ max (max 0 gT) L < RB ∧ RB < UB) := by
      rw [hTrueIff, hRotceIff]
      constructor
      · rintro ⟨hLlt, hRltU⟩
        have hLltU : L < UB := lt_trans hLlt hRltU
        have hThetaGt : 1 < θ := by
          have : 0 < (θ - 1) * (r - r0) := by linarith [hWidth]
          have : 0 < θ - 1 := pos_of_mul_pos_left this hrr0.le
          linarith
        have hcAltB : cA < cB := (one_lt_div hcAPos).mp hThetaGt
        exact ⟨hcAltB, max_lt hRB hLlt, hRltU⟩
      · rintro ⟨_, hMaxLt, hRltU⟩
        exact ⟨lt_of_le_of_lt (le_max_right _ _) hMaxLt, hRltU⟩
    have hImposs : cB ≤ cA → UB ≤ L := by
      intro hle
      have hThetaLe : θ ≤ 1 := (div_le_one hcAPos).mpr hle
      have : (θ - 1) * (r - r0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hrr0.le
      linarith [hWidth]
    have hGtCase : cA < cB →
        0 < (θ - 1) * (r - r0) ∧
        ((∃ RB' : ℝ, max (max 0 gT) L < RB' ∧ RB' < UB) ↔ max 0 gT < UB) ∧
        (r0 ≤ RA → max 0 gT < UB) ∧
        (UB - max (max 0 gT) L = (θ - 1) * (r - r0) ↔ max 0 gT ≤ L) ∧
        (r ≤ RA → max 0 gT ≤ L) := by
      intro hcAltB
      have hThetaGt : 1 < θ := (one_lt_div hcAPos).mpr hcAltB
      have hWPos : 0 < (θ - 1) * (r - r0) := mul_pos (by linarith) hrr0
      have hLltU : L < UB := by linarith [hWidth]
      refine ⟨hWPos, ?_, ?_, ?_, ?_⟩
      · constructor
        · rintro ⟨RB', h1, h2⟩
          exact lt_trans (lt_of_le_of_lt (le_max_left _ _) h1) h2
        · intro hUBgt
          have hLt : max (max 0 gT) L < UB := max_lt hUBgt hLltU
          exact ⟨(max (max 0 gT) L + UB) / 2, by linarith, by linarith⟩
      · intro hr0RA
        have hRAleUB : RA ≤ UB := by
          dsimp [UB]; nlinarith
        exact lt_of_lt_of_le hRA hRAleUB
      · constructor
        · intro hEq
          have hMaxEq : max (max 0 gT) L = L := by linarith [hWidth]
          exact max_eq_right_iff.mp hMaxEq
        · intro hLe
          rw [max_eq_right hLe, hWidth]
      · intro hrRA
        have hRAleL : RA ≤ L := by
          dsimp [L]; nlinarith
        exact le_of_lt (lt_of_lt_of_le hRA hRAleL)
    exact ⟨hRotceNaive, hConeIff, hImposs, hGtCase⟩

/-! ### 3. Global slope & convexity helpers for Corollary 12 -/

private lemma optValue_continuous_concave {N : ℕ} {A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) :
    Continuous (fun K => optValue N K A₀ cBar rho r0 r lam g gT) ∧
    ConcaveOn ℝ Set.univ (fun K => optValue N K A₀ cBar rho r0 r lam g gT) := by
  by_cases hgR : g ≤ rho / cBar
  · have hlam : 0 < lam := hP.2.2.2.2.2.2.2.1
    have hEq : (fun K => optValue N K A₀ cBar rho r0 r lam g gT) =
        (fun K => cBar * A₀ * vMinus N (rho / cBar) r gT g +
          min (K - cBar * A₀) ((1 + lam) * (K - cBar * A₀))) := by
      funext K
      rw [(selfFunding_optValue_isGreatest (K₀ := K) hP hgR).2]
      by_cases hb : 0 ≤ K - cBar * A₀
      · simp only [hb, ↓reduceIte]
        rw [min_eq_left (by nlinarith)]
      · simp only [hb, ↓reduceIte]
        rw [min_eq_right (by nlinarith [not_le.mp hb])]
    rw [hEq]
    refine ⟨continuous_const.add ((continuous_id.sub continuous_const).min
      (continuous_const.mul (continuous_id.sub continuous_const))), ⟨convex_univ, ?_⟩⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    set C := cBar * A₀ * vMinus N (rho / cBar) r gT g
    have hC : a * C + b * C = C := by
      calc a * C + b * C = (a + b) * C := by ring
        _ = C := by rw [hab, one_mul]
    have h1 : a * min (x - cBar * A₀) ((1 + lam) * (x - cBar * A₀)) +
        b * min (y - cBar * A₀) ((1 + lam) * (y - cBar * A₀)) ≤
        (a * x + b * y) - cBar * A₀ := by
      have hx := min_le_left (x - cBar * A₀) ((1 + lam) * (x - cBar * A₀))
      have hy := min_le_left (y - cBar * A₀) ((1 + lam) * (y - cBar * A₀))
      have hSub : a * (x - cBar * A₀) + b * (y - cBar * A₀) = (a * x + b * y) - cBar * A₀ := by
        have : (a + b) * (cBar * A₀) = cBar * A₀ := by rw [hab, one_mul]
        linarith
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    have h2 : a * min (x - cBar * A₀) ((1 + lam) * (x - cBar * A₀)) +
        b * min (y - cBar * A₀) ((1 + lam) * (y - cBar * A₀)) ≤
        (1 + lam) * ((a * x + b * y) - cBar * A₀) := by
      have hx := min_le_right (x - cBar * A₀) ((1 + lam) * (x - cBar * A₀))
      have hy := min_le_right (y - cBar * A₀) ((1 + lam) * (y - cBar * A₀))
      have hSub : a * ((1 + lam) * (x - cBar * A₀)) + b * ((1 + lam) * (y - cBar * A₀)) =
          (1 + lam) * ((a * x + b * y) - cBar * A₀) := by
        have : (a + b) * ((1 + lam) * (cBar * A₀)) = (1 + lam) * (cBar * A₀) := by rw [hab, one_mul]
        linarith
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    have hMin := le_min h1 h2
    linarith
  · have hT5 := bellman_envelope_and_shadow_ladder hP (not_le.mp hgR)
    exact ⟨hT5.2.1, hT5.2.2.1⟩

private lemma optValue_diff_bounds {N : ℕ} {A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    K₂ - K₁ ≤ optValue N K₂ A₀ cBar rho r0 r lam g gT -
      optValue N K₁ A₀ cBar rho r0 r lam g gT ∧
    optValue N K₂ A₀ cBar rho r0 r lam g gT -
      optValue N K₁ A₀ cBar rho r0 r lam g gT ≤ (1 + lam) * (K₂ - K₁) := by
  have hlam : 0 < lam := hP.2.2.2.2.2.2.2.1
  have hr0 : 0 ≤ r0 := hP.2.2.2.2.2.1
  have hr0r : r0 < r := hP.2.2.2.2.2.2.1
  by_cases hgR : g ≤ rho / cBar
  · rw [(selfFunding_optValue_isGreatest (K₀ := K₂) hP hgR).2,
      (selfFunding_optValue_isGreatest (K₀ := K₁) hP hgR).2]
    split_ifs with h2 h1
    · exact ⟨by nlinarith, by nlinarith⟩
    · have h1' : K₁ - cBar * A₀ < 0 := not_le.mp h1
      exact ⟨by nlinarith, by nlinarith⟩
    · have h2' : K₂ - cBar * A₀ < 0 := not_le.mp h2
      linarith
    · exact ⟨by nlinarith, by nlinarith⟩
  · have hgGt : rho / cBar < g := not_le.mp hgR
    set ks := kStar N r0 r lam
    have hEnv1 := optValue_eq_bellman_envelope (K₀ := K₁) hP hgGt
    have hEnv2 := optValue_eq_bellman_envelope (K₀ := K₂) hP hgGt
    have hPieceBounds : ∀ m ∈ Finset.range (ks + 2),
        K₂ - K₁ ≤ bellmanPiece N A₀ cBar rho r0 r lam g m (K₂ - cBar * A₀) -
          bellmanPiece N A₀ cBar rho r0 r lam g m (K₁ - cBar * A₀) ∧
        bellmanPiece N A₀ cBar rho r0 r lam g m (K₂ - cBar * A₀) -
          bellmanPiece N A₀ cBar rho r0 r lam g m (K₁ - cBar * A₀) ≤ (1 + lam) * (K₂ - K₁) := by
      intro m _
      unfold bellmanPiece
      dsimp only
      split_ifs with hm
      · have hDiff :
            (shadowLadder r0 r lam m * (K₂ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
              (1 + lam) * tailDeficitPV N A₀ cBar rho r g m) -
            (shadowLadder r0 r lam m * (K₁ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
              (1 + lam) * tailDeficitPV N A₀ cBar rho r g m) =
            shadowLadder r0 r lam m * (K₂ - K₁) := by ring
        rw [hDiff]
        have hGe1 : 1 ≤ shadowLadder r0 r lam m := by
          have := (shadowLadder_strictAnti hr0 hr0r hlam).antitone hm
          linarith [one_lt_shadowLadder_kStar N (r0 := r0) (r := r) hlam]
        have hLeU : shadowLadder r0 r lam m ≤ 1 + lam := by
          rw [← shadowLadder_zero r0 r lam]
          exact (shadowLadder_strictAnti hr0 hr0r hlam).antitone (Nat.zero_le m)
        exact ⟨by nlinarith, by nlinarith⟩
      · have hDiff :
            ((K₂ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g ks) -
              (1 + lam) * tailDeficitPV N A₀ cBar rho r g ks) -
            ((K₁ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g ks) -
              (1 + lam) * tailDeficitPV N A₀ cBar rho r g ks) = K₂ - K₁ := by ring
        rw [hDiff]
        exact ⟨le_rfl, by nlinarith⟩
    rw [hEnv1, hEnv2]
    set S := Finset.range (ks + 2)
    have hne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    constructor
    · have hLe : S.inf' hne (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K₁ - cBar * A₀)) +
          (K₂ - K₁) ≤
          S.inf' hne (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K₂ - cBar * A₀)) := by
        refine Finset.le_inf' _ _ fun m hm => ?_
        have hInf := Finset.inf'_le (f := fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (K₁ - cBar * A₀)) hm
        linarith [(hPieceBounds m hm).1]
      linarith
    · obtain ⟨m, hmS, hmEq⟩ := Finset.exists_mem_eq_inf' hne
        (fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (K₁ - cBar * A₀))
      have hInf2 := Finset.inf'_le (f := fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (K₂ - cBar * A₀)) hmS
      linarith [(hPieceBounds m hmS).2]

private lemma optValue_diff_eq_one_iff {N : ℕ} {A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    {K₁ K₂ : ℝ} (hK : K₁ < K₂) :
    optValue N K₂ A₀ cBar rho r0 r lam g gT -
      optValue N K₁ A₀ cBar rho r0 r lam g gT = K₂ - K₁ ↔
    cBar * A₀ + hoardingCap N A₀ cBar rho r0 r lam g ≤ K₁ := by
  have hP0 := hP
  rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  by_cases hgR : g ≤ rho / cBar
  · have hJ : hoardingCap N A₀ cBar rho r0 r lam g = 0 := by unfold hoardingCap; simp [hgR]
    rw [hJ, add_zero, (selfFunding_optValue_isGreatest (K₀ := K₂) hP0 hgR).2,
      (selfFunding_optValue_isGreatest (K₀ := K₁) hP0 hgR).2]
    constructor
    · intro hEq
      by_contra hlt; push Not at hlt
      have hnot1 : ¬ 0 ≤ K₁ - cBar * A₀ := by linarith
      simp only [hnot1, ↓reduceIte] at hEq
      split_ifs at hEq <;> nlinarith
    · intro hge
      have h1 : 0 ≤ K₁ - cBar * A₀ := by linarith
      have h2 : 0 ≤ K₂ - cBar * A₀ := by linarith
      simp only [h1, h2, ↓reduceIte]; ring
  · have hgGt : rho / cBar < g := not_le.mp hgR
    set ks := kStar N r0 r lam
    have hJ : hoardingCap N A₀ cBar rho r0 r lam g = headroomKnot A₀ cBar rho r0 g ks := by
      unfold hoardingCap; simp [hgR, ks]
    rw [hJ]
    constructor
    · intro hEq
      by_contra hlt; push Not at hlt
      -- Pick K' := min K₂ (cBar * A₀ + H^{(ks)}) > K₁
      set K' := min K₂ (cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks)
      have hK1ltK' : K₁ < K' := lt_min hK hlt
      have hK'leK2 : K' ≤ K₂ := min_le_left _ _
      have hUpperRest := (optValue_diff_bounds hP0 hK'leK2).1
      -- Show V(K') - V(K₁) > K' - K₁ strictly by checking the active piece at K₁!
      have hStrictLeft : K' - K₁ <
          optValue N K' A₀ cBar rho r0 r lam g gT -
          optValue N K₁ A₀ cBar rho r0 r lam g gT := by
        have hEnvK' := optValue_eq_bellman_envelope (K₀ := K') hP0 hgGt
        have hPhiAll : ∀ m : ℕ, m ≤ ks →
            shadowLadder r0 r lam ks * (K' - K₁) ≤
            bellmanPiece N A₀ cBar rho r0 r lam g m (K' - cBar * A₀) -
              bellmanPiece N A₀ cBar rho r0 r lam g m (K₁ - cBar * A₀) := by
          intro m hm
          have hm' : m ≤ kStar N r0 r lam := hm
          unfold bellmanPiece
          simp only [hm', ↓reduceIte]
          have hDiff :
              (shadowLadder r0 r lam m * (K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
                (1 + lam) * tailDeficitPV N A₀ cBar rho r g m) -
              (shadowLadder r0 r lam m * (K₁ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
                (1 + lam) * tailDeficitPV N A₀ cBar rho r g m) =
              shadowLadder r0 r lam m * (K' - K₁) := by ring
          rw [hDiff]
          exact mul_le_mul_of_nonneg_right ((shadowLadder_strictAnti hr0 hr0r hlam).antitone hm) (by linarith)
        -- Notice: at K' ≤ cBar * A₀ + H^{(ks)}, the minimum over range (ks + 2) is attained at some m ≤ ks!
        have hActiveLe : ∃ m ≤ ks,
            optValue N K' A₀ cBar rho r0 r lam g gT =
              coreFranchiseValue N A₀ cBar rho r g gT +
                bellmanPiece N A₀ cBar rho r0 r lam g m (K' - cBar * A₀) := by
          have hK'le : K' - cBar * A₀ ≤ headroomKnot A₀ cBar rho r0 g ks := by
            have := min_le_right K₂ (cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks)
            linarith
          by_cases hneg : K' - cBar * A₀ < 0
          · exact ⟨0, Nat.zero_le ks, (hoarding_deficit_case (K₀ := K') hP0 hgGt hneg).2.2.1⟩
          · by_cases heq : K' - cBar * A₀ = headroomKnot A₀ cBar rho r0 g ks
            · refine ⟨ks, le_rfl, ?_⟩
              rw [(hoarding_capped_case (K₀ := K') hP0 hgGt (le_of_eq heq.symm)).2.2.1, heq,
                bellmanPiece_eq_cap_at_kStar]
            · obtain ⟨m, hm, h1, h2⟩ := exists_knot_interval (not_lt.mp hneg)
                (lt_of_le_of_ne hK'le heq)
              exact ⟨m + 1, Nat.succ_le_of_lt hm,
                (hoarding_partial_case (K₀ := K') hP0 hgGt hm h1 h2.le).2.2.1⟩
        obtain ⟨m, hm, hValK'⟩ := hActiveLe
        have hEnvK1 := optValue_eq_bellman_envelope (K₀ := K₁) hP0 hgGt
        have hK1LeM : optValue N K₁ A₀ cBar rho r0 r lam g gT ≤
            coreFranchiseValue N A₀ cBar rho r g gT +
              bellmanPiece N A₀ cBar rho r0 r lam g m (K₁ - cBar * A₀) := by
          rw [hEnvK1]
          have hMem : m ∈ Finset.range (ks + 2) := Finset.mem_range.mpr (by omega)
          linarith [Finset.inf'_le (f := fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (K₁ - cBar * A₀)) hMem]
        have hMuGt : 1 < shadowLadder r0 r lam ks := one_lt_shadowLadder_kStar N hlam
        have hGe := hPhiAll m hm
        nlinarith
      linarith
    · intro hge
      have h1 := (hoarding_capped_case (K₀ := K₁) hP0 hgGt (by linarith)).2.2.1
      have h2 := (hoarding_capped_case (K₀ := K₂) hP0 hgGt (by linarith)).2.2.1
      rw [h1, h2]
      unfold bellmanPiece
      have hnot : ¬ kStar N r0 r lam + 1 ≤ kStar N r0 r lam := by omega
      simp only [hnot, ↓reduceIte]
      ring

private lemma optValue_diff_eq_upper_iff {N : ℕ} {A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    {K₁ K₂ : ℝ} (hK : K₁ < K₂) :
    optValue N K₂ A₀ cBar rho r0 r lam g gT -
      optValue N K₁ A₀ cBar rho r0 r lam g gT = (1 + lam) * (K₂ - K₁) ↔
    K₂ ≤ cBar * A₀ := by
  have hP0 := hP
  rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  by_cases hgR : g ≤ rho / cBar
  · rw [(selfFunding_optValue_isGreatest (K₀ := K₂) hP0 hgR).2,
      (selfFunding_optValue_isGreatest (K₀ := K₁) hP0 hgR).2]
    constructor
    · intro hEq
      by_contra hgt; push Not at hgt
      have hpos2 : 0 ≤ K₂ - cBar * A₀ := by linarith
      simp only [hpos2, ↓reduceIte] at hEq
      split_ifs at hEq <;> nlinarith
    · intro hle
      have h1 : ¬ 0 ≤ K₁ - cBar * A₀ := by linarith
      by_cases hEq2 : K₂ = cBar * A₀
      · subst hEq2; simp only [h1, ↓reduceIte, sub_self, le_refl]; ring
      · have h2 : ¬ 0 ≤ K₂ - cBar * A₀ := by linarith [lt_of_le_of_ne hle hEq2]
        simp only [h1, h2, ↓reduceIte]; ring
  · have hgGt : rho / cBar < g := not_le.mp hgR
    set ks := kStar N r0 r lam
    constructor
    · intro hEq
      by_contra hgt; push Not at hgt
      set K' := max K₁ (cBar * A₀)
      have hK'ltK2 : K' < K₂ := max_lt hK hgt
      have hK1leK' : K₁ ≤ K' := le_max_left _ _
      have hLeftBound := (optValue_diff_bounds hP0 hK1leK').2
      -- On [K', K₂] with K' ≥ cBar * A₀, active piece at K' has index m ≥ 1 (slope ≤ μ₁ or 1 < 1 + λ)!
      have hActiveGe1 : ∃ m, 1 ≤ m ∧ m < ks + 2 ∧
          optValue N K' A₀ cBar rho r0 r lam g gT =
            coreFranchiseValue N A₀ cBar rho r g gT +
              bellmanPiece N A₀ cBar rho r0 r lam g m (K' - cBar * A₀) := by
        have hK'ge : 0 ≤ K' - cBar * A₀ := by
          have := le_max_right K₁ (cBar * A₀); linarith
        by_cases hcap : headroomKnot A₀ cBar rho r0 g ks ≤ K' - cBar * A₀
        · exact ⟨ks + 1, by omega, by omega,
            (hoarding_capped_case (K₀ := K') hP0 hgGt hcap).2.2.1⟩
        · obtain ⟨m, hm, h1, h2⟩ := exists_knot_interval hK'ge (not_le.mp hcap)
          exact ⟨m + 1, by omega, by omega,
            (hoarding_partial_case (K₀ := K') hP0 hgGt hm h1 h2.le).2.2.1⟩
      obtain ⟨m, hm1, hmLt, hValK'⟩ := hActiveGe1
      have hEnvK2 := optValue_eq_bellman_envelope (K₀ := K₂) hP0 hgGt
      have hK2LeM : optValue N K₂ A₀ cBar rho r0 r lam g gT ≤
          coreFranchiseValue N A₀ cBar rho r g gT +
            bellmanPiece N A₀ cBar rho r0 r lam g m (K₂ - cBar * A₀) := by
        rw [hEnvK2]
        have hMem : m ∈ Finset.range (ks + 2) := Finset.mem_range.mpr hmLt
        linarith [Finset.inf'_le (f := fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (K₂ - cBar * A₀)) hMem]
      have hStrictRight :
          optValue N K₂ A₀ cBar rho r0 r lam g gT -
          optValue N K' A₀ cBar rho r0 r lam g gT < (1 + lam) * (K₂ - K') := by
        unfold bellmanPiece at hValK' hK2LeM
        dsimp only at hValK' hK2LeM
        split_ifs at hValK' hK2LeM with hm
        · have hSlopeLt : shadowLadder r0 r lam m < 1 + lam := by
            rw [← shadowLadder_zero r0 r lam]
            exact shadowLadder_strictAnti hr0 hr0r hlam hm1
          have hDiff :
              (shadowLadder r0 r lam m * (K₂ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
                (1 + lam) * tailDeficitPV N A₀ cBar rho r g m) -
              (shadowLadder r0 r lam m * (K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
                (1 + lam) * tailDeficitPV N A₀ cBar rho r g m) =
              shadowLadder r0 r lam m * (K₂ - K') := by ring
          nlinarith
        · have hDiff :
              ((K₂ - cBar * A₀ - headroomKnot A₀ cBar rho r0 g ks) -
                (1 + lam) * tailDeficitPV N A₀ cBar rho r g ks) -
              ((K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g ks) -
                (1 + lam) * tailDeficitPV N A₀ cBar rho r g ks) = K₂ - K' := by ring
          nlinarith
      linarith
    · intro hle
      have h1 := (hoarding_deficit_case (K₀ := K₁) hP0 hgGt (by linarith)).2.2.1
      have h2 : optValue N K₂ A₀ cBar rho r0 r lam g gT =
          coreFranchiseValue N A₀ cBar rho r g gT +
            bellmanPiece N A₀ cBar rho r0 r lam g 0 (K₂ - cBar * A₀) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · by_cases hks0 : ks = 0
          · have hks0' : kStar N r0 r lam = 0 := hks0
            rw [(hoarding_capped_case (K₀ := cBar * A₀) hP0 hgGt
              (by rw [hks0', headroomKnot_zero]; linarith)).2.2.1]
            have hAdj := bellmanPiece_eq_cap_at_kStar (N := N) A₀ cBar rho r0 r lam g
            rw [hks0', headroomKnot_zero] at hAdj
            simp only [sub_self]
            rw [hks0', hAdj]
          · have h0lt : 0 < kStar N r0 r lam := Nat.pos_of_ne_zero hks0
            rw [(hoarding_partial_case (K₀ := cBar * A₀) hP0 hgGt h0lt
              (by rw [headroomKnot_zero]; linarith)
              (by linarith [headroomKnot_nonneg hA hc hr0 hg hgGt 1])).2.2.1]
            have hAdj := bellmanPiece_eq_adjacent (N := N) (A₀ := A₀) (cBar := cBar)
              (rho := rho) (r0 := r0) (r := r) (lam := lam) (g := g) hr0 hr h0lt
            rw [headroomKnot_zero] at hAdj
            simp only [sub_self]
            rw [← hAdj]
        · exact (hoarding_deficit_case (K₀ := K₂) hP0 hgGt (by linarith)).2.2.1
      rw [h1, h2]
      unfold bellmanPiece
      simp only [Nat.zero_le, ↓reduceIte, shadowLadder_zero]
      ring

/-! ### 4. Corollary 12: Charge-Off Shock Amplification and Buffer Cliff -/

/-- Corollary 12 (Charge-Off Shock Amplification and Buffer Cliff):
under an instantaneous `t = 0` net charge-off shock `ξ A₀` (`ξ ≥ 0`), with equity loss
`L(ξ) = V_N^*(K₀, A₀) - V_N^*(K₀ - ξ A₀, A₀)` and piecewise hoarding cap `J`:
1. `L` is continuous, convex, and strictly increasing on `[0, ∞)` with `L(0) = 0`.
2. Off the finite kink set, the marginal loss per dollar `(1 / A₀) L'(ξ)` equals `1` above
   `c̄ + J / A₀`, climbs across the geometric ladder `μ_m` for `h_0 - ξ ∈ (H^{(m-1)}/A₀, H^{(m)}/A₀)`
   when `g > R*`, and equals `1 + λ` below `c̄`.
3. For all `ξ > 0`, the average amplification ratio `Λ(ξ) = L(ξ) / (ξ A₀)` is non-decreasing,
   lies in `[1, 1 + λ]`, satisfies `Λ(ξ) = 1 ↔ c_0 - ξ ≥ c̄ + J / A₀` and
   `Λ(ξ) = 1 + λ ↔ c_0 ≤ c̄`, and amplifies strictly above `1×` before floor breach whenever
   `g > R*`, `k* ≥ 1`, and `0 ≤ h_0 - ξ < J / A₀`. -/
theorem charge_off_shock_amplification {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) :
    let L := shockLoss N K₀ A₀ cBar rho r0 r lam g gT
    let J := hoardingCap N A₀ cBar rho r0 r lam g
    let Λ := avgShockAmplification N K₀ A₀ cBar rho r0 r lam g gT
    let c₀ := K₀ / A₀
    let h₀ := c₀ - cBar
    -- (1) Continuity, convexity, strict monotonicity, L(0) = 0
    (ContinuousOn L (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) L ∧
      StrictMonoOn L (Set.Ici 0) ∧
      L 0 = 0) ∧
    -- (2) Exact marginal loss per dollar of charge-off off kinks
    ((g ≤ rho / cBar →
        (∀ xi : ℝ, cBar < c₀ - xi → HasDerivAt (fun x => L x / A₀) 1 xi) ∧
        (∀ xi : ℝ, c₀ - xi < cBar → HasDerivAt (fun x => L x / A₀) (1 + lam) xi)) ∧
      (rho / cBar < g →
        let ks := kStar N r0 r lam
        (∀ xi : ℝ, headroomKnot A₀ cBar rho r0 g ks / A₀ < h₀ - xi →
          HasDerivAt (fun x => L x / A₀) 1 xi) ∧
        (∀ m : ℕ, m < ks → ∀ xi : ℝ,
          headroomKnot A₀ cBar rho r0 g m / A₀ < h₀ - xi →
          h₀ - xi < headroomKnot A₀ cBar rho r0 g (m + 1) / A₀ →
          HasDerivAt (fun x => L x / A₀) (shadowLadder r0 r lam (m + 1)) xi) ∧
        (∀ xi : ℝ, c₀ - xi < cBar → HasDerivAt (fun x => L x / A₀) (1 + lam) xi))) ∧
    -- (3) Average loss amplification ratio Λ(ξ)
    (MonotoneOn Λ (Set.Ioi 0) ∧
      (∀ xi > 0,
        1 ≤ Λ xi ∧ Λ xi ≤ 1 + lam ∧
        (Λ xi = 1 ↔ cBar + J / A₀ ≤ c₀ - xi) ∧
        (Λ xi = 1 + lam ↔ c₀ ≤ cBar) ∧
        (rho / cBar < g → 1 ≤ kStar N r0 r lam →
          0 ≤ h₀ - xi → h₀ - xi < J / A₀ →
          1 < Λ xi ∧ cBar ≤ c₀ - xi))) := by
  have hP0 := hP
  rcases hP with ⟨_, hA, hc, _, _, _, _, _, _, _, _⟩
  have hAne : A₀ ≠ 0 := ne_of_gt hA
  set V : ℝ → ℝ := fun K => optValue N K A₀ cBar rho r0 r lam g gT
  set L := shockLoss N K₀ A₀ cBar rho r0 r lam g gT
  set J := hoardingCap N A₀ cBar rho r0 r lam g
  set Λ := avgShockAmplification N K₀ A₀ cBar rho r0 r lam g gT
  set c₀ := K₀ / A₀
  set h₀ := c₀ - cBar
  rcases optValue_continuous_concave hP0 with ⟨hVCont, hVConc⟩
  -- Part 1
  have hLCont : Continuous L := by
    unfold L shockLoss
    exact continuous_const.sub (hVCont.comp (continuous_const.sub (continuous_id.mul continuous_const)))
  have hLConv : ConvexOn ℝ Set.univ L := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    unfold L shockLoss
    have hArg : K₀ - (a * x + b * y) * A₀ = a * (K₀ - x * A₀) + b * (K₀ - y * A₀) := by
      have : (a + b) * K₀ = K₀ := by rw [hab, one_mul]
      linarith
    have hVStep := hVConc.2 (Set.mem_univ (K₀ - x * A₀)) (Set.mem_univ (K₀ - y * A₀)) ha hb hab
    simp only [smul_eq_mul] at hVStep
    rw [hArg]
    have hK : a * optValue N K₀ A₀ cBar rho r0 r lam g gT +
        b * optValue N K₀ A₀ cBar rho r0 r lam g gT =
        optValue N K₀ A₀ cBar rho r0 r lam g gT := by
      calc _ = (a + b) * optValue N K₀ A₀ cBar rho r0 r lam g gT := by ring
        _ = _ := by rw [hab, one_mul]
    linarith
  have hLStrict : StrictMonoOn L (Set.Ici 0) := by
    intro x _ y _ hxy
    unfold L shockLoss
    have hKlt : K₀ - y * A₀ < K₀ - x * A₀ := by nlinarith
    have hDiff := (optValue_diff_bounds hP0 hKlt.le).1
    linarith
  have hL0 : L 0 = 0 := by unfold L shockLoss; simp
  -- Helper for chain rule on x ↦ L x / A₀
  have hDerivTransfer : ∀ {xi s : ℝ},
      HasDerivAt V s (K₀ - xi * A₀) → HasDerivAt (fun x => L x / A₀) s xi := by
    intro xi s hDV
    have hInner : HasDerivAt (fun x : ℝ => K₀ - x * A₀) (-A₀) xi := by
      simpa using ((hasDerivAt_id xi).mul_const A₀).const_sub K₀
    have hComp : HasDerivAt (fun x : ℝ => V (K₀ - x * A₀)) (s * (-A₀)) xi := by
      simpa [Function.comp_def] using hDV.comp xi hInner
    have hSub : HasDerivAt L (-(s * (-A₀))) xi := by
      have hLfun : L = fun x => V K₀ - V (K₀ - x * A₀) := rfl
      rw [hLfun]
      exact hComp.const_sub (V K₀)
    have hDiv := hSub.div_const A₀
    convert hDiv using 1
    field_simp [hAne]
  -- Part 2
  have hPart2 :
      (g ≤ rho / cBar →
        (∀ xi : ℝ, cBar < c₀ - xi → HasDerivAt (fun x => L x / A₀) 1 xi) ∧
        (∀ xi : ℝ, c₀ - xi < cBar → HasDerivAt (fun x => L x / A₀) (1 + lam) xi)) ∧
      (rho / cBar < g →
        let ks := kStar N r0 r lam
        (∀ xi : ℝ, headroomKnot A₀ cBar rho r0 g ks / A₀ < h₀ - xi →
          HasDerivAt (fun x => L x / A₀) 1 xi) ∧
        (∀ m : ℕ, m < ks → ∀ xi : ℝ,
          headroomKnot A₀ cBar rho r0 g m / A₀ < h₀ - xi →
          h₀ - xi < headroomKnot A₀ cBar rho r0 g (m + 1) / A₀ →
          HasDerivAt (fun x => L x / A₀) (shadowLadder r0 r lam (m + 1)) xi) ∧
        (∀ xi : ℝ, c₀ - xi < cBar → HasDerivAt (fun x => L x / A₀) (1 + lam) xi)) := by
    constructor
    · intro hgR
      have hT3 := (self_funding_regime (K₀ := K₀) hP0 hgR).2.2
      refine ⟨fun xi hgt => hDerivTransfer (hT3.2.2.2.1 _ ?_),
        fun xi hlt => hDerivTransfer (hT3.2.2.1 _ ?_)⟩
      · have h := mul_lt_mul_of_pos_right hgt hA
        have hEq : (c₀ - xi) * A₀ = K₀ - xi * A₀ := by dsimp [c₀]; field_simp [hAne]
        linarith
      · have h := mul_lt_mul_of_pos_right hlt hA
        have hEq : (c₀ - xi) * A₀ = K₀ - xi * A₀ := by dsimp [c₀]; field_simp [hAne]
        linarith
    · intro hgGt
      have hT5 := bellman_envelope_and_shadow_ladder hP0 hgGt
      have hArgEq : ∀ xi : ℝ, (h₀ - xi) * A₀ = K₀ - xi * A₀ - cBar * A₀ := by
        intro xi; dsimp [h₀, c₀]; field_simp [hAne]; ring
      refine ⟨?_, ?_, ?_⟩
      · intro xi hgt
        apply hDerivTransfer
        apply (hT5.2.2.2.2.2.2.1 _ ?_).2
        have h := mul_lt_mul_of_pos_right hgt hA
        rw [div_mul_cancel₀ _ hAne, hArgEq xi] at h
        linarith
      · intro m hm xi hlo hhi
        apply hDerivTransfer
        have h1 := mul_lt_mul_of_pos_right hlo hA
        have h2 := mul_lt_mul_of_pos_right hhi hA
        rw [div_mul_cancel₀ _ hAne, hArgEq xi] at h1 h2
        exact (hT5.2.2.2.2.2.1 m hm _ (by linarith) (by linarith)).2
      · intro xi hlt
        apply hDerivTransfer
        have h := mul_lt_mul_of_pos_right hlt hA
        have hEq : (c₀ - xi) * A₀ = K₀ - xi * A₀ := by dsimp [c₀]; field_simp [hAne]
        exact (hT5.2.2.2.2.1 _ (by linarith)).2
  -- Part 3
  have hMonoΛ : MonotoneOn Λ (Set.Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    unfold Λ avgShockAmplification
    set t := x / y
    have ht0 : 0 ≤ t := div_nonneg hx.le hy.le
    have ht1 : t ≤ 1 := (div_le_one hy).mpr hxy
    have hConv := hLConv.2 (Set.mem_univ y) (Set.mem_univ 0) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hL0] at hConv
    have hty : t * y = x := div_mul_cancel₀ x (ne_of_gt hy)
    rw [hty] at hConv
    rw [div_le_div_iff₀ (mul_pos hx hA) (mul_pos hy hA)]
    have hMul := mul_le_mul_of_nonneg_right hConv (mul_pos hy hA).le
    have hEqL : t * L y * (y * A₀) = L y * (x * A₀) := by dsimp [t]; field_simp [ne_of_gt hy]
    linarith
  have hPropΛ : ∀ xi > 0,
      1 ≤ Λ xi ∧ Λ xi ≤ 1 + lam ∧
      (Λ xi = 1 ↔ cBar + J / A₀ ≤ c₀ - xi) ∧
      (Λ xi = 1 + lam ↔ c₀ ≤ cBar) ∧
      (rho / cBar < g → 1 ≤ kStar N r0 r lam →
        0 ≤ h₀ - xi → h₀ - xi < J / A₀ →
        1 < Λ xi ∧ cBar ≤ c₀ - xi) := by
    intro xi hxi
    have hDenPos : 0 < xi * A₀ := mul_pos hxi hA
    have hKlt : K₀ - xi * A₀ < K₀ := by linarith
    have hKdiff : K₀ - (K₀ - xi * A₀) = xi * A₀ := by ring
    have hBnd := optValue_diff_bounds hP0 hKlt.le
    rw [hKdiff] at hBnd
    have hGe1 : 1 ≤ Λ xi := by
      unfold Λ avgShockAmplification shockLoss
      rw [le_div_iff₀ hDenPos, one_mul]
      exact hBnd.1
    have hLeU : Λ xi ≤ 1 + lam := by
      unfold Λ avgShockAmplification shockLoss
      rw [div_le_iff₀ hDenPos]
      exact hBnd.2
    have hEq1 : Λ xi = 1 ↔ cBar + J / A₀ ≤ c₀ - xi := by
      unfold Λ avgShockAmplification shockLoss
      rw [div_eq_iff (ne_of_gt hDenPos), one_mul]
      have hIff := optValue_diff_eq_one_iff hP0 hKlt
      rw [hKdiff] at hIff
      rw [hIff]
      constructor
      · intro h
        have := div_le_div_of_nonneg_right h hA.le
        have hEq1 : (cBar * A₀ + J) / A₀ = cBar + J / A₀ := by field_simp [hAne]
        have hEq2 : (K₀ - xi * A₀) / A₀ = c₀ - xi := by dsimp [c₀]; field_simp [hAne]
        linarith
      · intro h
        have := mul_le_mul_of_nonneg_right h hA.le
        have hEq1 : (cBar + J / A₀) * A₀ = cBar * A₀ + J := by field_simp [hAne]
        have hEq2 : (c₀ - xi) * A₀ = K₀ - xi * A₀ := by dsimp [c₀]; field_simp [hAne]
        linarith
    have hEqU : Λ xi = 1 + lam ↔ c₀ ≤ cBar := by
      unfold Λ avgShockAmplification shockLoss
      rw [div_eq_iff (ne_of_gt hDenPos)]
      have hIff := optValue_diff_eq_upper_iff hP0 hKlt
      rw [hKdiff] at hIff
      rw [hIff]
      constructor
      · intro h
        have := div_le_div_of_nonneg_right h hA.le
        have hEq : cBar * A₀ / A₀ = cBar := mul_div_cancel_right₀ cBar hAne
        dsimp [c₀]; linarith
      · intro h
        have := mul_le_mul_of_nonneg_right h hA.le
        have hEq : c₀ * A₀ = K₀ := div_mul_cancel₀ K₀ hAne
        linarith
    have hPreFloor : rho / cBar < g → 1 ≤ kStar N r0 r lam →
        0 ≤ h₀ - xi → h₀ - xi < J / A₀ →
        1 < Λ xi ∧ cBar ≤ c₀ - xi := by
      intro _ _ hge0 hltJ
      have hNe1 : Λ xi ≠ 1 := by
        intro hEq
        have h := hEq1.mp hEq
        dsimp [h₀] at hltJ
        linarith
      exact ⟨lt_of_le_of_ne hGe1 hNe1.symm, by dsimp [h₀] at hge0; linarith⟩
    exact ⟨hGe1, hLeU, hEq1, hEqU, hPreFloor⟩
  exact ⟨⟨hLCont.continuousOn, hLConv.subset (Set.subset_univ _) (convex_Ici 0), hLStrict, hL0⟩,
    hPart2, ⟨hMonoΛ, hPropΛ⟩⟩

end CapitalConstrainedBankPbv

end
