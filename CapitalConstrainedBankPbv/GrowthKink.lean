/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.BellmanAndMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth-Kink Slope Discontinuity, 4-Regime Phase Diagram, and Reverse P/TBV Non-Injectivity (`CapitalConstrainedBankPbv.GrowthKink`)

Proves:
- Theorem 7 (`growth_kink_slope_discontinuity`): piecewise polynomial formula `v_-(g)` / `v_+(g)`
  for `v(g) = V_N^*(c̄ A₀, A₀)/(c̄ A₀)`, continuity on `(-1, ∞)`, smoothness away from `g = R*`,
  and exact negative slope jump `-λ ∑_{t=1}^N (1 + R*)^{t-1} / (1 + r)^t < 0` at `g = R*`.
- Theorem 8 (`growth_kink_four_regime_phase_diagram`): exact 4-regime phase diagram for `N ≥ 2`
  (including flat-left equality `R* = r`, kink-peak `v_+'(R*) ≤ 0`, smooth-peak `v_+'(R*) > 0`
  via the unique root of `Q(x) = 0`, and high-spread monotone `R* ≥ R_crit`), non-emptiness of
  all four regimes for every `N ≥ 2`, and the exact `N = 1` boundary characterization.
- Theorem 9 (`reverse_ptbv_two_branch_noninjectivity`): exact 0/1/2/1 preimage count for
  `v(g) = P` across `v_min^- = (1 + R*)/(1 + r)` and `v_max = v(g_peak)`, Regime (ii)/(iii)
  self-funding vs. two-dilutive-root split, and non-negative growth restriction `[v(0), v_max)`.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-! ### 1. Algebraic identity between `vPlus` and `vMinus`, and derivatives -/

/-- Exact polynomial difference identity:
`v_+(g) - v_-(g) = -λ (g - R*) ∑_{t=0}^{N-1} (1 + g)^t / (1 + r)^{t+1}` for all `g ∈ ℝ`. -/
theorem vPlus_sub_vMinus (N : ℕ) {RStar r lam gT g : ℝ}
    (h1r : 1 + r ≠ 0) (hrgT : r - gT ≠ 0) :
    vPlus N RStar r lam gT g - vMinus N RStar r gT g =
      -lam * (g - RStar) * ∑ t ∈ Finset.range N, (1 + g) ^ t / (1 + r) ^ (t + 1) := by
  set x : ℝ := (1 + g) / (1 + r)
  have hSumEq :
      (∑ t ∈ Finset.range N, (1 + g) ^ t / (1 + r) ^ (t + 1)) =
      (1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [x, div_pow, pow_succ]
    field_simp [h1r]
  have hGeom : (1 - x) * (∑ k ∈ Finset.range N, x ^ k) = 1 - x ^ N := by
    have h := geom_sum_mul_neg x N
    linarith
  have hDecomp : RStar - g = (RStar - r) + (1 + r) * (1 - x) := by
    simp only [x]
    field_simp [h1r]
    ring
  have hMT : terminalMultiple RStar r gT = 1 + (RStar - r) / (r - gT) := by
    unfold terminalMultiple
    field_simp [hrgT]
    ring
  unfold vPlus vMinus
  rw [hSumEq, hMT]
  have hMul :
      -lam * (g - RStar) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) =
      lam * ((RStar - r) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) +
        (1 - x) * ∑ k ∈ Finset.range N, x ^ k) := by
    have : -(g - RStar) = (RStar - r) + (1 + r) * (1 - x) := by linarith [hDecomp]
    calc
      -lam * (g - RStar) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k)
          = lam * (-(g - RStar)) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) := by ring
      _ = lam * ((RStar - r) + (1 + r) * (1 - x)) *
            ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) := by rw [this]
      _ = lam * ((RStar - r) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) +
            (1 - x) * ∑ k ∈ Finset.range N, x ^ k) := by field_simp [h1r]
  rw [hMul, hGeom]
  ring

/-- `vGrowth` equals `vMinus` for `-1 < g ≤ R*` and `vPlus` for `R* ≤ g`. -/
lemma vGrowth_eq_branches {N : ℕ} {A₀ cBar rho r0 r lam gT g : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar) (hrho : 0 < rho)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hg : -1 < g) (hgTlo : -1 < gT) (hgT : gT < min r (rho / cBar)) :
    (g ≤ rho / cBar → vGrowth N A₀ cBar rho r0 r lam gT g = vMinus N (rho / cBar) r gT g) ∧
    (rho / cBar ≤ g → vGrowth N A₀ cBar rho r0 r lam gT g = vPlus N (rho / cBar) r lam gT g) := by
  have hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT :=
    ⟨hN, hA, hc, hrho, hr, hr0, hr0r, hlam, hg, hgTlo, hgT⟩
  have hcA : cBar * A₀ ≠ 0 := ne_of_gt (mul_pos hc hA)
  have h1r : 1 + r ≠ 0 := by linarith
  have hrgT : r - gT ≠ 0 := by linarith [lt_min_iff.mp hgT]
  have hLe : g ≤ rho / cBar → vGrowth N A₀ cBar rho r0 r lam gT g = vMinus N (rho / cBar) r gT g := by
    intro hgR
    unfold vGrowth
    rw [(selfFunding_optValue_isGreatest (K₀ := cBar * A₀) hP hgR).2]
    simp only [sub_self, le_refl, ↓reduceIte, add_zero]
    field_simp [hcA]
  refine ⟨hLe, ?_⟩
  intro hgGe
  rcases eq_or_lt_of_le hgGe with hEq | hGt
  · subst hEq
    rw [hLe le_rfl]
    have hDiff := vPlus_sub_vMinus N (RStar := rho / cBar) (r := r) (lam := lam)
      (gT := gT) (g := rho / cBar) h1r hrgT
    simp only [sub_self, mul_zero, zero_mul] at hDiff
    linarith
  · unfold vGrowth
    -- At K₀ = cBar * A₀ (b₀ = 0), V_N^*(cBar * A₀, A₀) = V_core + Φ_0(0)
    have hOpt0 : optValue N (cBar * A₀) A₀ cBar rho r0 r lam g gT =
        coreFranchiseValue N A₀ cBar rho r g gT +
          bellmanPiece N A₀ cBar rho r0 r lam g 0 0 := by
      by_cases hks0 : kStar N r0 r lam = 0
      · have hCap := (hoarding_capped_case (K₀ := cBar * A₀) hP hGt
          (by simp [hks0, headroomKnot_zero])).2.2.1
        rw [hCap]
        have hAdj := bellmanPiece_eq_cap_at_kStar (N := N) A₀ cBar rho r0 r lam g
        simp only [hks0, headroomKnot_zero, sub_self] at hAdj ⊢
        linarith
      · have h0lt : 0 < kStar N r0 r lam := Nat.pos_of_ne_zero hks0
        have hPart := (hoarding_partial_case (K₀ := cBar * A₀) hP hGt h0lt
          (by simp [headroomKnot_zero]) (by simp [headroomKnot_nonneg hA hc hr0 hg hGt])).2.2.1
        rw [hPart]
        have hAdj := bellmanPiece_eq_adjacent (N := N) (A₀ := A₀) (cBar := cBar)
          (rho := rho) (r0 := r0) (r := r) (lam := lam) (g := g) hr0 hr h0lt
        simp only [headroomKnot_zero, sub_self] at hAdj ⊢
        linarith
    rw [hOpt0]
    unfold bellmanPiece coreFranchiseValue rwa tailDeficitPV
    simp only [Nat.zero_le, ↓reduceIte, headroomKnot_zero, sub_self, mul_zero, zero_sub,
      Nat.Ico_zero_eq_range]
    have hDiv :
        (cBar * (A₀ * (1 + g) ^ N) * terminalMultiple (rho / cBar) r gT / (1 + r) ^ N +
          -((1 + lam) * ∑ t ∈ Finset.range N,
            ((cBar * g - rho) * A₀ * (1 + g) ^ t) / (1 + r) ^ (t + 1))) / (cBar * A₀) =
        terminalMultiple (rho / cBar) r gT * ((1 + g) / (1 + r)) ^ N -
          (1 + lam) * (g - rho / cBar) *
            ∑ t ∈ Finset.range N, (1 + g) ^ t / (1 + r) ^ (t + 1) := by
      have hTerm1 :
          (cBar * (A₀ * (1 + g) ^ N) * terminalMultiple (rho / cBar) r gT / (1 + r) ^ N) / (cBar * A₀) =
          terminalMultiple (rho / cBar) r gT * ((1 + g) / (1 + r)) ^ N := by
        rw [div_pow]
        field_simp [hcA]
      have hTerm2 :
          ((1 + lam) * ∑ t ∈ Finset.range N,
            ((cBar * g - rho) * A₀ * (1 + g) ^ t) / (1 + r) ^ (t + 1)) / (cBar * A₀) =
          (1 + lam) * (g - rho / cBar) *
            ∑ t ∈ Finset.range N, (1 + g) ^ t / (1 + r) ^ (t + 1) := by
        rw [mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp [ne_of_gt hc, ne_of_gt hA]
      rw [← sub_eq_add_neg, sub_div, hTerm1, hTerm2]
    rw [hDiv]
    have hVM := vMinus_eq_surplus_sum N (RStar := rho / cBar) (r := r) (gT := gT) (g := g) h1r hrgT
    have hDiff := vPlus_sub_vMinus N (RStar := rho / cBar) (r := r) (lam := lam)
      (gT := gT) (g := g) h1r hrgT
    rw [Fin.sum_univ_eq_sum_range (fun t => (1 + g) ^ t / (1 + r) ^ (t + 1))] at hVM
    linarith

lemma contDiff_vMinus (N : ℕ) (RStar r gT : ℝ) :
    ContDiff ℝ ⊤ (vMinus N RStar r gT) := by
  unfold vMinus
  have hx : ContDiff ℝ ⊤ (fun g : ℝ => (1 + g) / (1 + r)) :=
    (contDiff_const.add contDiff_id).div_const _
  have hSum : ContDiff ℝ ⊤ (fun g : ℝ => ∑ k ∈ Finset.range N, ((1 + g) / (1 + r)) ^ k) :=
    ContDiff.sum fun k _ => hx.pow k
  exact contDiff_const.add
    (contDiff_const.mul ((contDiff_const.mul hSum).add ((hx.pow N).div_const _)))

lemma contDiff_vPlus (N : ℕ) (RStar r lam gT : ℝ) :
    ContDiff ℝ ⊤ (vPlus N RStar r lam gT) := by
  unfold vPlus
  have hx : ContDiff ℝ ⊤ (fun g : ℝ => (1 + g) / (1 + r)) :=
    (contDiff_const.add contDiff_id).div_const _
  have hSum : ContDiff ℝ ⊤ (fun g : ℝ => ∑ k ∈ Finset.range N, ((1 + g) / (1 + r)) ^ k) :=
    ContDiff.sum fun k _ => hx.pow k
  exact (contDiff_const.add (contDiff_const.mul hSum)).add (contDiff_const.mul (hx.pow N))

private lemma hasDerivAt_x_pow (r : ℝ) (k : ℕ) (g : ℝ) :
    HasDerivAt (fun u : ℝ => ((1 + u) / (1 + r)) ^ k)
      ((k : ℝ) * ((1 + g) / (1 + r)) ^ (k - 1) * (1 / (1 + r))) g := by
  have hx : HasDerivAt (fun u : ℝ => (1 + u) / (1 + r)) (1 / (1 + r)) g := by
    simpa using ((hasDerivAt_id g).const_add 1).div_const (1 + r)
  have hp := hasDerivAt_pow k ((1 + g) / (1 + r))
  simpa [Function.comp_def] using hp.comp g hx

lemma hasDerivAt_vMinus (N : ℕ) {RStar r gT g : ℝ} (hN : 1 ≤ N) :
    HasDerivAt (vMinus N RStar r gT)
      ((RStar - r) *
        ((1 / (1 + r) ^ 2) *
          (∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j) +
        (N : ℝ) * ((1 + g) / (1 + r)) ^ (N - 1) / ((r - gT) * (1 + r)))) g := by
  unfold vMinus
  have hSumD : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range N, ((1 + u) / (1 + r)) ^ k)
      (∑ k ∈ Finset.range N, (k : ℝ) * ((1 + g) / (1 + r)) ^ (k - 1) * (1 / (1 + r))) g :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_x_pow r k g
  have hSumEq :
      (∑ k ∈ Finset.range N, (k : ℝ) * ((1 + g) / (1 + r)) ^ (k - 1) * (1 / (1 + r))) =
      (1 / (1 + r)) * ∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j := by
    cases N with
    | zero => omega
    | succ m =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  rw [hSumEq] at hSumD
  have hPowD := (hasDerivAt_x_pow r N g).div_const (r - gT)
  have hComb := ((hSumD.const_mul (1 / (1 + r))).add hPowD).const_mul (RStar - r)
  have hFinal := hComb.const_add 1
  convert hFinal using 1
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

lemma hasDerivAt_vPlus_Q (N : ℕ) {RStar r lam gT g : ℝ}
    (hN : 1 ≤ N) (hr : -1 < r) (hg : -1 < g) :
    HasDerivAt (vPlus N RStar r lam gT)
      ((((1 + g) / (1 + r)) ^ (N - 1) / (1 + r)) *
        smoothPeakQ N RStar r lam gT ((1 + g) / (1 + r))) g := by
  set x : ℝ := (1 + g) / (1 + r)
  have hxPos : 0 < x := div_pos (by linarith) (by linarith)
  have hxNe : x ≠ 0 := ne_of_gt hxPos
  unfold vPlus
  have hSumD : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range N, ((1 + u) / (1 + r)) ^ k)
      (∑ k ∈ Finset.range N, (k : ℝ) * x ^ (k - 1) * (1 / (1 + r))) g :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_x_pow r k g
  have hPowD := (hasDerivAt_x_pow r N g).const_mul (terminalMultiple RStar r gT - (1 + lam))
  have hComb := ((hSumD.const_mul ((1 + lam) * (RStar - r) / (1 + r))).const_add (1 + lam)).add hPowD
  -- Match the sum with x^(N-1) * ∑_{j ∈ Ico 1 N} (N - j) / x^j
  have hReindex :
      (∑ k ∈ Finset.range N, (k : ℝ) * x ^ (k - 1)) =
      x ^ (N - 1) * ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / x ^ j := by
    cases N with
    | zero => omega
    | succ m =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Finset.mul_sum]
        -- Bijection k ∈ range m ↔ j = m - k ∈ Ico 1 (m + 1)
        refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
        · intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : k₁ < m := Finset.mem_range.mp hk₁
          have h2 : k₂ < m := Finset.mem_range.mp hk₂
          omega
        · intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
          refine ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          have hCast : ((m + 1 : ℕ) : ℝ) - ((m - k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
            have hSub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkm)
            push_cast [hSub]
            ring
          rw [hCast]
          have hPow : x ^ m = x ^ k * x ^ (m - k) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm)]
          rw [hPow]
          have hNe : x ^ (m - k) ≠ 0 := pow_ne_zero _ hxNe
          field_simp [hNe]
  convert hComb using 1
  unfold smoothPeakQ
  have hFactor :
      (∑ k ∈ Finset.range N, (k : ℝ) * x ^ (k - 1) * (1 / (1 + r))) =
      (1 / (1 + r)) * ∑ k ∈ Finset.range N, (k : ℝ) * x ^ (k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hFactor, hReindex]
  ring

/-! ### 2. Theorem 7: Exact Growth-Kink Slope Discontinuity at `g = R*` -/

/-- Theorem 7 (Exact Growth-Kink Slope Discontinuity at `g = R*`):
at zero initial headroom `K₀ = c̄ A₀`, `v(g)` equals `v_-(g)` on `(-1, R*]` and `v_+(g)` on
`[R*, ∞)`, is continuous on `(-1, ∞)`, smooth on `(-1, R*)` and `(R*, ∞)`, has exact left
and right derivatives `v_-'(R*)` and `v_+'(R*)` at `g = R*`, and exhibits the exact negative
slope jump `v_+'(R*) - v_-'(R*) = -λ ∑_{t=1}^N (1 + R*)^{t-1} / (1 + r)^t < 0`. -/
theorem growth_kink_slope_discontinuity {N : ℕ} {A₀ cBar rho r0 r lam gT : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar) (hrho : 0 < rho)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hgTlo : -1 < gT) (hgT : gT < min r (rho / cBar)) :
    let RStar := rho / cBar
    let v := vGrowth N A₀ cBar rho r0 r lam gT
    (∀ g > -1, g ≤ RStar → v g = vMinus N RStar r gT g) ∧
    (∀ g > -1, RStar ≤ g → v g = vPlus N RStar r lam gT g) ∧
    vMinus N RStar r gT RStar = vPlus N RStar r lam gT RStar ∧
    ContinuousOn v (Set.Ioi (-1)) ∧
    ContDiffOn ℝ ⊤ v (Set.Ioo (-1) RStar) ∧
    ContDiffOn ℝ ⊤ v (Set.Ioi RStar) ∧
    HasDerivWithinAt v (deriv (vMinus N RStar r gT) RStar) (Set.Iic RStar) RStar ∧
    HasDerivWithinAt v (deriv (vPlus N RStar r lam gT) RStar) (Set.Ici RStar) RStar ∧
    deriv (vPlus N RStar r lam gT) RStar - deriv (vMinus N RStar r gT) RStar =
      -lam * ∑ t ∈ Finset.range N, (1 + RStar) ^ t / (1 + r) ^ (t + 1) ∧
    deriv (vPlus N RStar r lam gT) RStar - deriv (vMinus N RStar r gT) RStar < 0 := by
  set RStar := rho / cBar
  set v := vGrowth N A₀ cBar rho r0 r lam gT
  have hRPos : 0 < RStar := div_pos hrho hc
  have hRgt : -1 < RStar := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  have hrgT : r - gT ≠ 0 := by linarith [lt_min_iff.mp hgT]
  have hLeftEq : ∀ g > -1, g ≤ RStar → v g = vMinus N RStar r gT g :=
    fun g hg hle => (vGrowth_eq_branches hN hA hc hrho hr hr0 hr0r hlam hg hgTlo hgT).1 hle
  have hRightEq : ∀ g > -1, RStar ≤ g → v g = vPlus N RStar r lam gT g :=
    fun g hg hge => (vGrowth_eq_branches hN hA hc hrho hr hr0 hr0r hlam hg hgTlo hgT).2 hge
  have hMatch : vMinus N RStar r gT RStar = vPlus N RStar r lam gT RStar := by
    have h1 := hLeftEq RStar hRgt le_rfl
    have h2 := hRightEq RStar hRgt le_rfl
    linarith
  have hContM : Continuous (vMinus N RStar r gT) := (contDiff_vMinus N RStar r gT).continuous
  have hContP : Continuous (vPlus N RStar r lam gT) := (contDiff_vPlus N RStar r lam gT).continuous
  have hContOn : ContinuousOn v (Set.Ioi (-1)) := by
    intro g hg
    change -1 < g at hg
    rcases lt_trichotomy g RStar with hlt | heq | hgt
    · have hNhds : Set.Ioo (-1) RStar ∈ nhdsWithin g (Set.Ioi (-1)) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds hg hlt)
      refine (hContM.continuousWithinAt).congr_of_eventuallyEq ?_ (hLeftEq g hg hlt.le)
      filter_upwards [hNhds] with u ⟨hu1, hu2⟩
      exact hLeftEq u hu1 hu2.le
    · subst heq
      have hLeftC : ContinuousWithinAt v (Set.Iic RStar) RStar := by
        refine (hContM.continuousWithinAt).congr_of_eventuallyEq ?_ (hLeftEq RStar hRgt le_rfl)
        filter_upwards [Ioc_mem_nhdsLE hRgt] with u ⟨hu1, hu2⟩
        exact hLeftEq u hu1 hu2
      have hRightC : ContinuousWithinAt v (Set.Ici RStar) RStar := by
        refine (hContP.continuousWithinAt).congr_of_eventuallyEq ?_ (hRightEq RStar hRgt le_rfl)
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hRightEq u (lt_of_lt_of_le hRgt hu) hu
      have hContAt : ContinuousAt v RStar :=
        continuousAt_iff_continuous_left'_right'.mpr
          ⟨hLeftC.mono Set.Iio_subset_Iic_self, hRightC.mono Set.Ioi_subset_Ici_self⟩
      exact hContAt.continuousWithinAt
    · have hNhds : Set.Ioi RStar ∈ nhdsWithin g (Set.Ioi (-1)) :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
      refine (hContP.continuousWithinAt).congr_of_eventuallyEq ?_ (hRightEq g hg hgt.le)
      filter_upwards [hNhds] with u hu
      exact hRightEq u (lt_trans hRgt hu) hu.le
  have hSmoothL : ContDiffOn ℝ ⊤ v (Set.Ioo (-1) RStar) :=
    (contDiff_vMinus N RStar r gT).contDiffOn.congr fun g ⟨hg1, hg2⟩ => hLeftEq g hg1 hg2.le
  have hSmoothR : ContDiffOn ℝ ⊤ v (Set.Ioi RStar) :=
    (contDiff_vPlus N RStar r lam gT).contDiffOn.congr fun g hg =>
      hRightEq g (lt_trans hRgt hg) hg.le
  have hDiffM : DifferentiableAt ℝ (vMinus N RStar r gT) RStar :=
    (contDiff_vMinus N RStar r gT).differentiable (by simp) RStar
  have hDiffP : DifferentiableAt ℝ (vPlus N RStar r lam gT) RStar :=
    (contDiff_vPlus N RStar r lam gT).differentiable (by simp) RStar
  have hLeftD : HasDerivWithinAt v (deriv (vMinus N RStar r gT) RStar) (Set.Iic RStar) RStar := by
    refine hDiffM.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hLeftEq RStar hRgt le_rfl)
    filter_upwards [Ioc_mem_nhdsLE hRgt] with u ⟨hu1, hu2⟩
    exact hLeftEq u hu1 hu2
  have hRightD : HasDerivWithinAt v (deriv (vPlus N RStar r lam gT) RStar) (Set.Ici RStar) RStar := by
    refine hDiffP.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hRightEq RStar hRgt le_rfl)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hRightEq u (lt_of_lt_of_le hRgt hu) hu
  -- Exact jump via product rule on vPlus - vMinus
  have hJump :
      deriv (vPlus N RStar r lam gT) RStar - deriv (vMinus N RStar r gT) RStar =
      -lam * ∑ t ∈ Finset.range N, (1 + RStar) ^ t / (1 + r) ^ (t + 1) := by
    set S : ℝ → ℝ := fun g => ∑ t ∈ Finset.range N, (1 + g) ^ t / (1 + r) ^ (t + 1)
    have hFunEq : (fun g => vPlus N RStar r lam gT g - vMinus N RStar r gT g) =
        (fun g => (-lam * (g - RStar)) * S g) := by
      funext g
      exact vPlus_sub_vMinus N h1r hrgT
    have hSDiff : DifferentiableAt ℝ S RStar := by
      have hCD : ContDiff ℝ ⊤ S :=
        ContDiff.sum fun t _ => ((contDiff_const.add contDiff_id).pow t).div_const _
      exact hCD.differentiable (by simp) RStar
    have hLin : HasDerivAt (fun g => -lam * (g - RStar)) (-lam) RStar := by
      simpa using ((hasDerivAt_id RStar).sub_const RStar).const_mul (-lam)
    have hProd : HasDerivAt (fun g => (-lam * (g - RStar)) * S g)
        (-lam * S RStar + (-lam * (RStar - RStar)) * deriv S RStar) RStar :=
      hLin.mul hSDiff.hasDerivAt
    have hSub : HasDerivAt (fun g => vPlus N RStar r lam gT g - vMinus N RStar r gT g)
        (deriv (vPlus N RStar r lam gT) RStar - deriv (vMinus N RStar r gT) RStar) RStar :=
      hDiffP.hasDerivAt.sub hDiffM.hasDerivAt
    rw [hFunEq] at hSub
    have hUniq := hSub.unique hProd
    simpa [S] using hUniq
  have hJumpNeg : deriv (vPlus N RStar r lam gT) RStar - deriv (vMinus N RStar r gT) RStar < 0 := by
    rw [hJump]
    have hSumPos : 0 < ∑ t ∈ Finset.range N, (1 + RStar) ^ t / (1 + r) ^ (t + 1) := by
      refine Finset.sum_pos (fun t _ => ?_) (Finset.nonempty_range_iff.mpr (by omega))
      exact div_pos (pow_pos (by linarith) t) (pow_pos (by linarith) (t + 1))
    nlinarith
  exact ⟨hLeftEq, hRightEq, hMatch, hContOn, hSmoothL, hSmoothR, hLeftD, hRightD, hJump, hJumpNeg⟩

/-! ### 3. Helpers for Theorem 8 (4-regime phase diagram) -/

private lemma strictMonoOn_glue {f : ℝ → ℝ} {a b : ℝ}
    (hL : StrictMonoOn f (Set.Ioc a b)) (hR : StrictMonoOn f (Set.Ici b)) :
    StrictMonoOn f (Set.Ioi a) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact hL ⟨hx, le_trans hxy.le hyb⟩ ⟨hy, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact hR hbx hyb.le hxy
    · exact lt_trans (hL ⟨hx, hbx.le⟩ ⟨lt_trans hx hbx, le_rfl⟩ hbx)
        (hR le_rfl hyb.le hyb)

private lemma strictMonoOn_Ioc_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hL : StrictMonoOn f (Set.Ioc a b)) (hR : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Ioc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact hL ⟨hx.1, le_trans hxy.le hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact hR ⟨hbx, hx.2⟩ ⟨hyb.le, hy.2⟩ hxy
    · exact lt_trans (hL ⟨hx.1, hbx.le⟩ ⟨hab, le_rfl⟩ hbx)
        (hR ⟨le_rfl, hbc.le⟩ ⟨hyb.le, hy.2⟩ hyb)

private lemma strictAntiOn_glue {f : ℝ → ℝ} {a b : ℝ}
    (hL : StrictAntiOn f (Set.Ioc a b)) (hR : StrictAntiOn f (Set.Ici b)) :
    StrictAntiOn f (Set.Ioi a) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact hL ⟨hx, le_trans hxy.le hyb⟩ ⟨hy, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact hR hbx hyb.le hxy
    · exact lt_trans (hR le_rfl hyb.le hyb)
        (hL ⟨hx, hbx.le⟩ ⟨lt_trans hx hbx, le_rfl⟩ hbx)

private lemma tendsto_x_atTop {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun g : ℝ => (1 + g) / (1 + r)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun g : ℝ => 1 + g) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id
  simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr (by linarith : 0 < 1 + r))

private lemma tendsto_vPlus_atBot_of_lt {N : ℕ} {RStar r lam gT : ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hMTlt : terminalMultiple RStar r gT < 1 + lam) :
    Filter.Tendsto (vPlus N RStar r lam gT) Filter.atTop Filter.atBot := by
  set c := terminalMultiple RStar r gT - (1 + lam)
  have hcNeg : c < 0 := sub_neg.mpr hMTlt
  set a := (1 + lam) * (RStar - r) / (1 + r)
  have hxTop := tendsto_x_atTop hr
  -- Rewrite vPlus(g) = (1 + lam) + x^N * (c + a * ∑_{k=0}^{N-1} 1 / x^{N - k}) for x > 0
  have hPowTop : Filter.Tendsto (fun g : ℝ => ((1 + g) / (1 + r)) ^ N) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : N ≠ 0)).comp hxTop
  have hSumZero : Filter.Tendsto
      (fun g : ℝ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((1 + g) / (1 + r)) ^ (N - k))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range N, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k hk => ?_
    have hklt : k < N := Finset.mem_range.mp hk
    have hPow : Filter.Tendsto (fun g : ℝ => ((1 + g) / (1 + r)) ^ (N - k)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : N - k ≠ 0)).comp hxTop
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hPow
  have hCoeff : Filter.Tendsto
      (fun g : ℝ => c + a * ∑ k ∈ Finset.range N, (1 : ℝ) / ((1 + g) / (1 + r)) ^ (N - k))
      Filter.atTop (nhds c) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hSumZero))
  have hProd : Filter.Tendsto
      (fun g : ℝ => ((1 + g) / (1 + r)) ^ N *
        (c + a * ∑ k ∈ Finset.range N, (1 : ℝ) / ((1 + g) / (1 + r)) ^ (N - k)))
      Filter.atTop Filter.atBot :=
    Filter.Tendsto.atTop_mul_neg hcNeg hPowTop hCoeff
  have hFull := Filter.tendsto_atBot_add_const_left _ (1 + lam) hProd
  refine hFull.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  set x := (1 + g) / (1 + r)
  have hxNe : x ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
  unfold vPlus
  have hSumFactor :
      x ^ N * (∑ k ∈ Finset.range N, (1 : ℝ) / x ^ (N - k)) = ∑ k ∈ Finset.range N, x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < N := Finset.mem_range.mp hk
    have hPow : x ^ N = x ^ k * x ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hklt)]
    rw [hPow]
    field_simp [pow_ne_zero (N - k) hxNe]
  calc
    (1 + lam) + x ^ N * (c + a * ∑ k ∈ Finset.range N, (1 : ℝ) / x ^ (N - k))
        = (1 + lam) + a * (x ^ N * ∑ k ∈ Finset.range N, (1 : ℝ) / x ^ (N - k)) + c * x ^ N := by ring
    _ = (1 + lam) + a * (∑ k ∈ Finset.range N, x ^ k) + c * x ^ N := by rw [hSumFactor]

private lemma strictAntiOn_smoothPeakQ {N : ℕ} {RStar r lam gT : ℝ}
    (hN : 2 ≤ N) (hr : 0 < r) (hlam : 0 < lam) (hRgt : r < RStar) :
    StrictAntiOn (smoothPeakQ N RStar r lam gT) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  unfold smoothPeakQ
  have hCoeffPos : 0 < (1 + lam) * (RStar - r) / (1 + r) := by
    have h1 : 0 < 1 + lam := by linarith
    have h2 : 0 < RStar - r := sub_pos.mpr hRgt
    have h3 : 0 < 1 + r := by linarith
    positivity
  have hSumLt :
      (∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / y ^ j) <
      (∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / x ^ j) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ ?_
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjN⟩
    have hNumPos : 0 < (N : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hjN
      linarith
    have hPowLt : x ^ j < y ^ j := pow_lt_pow_left₀ hxy hx.le (by omega)
    exact div_lt_div_of_pos_left hNumPos (pow_pos hx j) hPowLt
  nlinarith

private lemma continuousOn_smoothPeakQ (N : ℕ) (RStar r lam gT : ℝ) :
    ContinuousOn (smoothPeakQ N RStar r lam gT) (Set.Ioi 0) := by
  unfold smoothPeakQ
  refine continuousOn_const.add (continuousOn_const.mul ?_)
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact continuousOn_const.div (continuousOn_pow j) fun x hx => pow_ne_zero j (ne_of_gt hx)

private lemma tendsto_smoothPeakQ_atTop (N : ℕ) (RStar r lam gT : ℝ) :
    Filter.Tendsto (smoothPeakQ N RStar r lam gT) Filter.atTop
      (nhds ((N : ℝ) * (terminalMultiple RStar r gT - (1 + lam)))) := by
  unfold smoothPeakQ
  have hSumZero : Filter.Tendsto
      (fun x : ℝ => ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / x ^ j)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.Ico 1 N, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hInv : Filter.Tendsto (fun x : ℝ => (x ^ j)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega : j ≠ 0))
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hInv)
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hSumZero)

/-! ### 4. Theorem 8: Exact 4-Regime Growth-Kink Phase Diagram -/

/-- Theorem 8 (Exact 4-Regime Growth-Kink Phase Diagram):
for `N ≥ 2` and `c₀ = c̄`, with `R_crit = r + λ (r - g_T)` (satisfying `M_T < 1 + λ ↔ R* < R_crit`),
partitions `v(g)` on `(-1, ∞)` into four exhaustive, mutually exclusive regimes:
1. Regime (i) (`R* ≤ r`): strictly decreasing (`R* < r`) or constant `1` on `(-1, r]` and
   strictly decreasing `1 + λ(1 - x^N)` on `[r, ∞)` (`R* = r`), tending to `-∞`.
2. Regime (ii) (`r < R* < R_crit`, `v_+'(R*) ≤ 0`): strictly increasing on `(-1, R*]`,
   strictly decreasing on `[R*, ∞)`, unique global maximum at the non-differentiable kink `R*`.
3. Regime (iii) (`r < R* < R_crit`, `v_+'(R*) > 0`): unique smooth peak `g_peak > R*` solving
   `Q((1 + g_peak)/(1 + r)) = 0`, strictly increasing on `(-1, g_peak]` and strictly decreasing on
   `[g_peak, ∞)`, tending to `-∞`.
4. Regime (iv) (`R* ≥ R_crit`): strictly increasing on `(-1, ∞)` tending to `+∞`.
Moreover, all four regimes are non-empty for every `N ≥ 2`, and for `N = 1` the exact boundary
classification holds (Regime (iii) empty; constant right branch at `R* = R_crit`). -/
theorem growth_kink_four_regime_phase_diagram {N : ℕ} {A₀ cBar rho r0 r lam gT : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar) (hrho : 0 < rho)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hgTlo : -1 < gT) (hgT : gT < min r (rho / cBar)) :
    let RStar := rho / cBar
    let Rc := rCrit r lam gT
    let v := vGrowth N A₀ cBar rho r0 r lam gT
    -- Equivalence M_T < 1 + λ ↔ R* < R_crit
    (r < Rc ∧ (terminalMultiple RStar r gT < 1 + lam ↔ RStar < Rc)) ∧
    -- Main 4-regime classification for N ≥ 2
    (2 ≤ N →
      -- Regime (i): R* ≤ r
      (RStar < r → StrictAntiOn v (Set.Ioi (-1)) ∧ Filter.Tendsto v Filter.atTop Filter.atBot) ∧
      (RStar = r →
        (∀ g ∈ Set.Ioc (-1) r, v g = 1) ∧
        (∀ g ≥ r, v g = 1 + lam * (1 - ((1 + g) / (1 + r)) ^ N)) ∧
        StrictAntiOn v (Set.Ici r) ∧
        Filter.Tendsto v Filter.atTop Filter.atBot) ∧
      -- Regime (ii): r < R* < R_crit and v_+'(R*) ≤ 0
      (r < RStar → RStar < Rc → deriv (vPlus N RStar r lam gT) RStar ≤ 0 →
        StrictMonoOn v (Set.Ioc (-1) RStar) ∧
        StrictAntiOn v (Set.Ici RStar) ∧
        Filter.Tendsto v Filter.atTop Filter.atBot ∧
        (∀ g > -1, g ≠ RStar → v g < v RStar) ∧
        ¬ DifferentiableAt ℝ v RStar) ∧
      -- Regime (iii): r < R* < R_crit and v_+'(R*) > 0
      (r < RStar → RStar < Rc → 0 < deriv (vPlus N RStar r lam gT) RStar →
        ∃! gPeak : ℝ, RStar < gPeak ∧
          smoothPeakQ N RStar r lam gT ((1 + gPeak) / (1 + r)) = 0 ∧
          (∀ g' : ℝ, RStar < g' →
            smoothPeakQ N RStar r lam gT ((1 + g') / (1 + r)) = 0 → g' = gPeak) ∧
          HasDerivAt v 0 gPeak ∧
          StrictMonoOn v (Set.Ioc (-1) gPeak) ∧
          StrictAntiOn v (Set.Ici gPeak) ∧
          Filter.Tendsto v Filter.atTop Filter.atBot ∧
          (∀ g > -1, g ≠ gPeak → v g < v gPeak)) ∧
      -- Regime (iv): R* ≥ R_crit
      (Rc ≤ RStar →
        StrictMonoOn v (Set.Ioi (-1)) ∧
        Filter.Tendsto v Filter.atTop Filter.atTop) ∧
      -- Non-emptiness of all four regimes for this N ≥ 2
      ((∃ A₀' cBar' rho' r0' r' lam' gT' : ℝ,
          0 < A₀' ∧ 0 < cBar' ∧ 0 < rho' ∧ 0 < r' ∧ 0 ≤ r0' ∧ r0' < r' ∧ 0 < lam' ∧
          -1 < gT' ∧ gT' < min r' (rho' / cBar') ∧ rho' / cBar' < r') ∧
       (∃ A₀' cBar' rho' r0' r' lam' gT' : ℝ,
          0 < A₀' ∧ 0 < cBar' ∧ 0 < rho' ∧ 0 < r' ∧ 0 ≤ r0' ∧ r0' < r' ∧ 0 < lam' ∧
          -1 < gT' ∧ gT' < min r' (rho' / cBar') ∧
          r' < rho' / cBar' ∧ rho' / cBar' < rCrit r' lam' gT' ∧
          deriv (vPlus N (rho' / cBar') r' lam' gT') (rho' / cBar') ≤ 0) ∧
       (∃ A₀' cBar' rho' r0' r' lam' gT' : ℝ,
          0 < A₀' ∧ 0 < cBar' ∧ 0 < rho' ∧ 0 < r' ∧ 0 ≤ r0' ∧ r0' < r' ∧ 0 < lam' ∧
          -1 < gT' ∧ gT' < min r' (rho' / cBar') ∧
          r' < rho' / cBar' ∧ rho' / cBar' < rCrit r' lam' gT' ∧
          0 < deriv (vPlus N (rho' / cBar') r' lam' gT') (rho' / cBar')) ∧
       (∃ A₀' cBar' rho' r0' r' lam' gT' : ℝ,
          0 < A₀' ∧ 0 < cBar' ∧ 0 < rho' ∧ 0 < r' ∧ 0 ≤ r0' ∧ r0' < r' ∧ 0 < lam' ∧
          -1 < gT' ∧ gT' < min r' (rho' / cBar') ∧
          rCrit r' lam' gT' ≤ rho' / cBar'))) ∧
    -- Boundary remark for N = 1
    (N = 1 →
      (∀ g > -1, deriv (vPlus N RStar r lam gT) g =
        (terminalMultiple RStar r gT - (1 + lam)) / (1 + r)) ∧
      (r < RStar → RStar < Rc →
        StrictMonoOn v (Set.Ioc (-1) RStar) ∧
        StrictAntiOn v (Set.Ici RStar) ∧
        Filter.Tendsto v Filter.atTop Filter.atBot ∧
        (∀ g > -1, g ≠ RStar → v g < v RStar) ∧
        ¬ DifferentiableAt ℝ v RStar) ∧
      (RStar = Rc → ∀ g ≥ RStar, v g = v RStar) ∧
      (Rc < RStar → StrictMonoOn v (Set.Ioi (-1)))) := by
  set RStar := rho / cBar
  set Rc := rCrit r lam gT
  set v := vGrowth N A₀ cBar rho r0 r lam gT
  have hrgT_pos : 0 < r - gT := by linarith [lt_min_iff.mp hgT]
  have hRPos : 0 < RStar := div_pos hrho hc
  have hRgt : -1 < RStar := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hT7 := growth_kink_slope_discontinuity hN hA hc hrho hr hr0 hr0r hlam hgTlo hgT
  have hLeftEq : ∀ g > -1, g ≤ RStar → v g = vMinus N RStar r gT g := hT7.1
  have hRightEq : ∀ g > -1, RStar ≤ g → v g = vPlus N RStar r lam gT g := hT7.2.1
  have hRcGt : r < Rc := by unfold Rc rCrit; nlinarith
  have hMTIff : terminalMultiple RStar r gT < 1 + lam ↔ RStar < Rc := by
    unfold terminalMultiple Rc rCrit
    rw [div_lt_iff₀ hrgT_pos]
    constructor <;> intro h <;> nlinarith
  -- Helper: v tends to atBot when vPlus tends to atBot
  have hTendstoRight : ∀ {F : Filter ℝ},
      Filter.Tendsto (vPlus N RStar r lam gT) Filter.atTop F →
      Filter.Tendsto v Filter.atTop F := by
    intro F hF
    refine hF.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop RStar] with g hg
    exact (hRightEq g (lt_of_lt_of_le hRgt hg) hg).symm
  -- Helper: strict monotonicity of v on (-1, R*] when r < R*
  have hMonoLeft : r < RStar → StrictMonoOn v (Set.Ioc (-1) RStar) := by
    intro hRgt_r
    have hM : StrictMonoOn (vMinus N RStar r gT) (Set.Ioc (-1) RStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (contDiff_vMinus N RStar r gT).continuous.continuousOn ?_
      intro g hg
      rw [interior_Ioc] at hg
      have hD := hasDerivAt_vMinus N (RStar := RStar) (r := r) (gT := gT) (g := g) hN
      rw [hD.deriv]
      have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith [hg.1]) h1r
      have hSumNN : 0 ≤ ∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (pow_nonneg hxPos.le j)
      have hLastPos : 0 < (N : ℝ) * ((1 + g) / (1 + r)) ^ (N - 1) / ((r - gT) * (1 + r)) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        positivity
      have hBrPos : 0 < (1 / (1 + r) ^ 2) *
          (∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j) +
          (N : ℝ) * ((1 + g) / (1 + r)) ^ (N - 1) / ((r - gT) * (1 + r)) := by
        have h1 : 0 ≤ (1 / (1 + r) ^ 2) *
            (∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j) :=
          mul_nonneg (by positivity) hSumNN
        linarith
      exact mul_pos (sub_pos.mpr hRgt_r) hBrPos
    intro x hx y hy hxy
    rw [hLeftEq x hx.1 hx.2, hLeftEq y hy.1 hy.2]
    exact hM hx hy hxy
  refine ⟨⟨hRcGt, hMTIff⟩, ?_, ?_⟩
  · -- Main 2 ≤ N branch
    intro hN2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Regime (i), R* < r
      intro hRlt
      have hMTlt : terminalMultiple RStar r gT < 1 + lam := hMTIff.mpr (lt_trans hRlt hRcGt)
      have hAntiL : StrictAntiOn v (Set.Ioc (-1) RStar) := by
        have hM : StrictAntiOn (vMinus N RStar r gT) (Set.Ioc (-1) RStar) := by
          refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
            (contDiff_vMinus N RStar r gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Ioc] at hg
          have hD := hasDerivAt_vMinus N (RStar := RStar) (r := r) (gT := gT) (g := g) hN
          rw [hD.deriv]
          have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith [hg.1]) h1r
          have hSumNN : 0 ≤ ∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (pow_nonneg hxPos.le j)
          have hLastPos : 0 < (N : ℝ) * ((1 + g) / (1 + r)) ^ (N - 1) / ((r - gT) * (1 + r)) := by
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            positivity
          have hBrPos : 0 < (1 / (1 + r) ^ 2) *
              (∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j) +
              (N : ℝ) * ((1 + g) / (1 + r)) ^ (N - 1) / ((r - gT) * (1 + r)) := by
            have h1 : 0 ≤ (1 / (1 + r) ^ 2) *
                (∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 1) * ((1 + g) / (1 + r)) ^ j) :=
              mul_nonneg (by positivity) hSumNN
            linarith
          exact mul_neg_of_neg_of_pos (sub_neg.mpr hRlt) hBrPos
        intro x hx y hy hxy
        rw [hLeftEq x hx.1 hx.2, hLeftEq y hy.1 hy.2]
        exact hM hx hy hxy
      have hAntiR : StrictAntiOn v (Set.Ici RStar) := by
        have hP : StrictAntiOn (vPlus N RStar r lam gT) (Set.Ici RStar) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici _)
            (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Ici] at hg
          have hgGt : -1 < g := lt_trans hRgt hg
          have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
            hN (by linarith) hgGt
          rw [hD.deriv]
          have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith) h1r
          have hFacPos : 0 < ((1 + g) / (1 + r)) ^ (N - 1) / (1 + r) := by positivity
          have hQNeg : smoothPeakQ N RStar r lam gT ((1 + g) / (1 + r)) < 0 := by
            unfold smoothPeakQ
            have h1 : (N : ℝ) * (terminalMultiple RStar r gT - (1 + lam)) < 0 :=
              mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) (sub_neg.mpr hMTlt)
            have hSumNN : 0 ≤ ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / ((1 + g) / (1 + r)) ^ j := by
              refine Finset.sum_nonneg fun j hj => ?_
              have hjN : j < N := (Finset.mem_Ico.mp hj).2
              have hNum : 0 ≤ (N : ℝ) - (j : ℝ) := by
                have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hjN)
                linarith
              exact div_nonneg hNum (pow_nonneg hxPos.le j)
            have hCoeffNeg : (1 + lam) * (RStar - r) / (1 + r) ≤ 0 := by
              have : (1 + lam) * (RStar - r) < 0 := mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hRlt)
              exact (div_neg_of_neg_of_pos this h1r).le
            have h2 : (1 + lam) * (RStar - r) / (1 + r) *
                ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / ((1 + g) / (1 + r)) ^ j ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hCoeffNeg hSumNN
            linarith
          exact mul_neg_of_pos_of_neg hFacPos hQNeg
        intro x hx y hy hxy
        rw [hRightEq x (lt_of_lt_of_le hRgt hx) hx, hRightEq y (lt_of_lt_of_le hRgt hy) hy]
        exact hP hx hy hxy
      exact ⟨strictAntiOn_glue hAntiL hAntiR,
        hTendstoRight (tendsto_vPlus_atBot_of_lt hN hr hMTlt)⟩
    · -- Regime (i), R* = r
      intro hReq
      have hMT1 : terminalMultiple RStar r gT = 1 := by
        unfold terminalMultiple
        rw [hReq, div_self (ne_of_gt hrgT_pos)]
      have hLeft1 : ∀ g ∈ Set.Ioc (-1) r, v g = 1 := by
        intro g ⟨hg1, hg2⟩
        rw [hLeftEq g hg1 (by rw [hReq]; exact hg2)]
        unfold vMinus
        rw [hReq]; simp
      have hRightForm : ∀ g ≥ r, v g = 1 + lam * (1 - ((1 + g) / (1 + r)) ^ N) := by
        intro g hg
        rw [hRightEq g (by linarith) (by rw [hReq]; exact hg)]
        unfold vPlus
        rw [hMT1, hReq]
        ring
      have hAntiR : StrictAntiOn v (Set.Ici r) := by
        intro x hx y hy hxy
        rw [hRightForm x hx, hRightForm y hy]
        have hxPos : 0 < (1 + x) / (1 + r) := div_pos (by linarith [Set.mem_Ici.mp hx]) h1r
        have hBase : (1 + x) / (1 + r) < (1 + y) / (1 + r) :=
          div_lt_div_of_pos_right (by linarith) h1r
        have hPow : ((1 + x) / (1 + r)) ^ N < ((1 + y) / (1 + r)) ^ N :=
          pow_lt_pow_left₀ hBase hxPos.le (by omega)
        nlinarith
      have hMTlt : terminalMultiple RStar r gT < 1 + lam := by rw [hMT1]; linarith
      exact ⟨hLeft1, hRightForm, hAntiR,
        hTendstoRight (tendsto_vPlus_atBot_of_lt hN hr hMTlt)⟩
    · -- Regime (ii): r < R* < R_crit and v_+'(R*) ≤ 0
      intro hRgt_r hRltRc hdvLe
      have hMTlt : terminalMultiple RStar r gT < 1 + lam := hMTIff.mpr hRltRc
      have hML := hMonoLeft hRgt_r
      have hxStarPos : 0 < (1 + RStar) / (1 + r) := div_pos (by linarith) h1r
      have hQStarLe : smoothPeakQ N RStar r lam gT ((1 + RStar) / (1 + r)) ≤ 0 := by
        have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
          hN (by linarith) hRgt
        rw [hD.deriv] at hdvLe
        have hFacPos : 0 < ((1 + RStar) / (1 + r)) ^ (N - 1) / (1 + r) := by positivity
        exact nonpos_of_mul_nonpos_right hdvLe hFacPos
      have hAntiR : StrictAntiOn v (Set.Ici RStar) := by
        have hP : StrictAntiOn (vPlus N RStar r lam gT) (Set.Ici RStar) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici _)
            (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Ici] at hg
          have hgGt : -1 < g := lt_trans hRgt hg
          have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
            hN (by linarith) hgGt
          rw [hD.deriv]
          have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith) h1r
          have hxGt : (1 + RStar) / (1 + r) < (1 + g) / (1 + r) :=
            div_lt_div_of_pos_right (by linarith [Set.mem_Ioi.mp hg]) h1r
          have hQLt := strictAntiOn_smoothPeakQ (gT := gT) hN2 hr hlam hRgt_r hxStarPos hxPos hxGt
          have hFacPos : 0 < ((1 + g) / (1 + r)) ^ (N - 1) / (1 + r) := by positivity
          exact mul_neg_of_pos_of_neg hFacPos (lt_of_lt_of_le hQLt hQStarLe)
        intro x hx y hy hxy
        rw [hRightEq x (lt_of_lt_of_le hRgt hx) hx, hRightEq y (lt_of_lt_of_le hRgt hy) hy]
        exact hP hx hy hxy
      have hMax : ∀ g > -1, g ≠ RStar → v g < v RStar := by
        intro g hg hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hML ⟨hg, hlt.le⟩ ⟨hRgt, le_rfl⟩ hlt
        · exact hAntiR le_rfl hgt.le hgt
      have hNotDiff : ¬ DifferentiableAt ℝ v RStar :=
        not_differentiableAt_of_left_right_deriv_ne hT7.2.2.2.2.2.2.1 hT7.2.2.2.2.2.2.2.1
          (by linarith [hT7.2.2.2.2.2.2.2.2.2])
      exact ⟨hML, hAntiR, hTendstoRight (tendsto_vPlus_atBot_of_lt hN hr hMTlt), hMax, hNotDiff⟩
    · -- Regime (iii): r < R* < R_crit and v_+'(R*) > 0
      intro hRgt_r hRltRc hdvPos
      have hMTlt : terminalMultiple RStar r gT < 1 + lam := hMTIff.mpr hRltRc
      have hML := hMonoLeft hRgt_r
      set xStar := (1 + RStar) / (1 + r)
      have hxStarPos : 0 < xStar := div_pos (by linarith) h1r
      have hQStarPos : 0 < smoothPeakQ N RStar r lam gT xStar := by
        have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
          hN (by linarith) hRgt
        rw [hD.deriv] at hdvPos
        have hFacPos : 0 < xStar ^ (N - 1) / (1 + r) := by positivity
        exact pos_of_mul_pos_right hdvPos hFacPos.le
      have hLimNeg : (N : ℝ) * (terminalMultiple RStar r gT - (1 + lam)) < 0 :=
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) (sub_neg.mpr hMTlt)
      have hEvNeg : ∀ᶠ x in Filter.atTop, smoothPeakQ N RStar r lam gT x < 0 :=
        (tendsto_smoothPeakQ_atTop N RStar r lam gT).eventually (gt_mem_nhds hLimNeg)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hEvNeg
      set xHi := max (xStar + 1) M
      have hxStarLtHi : xStar < xHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hQHiNeg : smoothPeakQ N RStar r lam gT xHi < 0 := hM xHi (le_max_right _ _)
      have hContIcc : ContinuousOn (smoothPeakQ N RStar r lam gT) (Set.Icc xStar xHi) :=
        (continuousOn_smoothPeakQ N RStar r lam gT).mono fun x hx => lt_of_lt_of_le hxStarPos hx.1
      have hZeroMem : (0 : ℝ) ∈ Set.Icc (smoothPeakQ N RStar r lam gT xHi)
          (smoothPeakQ N RStar r lam gT xStar) := ⟨hQHiNeg.le, hQStarPos.le⟩
      obtain ⟨xPeak, hxPeakMem, hQxPeak⟩ :=
        intermediate_value_Icc' hxStarLtHi.le hContIcc hZeroMem
      have hxStarLtPeak : xStar < xPeak := by
        refine lt_of_le_of_ne hxPeakMem.1 ?_
        intro heq; rw [← heq] at hQxPeak; linarith
      have hxPeakPos : 0 < xPeak := lt_trans hxStarPos hxStarLtPeak
      set gPeak := xPeak * (1 + r) - 1
      have hxPeakEq : (1 + gPeak) / (1 + r) = xPeak := by
        dsimp [gPeak]; field_simp [ne_of_gt h1r]; ring
      have hRltPeak : RStar < gPeak := by
        have h1 : xStar * (1 + r) < xPeak * (1 + r) := mul_lt_mul_of_pos_right hxStarLtPeak h1r
        have h2 : xStar * (1 + r) = 1 + RStar := by dsimp [xStar]; field_simp [ne_of_gt h1r]
        dsimp [gPeak]; linarith
      have hQAnti := strictAntiOn_smoothPeakQ (gT := gT) hN2 hr hlam hRgt_r
      have hDerivPeak : HasDerivAt v 0 gPeak := by
        have hDP := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
          hN (by linarith) (lt_trans hRgt hRltPeak)
        rw [hxPeakEq, hQxPeak, mul_zero] at hDP
        refine hDP.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hRltPeak] with g hg
        exact hRightEq g (lt_trans hRgt hg) hg.le
      have hMonoMid : StrictMonoOn v (Set.Icc RStar gPeak) := by
        have hP : StrictMonoOn (vPlus N RStar r lam gT) (Set.Icc RStar gPeak) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Icc] at hg
          have hgGt : -1 < g := lt_trans hRgt hg.1
          have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
            hN (by linarith) hgGt
          rw [hD.deriv]
          have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith) h1r
          have hxLt : (1 + g) / (1 + r) < xPeak := by
            rw [← hxPeakEq]; exact div_lt_div_of_pos_right (by linarith [hg.2]) h1r
          have hQPos : 0 < smoothPeakQ N RStar r lam gT ((1 + g) / (1 + r)) := by
            rw [← hQxPeak]; exact hQAnti hxPos hxPeakPos hxLt
          have hFacPos : 0 < ((1 + g) / (1 + r)) ^ (N - 1) / (1 + r) := by positivity
          exact mul_pos hFacPos hQPos
        intro x hx y hy hxy
        rw [hRightEq x (lt_of_lt_of_le hRgt hx.1) hx.1, hRightEq y (lt_of_lt_of_le hRgt hy.1) hy.1]
        exact hP hx hy hxy
      have hMonoFull : StrictMonoOn v (Set.Ioc (-1) gPeak) :=
        strictMonoOn_Ioc_glue hRgt hRltPeak hML hMonoMid
      have hAntiFull : StrictAntiOn v (Set.Ici gPeak) := by
        have hP : StrictAntiOn (vPlus N RStar r lam gT) (Set.Ici gPeak) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici _)
            (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Ici] at hg
          have hgGt : -1 < g := lt_trans (lt_trans hRgt hRltPeak) hg
          have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
            hN (by linarith) hgGt
          rw [hD.deriv]
          have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith) h1r
          have hxGt : xPeak < (1 + g) / (1 + r) := by
            rw [← hxPeakEq]; exact div_lt_div_of_pos_right (by linarith [Set.mem_Ioi.mp hg]) h1r
          have hQNeg : smoothPeakQ N RStar r lam gT ((1 + g) / (1 + r)) < 0 := by
            rw [← hQxPeak]; exact hQAnti hxPeakPos hxPos hxGt
          have hFacPos : 0 < ((1 + g) / (1 + r)) ^ (N - 1) / (1 + r) := by positivity
          exact mul_neg_of_pos_of_neg hFacPos hQNeg
        intro x hx y hy hxy
        have hRx : RStar ≤ x := le_trans hRltPeak.le hx
        have hRy : RStar ≤ y := le_trans hRltPeak.le hy
        rw [hRightEq x (lt_of_lt_of_le hRgt hRx) hRx, hRightEq y (lt_of_lt_of_le hRgt hRy) hRy]
        exact hP hx hy hxy
      have hMax : ∀ g > -1, g ≠ gPeak → v g < v gPeak := by
        intro g hg hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hMonoFull ⟨hg, hlt.le⟩ ⟨lt_trans hRgt hRltPeak, le_rfl⟩ hlt
        · exact hAntiFull le_rfl hgt.le hgt
      have hRootUniq : ∀ g' : ℝ, RStar < g' →
          smoothPeakQ N RStar r lam gT ((1 + g') / (1 + r)) = 0 → g' = gPeak := by
        intro g' hg'R hQg'
        have hx'Pos : 0 < (1 + g') / (1 + r) := div_pos (by linarith [lt_trans hRgt hg'R]) h1r
        have hxEq : (1 + g') / (1 + r) = xPeak := by
          rcases lt_trichotomy ((1 + g') / (1 + r)) xPeak with hlt | heq | hgt
          · linarith [hQAnti hx'Pos hxPeakPos hlt]
          · exact heq
          · linarith [hQAnti hxPeakPos hx'Pos hgt]
        rw [← hxPeakEq] at hxEq
        have hMul := congrArg (· * (1 + r)) hxEq
        have h1 : (1 + g') / (1 + r) * (1 + r) = 1 + g' := div_mul_cancel₀ _ (ne_of_gt h1r)
        have h2 : (1 + gPeak) / (1 + r) * (1 + r) = 1 + gPeak := div_mul_cancel₀ _ (ne_of_gt h1r)
        linarith
      refine ⟨gPeak, ⟨hRltPeak, by rw [hxPeakEq]; exact hQxPeak, hRootUniq, hDerivPeak, hMonoFull, hAntiFull,
        hTendstoRight (tendsto_vPlus_atBot_of_lt hN hr hMTlt), hMax⟩, ?_⟩
      rintro g' ⟨hg'R, hQg', _⟩
      exact hRootUniq g' hg'R hQg'
    · -- Regime (iv): R* ≥ R_crit
      intro hRgeRc
      have hRgt_r : r < RStar := lt_of_lt_of_le hRcGt hRgeRc
      have hMTge : 1 + lam ≤ terminalMultiple RStar r gT := by
        by_contra hlt; push Not at hlt; linarith [hMTIff.mp hlt]
      have hML := hMonoLeft hRgt_r
      have hMonoR : StrictMonoOn v (Set.Ici RStar) := by
        have hP : StrictMonoOn (vPlus N RStar r lam gT) (Set.Ici RStar) := by
          refine strictMonoOn_of_deriv_pos (convex_Ici _)
            (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Ici] at hg
          have hgGt : -1 < g := lt_trans hRgt hg
          have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
            hN (by linarith) hgGt
          rw [hD.deriv]
          have hxPos : 0 < (1 + g) / (1 + r) := div_pos (by linarith) h1r
          have hFacPos : 0 < ((1 + g) / (1 + r)) ^ (N - 1) / (1 + r) := by positivity
          have hQPos : 0 < smoothPeakQ N RStar r lam gT ((1 + g) / (1 + r)) := by
            unfold smoothPeakQ
            have h1 : 0 ≤ (N : ℝ) * (terminalMultiple RStar r gT - (1 + lam)) :=
              mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hMTge)
            have hSumPos : 0 < ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / ((1 + g) / (1 + r)) ^ j := by
              refine Finset.sum_pos (fun j hj => ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
              have hjN : j < N := (Finset.mem_Ico.mp hj).2
              have hNum : 0 < (N : ℝ) - (j : ℝ) := by
                have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hjN
                linarith
              exact div_pos hNum (pow_pos hxPos j)
            have hCoeffPos : 0 < (1 + lam) * (RStar - r) / (1 + r) := by
              have : 0 < 1 + lam := by linarith
              have : 0 < RStar - r := sub_pos.mpr hRgt_r
              positivity
            linarith [mul_pos hCoeffPos hSumPos]
          exact mul_pos hFacPos hQPos
        intro x hx y hy hxy
        rw [hRightEq x (lt_of_lt_of_le hRgt hx) hx, hRightEq y (lt_of_lt_of_le hRgt hy) hy]
        exact hP hx hy hxy
      have hTop : Filter.Tendsto v Filter.atTop Filter.atTop := by
        apply hTendstoRight
        have hLinTop : Filter.Tendsto
            (fun g : ℝ => (1 + lam) + ((1 + lam) * (RStar - r) / (1 + r)) * ((1 + g) / (1 + r)))
            Filter.atTop Filter.atTop := by
          have hCoeffPos : 0 < (1 + lam) * (RStar - r) / (1 + r) := by
            have : 0 < 1 + lam := by linarith
            have : 0 < RStar - r := sub_pos.mpr hRgt_r
            positivity
          exact Filter.tendsto_atTop_add_const_left _ (1 + lam)
            ((tendsto_x_atTop hr).const_mul_atTop hCoeffPos)
        refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hLinTop
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
        set x := (1 + g) / (1 + r)
        have hxPos : 0 < x := div_pos (by linarith) h1r
        unfold vPlus
        have hTerm1 : x ≤ ∑ k ∈ Finset.range N, x ^ k := by
          have h1mem : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          simpa using Finset.single_le_sum (f := fun k => x ^ k)
            (fun k _ => pow_nonneg hxPos.le k) h1mem
        have hCoeffNN : 0 ≤ (1 + lam) * (RStar - r) / (1 + r) := by
          have : 0 ≤ 1 + lam := by linarith
          have : 0 ≤ RStar - r := by linarith
          positivity
        have hTailNN : 0 ≤ (terminalMultiple RStar r gT - (1 + lam)) * x ^ N :=
          mul_nonneg (sub_nonneg.mpr hMTge) (pow_nonneg hxPos.le N)
        nlinarith
      exact ⟨strictMonoOn_glue hML hMonoR, hTop⟩
    · -- Non-emptiness of all four regimes for every N ≥ 2
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- Regime (i) witness: A₀=1, cBar=1, rho=1/2, r0=0, r=1, lam=1, gT=0
        refine ⟨1, 1, 1 / 2, 0, 1, 1, 0, ?_⟩
        norm_num
      · -- Regime (ii) witness: A₀=1, cBar=1, rho=3, r0=0, r=1, lam=4*N - 1, gT=0
        refine ⟨1, 1, 3, 0, 1, 4 * (N : ℝ) - 1, 0, by norm_num, by norm_num, by norm_num,
          by norm_num, le_rfl, by norm_num, by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2],
          by norm_num, by norm_num, by norm_num, ?_, ?_⟩
        · unfold rCrit
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          linarith
        · have hD := hasDerivAt_vPlus_Q N (RStar := 3 / 1) (r := 1)
            (lam := 4 * (N : ℝ) - 1) (gT := 0) (g := 3 / 1) hN (by norm_num) (by norm_num)
          rw [hD.deriv]
          have hFacNN : (0 : ℝ) ≤ ((1 + 3 / 1 : ℝ) / (1 + 1)) ^ (N - 1) / (1 + 1) := by positivity
          have hQNeg : smoothPeakQ N (3 / 1) 1 (4 * (N : ℝ) - 1) 0 ((1 + 3 / 1) / (1 + 1)) ≤ 0 := by
            unfold smoothPeakQ terminalMultiple
            have hSimpl : ((1 + 3 / 1 : ℝ) / (1 + 1)) = 2 := by norm_num
            rw [hSimpl]
            -- Bound ∑_{j=1}^{N-1} (N - j) / 2^j ≤ (N - 1) * ∑_{j=1}^{N-1} (1/2)^j < N - 1
            have hSumLe : (∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / (2 : ℝ) ^ j) ≤
                ((N : ℝ) - 1) * ∑ j ∈ Finset.Ico 1 N, ((1 / 2 : ℝ) ^ j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
              have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
              have hEq : ((N : ℝ) - (j : ℝ)) / (2 : ℝ) ^ j =
                  ((N : ℝ) - (j : ℝ)) * (1 / 2 : ℝ) ^ j := by rw [one_div, inv_pow, div_eq_mul_inv]
              rw [hEq]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have hGeomHalf : (∑ j ∈ Finset.Ico 1 N, ((1 / 2 : ℝ) ^ j)) ≤ 1 := by
              have hFull : (∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j)) =
                  1 + ∑ j ∈ Finset.Ico 1 N, ((1 / 2 : ℝ) ^ j) := by
                have hSplit := Finset.sum_range_add_sum_Ico (fun j => (1 / 2 : ℝ) ^ j) hN
                simpa using hSplit.symm
              have hGeom : (∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j)) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
                have hg := geom_sum_mul (1 / 2 : ℝ) N
                linarith
              have hPowNN : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
              linarith
            have hBound : (∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / (2 : ℝ) ^ j) ≤ (N : ℝ) - 1 := by
              have hN1NN : 0 ≤ (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2]
              calc (∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / (2 : ℝ) ^ j)
                  ≤ ((N : ℝ) - 1) * ∑ j ∈ Finset.Ico 1 N, ((1 / 2 : ℝ) ^ j) := hSumLe
                _ ≤ ((N : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left hGeomHalf hN1NN
                _ = (N : ℝ) - 1 := mul_one _
            have hCoeffEq : (1 + (4 * (N : ℝ) - 1)) * (3 / 1 - 1) / (1 + 1) = 4 * (N : ℝ) := by ring
            have hTerm1Eq : (N : ℝ) * ((3 / 1 - 0) / (1 - 0) - (1 + (4 * (N : ℝ) - 1))) =
                (N : ℝ) * (3 - 4 * (N : ℝ)) := by ring
            rw [hCoeffEq, hTerm1Eq]
            have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos hFacNN hQNeg
      · -- Regime (iii) witness: A₀=1, cBar=1, rho=2, r0=0, r=1, lam=1 + 1/(3*N), gT=0
        refine ⟨1, 1, 2, 0, 1, 1 + 1 / (3 * (N : ℝ)), 0, by norm_num, by norm_num, by norm_num,
          by norm_num, le_rfl, by norm_num, by positivity, by norm_num, by norm_num, by norm_num,
          ?_, ?_⟩
        · unfold rCrit
          have hPos : 0 < 1 / (3 * (N : ℝ)) := by positivity
          linarith
        · have hD := hasDerivAt_vPlus_Q N (RStar := 2 / 1) (r := 1)
            (lam := 1 + 1 / (3 * (N : ℝ))) (gT := 0) (g := 2 / 1) hN (by norm_num) (by norm_num)
          rw [hD.deriv]
          have hFacPos : (0 : ℝ) < ((1 + 2 / 1 : ℝ) / (1 + 1)) ^ (N - 1) / (1 + 1) := by
            have hBase : (0 : ℝ) < (1 + 2 / 1 : ℝ) / (1 + 1) := by norm_num
            positivity
          have hQPos : 0 < smoothPeakQ N (2 / 1) 1 (1 + 1 / (3 * (N : ℝ))) 0 ((1 + 2 / 1) / (1 + 1)) := by
            unfold smoothPeakQ terminalMultiple
            have hSimpl : ((1 + 2 / 1 : ℝ) / (1 + 1)) = 3 / 2 := by norm_num
            rw [hSimpl]
            have hSumGe : ((N : ℝ) - 1) / (3 / 2 : ℝ) ≤
                ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / (3 / 2 : ℝ) ^ j := by
              have h1mem : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
              simpa using Finset.single_le_sum
                (f := fun j : ℕ => ((N : ℝ) - (j : ℝ)) / (3 / 2 : ℝ) ^ j)
                (fun j hj => by
                  have hjN : j < N := (Finset.mem_Ico.mp hj).2
                  have hNum : 0 ≤ (N : ℝ) - (j : ℝ) := by
                    have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hjN)
                    linarith
                  exact div_nonneg hNum (by positivity)) h1mem
            have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            have hTerm1Eq : (N : ℝ) * ((2 / 1 - 0) / (1 - 0) - (1 + (1 + 1 / (3 * (N : ℝ))))) = -(1 / 3) := by
              field_simp [ne_of_gt hNposR]
              ring
            rw [hTerm1Eq]
            have hCoeffGe : 1 ≤ (1 + (1 + 1 / (3 * (N : ℝ)))) * (2 / 1 - 1) / (1 + 1) := by
              have : 0 < 1 / (3 * (N : ℝ)) := by positivity
              linarith
            have hLower : 2 / 3 ≤ ((N : ℝ) - 1) / (3 / 2 : ℝ) := by linarith
            have hProdGe : 2 / 3 ≤
                (1 + (1 + 1 / (3 * (N : ℝ)))) * (2 / 1 - 1) / (1 + 1) *
                  ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / (3 / 2 : ℝ) ^ j := by
              nlinarith
            linarith
          exact mul_pos hFacPos hQPos
      · -- Regime (iv) witness: A₀=1, cBar=1, rho=3, r0=0, r=1, lam=1, gT=0
        refine ⟨1, 1, 3, 0, 1, 1, 0, ?_⟩
        unfold rCrit
        norm_num
  · -- Boundary remark for N = 1
    intro hN1
    have hDeriv1 : ∀ g > -1, deriv (vPlus N RStar r lam gT) g =
        (terminalMultiple RStar r gT - (1 + lam)) / (1 + r) := by
      intro g hg
      have hD := hasDerivAt_vPlus_Q N (RStar := RStar) (r := r) (lam := lam) (gT := gT)
        hN (by linarith) hg
      rw [hD.deriv]
      subst hN1
      unfold smoothPeakQ
      simp
      ring
    refine ⟨hDeriv1, ?_, ?_, ?_⟩
    · intro hRgt_r hRltRc
      have hMTlt : terminalMultiple RStar r gT < 1 + lam := hMTIff.mpr hRltRc
      have hML := hMonoLeft hRgt_r
      have hAntiR : StrictAntiOn v (Set.Ici RStar) := by
        have hP : StrictAntiOn (vPlus N RStar r lam gT) (Set.Ici RStar) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici _)
            (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
          intro g hg
          rw [interior_Ici] at hg
          rw [hDeriv1 g (lt_trans hRgt hg)]
          exact div_neg_of_neg_of_pos (sub_neg.mpr hMTlt) h1r
        intro x hx y hy hxy
        rw [hRightEq x (lt_of_lt_of_le hRgt hx) hx, hRightEq y (lt_of_lt_of_le hRgt hy) hy]
        exact hP hx hy hxy
      have hMax : ∀ g > -1, g ≠ RStar → v g < v RStar := by
        intro g hg hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hML ⟨hg, hlt.le⟩ ⟨hRgt, le_rfl⟩ hlt
        · exact hAntiR le_rfl hgt.le hgt
      have hNotDiff : ¬ DifferentiableAt ℝ v RStar :=
        not_differentiableAt_of_left_right_deriv_ne hT7.2.2.2.2.2.2.1 hT7.2.2.2.2.2.2.2.1
          (by linarith [hT7.2.2.2.2.2.2.2.2.2])
      exact ⟨hML, hAntiR, hTendstoRight (tendsto_vPlus_atBot_of_lt hN hr hMTlt), hMax, hNotDiff⟩
    · intro hReq g hg
      have hMT : terminalMultiple RStar r gT = 1 + lam := by
        unfold terminalMultiple
        rw [hReq]; unfold Rc rCrit
        field_simp [ne_of_gt hrgT_pos]; ring
      rw [hRightEq g (lt_of_lt_of_le hRgt hg) hg, hRightEq RStar hRgt le_rfl]
      subst hN1
      unfold vPlus
      rw [hMT]
      simp
    · intro hRgtRc
      have hRgt_r : r < RStar := lt_trans hRcGt hRgtRc
      have hMTgt : 1 + lam < terminalMultiple RStar r gT := by
        unfold terminalMultiple
        rw [lt_div_iff₀ hrgT_pos]
        unfold Rc rCrit at hRgtRc
        nlinarith
      have hP : StrictMonoOn (vPlus N RStar r lam gT) (Set.Ici RStar) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _)
          (contDiff_vPlus N RStar r lam gT).continuous.continuousOn ?_
        intro g hg
        rw [interior_Ici] at hg
        rw [hDeriv1 g (lt_trans hRgt hg)]
        exact div_pos (sub_pos.mpr hMTgt) h1r
      have hMonoR : StrictMonoOn v (Set.Ici RStar) := by
        intro x hx y hy hxy
        rw [hRightEq x (lt_of_lt_of_le hRgt hx) hx, hRightEq y (lt_of_lt_of_le hRgt hy) hy]
        exact hP hx hy hxy
      exact strictMonoOn_glue (hMonoLeft hRgt_r) hMonoR

/-! ### 5. Theorem 9: Two-Branch Reverse P/TBV Non-Injectivity -/

/-- Theorem 9 (Two-Branch Reverse P/TBV Non-Injectivity):
in Regimes (ii) and (iii) of Theorem 8 (`N ≥ 2`, `r < R* < R_crit`), with
`v_min^- = lim_{g → -1⁺} v(g) = (1 + R*)/(1 + r) > 1` and `v_max = v(g_peak) > v_min^-`:
1. Exact 0/1/2/1 preimage classification of `{g > -1 : v(g) = P}` across `v_min^-` and `v_max`.
2. In Regime (ii) (`g_peak = R*`), every `P ∈ (v_min^-, v(R*))` yields one self-funding root
   `g₁ < R*` and one dilutive root `g₂ > R*`.
3. In Regime (iii) (`g_peak > R*`), every `P ∈ (v_min^-, v(R*)]` yields one self-funding root
   `g₁ ≤ R*` and one dilutive root `g₂ > g_peak`, while every `P ∈ (v(R*), v_max)` yields two
   distinct dilutive roots `R* < g₁ < g_peak < g₂`.
4. Restricting to non-negative growth `g ≥ 0`, `v_min^- < v(0) < v_max` and every
   `P ∈ [v(0), v_max)` admits exact two non-negative implied growth rates `0 ≤ g₁ < g_peak < g₂`. -/
theorem reverse_ptbv_two_branch_noninjectivity {N : ℕ} {A₀ cBar rho r0 r lam gT : ℝ}
    (hN : 2 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar) (hrho : 0 < rho)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hgTlo : -1 < gT) (hgT : gT < min r (rho / cBar))
    (hRgt : r < rho / cBar) (hRltRc : rho / cBar < rCrit r lam gT) :
    let RStar := rho / cBar
    let v := vGrowth N A₀ cBar rho r0 r lam gT
    let vMinMinus := (1 + RStar) / (1 + r)
    ∃ gPeak : ℝ,
      RStar ≤ gPeak ∧
      Filter.Tendsto v (nhdsWithin (-1) (Set.Ioi (-1))) (nhds vMinMinus) ∧
      1 < vMinMinus ∧
      vMinMinus < v gPeak ∧
      -- (1) Four-case exact preimage classification on (-1, ∞)
      (∀ P : ℝ,
        (v gPeak < P → {g : ℝ | -1 < g ∧ v g = P} = ∅) ∧
        (P = v gPeak → {g : ℝ | -1 < g ∧ v g = P} = {gPeak}) ∧
        (vMinMinus < P → P < v gPeak →
          ∃ g₁ g₂ : ℝ, -1 < g₁ ∧ g₁ < gPeak ∧ gPeak < g₂ ∧
            {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂}) ∧
        (P ≤ vMinMinus →
          ∃ g₂ : ℝ, gPeak < g₂ ∧ {g : ℝ | -1 < g ∧ v g = P} = {g₂})) ∧
      -- (2) Regime (ii) branch split
      (gPeak = RStar → ∀ P : ℝ, vMinMinus < P → P < v RStar →
        ∃ g₁ g₂ : ℝ, -1 < g₁ ∧ g₁ < RStar ∧ RStar < g₂ ∧
          {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂}) ∧
      -- (3) Regime (iii) branch split (self-funding + dilutive vs two dilutive roots)
      (RStar < gPeak →
        (∀ P : ℝ, vMinMinus < P → P ≤ v RStar →
          ∃ g₁ g₂ : ℝ, -1 < g₁ ∧ g₁ ≤ RStar ∧ gPeak < g₂ ∧
            {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂}) ∧
        (∀ P : ℝ, v RStar < P → P < v gPeak →
          ∃ g₁ g₂ : ℝ, RStar < g₁ ∧ g₁ < gPeak ∧ gPeak < g₂ ∧
            {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂})) ∧
      -- (4) Non-negative growth restriction g ≥ 0
      (vMinMinus < v 0 ∧ v 0 < v gPeak ∧
        ∀ P : ℝ, v 0 ≤ P → P < v gPeak →
          ∃ g₁ g₂ : ℝ, 0 ≤ g₁ ∧ g₁ < gPeak ∧ gPeak < g₂ ∧
            {g : ℝ | 0 ≤ g ∧ v g = P} = {g₁, g₂}) := by
  have hN1 : 1 ≤ N := by omega
  set RStar := rho / cBar
  set v := vGrowth N A₀ cBar rho r0 r lam gT
  set vMinMinus := (1 + RStar) / (1 + r)
  have h1r : 0 < 1 + r := by linarith
  have hRPos : 0 < RStar := lt_trans hr hRgt
  have hRgtM1 : -1 < RStar := by linarith
  have hT7 := growth_kink_slope_discontinuity hN1 hA hc hrho hr hr0 hr0r hlam hgTlo hgT
  have hT8 := (growth_kink_four_regime_phase_diagram hN1 hA hc hrho hr hr0 hr0r hlam hgTlo hgT).2.1 hN
  have hContOn := hT7.2.2.2.1
  -- Extract unified peak data from Regime (ii) or Regime (iii)
  have hPeakData : ∃ gPeak : ℝ,
      RStar ≤ gPeak ∧
      StrictMonoOn v (Set.Ioc (-1) gPeak) ∧
      StrictAntiOn v (Set.Ici gPeak) ∧
      Filter.Tendsto v Filter.atTop Filter.atBot ∧
      (∀ g > -1, g ≠ gPeak → v g < v gPeak) := by
    by_cases hdv : deriv (vPlus N RStar r lam gT) RStar ≤ 0
    · have hReg2 := hT8.2.2.1 hRgt hRltRc hdv
      exact ⟨RStar, le_rfl, hReg2.1, hReg2.2.1, hReg2.2.2.1, hReg2.2.2.2.1⟩
    · obtain ⟨gPeak, hP, _⟩ := hT8.2.2.2.1 hRgt hRltRc (not_le.mp hdv)
      exact ⟨gPeak, hP.1.le, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩
  obtain ⟨gPeak, hRlePeak, hMono, hAnti, hBot, hMax⟩ := hPeakData
  have hPeakPos : 0 < gPeak := lt_of_lt_of_le hRPos hRlePeak
  have hPeakGtM1 : -1 < gPeak := by linarith
  -- Limit at g → -1⁺
  have hLimM1 : Filter.Tendsto v (nhdsWithin (-1) (Set.Ioi (-1))) (nhds vMinMinus) := by
    have hValM1 : vMinus N RStar r gT (-1) = vMinMinus := by
      unfold vMinus vMinMinus
      have h0pow : ((1 + (-1 : ℝ)) / (1 + r)) ^ N = 0 := by
        rw [add_neg_cancel, zero_div, zero_pow (by omega : N ≠ 0)]
      have hSum0 : (∑ k ∈ Finset.range N, ((1 + (-1 : ℝ)) / (1 + r)) ^ k) = 1 := by
        rw [add_neg_cancel, zero_div]
        cases N with
        | zero => omega
        | succ m =>
            rw [Finset.sum_range_succ']
            simp [zero_pow (Nat.succ_ne_zero _)]
      rw [h0pow, hSum0]
      field_simp [ne_of_gt h1r]
      ring
    have hT : Filter.Tendsto (vMinus N RStar r gT) (nhdsWithin (-1) (Set.Ioi (-1))) (nhds vMinMinus) := by
      rw [← hValM1]
      exact (contDiff_vMinus N RStar r gT).continuous.continuousWithinAt
    refine hT.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hRgtM1] with g ⟨hg1, hg2⟩
    exact (hT7.1 g hg1 hg2.le).symm
  have hVMinGt1 : 1 < vMinMinus := (one_lt_div h1r).mpr (by linarith)
  -- For any g ∈ (-1, gPeak], vMinMinus < v g
  have hGtVMin : ∀ g : ℝ, -1 < g → g ≤ gPeak → vMinMinus < v g := by
    intro g hg1 hg2
    -- Pick midpoint m = (-1 + g) / 2 ∈ (-1, g)
    set mid := (-1 + g) / 2
    have hM1LtMid : -1 < mid := by dsimp [mid]; linarith
    have hMidLtG : mid < g := by dsimp [mid]; linarith
    have hVmLtVg : v mid < v g := hMono ⟨hM1LtMid, le_trans hMidLtG.le hg2⟩ ⟨hg1, hg2⟩ hMidLtG
    have hVMinLeVm : vMinMinus ≤ v mid := by
      have hEv : ∀ᶠ u in nhdsWithin (-1) (Set.Ioi (-1)), v u ≤ v mid := by
        filter_upwards [Ioo_mem_nhdsGT hM1LtMid] with u ⟨hu1, hu2⟩
        exact (hMono ⟨hu1, le_trans hu2.le (le_trans hMidLtG.le hg2)⟩
          ⟨hM1LtMid, le_trans hMidLtG.le hg2⟩ hu2).le
      exact le_of_tendsto hLimM1 hEv
    linarith
  have hVMinLtMax : vMinMinus < v gPeak := hGtVMin gPeak hPeakGtM1 le_rfl
  -- Existence and uniqueness on left branch (-1, gPeak) for P ∈ (vMinMinus, v gPeak)
  have hLeftRoot : ∀ P : ℝ, vMinMinus < P → P < v gPeak →
      ∃ g₁ : ℝ, -1 < g₁ ∧ g₁ < gPeak ∧ v g₁ = P := by
    intro P hPlo hPhi
    have hEvLt : ∀ᶠ u in nhdsWithin (-1) (Set.Ioi (-1)), v u < P :=
      hLimM1.eventually (gt_mem_nhds hPlo)
    have hEvBoth := hEvLt.and (Ioo_mem_nhdsGT hPeakGtM1)
    obtain ⟨a, hvaLt, ha1, haPeak⟩ := hEvBoth.exists
    have hContIcc : ContinuousOn v (Set.Icc a gPeak) :=
      hContOn.mono fun u hu => lt_of_lt_of_le ha1 hu.1
    obtain ⟨g₁, hg₁Mem, hvg₁⟩ :=
      intermediate_value_Icc haPeak.le hContIcc ⟨hvaLt.le, hPhi.le⟩
    have hg₁Lt : g₁ < gPeak := lt_of_le_of_ne hg₁Mem.2 fun heq => by rw [heq] at hvg₁; linarith
    exact ⟨g₁, lt_of_lt_of_le ha1 hg₁Mem.1, hg₁Lt, hvg₁⟩
  -- Existence on right branch (gPeak, ∞) for any P < v gPeak
  have hRightRoot : ∀ P : ℝ, P < v gPeak →
      ∃ g₂ : ℝ, gPeak < g₂ ∧ v g₂ = P := by
    intro P hPhi
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hBot.eventually (Filter.eventually_lt_atBot P))
    set b := max (gPeak + 1) M
    have hPeakLtB : gPeak < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hvbLt : v b < P := hM b (le_max_right _ _)
    have hContIcc : ContinuousOn v (Set.Icc gPeak b) :=
      hContOn.mono fun u hu => lt_of_lt_of_le hPeakGtM1 hu.1
    obtain ⟨g₂, hg₂Mem, hvg₂⟩ :=
      intermediate_value_Icc' hPeakLtB.le hContIcc ⟨hvbLt.le, hPhi.le⟩
    have hg₂Gt : gPeak < g₂ := lt_of_le_of_ne hg₂Mem.1 fun heq => by rw [← heq] at hvg₂; linarith
    exact ⟨g₂, hg₂Gt, hvg₂⟩
  -- Uniqueness on each branch
  have hLeftUniq : ∀ {x y : ℝ}, -1 < x → x ≤ gPeak → -1 < y → y ≤ gPeak → v x = v y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hEq
    rcases lt_trichotomy x y with hlt | heq | hgt
    · linarith [hMono ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hlt]
    · exact heq
    · linarith [hMono ⟨hy1, hy2⟩ ⟨hx1, hx2⟩ hgt]
  have hRightUniq : ∀ {x y : ℝ}, gPeak ≤ x → gPeak ≤ y → v x = v y → x = y := by
    intro x y hx hy hEq
    rcases lt_trichotomy x y with hlt | heq | hgt
    · linarith [hAnti hx hy hlt]
    · exact heq
    · linarith [hAnti hy hx hgt]
  -- Assemble all four claims
  refine ⟨gPeak, hRlePeak, hLimM1, hVMinGt1, hVMinLtMax, ?_, ?_, ?_, ?_⟩
  · -- (1) Four-case exact preimage classification
    intro P
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hPgt
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hg hvg
      by_cases hEq : g = gPeak
      · subst hEq; linarith
      · linarith [hMax g hg hEq]
    · intro hPeq
      subst hPeq
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg, hvg⟩
        by_contra hne
        linarith [hMax g hg hne]
      · rintro rfl; exact ⟨hPeakGtM1, rfl⟩
    · intro hPlo hPhi
      obtain ⟨g₁, hg₁Gt, hg₁Lt, hvg₁⟩ := hLeftRoot P hPlo hPhi
      obtain ⟨g₂, hg₂Gt, hvg₂⟩ := hRightRoot P hPhi
      refine ⟨g₁, g₂, hg₁Gt, hg₁Lt, hg₂Gt, ?_⟩
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg, hvg⟩
        rcases le_or_gt g gPeak with hle | hgt
        · left; exact hLeftUniq hg hle hg₁Gt hg₁Lt.le (hvg.trans hvg₁.symm)
        · right; exact hRightUniq hgt.le hg₂Gt.le (hvg.trans hvg₂.symm)
      · rintro (rfl | rfl)
        · exact ⟨hg₁Gt, hvg₁⟩
        · exact ⟨lt_trans hPeakGtM1 hg₂Gt, hvg₂⟩
    · intro hPle
      have hPhi : P < v gPeak := lt_of_le_of_lt hPle hVMinLtMax
      obtain ⟨g₂, hg₂Gt, hvg₂⟩ := hRightRoot P hPhi
      refine ⟨g₂, hg₂Gt, ?_⟩
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg, hvg⟩
        rcases le_or_gt g gPeak with hle | hgt
        · linarith [hGtVMin g hg hle]
        · exact hRightUniq hgt.le hg₂Gt.le (hvg.trans hvg₂.symm)
      · rintro rfl
        exact ⟨lt_trans hPeakGtM1 hg₂Gt, hvg₂⟩
  · -- (2) Regime (ii)
    intro hEq P hPlo hPhi
    have hPhi' : P < v gPeak := by rw [hEq]; exact hPhi
    obtain ⟨g₁, hg₁Gt, hg₁Lt, hvg₁⟩ := hLeftRoot P hPlo hPhi'
    obtain ⟨g₂, hg₂Gt, hvg₂⟩ := hRightRoot P hPhi'
    rw [hEq] at hg₁Lt hg₂Gt
    refine ⟨g₁, g₂, hg₁Gt, hg₁Lt, hg₂Gt, ?_⟩
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hg, hvg⟩
      rcases le_or_gt g gPeak with hle | hgt
      · left; exact hLeftUniq hg hle hg₁Gt (by rw [hEq]; exact hg₁Lt.le) (hvg.trans hvg₁.symm)
      · right; exact hRightUniq hgt.le (by rw [hEq]; exact hg₂Gt.le) (hvg.trans hvg₂.symm)
    · rintro (rfl | rfl)
      · exact ⟨hg₁Gt, hvg₁⟩
      · exact ⟨lt_trans hRgtM1 hg₂Gt, hvg₂⟩
  · -- (3) Regime (iii)
    intro hRltPeak
    have hVRltMax : v RStar < v gPeak := hMono ⟨hRgtM1, hRltPeak.le⟩ ⟨hPeakGtM1, le_rfl⟩ hRltPeak
    refine ⟨?_, ?_⟩
    · intro P hPlo hPleR
      have hPhi : P < v gPeak := lt_of_le_of_lt hPleR hVRltMax
      obtain ⟨g₁, hg₁Gt, hg₁Lt, hvg₁⟩ := hLeftRoot P hPlo hPhi
      obtain ⟨g₂, hg₂Gt, hvg₂⟩ := hRightRoot P hPhi
      have hg₁LeR : g₁ ≤ RStar := by
        by_contra hgt; push Not at hgt
        have := hMono ⟨hRgtM1, hRltPeak.le⟩ ⟨hg₁Gt, hg₁Lt.le⟩ hgt
        linarith
      refine ⟨g₁, g₂, hg₁Gt, hg₁LeR, hg₂Gt, ?_⟩
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg, hvg⟩
        rcases le_or_gt g gPeak with hle | hgt
        · left; exact hLeftUniq hg hle hg₁Gt hg₁Lt.le (hvg.trans hvg₁.symm)
        · right; exact hRightUniq hgt.le hg₂Gt.le (hvg.trans hvg₂.symm)
      · rintro (rfl | rfl)
        · exact ⟨hg₁Gt, hvg₁⟩
        · exact ⟨lt_trans hPeakGtM1 hg₂Gt, hvg₂⟩
    · intro P hPgtR hPhi
      have hPlo : vMinMinus < P := lt_trans (hGtVMin RStar hRgtM1 hRltPeak.le) hPgtR
      obtain ⟨g₁, hg₁Gt, hg₁Lt, hvg₁⟩ := hLeftRoot P hPlo hPhi
      obtain ⟨g₂, hg₂Gt, hvg₂⟩ := hRightRoot P hPhi
      have hg₁GtR : RStar < g₁ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := hMono ⟨hg₁Gt, hg₁Lt.le⟩ ⟨hRgtM1, hRltPeak.le⟩ hlt
          linarith
      refine ⟨g₁, g₂, hg₁GtR, hg₁Lt, hg₂Gt, ?_⟩
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hg, hvg⟩
        rcases le_or_gt g gPeak with hle | hgt
        · left; exact hLeftUniq hg hle hg₁Gt hg₁Lt.le (hvg.trans hvg₁.symm)
        · right; exact hRightUniq hgt.le hg₂Gt.le (hvg.trans hvg₂.symm)
      · rintro (rfl | rfl)
        · exact ⟨hg₁Gt, hvg₁⟩
        · exact ⟨lt_trans hPeakGtM1 hg₂Gt, hvg₂⟩
  · -- (4) Non-negative growth restriction g ≥ 0
    have hVMinLtV0 : vMinMinus < v 0 := hGtVMin 0 (by norm_num) hPeakPos.le
    have hV0LtMax : v 0 < v gPeak := hMono ⟨by norm_num, hPeakPos.le⟩ ⟨hPeakGtM1, le_rfl⟩ hPeakPos
    refine ⟨hVMinLtV0, hV0LtMax, ?_⟩
    intro P hPge0 hPhi
    obtain ⟨g₁, hg₁Gt, hg₁Lt, hvg₁⟩ := hLeftRoot P (lt_of_lt_of_le hVMinLtV0 hPge0) hPhi
    obtain ⟨g₂, hg₂Gt, hvg₂⟩ := hRightRoot P hPhi
    have hg₁Nonneg : 0 ≤ g₁ := by
      by_contra hlt; push Not at hlt
      have := hMono ⟨hg₁Gt, hg₁Lt.le⟩ ⟨by norm_num, hPeakPos.le⟩ hlt
      linarith
    refine ⟨g₁, g₂, hg₁Nonneg, hg₁Lt, hg₂Gt, ?_⟩
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hg, hvg⟩
      have hgM1 : -1 < g := by linarith
      rcases le_or_gt g gPeak with hle | hgt
      · left; exact hLeftUniq hgM1 hle hg₁Gt hg₁Lt.le (hvg.trans hvg₁.symm)
      · right; exact hRightUniq hgt.le hg₂Gt.le (hvg.trans hvg₂.symm)
    · rintro (rfl | rfl)
      · exact ⟨hg₁Nonneg, hvg₁⟩
      · exact ⟨le_of_lt (lt_trans hPeakPos hg₂Gt), hvg₂⟩

end CapitalConstrainedBankPbv

end
