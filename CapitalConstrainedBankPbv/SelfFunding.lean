/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.Duality
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Funding Regime (`CapitalConstrainedBankPbv.SelfFunding`)

Proves Proposition 3 (`self_funding_regime`): when `g ≤ R* = ρ / c̄`, the zero-hoarding plan is
optimal, every optimal plan is unique up to the payoff-equivalent terminal split `d_N + H_N = b_N`
(collapsing to `d_N = H_N = 0` at `g = R*`), and the optimal value function is the exact
2-piece concave piecewise-linear function of `K₀` with slopes `1 + λ` and `1` and kink `-λ` at
`K₀ = c̄ A₀`.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-- Exact equivalence between the explicit period-surplus sum and the polynomial form of `v_-(g)`,
valid for all `g` (including `g = r` and `N = 1`). -/
theorem vMinus_eq_surplus_sum (N : ℕ) {RStar r gT g : ℝ}
    (h1r : 1 + r ≠ 0) (hrgT : r - gT ≠ 0) :
    vMinus N RStar r gT g =
      (RStar - g) * (∑ t : Fin N, (1 + g) ^ (t : ℕ) / (1 + r) ^ ((t : ℕ) + 1)) +
        terminalMultiple RStar r gT * ((1 + g) / (1 + r)) ^ N := by
  set x : ℝ := (1 + g) / (1 + r)
  have hSumEq :
      (∑ t : Fin N, (1 + g) ^ (t : ℕ) / (1 + r) ^ ((t : ℕ) + 1)) =
      (1 / (1 + r)) * (∑ k ∈ Finset.range N, x ^ k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 + g) ^ k / (1 + r) ^ (k + 1)), Finset.mul_sum]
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
  unfold vMinus
  rw [hSumEq, hDecomp, hMT]
  have hMul :
      ((RStar - r) + (1 + r) * (1 - x)) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) =
      (RStar - r) * ((1 / (1 + r)) * ∑ k ∈ Finset.range N, x ^ k) +
      (1 - x) * ∑ k ∈ Finset.range N, x ^ k := by
    field_simp [h1r]
  rw [hMul, hGeom]
  ring

/-- Dual shadow prices for the self-funding regime: `q_0 = q₀`, `q_t = 1` for `t ≥ 1`. -/
def selfFundingDual (N : ℕ) (q₀ : ℝ) : Fin (N + 1) → ℝ :=
  fun t => if t = 0 then q₀ else 1

lemma selfFundingDual_feasible {N : ℕ} {r0 r lam q₀ : ℝ}
    (hr0r : r0 < r) (hr : 0 < r) (hq1 : 1 ≤ q₀) (hq2 : q₀ ≤ 1 + lam) :
    IsDualFeasible r0 r lam (selfFundingDual N q₀) := by
  have h1r : 0 < 1 + r := by linarith
  have hRatio : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · intro t
    unfold selfFundingDual
    split_ifs
    · exact ⟨hq1, hq2⟩
    · exact ⟨le_rfl, by linarith⟩
  · intro t
    unfold selfFundingDual
    have hsucc : t.succ ≠ 0 := Fin.succ_ne_zero t
    simp only [hsucc, ↓reduceIte, mul_one]
    split_ifs
    · linarith
    · linarith

lemma selfFundingDual_carry_strict {N : ℕ} {r0 r q₀ : ℝ}
    (hr0r : r0 < r) (hr : 0 < r) (hq1 : 1 ≤ q₀) (t : Fin N) :
    (1 + r0) / (1 + r) * selfFundingDual N q₀ t.succ < selfFundingDual N q₀ t.castSucc := by
  have h1r : 0 < 1 + r := by linarith
  have hRatio : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
  unfold selfFundingDual
  have hsucc : t.succ ≠ 0 := Fin.succ_ne_zero t
  simp only [hsucc, ↓reduceIte, mul_one]
  split_ifs <;> linarith

lemma selfFundingDual_bound_eq {N : ℕ} {K₀ A₀ cBar rho r g gT q₀ : ℝ}
    (hc : cBar ≠ 0) (h1r : 1 + r ≠ 0) (hrgT : r - gT ≠ 0) :
    dualBound K₀ A₀ cBar rho r g gT (selfFundingDual N q₀) =
      cBar * A₀ * vMinus N (rho / cBar) r gT g + q₀ * (K₀ - cBar * A₀) := by
  unfold dualBound
  rw [Fin.sum_univ_succ]
  simp only [selfFundingDual, ↓reduceIte, Fin.val_zero, pow_zero, div_one, headroomSurplus,
    Fin.succ_ne_zero, Fin.val_succ, one_div]
  rw [vMinus_eq_surplus_sum N h1r hrgT]
  unfold coreFranchiseValue rwa
  have hSum :
      (∑ t : Fin N, ((1 + r) ^ ((t : ℕ) + 1))⁻¹ * ((rho - cBar * g) * (A₀ * (1 + g) ^ (t : ℕ)))) =
      cBar * A₀ * ((rho / cBar - g) *
        ∑ t : Fin N, (1 + g) ^ (t : ℕ) / (1 + r) ^ ((t : ℕ) + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [hc]
  have hCore :
      cBar * (A₀ * (1 + g) ^ N) * terminalMultiple (rho / cBar) r gT / (1 + r) ^ N =
      cBar * A₀ * (terminalMultiple (rho / cBar) r gT * ((1 + g) / (1 + r)) ^ N) := by
    rw [div_pow]
    ring
  rw [hSum, hCore]
  ring

/-- Canonical zero-hoarding optimal plan for the self-funding regime `g ≤ R*`. -/
def selfFundingPlanD (N : ℕ) (K₀ A₀ cBar rho g : ℝ) : Fin (N + 1) → ℝ :=
  fun t =>
    if t = 0 then max 0 (K₀ - cBar * A₀)
    else headroomSurplus K₀ A₀ cBar rho g (t : ℕ)

def selfFundingPlanE (N : ℕ) (K₀ A₀ cBar : ℝ) : Fin (N + 1) → ℝ :=
  fun t => if t = 0 then max 0 (-(K₀ - cBar * A₀)) else 0

lemma selfFundingPlan_feasible {N : ℕ} {K₀ A₀ cBar rho r0 g : ℝ}
    (hA : 0 < A₀) (hc : 0 < cBar) (hg : -1 < g) (hgR : g ≤ rho / cBar) :
    IsFeasiblePlan K₀ A₀ cBar rho r0 g
      (fun _ => 0) (selfFundingPlanD N K₀ A₀ cBar rho g) (selfFundingPlanE N K₀ A₀ cBar) := by
  have hSurplus : 0 ≤ rho - cBar * g := by
    have h1 : cBar * g ≤ rho := by
      have := (le_div_iff₀ hc).mp hgR
      linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨le_rfl, ?_, ?_⟩
    · unfold selfFundingPlanD
      split_ifs with ht
      · exact le_max_left _ _
      · cases htv : (t : ℕ) with
        | zero => exact absurd (Fin.ext htv) ht
        | succ k =>
            simp only [headroomSurplus]
            exact mul_nonneg hSurplus (rwa_pos hA hg k).le
    · unfold selfFundingPlanE
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
  · simp only [selfFundingPlanD, selfFundingPlanE, ↓reduceIte, zero_add, headroomSurplus]
    rcases le_total 0 (K₀ - cBar * A₀) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · intro t
    simp only [selfFundingPlanD, selfFundingPlanE, Fin.succ_ne_zero, ↓reduceIte,
      mul_zero, sub_zero, zero_add, Fin.val_succ]

lemma selfFundingPlan_value_eq_dual {N : ℕ} {K₀ A₀ cBar rho r lam g gT : ℝ} :
    planValue A₀ cBar rho r lam g gT
      (fun _ => 0) (selfFundingPlanD N K₀ A₀ cBar rho g) (selfFundingPlanE N K₀ A₀ cBar) =
    dualBound K₀ A₀ cBar rho r g gT
      (selfFundingDual N (if 0 ≤ K₀ - cBar * A₀ then 1 else 1 + lam)) := by
  unfold planValue dualBound
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [selfFundingPlanD, selfFundingPlanE, selfFundingDual, ↓reduceIte, Fin.succ_ne_zero,
    Fin.val_zero, Fin.val_succ, pow_zero, div_one, zero_div, add_zero, mul_zero, sub_zero]
  have hTail :
      (∑ t : Fin N, headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1) / (1 + r) ^ ((t : ℕ) + 1)) =
      ∑ t : Fin N, 1 / (1 + r) ^ ((t : ℕ) + 1) * headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hTail]
  simp only [headroomSurplus]
  by_cases hb : 0 ≤ K₀ - cBar * A₀
  · simp only [hb, ↓reduceIte]
    rw [max_eq_right hb, max_eq_left (by linarith)]
    ring
  · simp only [hb, ↓reduceIte]
    have hlt : K₀ - cBar * A₀ < 0 := not_le.mp hb
    rw [max_eq_left hlt.le, max_eq_right (by linarith)]
    ring

/-- Attainment (`IsGreatest`) and exact value of `optValue` in the self-funding regime `g ≤ R*`. -/
lemma selfFunding_optValue_isGreatest {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : g ≤ rho / cBar) :
    IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (cBar * A₀ * vMinus N (rho / cBar) r gT g +
        if 0 ≤ K₀ - cBar * A₀ then K₀ - cBar * A₀ else (1 + lam) * (K₀ - cBar * A₀)) ∧
    optValue N K₀ A₀ cBar rho r0 r lam g gT =
      cBar * A₀ * vMinus N (rho / cBar) r gT g +
        if 0 ≤ K₀ - cBar * A₀ then K₀ - cBar * A₀ else (1 + lam) * (K₀ - cBar * A₀) := by
  rcases hP with ⟨_, hA, hc, _, hr, _, hr0r, hlam, hg, _, hgT⟩
  have hrgT : r - gT ≠ 0 := by linarith [lt_min_iff.mp hgT]
  have h1r : 1 + r ≠ 0 := by linarith
  set q₀ : ℝ := if 0 ≤ K₀ - cBar * A₀ then 1 else 1 + lam
  have hDual : IsDualFeasible r0 r lam (selfFundingDual N q₀) := by
    apply selfFundingDual_feasible hr0r hr
    · dsimp [q₀]; split_ifs <;> linarith
    · dsimp [q₀]; split_ifs <;> linarith
  have hFeas := selfFundingPlan_feasible (N := N) (K₀ := K₀) (r0 := r0) hA hc hg hgR
  have hEq := selfFundingPlan_value_eq_dual (N := N) (K₀ := K₀) (A₀ := A₀)
    (cBar := cBar) (rho := rho) (r := r) (lam := lam) (g := g) (gT := gT)
  have hMain := isGreatest_optValue_of_dual (by linarith) hFeas hDual hEq
  have hBoundEq := selfFundingDual_bound_eq (N := N) (K₀ := K₀) (A₀ := A₀) (cBar := cBar)
    (rho := rho) (r := r) (g := g) (gT := gT) (q₀ := q₀) (ne_of_gt hc) h1r hrgT
  have hSimpl :
      cBar * A₀ * vMinus N (rho / cBar) r gT g + q₀ * (K₀ - cBar * A₀) =
      cBar * A₀ * vMinus N (rho / cBar) r gT g +
        if 0 ≤ K₀ - cBar * A₀ then K₀ - cBar * A₀ else (1 + lam) * (K₀ - cBar * A₀) := by
    dsimp [q₀]
    split_ifs <;> ring
  rw [hBoundEq, hSimpl] at hMain
  exact hMain

/-- Proposition 3 (Self-Funding Regime, `g ≤ R*`):
1. The zero-hoarding plan `(H = 0, d_0 = max(0, b_0), e_0 = max(0, -b_0), d_t = b_t, e_t = 0)`
   is feasible and optimal.
2. A feasible plan `(H, d, e)` is optimal iff `H_t = 0` (`0 ≤ t ≤ N - 1`), `d_0 = max(0, b_0)`,
   `e_0 = max(0, -b_0)`, `e_t = 0` (`1 ≤ t ≤ N`), `d_t = b_t` (`1 ≤ t ≤ N - 1`), and
   `d_N + H_N = b_N` (which forces `d_N = H_N = 0` when `g = R*`).
3. `optValue` is the exact 2-piece concave piecewise-linear function of `K₀` with polynomial
   form `vMinus`, derivative `1 + λ` on `(-∞, c̄ A₀)`, derivative `1` on `(c̄ A₀, ∞)`, and exact
   one-sided derivatives `1 + λ` (left) and `1` (right) with kink `-λ` at `K₀ = c̄ A₀`. -/
theorem self_funding_regime {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : g ≤ rho / cBar) :
    (let dStar : Fin (N + 1) → ℝ := fun t =>
        if t = 0 then max 0 (K₀ - cBar * A₀) else headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
      let eStar : Fin (N + 1) → ℝ := fun t =>
        if t = 0 then max 0 (-(K₀ - cBar * A₀)) else 0
      IsFeasiblePlan K₀ A₀ cBar rho r0 g (fun _ => 0) dStar eStar ∧
      planValue A₀ cBar rho r lam g gT (fun _ => 0) dStar eStar =
        optValue N K₀ A₀ cBar rho r0 r lam g gT) ∧
    (∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
      (planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT ↔
        (∀ t : Fin N, H t.castSucc = 0) ∧
        d 0 = max 0 (K₀ - cBar * A₀) ∧
        e 0 = max 0 (-(K₀ - cBar * A₀)) ∧
        (∀ t : Fin N, e t.succ = 0) ∧
        (∀ t : Fin N, (t : ℕ) + 1 < N →
          d t.succ = headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1)) ∧
        d (Fin.last N) + H (Fin.last N) = headroomSurplus K₀ A₀ cBar rho g N) ∧
      (planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
        g = rho / cBar → d (Fin.last N) = 0 ∧ H (Fin.last N) = 0)) ∧
    (optValue N K₀ A₀ cBar rho r0 r lam g gT =
      cBar * A₀ * vMinus N (rho / cBar) r gT g +
        (if 0 ≤ K₀ - cBar * A₀ then K₀ - cBar * A₀ else (1 + lam) * (K₀ - cBar * A₀)) ∧
      vMinus N (rho / cBar) r gT g =
        (rho / cBar - g) * (∑ t : Fin N, (1 + g) ^ (t : ℕ) / (1 + r) ^ ((t : ℕ) + 1)) +
          terminalMultiple (rho / cBar) r gT * ((1 + g) / (1 + r)) ^ N ∧
      (∀ K < cBar * A₀,
        HasDerivAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT) (1 + lam) K) ∧
      (∀ K > cBar * A₀,
        HasDerivAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT) 1 K) ∧
      HasDerivWithinAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT)
        (1 + lam) (Set.Iic (cBar * A₀)) (cBar * A₀) ∧
      HasDerivWithinAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT)
        1 (Set.Ici (cBar * A₀)) (cBar * A₀)) := by
  have hP0 := hP
  rcases hP with ⟨hN, hA, hc, hrho, hr, hr0, hr0r, hlam, hg, hgTlo, hgT⟩
  have h1r : 0 < 1 + r := by linarith
  have h1rne : 1 + r ≠ 0 := ne_of_gt h1r
  have hrgT : r - gT ≠ 0 := by linarith [lt_min_iff.mp hgT]
  have hOptAll : ∀ K : ℝ,
      optValue N K A₀ cBar rho r0 r lam g gT =
        cBar * A₀ * vMinus N (rho / cBar) r gT g +
          if 0 ≤ K - cBar * A₀ then K - cBar * A₀ else (1 + lam) * (K - cBar * A₀) :=
    fun K => (selfFunding_optValue_isGreatest (K₀ := K) hP0 hgR).2
  have hOptK0 := hOptAll K₀
  -- Part 1
  have hPart1 :
      IsFeasiblePlan K₀ A₀ cBar rho r0 g
        (fun _ => 0) (selfFundingPlanD N K₀ A₀ cBar rho g) (selfFundingPlanE N K₀ A₀ cBar) ∧
      planValue A₀ cBar rho r lam g gT
        (fun _ => 0) (selfFundingPlanD N K₀ A₀ cBar rho g) (selfFundingPlanE N K₀ A₀ cBar) =
        optValue N K₀ A₀ cBar rho r0 r lam g gT := by
    refine ⟨selfFundingPlan_feasible hA hc hg hgR, ?_⟩
    rw [selfFundingPlan_value_eq_dual,
      selfFundingDual_bound_eq (ne_of_gt hc) h1rne hrgT, hOptK0]
    split_ifs <;> ring
  -- Part 2
  have hPart2 :
      ∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
        (planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT ↔
          (∀ t : Fin N, H t.castSucc = 0) ∧
          d 0 = max 0 (K₀ - cBar * A₀) ∧
          e 0 = max 0 (-(K₀ - cBar * A₀)) ∧
          (∀ t : Fin N, e t.succ = 0) ∧
          (∀ t : Fin N, (t : ℕ) + 1 < N →
            d t.succ = headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1)) ∧
          d (Fin.last N) + H (Fin.last N) = headroomSurplus K₀ A₀ cBar rho g N) ∧
        (planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
          g = rho / cBar → d (Fin.last N) = 0 ∧ H (Fin.last N) = 0) := by
    intro H d e hFeas
    have hIff :
        planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT ↔
        (∀ t : Fin N, H t.castSucc = 0) ∧
        d 0 = max 0 (K₀ - cBar * A₀) ∧
        e 0 = max 0 (-(K₀ - cBar * A₀)) ∧
        (∀ t : Fin N, e t.succ = 0) ∧
        (∀ t : Fin N, (t : ℕ) + 1 < N →
          d t.succ = headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1)) ∧
        d (Fin.last N) + H (Fin.last N) = headroomSurplus K₀ A₀ cBar rho g N := by
      set q₀ : ℝ := if 0 ≤ K₀ - cBar * A₀ then 1 else 1 + lam
      have hDualMain : IsDualFeasible r0 r lam (selfFundingDual N q₀) := by
        apply selfFundingDual_feasible hr0r hr
        · dsimp [q₀]; split_ifs <;> linarith
        · dsimp [q₀]; split_ifs <;> linarith
      have hOptEqDual : optValue N K₀ A₀ cBar rho r0 r lam g gT =
          dualBound K₀ A₀ cBar rho r g gT (selfFundingDual N q₀) := by
        rw [hOptK0, selfFundingDual_bound_eq (ne_of_gt hc) h1rne hrgT]
        dsimp [q₀]
        split_ifs <;> ring
      constructor
      · intro hValEq
        have hCS := ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDualMain).2.mp
          (hValEq.trans hOptEqDual)
        rcases hCS with ⟨hHcs, _, hDcs, hEcs⟩
        have hH0 : ∀ t : Fin N, H t.castSucc = 0 := by
          intro t
          have hStrict := selfFundingDual_carry_strict (N := N) (q₀ := q₀) hr0r hr
            (by dsimp [q₀]; split_ifs <;> linarith) t
          have hMul := hHcs t
          have hPos : 0 < selfFundingDual N q₀ t.castSucc -
              (1 + r0) / (1 + r) * selfFundingDual N q₀ t.succ := sub_pos.mpr hStrict
          have hDiv0 : H t.castSucc / (1 + r) ^ (t : ℕ) = 0 :=
            (mul_eq_zero.mp hMul).resolve_right (ne_of_gt hPos)
          exact (div_eq_zero_iff.mp hDiv0).resolve_right (pow_ne_zero _ h1rne)
        have hEsucc : ∀ t : Fin N, e t.succ = 0 := by
          intro t
          have hMul := hEcs t.succ
          have hQ : selfFundingDual N q₀ t.succ = 1 := by
            simp [selfFundingDual, Fin.succ_ne_zero]
          rw [hQ] at hMul
          have hPos : 0 < 1 + lam - 1 := by linarith
          have hDiv0 : e t.succ / (1 + r) ^ (t.succ : ℕ) = 0 :=
            (mul_eq_zero.mp hMul).resolve_right (ne_of_gt hPos)
          exact (div_eq_zero_iff.mp hDiv0).resolve_right (pow_ne_zero _ h1rne)
        have hH0_zero : H 0 = 0 := by
          have h := hH0 ⟨0, hN⟩
          simpa using h
        have hBal0 := hFeas.2.1
        simp only [headroomSurplus] at hBal0
        have hDE0 : d 0 = max 0 (K₀ - cBar * A₀) ∧ e 0 = max 0 (-(K₀ - cBar * A₀)) := by
          rcases lt_trichotomy (K₀ - cBar * A₀) 0 with hlt | heq | hgt
          · have hq0val : q₀ = 1 + lam := by simp [q₀, not_le.mpr hlt]
            have hD0 := hDcs 0
            simp only [selfFundingDual, ↓reduceIte, hq0val, Fin.val_zero, pow_zero, div_one] at hD0
            have hd0 : d 0 = 0 := (mul_eq_zero.mp hD0).resolve_right (by linarith)
            rw [max_eq_left hlt.le, max_eq_right (by linarith)]
            exact ⟨hd0, by linarith⟩
          · have hDual1 : IsDualFeasible r0 r lam (selfFundingDual N 1) :=
              selfFundingDual_feasible hr0r hr le_rfl (by linarith)
            have hDualU : IsDualFeasible r0 r lam (selfFundingDual N (1 + lam)) :=
              selfFundingDual_feasible hr0r hr (by linarith) le_rfl
            have hEq1 : planValue A₀ cBar rho r lam g gT H d e =
                dualBound K₀ A₀ cBar rho r g gT (selfFundingDual N 1) := by
              rw [hValEq, hOptK0, selfFundingDual_bound_eq (ne_of_gt hc) h1rne hrgT, heq]
              simp
            have hEqU : planValue A₀ cBar rho r lam g gT H d e =
                dualBound K₀ A₀ cBar rho r g gT (selfFundingDual N (1 + lam)) := by
              rw [hValEq, hOptK0, selfFundingDual_bound_eq (ne_of_gt hc) h1rne hrgT, heq]
              simp
            have hCS1 := ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDual1).2.mp hEq1
            have hCSU := ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDualU).2.mp hEqU
            have hE0 := hCS1.2.2.2 0
            have hD0 := hCSU.2.2.1 0
            simp only [selfFundingDual, ↓reduceIte, Fin.val_zero, pow_zero, div_one] at hE0 hD0
            have he0 : e 0 = 0 := (mul_eq_zero.mp hE0).resolve_right (by linarith)
            have hd0 : d 0 = 0 := (mul_eq_zero.mp hD0).resolve_right (by linarith)
            rw [heq]
            simp [hd0, he0]
          · have hq0val : q₀ = 1 := by simp [q₀, hgt.le]
            have hE0 := hEcs 0
            simp only [selfFundingDual, ↓reduceIte, hq0val, Fin.val_zero, pow_zero, div_one] at hE0
            have he0 : e 0 = 0 := (mul_eq_zero.mp hE0).resolve_right (by linarith)
            rw [max_eq_right hgt.le, max_eq_left (by linarith)]
            exact ⟨by linarith, he0⟩
        have hDmid : ∀ t : Fin N, (t : ℕ) + 1 < N →
            d t.succ = headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1) := by
          intro t hlt
          have hStep := hFeas.2.2 t
          have hHcurr := hH0 t
          have hHnext : H t.succ = 0 := by
            have htEq : t.succ = (⟨(t : ℕ) + 1, hlt⟩ : Fin N).castSucc := Fin.ext (by simp)
            rw [htEq]
            exact hH0 ⟨(t : ℕ) + 1, hlt⟩
          have hEnext := hEsucc t
          rw [hHcurr, hHnext, hEnext] at hStep
          linarith
        have hLast : d (Fin.last N) + H (Fin.last N) = headroomSurplus K₀ A₀ cBar rho g N := by
          let tLast : Fin N := ⟨N - 1, Nat.sub_lt hN (by omega)⟩
          have hStep := hFeas.2.2 tLast
          have hSuccLast : tLast.succ = Fin.last N := by
            ext; simp [tLast]; omega
          have hValLast : (tLast : ℕ) + 1 = N := by
            simp [tLast]; omega
          have hHprev := hH0 tLast
          have hElast := hEsucc tLast
          rw [hSuccLast, hValLast] at hStep
          rw [hSuccLast] at hElast
          rw [hHprev, hElast] at hStep
          linarith
        exact ⟨hH0, hDE0.1, hDE0.2, hEsucc, hDmid, hLast⟩
      · rintro ⟨hH0, hd0, he0, hEsucc, _, _⟩
        rw [hOptEqDual]
        apply ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDualMain).2.mpr
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t; simp [hH0 t]
        · have hLastNe : Fin.last N ≠ (0 : Fin (N + 1)) := by
            intro h
            have hval := congrArg Fin.val h
            simp at hval
            omega
          simp [selfFundingDual, hLastNe]
        · intro t
          by_cases ht : t = 0
          · subst ht
            simp only [selfFundingDual, ↓reduceIte, Fin.val_zero, pow_zero, div_one]
            dsimp [q₀]
            split_ifs with hb
            · ring
            · have hlt : K₀ - cBar * A₀ < 0 := not_le.mp hb
              rw [hd0, max_eq_left hlt.le]
              ring
          · simp [selfFundingDual, ht]
        · intro t
          by_cases ht : t = 0
          · subst ht
            simp only [selfFundingDual, ↓reduceIte, Fin.val_zero, pow_zero, div_one]
            dsimp [q₀]
            split_ifs with hb
            · rw [he0, max_eq_left (by linarith)]
              ring
            · ring
          · rcases Fin.eq_succ_of_ne_zero ht with ⟨t', rfl⟩
            simp [hEsucc t']
    refine ⟨hIff, ?_⟩
    intro hOptEq hgEq
    have hChar := hIff.mp hOptEq
    have hSum0 : d (Fin.last N) + H (Fin.last N) = 0 := by
      rw [hChar.2.2.2.2.2]
      cases hN' : N with
      | zero => omega
      | succ k =>
          simp only [headroomSurplus, hgEq]
          have : rho - cBar * (rho / cBar) = 0 := by field_simp [ne_of_gt hc]; ring
          rw [this, zero_mul]
    have hdN : 0 ≤ d (Fin.last N) := (hFeas.1 (Fin.last N)).2.1
    have hHN : 0 ≤ H (Fin.last N) := (hFeas.1 (Fin.last N)).1
    exact ⟨by linarith, by linarith⟩
  -- Part 3
  have hPart3 :
      optValue N K₀ A₀ cBar rho r0 r lam g gT =
        cBar * A₀ * vMinus N (rho / cBar) r gT g +
          (if 0 ≤ K₀ - cBar * A₀ then K₀ - cBar * A₀ else (1 + lam) * (K₀ - cBar * A₀)) ∧
      vMinus N (rho / cBar) r gT g =
        (rho / cBar - g) * (∑ t : Fin N, (1 + g) ^ (t : ℕ) / (1 + r) ^ ((t : ℕ) + 1)) +
          terminalMultiple (rho / cBar) r gT * ((1 + g) / (1 + r)) ^ N ∧
      (∀ K < cBar * A₀,
        HasDerivAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT) (1 + lam) K) ∧
      (∀ K > cBar * A₀,
        HasDerivAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT) 1 K) ∧
      HasDerivWithinAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT)
        (1 + lam) (Set.Iic (cBar * A₀)) (cBar * A₀) ∧
      HasDerivWithinAt (fun K' => optValue N K' A₀ cBar rho r0 r lam g gT)
        1 (Set.Ici (cBar * A₀)) (cBar * A₀) := by
    set C : ℝ := cBar * A₀ * vMinus N (rho / cBar) r gT g
    have hLeftDeriv : ∀ K : ℝ,
        HasDerivAt (fun K' => C + (1 + lam) * (K' - cBar * A₀)) (1 + lam) K := by
      intro K
      have h1 : HasDerivAt (fun K' => K' - cBar * A₀) 1 K := (hasDerivAt_id K).sub_const _
      have h2 := h1.const_mul (1 + lam)
      simpa using h2.const_add C
    have hRightDeriv : ∀ K : ℝ,
        HasDerivAt (fun K' => C + (K' - cBar * A₀)) 1 K := by
      intro K
      have h1 : HasDerivAt (fun K' => K' - cBar * A₀) 1 K := (hasDerivAt_id K).sub_const _
      simpa using h1.const_add C
    refine ⟨hOptK0, vMinus_eq_surplus_sum N h1rne hrgT, ?_, ?_, ?_, ?_⟩
    · intro K hK
      refine (hLeftDeriv K).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hK] with K' hK'
      rw [hOptAll K']
      have hneg : ¬ 0 ≤ K' - cBar * A₀ := by linarith
      simp [C, hneg]
    · intro K hK
      refine (hRightDeriv K).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hK] with K' hK'
      rw [hOptAll K']
      have hpos : 0 ≤ K' - cBar * A₀ := by linarith
      simp [C, hpos]
    · refine (hLeftDeriv (cBar * A₀)).hasDerivWithinAt.congr ?_ ?_
      · intro K' hK'
        rw [hOptAll K']
        by_cases hEq : K' = cBar * A₀
        · subst hEq; simp [C]
        · have hneg : ¬ 0 ≤ K' - cBar * A₀ := by
            have : K' ≤ cBar * A₀ := hK'
            linarith [lt_of_le_of_ne this hEq]
          simp [C, hneg]
      · rw [hOptAll (cBar * A₀)]; simp [C]
    · refine (hRightDeriv (cBar * A₀)).hasDerivWithinAt.congr ?_ ?_
      · intro K' hK'
        rw [hOptAll K']
        have hpos : 0 ≤ K' - cBar * A₀ := by
          have : cBar * A₀ ≤ K' := hK'
          linarith
        simp [C, hpos]
      · rw [hOptAll (cBar * A₀)]; simp [C]
  exact ⟨hPart1, hPart2, hPart3⟩

end CapitalConstrainedBankPbv

end
