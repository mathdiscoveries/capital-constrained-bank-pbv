/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: Capital-Constrained Bank Equity Valuation

Definitions verbatim as in `CapitalConstrainedBankPbv/Defs.lean`; all 12 compared results
(6 main theorems: Theorems 4-5, 7-9, 11; 4 supporting propositions: Propositions 1-3, 10;
2 corollaries: Corollaries 6, 12) matched by `Solution.lean` via `comparator.json`.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-- Standing parameter domain assumptions for the deterministic `N`-period regulated bank valuation model. -/
def ValidOperatingParams (N : ℕ) (A₀ cBar rho r0 r lam g gT : ℝ) : Prop :=
  1 ≤ N ∧ 0 < A₀ ∧ 0 < cBar ∧ 0 < rho ∧ 0 < r ∧ 0 ≤ r0 ∧ r0 < r ∧ 0 < lam ∧
    -1 < g ∧ -1 < gT ∧ gT < min r (rho / cBar)

/-- Stage-1 risk-weighted assets `A_t = A₀ (1 + g)^t` at period `t`, an exogenous path that neither the capital policy nor an equity shock changes. -/
def rwa (A₀ g : ℝ) (t : ℕ) : ℝ :=
  A₀ * (1 + g) ^ t

/-- Terminal perpetual core franchise P/TBV multiple `M_T = (R* - g_T) / (r - g_T)`. -/
def terminalMultiple (RStar r gT : ℝ) : ℝ :=
  (RStar - gT) / (r - gT)

/-- Present value of the terminal core franchise `V_core = c̄ A_N M_T / (1 + r)^N`. -/
def coreFranchiseValue (N : ℕ) (A₀ cBar rho r g gT : ℝ) : ℝ :=
  cBar * rwa A₀ g N * terminalMultiple (rho / cBar) r gT / (1 + r) ^ N

/-- Period headroom surplus `b_0 = K₀ - c̄ A₀` and `b_{t+1} = (ρ - c̄ g) A_t`. -/
def headroomSurplus (K₀ A₀ cBar rho g : ℝ) : ℕ → ℝ
  | 0 => K₀ - cBar * A₀
  | t + 1 => (rho - cBar * g) * rwa A₀ g t

/-- Raw post-adjustment capital feasibility predicate with hard CET1 floor `K_t^+ ≥ c̄ A_t` (tangible common equity is identified with CET1 capital; every shortfall must be funded, with no default option). -/
def IsRawFeasiblePlan {N : ℕ} (K₀ A₀ cBar rho r0 g : ℝ)
    (Kplus d e : Fin (N + 1) → ℝ) : Prop :=
  (∀ t : Fin (N + 1), cBar * rwa A₀ g (t : ℕ) ≤ Kplus t ∧ 0 ≤ d t ∧ 0 ≤ e t) ∧
  Kplus 0 = K₀ - d 0 + e 0 ∧
  (∀ t : Fin N,
    Kplus t.succ =
      Kplus t.castSucc +
        (rho * rwa A₀ g (t : ℕ) + r0 * (Kplus t.castSucc - cBar * rwa A₀ g (t : ℕ))) -
        d t.succ + e t.succ)

/-- Linear headroom balance feasibility predicate for `(H, d, e) ∈ ℝ_{≥ 0}^{3(N+1)}` (every shortfall must be funded: there is no default option; tangible common equity is identified with CET1 capital). -/
def IsFeasiblePlan {N : ℕ} (K₀ A₀ cBar rho r0 g : ℝ)
    (H d e : Fin (N + 1) → ℝ) : Prop :=
  (∀ t : Fin (N + 1), 0 ≤ H t ∧ 0 ≤ d t ∧ 0 ≤ e t) ∧
  H 0 + d 0 - e 0 = headroomSurplus K₀ A₀ cBar rho g 0 ∧
  (∀ t : Fin N,
    H t.succ - (1 + r0) * H t.castSucc + d t.succ - e t.succ =
      headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1))

/-- Present value `V(H, d, e)` to initial shareholders under issuance friction `λ`: a payout returns `1`, an issued dollar costs `1 + λ` with no fixed cost or cap, and terminal headroom counts at par. -/
def planValue {N : ℕ} (A₀ cBar rho r lam g gT : ℝ)
    (H d e : Fin (N + 1) → ℝ) : ℝ :=
  (∑ t : Fin (N + 1), (d t - (1 + lam) * e t) / (1 + r) ^ (t : ℕ)) +
    H (Fin.last N) / (1 + r) ^ N +
    coreFranchiseValue N A₀ cBar rho r g gT

/-- Optimal equity value `V_N^*(K₀, A₀)` as the supremum over all feasible plans. -/
noncomputable def optValue (N : ℕ) (K₀ A₀ cBar rho r0 r lam g gT : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
    IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
    v = planValue A₀ cBar rho r lam g gT H d e}

/-- Dual shadow-price upper bound `∑_{t=0}^N (q_t / (1 + r)^t) b_t + V_core`. -/
def dualBound {N : ℕ} (K₀ A₀ cBar rho r g gT : ℝ)
    (q : Fin (N + 1) → ℝ) : ℝ :=
  (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * headroomSurplus K₀ A₀ cBar rho g (t : ℕ)) +
    coreFranchiseValue N A₀ cBar rho r g gT

/-- Dual feasibility of a shadow-price sequence `q = (q_0, ..., q_N)`. -/
def IsDualFeasible {N : ℕ} (r0 r lam : ℝ) (q : Fin (N + 1) → ℝ) : Prop :=
  (∀ t : Fin (N + 1), 1 ≤ q t ∧ q t ≤ 1 + lam) ∧
  (∀ t : Fin N, (1 + r0) / (1 + r) * q t.succ ≤ q t.castSucc)

/-- Self-funding zero-headroom P/TBV polynomial branch `v_-(g)`. -/
def vMinus (N : ℕ) (RStar r gT g : ℝ) : ℝ :=
  1 + (RStar - r) *
    ((1 / (1 + r)) * (∑ k ∈ Finset.range N, ((1 + g) / (1 + r)) ^ k) +
      ((1 + g) / (1 + r)) ^ N / (r - gT))

/-- Dilutive zero-headroom P/TBV polynomial branch `v_+(g)`. -/
def vPlus (N : ℕ) (RStar r lam gT g : ℝ) : ℝ :=
  (1 + lam) +
    ((1 + lam) * (RStar - r) / (1 + r)) * (∑ k ∈ Finset.range N, ((1 + g) / (1 + r)) ^ k) +
    (terminalMultiple RStar r gT - (1 + lam)) * ((1 + g) / (1 + r)) ^ N

/-- Geometric shadow-price ladder `μ_k = (1 + λ) ((1 + r_0) / (1 + r))^k`. -/
def shadowLadder (r0 r lam : ℝ) (k : ℕ) : ℝ :=
  (1 + lam) * ((1 + r0) / (1 + r)) ^ k

/-- Discrete hoarding horizon `k* = max {k ∈ {0, ..., N} : μ_k > 1}`. -/
noncomputable def kStar (N : ℕ) (r0 r lam : ℝ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun k => 1 < shadowLadder r0 r lam k)).sup id

/-- Headroom knot `H^{(k)} = ∑_{j=1}^k D_j / (1 + r_0)^j` for deficit growth `g > R*`. -/
def headroomKnot (A₀ cBar rho r0 g : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ((cBar * g - rho) * A₀ * (1 + g) ^ j) / (1 + r0) ^ (j + 1)

/-- Present value of unhoarded future period deficits `∑_{t=m+1}^N D_t / (1 + r)^t`. -/
def tailDeficitPV (N : ℕ) (A₀ cBar rho r g : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico m N, ((cBar * g - rho) * A₀ * (1 + g) ^ t) / (1 + r) ^ (t + 1)

/-- Affine envelope piece `Φ_m(b)` for `m = 0, ..., k*` and `Φ_{k*+1}(b)` for `m > k*`. -/
noncomputable def bellmanPiece (N : ℕ) (A₀ cBar rho r0 r lam g : ℝ) (m : ℕ) (b : ℝ) : ℝ :=
  let ks := kStar N r0 r lam
  if m ≤ ks then
    shadowLadder r0 r lam m * (b - headroomKnot A₀ cBar rho r0 g m) -
      (1 + lam) * tailDeficitPV N A₀ cBar rho r g m
  else
    (b - headroomKnot A₀ cBar rho r0 g ks) -
      (1 + lam) * tailDeficitPV N A₀ cBar rho r g ks

/-- Justified zero-headroom P/TBV multiple `v(g) = V_N^*(c̄ A₀, A₀) / (c̄ A₀)`. -/
noncomputable def vGrowth (N : ℕ) (A₀ cBar rho r0 r lam gT g : ℝ) : ℝ :=
  optValue N (cBar * A₀) A₀ cBar rho r0 r lam g gT / (cBar * A₀)

/-- Critical core-return threshold `R_crit = r + λ (r - g_T)` separating bounded from monotone growth. -/
def rCrit (r lam gT : ℝ) : ℝ :=
  r + lam * (r - gT)

/-- Stationary-point auxiliary function `Q(x)` determining the smooth peak in Regime (iii). -/
def smoothPeakQ (N : ℕ) (RStar r lam gT x : ℝ) : ℝ :=
  (N : ℝ) * (terminalMultiple RStar r gT - (1 + lam)) +
    ((1 + lam) * (RStar - r) / (1 + r)) *
      ∑ j ∈ Finset.Ico 1 N, ((N : ℝ) - (j : ℝ)) / x ^ j

/-- Basel III critical average risk weight (CARW) threshold `w̄* = ℓ̄ / c̄`, for one equity numerator that must meet both floors, with total assets standing in for the leverage exposure. -/
def carw (cBar lBar : ℝ) : ℝ :=
  lBar / cBar

/-- Return on required capital `R_req(w̄) = (a_0 + a_1 w̄) / max(c̄ w̄, ℓ̄)` under dual CET1/SLR floors.
This is a stylized shared-capital, total-assets dual floor with affine asset return `a_0 + a_1 w̄`: one equity
numerator must meet a risk-weighted floor `c̄ w̄ L` and an unweighted floor `ℓ̄ L`, and total assets `L` stand in
for the leverage exposure. Positive `L` cancels, so it is not an argument. -/
def returnOnReqCapital (a0 a1 cBar lBar w : ℝ) : ℝ :=
  (a0 + a1 * w) / max (cBar * w) lBar

/-- Admissible self-funding risk-density domain `Ω(g_T) = {w̄ > 0 : R_req(w̄) > g_T}`, with the stylized shared-capital, total-assets dual floor and affine asset return of `returnOnReqCapital`. -/
def selfFundingRiskDomain (a0 a1 cBar lBar gT : ℝ) : Set ℝ :=
  {w : ℝ | 0 < w ∧ gT < returnOnReqCapital a0 a1 cBar lBar w}

/-- Steady-state zero-headroom P/TBV multiple `M_T(w̄) = (R_req(w̄) - g_T) / (r - g_T)`, with the stylized shared-capital, total-assets dual floor and affine asset return of `returnOnReqCapital`. -/
def steadyStateMultiple (a0 a1 cBar lBar r gT w : ℝ) : ℝ :=
  (returnOnReqCapital a0 a1 cBar lBar w - gT) / (r - gT)

/-- True CET1-constrained justified P/TBV multiple at `g = g_T` and `c_0 ≥ c̄`, where opening excess equity is paid out immediately at par. -/
def trueMultiple (cBar r gT c0 RStar : ℝ) : ℝ :=
  1 + (cBar / c0) * ((RStar - r) / (r - gT))

/-- Opening pre-payout ROTCE proxy `ROTCE_0(c_0, R*) = (c̄ R* + r_0 (c_0 - c̄)) / c_0` (credits carry on opening excess capital before immediate payout; not an observed period-average reported return). -/
def reportedRotce (cBar r0 c0 RStar : ℝ) : ℝ :=
  (cBar * RStar + r0 * (c0 - cBar)) / c0

/-- Naive opening-proxy single-stage Gordon P/TBV multiple `M_naive = (ROTCE_0 - g_T) / (r - g_T)`. -/
def naiveMultiple (cBar r0 r gT c0 RStar : ℝ) : ℝ :=
  (reportedRotce cBar r0 c0 RStar - gT) / (r - gT)

/-- Equity-value loss `L(ξ) = V_N^*(K₀, A₀) - V_N^*(K₀ - ξ A₀, A₀)` from an instantaneous charge-off shock `ξ A₀`, with the path of risk-weighted assets held fixed. -/
noncomputable def shockLoss (N : ℕ) (K₀ A₀ cBar rho r0 r lam g gT xi : ℝ) : ℝ :=
  optValue N K₀ A₀ cBar rho r0 r lam g gT -
    optValue N (K₀ - xi * A₀) A₀ cBar rho r0 r lam g gT

/-- Regime-dependent hoarding cap `J = 0` when `g ≤ R*` and `J = H^{(k*)}` when `g > R*`. -/
noncomputable def hoardingCap (N : ℕ) (A₀ cBar rho r0 r lam g : ℝ) : ℝ :=
  if g ≤ rho / cBar then 0
  else headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)

/-- Average charge-off loss amplification ratio `Λ(ξ) = L(ξ) / (ξ A₀)`. -/
noncomputable def avgShockAmplification (N : ℕ) (K₀ A₀ cBar rho r0 r lam g gT xi : ℝ) : ℝ :=
  shockLoss N K₀ A₀ cBar rho r0 r lam g gT xi / (xi * A₀)

/-! ### Compared Declarations (12 compared results: 6 main theorems, 4 propositions, 2 corollaries) -/

/-- Proposition 1 (Headroom Reduction and Positive Homogeneity). -/
theorem headroom_reduction_and_homogeneity {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) :
    (∀ H d e : Fin (N + 1) → ℝ,
      IsRawFeasiblePlan K₀ A₀ cBar rho r0 g
        (fun t => cBar * rwa A₀ g (t : ℕ) + H t) d e ↔
      IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e) ∧
    (∃ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e) ∧
    IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (optValue N K₀ A₀ cBar rho r0 r lam g gT) ∧
    (∀ α : ℝ, 0 < α →
      optValue N (α * K₀) (α * A₀) cBar rho r0 r lam g gT =
        α * optValue N K₀ A₀ cBar rho r0 r lam g gT) ∧
    (0 < K₀ →
      optValue N K₀ A₀ cBar rho r0 r lam g gT / K₀ =
        optValue N (K₀ / A₀) 1 cBar rho r0 r lam g gT / (K₀ / A₀)) := by
  sorry

/-- Proposition 2 (Weak-Duality Shadow-Price Invariant and Complementary Slackness). -/
theorem weak_duality_and_complementary_slackness {N : ℕ}
    {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hr : -1 < r)
    {H d e q : Fin (N + 1) → ℝ}
    (hFeas : IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e) :
    (dualBound K₀ A₀ cBar rho r g gT q - planValue A₀ cBar rho r lam g gT H d e =
      (∑ t : Fin N,
        H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ)) +
      H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) +
      (∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1)) +
      (∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t))) ∧
    (IsDualFeasible r0 r lam q →
      planValue A₀ cBar rho r lam g gT H d e ≤ dualBound K₀ A₀ cBar rho r g gT q ∧
      (planValue A₀ cBar rho r lam g gT H d e = dualBound K₀ A₀ cBar rho r g gT q ↔
        (∀ t : Fin N,
          H t.castSucc / (1 + r) ^ (t : ℕ) *
            (q t.castSucc - (1 + r0) / (1 + r) * q t.succ) = 0) ∧
        H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) = 0 ∧
        (∀ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1) = 0) ∧
        (∀ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t) = 0))) := by
  sorry

/-- Proposition 3 (Self-Funding Regime, `g ≤ R*`). -/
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
  sorry

/-- Theorem 4 (Exact Discrete Hoarding-Horizon Phase Transition, `g > R*`). -/
theorem hoarding_horizon_phase_transition {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g) :
    let b₀ := K₀ - cBar * A₀
    let ks := kStar N r0 r lam
    (ks ≤ N ∧
      1 < shadowLadder r0 r lam ks ∧
      (∀ k ≤ N, 1 < shadowLadder r0 r lam k ↔ k ≤ ks) ∧
      ks = min N (Nat.ceil (Real.log (1 + lam) / Real.log ((1 + r) / (1 + r0))) - 1) ∧
      headroomKnot A₀ cBar rho r0 g 0 = 0 ∧
      StrictMono (headroomKnot A₀ cBar rho r0 g)) ∧
    (b₀ < 0 →
      let Hstar : Fin (N + 1) → ℝ := fun _ => 0
      let dstar : Fin (N + 1) → ℝ := fun _ => 0
      let estar : Fin (N + 1) → ℝ :=
        fun t => if t = 0 then -b₀ else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
      IsFeasiblePlan K₀ A₀ cBar rho r0 g Hstar dstar estar ∧
      planValue A₀ cBar rho r lam g gT Hstar dstar estar =
        optValue N K₀ A₀ cBar rho r0 r lam g gT ∧
      (∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
        planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
        H = Hstar ∧ d = dstar ∧ e = estar)) ∧
    (∀ m : ℕ, m < ks →
      headroomKnot A₀ cBar rho r0 g m ≤ b₀ →
      b₀ < headroomKnot A₀ cBar rho r0 g (m + 1) →
      let Hstar : Fin (N + 1) → ℝ :=
        fun t => if (t : ℕ) ≤ m then
          (1 + r0) ^ (t : ℕ) * (b₀ - headroomKnot A₀ cBar rho r0 g (t : ℕ)) else 0
      let dstar : Fin (N + 1) → ℝ := fun _ => 0
      let estar : Fin (N + 1) → ℝ :=
        fun t =>
          if (t : ℕ) ≤ m then 0
          else if (t : ℕ) = m + 1 then
            (1 + r0) ^ (m + 1) * (headroomKnot A₀ cBar rho r0 g (m + 1) - b₀)
          else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
      IsFeasiblePlan K₀ A₀ cBar rho r0 g Hstar dstar estar ∧
      0 < (1 + r0) ^ (m + 1) * (headroomKnot A₀ cBar rho r0 g (m + 1) - b₀) ∧
      planValue A₀ cBar rho r lam g gT Hstar dstar estar =
        optValue N K₀ A₀ cBar rho r0 r lam g gT ∧
      (∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
        planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
        H = Hstar ∧ d = dstar ∧ e = estar)) ∧
    (headroomKnot A₀ cBar rho r0 g ks ≤ b₀ →
      let Hcap : Fin (N + 1) → ℝ :=
        fun t => if (t : ℕ) ≤ ks then
          (1 + r0) ^ (t : ℕ) * (headroomKnot A₀ cBar rho r0 g ks - headroomKnot A₀ cBar rho r0 g (t : ℕ))
        else 0
      let dcap : Fin (N + 1) → ℝ :=
        fun t => if t = 0 then b₀ - headroomKnot A₀ cBar rho r0 g ks else 0
      let ecap : Fin (N + 1) → ℝ :=
        fun t => if (t : ℕ) ≤ ks then 0 else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
      IsFeasiblePlan K₀ A₀ cBar rho r0 g Hcap dcap ecap ∧
      planValue A₀ cBar rho r lam g gT Hcap dcap ecap =
        optValue N K₀ A₀ cBar rho r0 r lam g gT ∧
      ((b₀ = headroomKnot A₀ cBar rho r0 g ks ∨ ks = N ∨ shadowLadder r0 r lam (ks + 1) < 1) →
        ∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
          planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
          H = Hcap ∧ d = dcap ∧ e = ecap) ∧
      ((headroomKnot A₀ cBar rho r0 g ks < b₀ ∧ ks < N ∧ shadowLadder r0 r lam (ks + 1) = 1) →
        headroomKnot A₀ cBar rho r0 g ks <
          min b₀ (headroomKnot A₀ cBar rho r0 g (ks + 1)) ∧
        ∀ H d e : Fin (N + 1) → ℝ,
          ((IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
            planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT) ↔
            ∃ H₀ : ℝ,
              headroomKnot A₀ cBar rho r0 g ks ≤ H₀ ∧
              H₀ ≤ min b₀ (headroomKnot A₀ cBar rho r0 g (ks + 1)) ∧
              H = (fun t : Fin (N + 1) => if (t : ℕ) ≤ ks then
                (1 + r0) ^ (t : ℕ) * (H₀ - headroomKnot A₀ cBar rho r0 g (t : ℕ)) else 0) ∧
              d = (fun t : Fin (N + 1) => if t = 0 then b₀ - H₀ else 0) ∧
              e = (fun t : Fin (N + 1) =>
                if (t : ℕ) ≤ ks then 0
                else if (t : ℕ) = ks + 1 then
                  (1 + r0) ^ (ks + 1) * (headroomKnot A₀ cBar rho r0 g (ks + 1) - H₀)
                else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ))))) := by
  sorry

/-- Theorem 5 (Exact `(k* + 2)`-Piece Concave Bellman Value Function and Geometric Shadow-Price Ladder). -/
theorem bellman_envelope_and_shadow_ladder {N : ℕ} {A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g) :
    let ks := kStar N r0 r lam
    let V : ℝ → ℝ := fun K => optValue N K A₀ cBar rho r0 r lam g gT
    (∀ K₀ : ℝ,
      V K₀ = coreFranchiseValue N A₀ cBar rho r g gT +
        (Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K₀ - cBar * A₀))) ∧
    Continuous V ∧
    ConcaveOn ℝ Set.univ V ∧
    (shadowLadder r0 r lam 0 = 1 + lam ∧
      (∀ i j : ℕ, i < j → j ≤ ks → shadowLadder r0 r lam j < shadowLadder r0 r lam i) ∧
      1 < shadowLadder r0 r lam ks) ∧
    (∀ K < cBar * A₀,
      V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g 0 (K - cBar * A₀) ∧
      HasDerivAt V (1 + lam) K) ∧
    (∀ m : ℕ, m < ks →
      ∀ K : ℝ, cBar * A₀ + headroomKnot A₀ cBar rho r0 g m < K →
        K < cBar * A₀ + headroomKnot A₀ cBar rho r0 g (m + 1) →
        V K = coreFranchiseValue N A₀ cBar rho r g gT +
          bellmanPiece N A₀ cBar rho r0 r lam g (m + 1) (K - cBar * A₀) ∧
        HasDerivAt V (shadowLadder r0 r lam (m + 1)) K) ∧
    (∀ K > cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks,
      V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (ks + 1) (K - cBar * A₀) ∧
      HasDerivAt V 1 K) ∧
    (∀ m : ℕ, m ≤ ks →
      let knot := cBar * A₀ + headroomKnot A₀ cBar rho r0 g m
      let sL := shadowLadder r0 r lam m
      let sR := if m < ks then shadowLadder r0 r lam (m + 1) else 1
      HasDerivWithinAt V sL (Set.Iic knot) knot ∧
      HasDerivWithinAt V sR (Set.Ici knot) knot ∧
      sR < sL ∧
      ¬ DifferentiableAt ℝ V knot) := by
  sorry

/-- Corollary 6 (Monotonicity of Hoarding Horizon and Strict Above-Par Shadow Premium). -/
theorem hoarding_horizon_monotonicity_and_shadow_premium :
    (∀ N : ℕ, ∀ r0 r lam₁ lam₂ : ℝ,
      0 ≤ r0 → r0 < r → 0 < lam₁ → lam₁ ≤ lam₂ →
      kStar N r0 r lam₁ ≤ kStar N r0 r lam₂) ∧
    (∀ N : ℕ, ∀ r0₁ r0₂ r lam : ℝ,
      0 < lam → 0 ≤ r0₁ → r0₁ ≤ r0₂ → r0₂ < r →
      kStar N r0₁ r lam ≤ kStar N r0₂ r lam) ∧
    (∀ N₁ N₂ : ℕ, ∀ r0 r lam : ℝ,
      1 ≤ N₁ → N₁ ≤ N₂ → 0 ≤ r0 → r0 < r → 0 < lam →
      kStar N₁ r0 r lam ≤ kStar N₂ r0 r lam) ∧
    (∀ N : ℕ, ∀ r0 r₁ r₂ lam : ℝ,
      0 < lam → 0 ≤ r0 → r0 < r₁ → r₁ ≤ r₂ →
      kStar N r0 r₂ lam ≤ kStar N r0 r₁ lam) ∧
    (∀ N : ℕ, ∀ r0 r lam : ℝ,
      1 ≤ N → 0 ≤ r0 → r0 < r → 0 < lam →
      (1 ≤ kStar N r0 r lam ↔ 1 < (1 + lam) * ((1 + r0) / (1 + r))) ∧
      (1 < (1 + lam) * ((1 + r0) / (1 + r)) ↔ (r - r0) / (1 + r0) < lam)) ∧
    (∀ (N : ℕ) (A₀ cBar rho r0 r lam g gT : ℝ),
      ValidOperatingParams N A₀ cBar rho r0 r lam g gT →
      rho / cBar < g →
      1 ≤ kStar N r0 r lam →
      let ks := kStar N r0 r lam
      let V : ℝ → ℝ := fun K => optValue N K A₀ cBar rho r0 r lam g gT
      (∀ K : ℝ, cBar * A₀ < K → K < cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks →
        (∀ m : ℕ, 1 ≤ m → m < ks → K ≠ cBar * A₀ + headroomKnot A₀ cBar rho r0 g m) →
        ∃ s : ℝ, HasDerivAt V s K ∧ 1 < shadowLadder r0 r lam ks ∧ shadowLadder r0 r lam ks ≤ s) ∧
      (∀ m : ℕ, 1 ≤ m → m < ks →
        let knot := cBar * A₀ + headroomKnot A₀ cBar rho r0 g m
        HasDerivWithinAt V (shadowLadder r0 r lam m) (Set.Iic knot) knot ∧
        HasDerivWithinAt V (shadowLadder r0 r lam (m + 1)) (Set.Ici knot) knot ∧
        1 < shadowLadder r0 r lam m ∧ 1 < shadowLadder r0 r lam (m + 1)) ∧
      (HasDerivWithinAt V (shadowLadder r0 r lam ks)
          (Set.Iic (cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks))
          (cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks) ∧
        1 < shadowLadder r0 r lam ks) ∧
      (HasDerivWithinAt V (shadowLadder r0 r lam 1) (Set.Ici (cBar * A₀)) (cBar * A₀) ∧
        1 < shadowLadder r0 r lam 1)) := by
  sorry

/-- Theorem 7 (Exact Growth-Kink Slope Discontinuity at `g = R*`). -/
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
  sorry

/-- Theorem 8 (Exact 4-Regime Growth-Kink Phase Diagram). -/
theorem growth_kink_four_regime_phase_diagram {N : ℕ} {A₀ cBar rho r0 r lam gT : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar) (hrho : 0 < rho)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hgTlo : -1 < gT) (hgT : gT < min r (rho / cBar)) :
    let RStar := rho / cBar
    let Rc := rCrit r lam gT
    let v := vGrowth N A₀ cBar rho r0 r lam gT
    (r < Rc ∧ (terminalMultiple RStar r gT < 1 + lam ↔ RStar < Rc)) ∧
    (2 ≤ N →
      (RStar < r → StrictAntiOn v (Set.Ioi (-1)) ∧ Filter.Tendsto v Filter.atTop Filter.atBot) ∧
      (RStar = r →
        (∀ g ∈ Set.Ioc (-1) r, v g = 1) ∧
        (∀ g ≥ r, v g = 1 + lam * (1 - ((1 + g) / (1 + r)) ^ N)) ∧
        StrictAntiOn v (Set.Ici r) ∧
        Filter.Tendsto v Filter.atTop Filter.atBot) ∧
      (r < RStar → RStar < Rc → deriv (vPlus N RStar r lam gT) RStar ≤ 0 →
        StrictMonoOn v (Set.Ioc (-1) RStar) ∧
        StrictAntiOn v (Set.Ici RStar) ∧
        Filter.Tendsto v Filter.atTop Filter.atBot ∧
        (∀ g > -1, g ≠ RStar → v g < v RStar) ∧
        ¬ DifferentiableAt ℝ v RStar) ∧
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
      (Rc ≤ RStar →
        StrictMonoOn v (Set.Ioi (-1)) ∧
        Filter.Tendsto v Filter.atTop Filter.atTop) ∧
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
  sorry

/-- Theorem 9 (Two-Branch Reverse P/TBV Non-Injectivity). -/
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
      (∀ P : ℝ,
        (v gPeak < P → {g : ℝ | -1 < g ∧ v g = P} = ∅) ∧
        (P = v gPeak → {g : ℝ | -1 < g ∧ v g = P} = {gPeak}) ∧
        (vMinMinus < P → P < v gPeak →
          ∃ g₁ g₂ : ℝ, -1 < g₁ ∧ g₁ < gPeak ∧ gPeak < g₂ ∧
            {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂}) ∧
        (P ≤ vMinMinus →
          ∃ g₂ : ℝ, gPeak < g₂ ∧ {g : ℝ | -1 < g ∧ v g = P} = {g₂})) ∧
      (gPeak = RStar → ∀ P : ℝ, vMinMinus < P → P < v RStar →
        ∃ g₁ g₂ : ℝ, -1 < g₁ ∧ g₁ < RStar ∧ RStar < g₂ ∧
          {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂}) ∧
      (RStar < gPeak →
        (∀ P : ℝ, vMinMinus < P → P ≤ v RStar →
          ∃ g₁ g₂ : ℝ, -1 < g₁ ∧ g₁ ≤ RStar ∧ gPeak < g₂ ∧
            {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂}) ∧
        (∀ P : ℝ, v RStar < P → P < v gPeak →
          ∃ g₁ g₂ : ℝ, RStar < g₁ ∧ g₁ < gPeak ∧ gPeak < g₂ ∧
            {g : ℝ | -1 < g ∧ v g = P} = {g₁, g₂})) ∧
      (vMinMinus < v 0 ∧ v 0 < v gPeak ∧
        ∀ P : ℝ, v 0 ≤ P → P < v gPeak →
          ∃ g₁ g₂ : ℝ, 0 ≤ g₁ ∧ g₁ < gPeak ∧ gPeak < g₂ ∧
            {g : ℝ | 0 ≤ g ∧ v g = P} = {g₁, g₂}) := by
  sorry

/-- Proposition 10 (Dual-Constraint CET1 vs. Leverage Ratio Risk-Density Valuation Kink), under the stylized
shared-capital, total-assets dual floor `max(c̄ w̄, ℓ̄) L` and affine asset return `a_0 + a_1 w̄`. -/
theorem dual_constraint_risk_density_valuation_kink
    {L a0 a1 cBar lBar : ℝ}
    (hL : 0 < L) (hc : 0 < cBar) (hl : 0 < lBar) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    let wStar := carw cBar lBar
    let Rreq := returnOnReqCapital a0 a1 cBar lBar
    (∀ w > 0, ((a0 + a1 * w) * L) / (max (cBar * w) lBar * L) = Rreq w) ∧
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
    Rreq wStar = a0 / lBar + a1 / cBar ∧
    (∀ w > 0, w ≠ wStar → Rreq w < Rreq wStar) ∧
    Filter.Tendsto Rreq (nhdsWithin 0 (Set.Ioi 0)) (nhds (a0 / lBar)) ∧
    Filter.Tendsto Rreq Filter.atTop (nhds (a1 / cBar)) ∧
    ((-a0 / (cBar * wStar ^ 2)) - (a1 / lBar) = -(a0 * cBar + a1 * lBar) / lBar ^ 2 ∧
      -(a0 * cBar + a1 * lBar) / lBar ^ 2 = -Rreq wStar / wStar ∧
      -Rreq wStar / wStar < 0) ∧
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
  sorry

/-- Theorem 11 (Exact Opening-Proxy ROTCE Valuation Distortion and Ranking-Inversion Cone). -/
theorem rotce_distortion_and_ranking_inversion_cone
    {N : ℕ} {A₀ cBar r0 r lam gT : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A₀) (hc : 0 < cBar)
    (hr : 0 < r) (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam)
    (hgTlo : -1 < gT) (hgTr : gT < r) :
    (∀ c0 RStar : ℝ, cBar ≤ c0 → max 0 gT < RStar →
      optValue N (c0 * A₀) A₀ cBar (cBar * RStar) r0 r lam gT gT / (c0 * A₀) =
        trueMultiple cBar r gT c0 RStar ∧
      trueMultiple cBar r gT c0 RStar - naiveMultiple cBar r0 r gT c0 RStar =
        ((c0 - cBar) / c0) * ((r - r0) / (r - gT)) ∧
      (naiveMultiple cBar r0 r gT c0 RStar < trueMultiple cBar r gT c0 RStar ↔ cBar < c0) ∧
      (trueMultiple cBar r gT c0 RStar = naiveMultiple cBar r0 r gT c0 RStar ↔ c0 = cBar)) ∧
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
  sorry

/-- Corollary 12 (Charge-Off Shock Amplification and Buffer Cliff), with the path of risk-weighted assets held fixed. -/
theorem charge_off_shock_amplification {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) :
    let L := shockLoss N K₀ A₀ cBar rho r0 r lam g gT
    let J := hoardingCap N A₀ cBar rho r0 r lam g
    let Λ := avgShockAmplification N K₀ A₀ cBar rho r0 r lam g gT
    let c₀ := K₀ / A₀
    let h₀ := c₀ - cBar
    (ContinuousOn L (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) L ∧
      StrictMonoOn L (Set.Ici 0) ∧
      L 0 = 0) ∧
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
    (MonotoneOn Λ (Set.Ioi 0) ∧
      (∀ xi > 0,
        1 ≤ Λ xi ∧ Λ xi ≤ 1 + lam ∧
        (Λ xi = 1 ↔ cBar + J / A₀ ≤ c₀ - xi) ∧
        (Λ xi = 1 + lam ↔ c₀ ≤ cBar) ∧
        (rho / cBar < g → 1 ≤ kStar N r0 r lam →
          0 ≤ h₀ - xi → h₀ - xi < J / A₀ →
          1 < Λ xi ∧ cBar ≤ c₀ - xi))) := by
  sorry

end CapitalConstrainedBankPbv

end
