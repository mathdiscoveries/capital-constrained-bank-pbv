/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions (`CapitalConstrainedBankPbv.Defs`)

Deterministic finite-horizon fundamental equity valuation model for a CET1-regulated bank
with asymmetric external equity issuance friction, exact geometric shadow-price ladder,
discrete hoarding horizon, Bellman min-affine envelope, zero-headroom growth-kink multiple,
dual CET1/leverage-ratio risk-density return function, opening-proxy ROTCE multiples, and
charge-off shock amplification metrics.

Definitions in this file match `Challenge.lean` verbatim.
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

end CapitalConstrainedBankPbv

end
