/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.HeadroomAndHoarding
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman Min-Affine Envelope, Piece Count, and Hoarding-Horizon Monotonicity (`CapitalConstrainedBankPbv.BellmanAndMonotonicity`)

Proves:
- Theorem 5 (`bellman_envelope_and_shadow_ladder`): exact min-affine envelope
  `V_N^*(K₀, A₀) = V_core + min_{m ∈ {0, ..., k*+1}} Φ_m(K₀ - c̄ A₀)`, continuity, concavity,
  exact `k* + 2` maximal affine pieces with `k* + 1` strict slope kinks, and strictly decreasing
  geometric shadow-price slope ladder `1 + λ = μ_0 > μ_1 > ... > μ_{k*} > 1`.
- Corollary 6 (`hoarding_horizon_monotonicity_and_shadow_premium`): comparative statics of `k*` in
  `(λ, r_0, r, N)`, exact threshold `k* ≥ 1 ↔ λ > (r - r_0) / (1 + r_0)`, and strictly above-par
  marginal valuation (`> 1`) of every dollar of CET1 headroom below `H^{(k*)}` despite `r_0 < r`.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-! ### 1. Min-affine envelope representation and global properties (Theorem 5) -/

/-- Exact min-affine envelope `V_N^*(K₀, A₀) = V_core + min_{0 ≤ m ≤ k*+1} Φ_m(K₀ - c̄ A₀)`. -/
theorem optValue_eq_bellman_envelope {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g) :
    optValue N K₀ A₀ cBar rho r0 r lam g gT =
      coreFranchiseValue N A₀ cBar rho r g gT +
        (Finset.range (kStar N r0 r lam + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K₀ - cBar * A₀)) := by
  have hP0 := hP
  rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  set ks := kStar N r0 r lam
  set b₀ := K₀ - cBar * A₀
  have hUpper : ∀ m : ℕ,
      optValue N K₀ A₀ cBar rho r0 r lam g gT ≤
        coreFranchiseValue N A₀ cBar rho r g gT +
          bellmanPiece N A₀ cBar rho r0 r lam g m b₀ := by
    intro m
    rcases (optValue_isGreatest (K₀ := K₀) hP0).1 with ⟨H, d, e, hFeas, hEq⟩
    have hDual := hoardingDual_feasible (N := N) hr0 hr0r hlam m
    have hWeak := ((weak_duality_and_complementary_slackness (r := r) (gT := gT) (by linarith) hFeas).2 hDual).1
    rw [hoardingDual_bound_eq hr0 hr m] at hWeak
    linarith
  apply le_antisymm
  · have hLeInf :
        optValue N K₀ A₀ cBar rho r0 r lam g gT - coreFranchiseValue N A₀ cBar rho r g gT ≤
          (Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
            (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m b₀) := by
      refine Finset.le_inf' _ _ fun m _ => ?_
      linarith [hUpper m]
    linarith
  · by_cases hneg : b₀ < 0
    · have hEq := (hoarding_deficit_case hP0 hgR hneg).2.2.1
      have hMem : 0 ∈ Finset.range (ks + 2) := Finset.mem_range.mpr (by omega)
      have hInf := Finset.inf'_le (f := fun m => bellmanPiece N A₀ cBar rho r0 r lam g m b₀) hMem
      linarith
    · by_cases hcap : headroomKnot A₀ cBar rho r0 g ks ≤ b₀
      · have hEq := (hoarding_capped_case hP0 hgR hcap).2.2.1
        have hMem : ks + 1 ∈ Finset.range (ks + 2) := Finset.mem_range.mpr (by omega)
        have hInf := Finset.inf'_le (f := fun m => bellmanPiece N A₀ cBar rho r0 r lam g m b₀) hMem
        linarith
      · obtain ⟨m, hm, h1, h2⟩ := exists_knot_interval (not_lt.mp hneg) (not_le.mp hcap)
        have hEq := (hoarding_partial_case hP0 hgR hm h1 h2.le).2.2.1
        have hMem : m + 1 ∈ Finset.range (ks + 2) := Finset.mem_range.mpr (by omega)
        have hInf := Finset.inf'_le (f := fun m => bellmanPiece N A₀ cBar rho r0 r lam g m b₀) hMem
        linarith

private lemma continuous_bellmanPiece (N : ℕ) (A₀ cBar rho r0 r lam g : ℝ) (m : ℕ) :
    Continuous (fun K : ℝ => bellmanPiece N A₀ cBar rho r0 r lam g m (K - cBar * A₀)) := by
  unfold bellmanPiece
  dsimp only
  split_ifs
  · exact ((continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)).sub
      continuous_const)
  · exact (((continuous_id.sub continuous_const).sub continuous_const).sub continuous_const)

private lemma bellmanPiece_affine_comb (N : ℕ) (A₀ cBar rho r0 r lam g : ℝ) (m : ℕ)
    (x y a b : ℝ) (hab : a + b = 1) :
    bellmanPiece N A₀ cBar rho r0 r lam g m (a * x + b * y - cBar * A₀) =
      a * bellmanPiece N A₀ cBar rho r0 r lam g m (x - cBar * A₀) +
      b * bellmanPiece N A₀ cBar rho r0 r lam g m (y - cBar * A₀) := by
  unfold bellmanPiece
  dsimp only
  split_ifs
  · have h1 : a * x + b * y - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m =
        a * (x - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) +
        b * (y - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) := by
      have : (a + b) * (cBar * A₀ + headroomKnot A₀ cBar rho r0 g m) =
          cBar * A₀ + headroomKnot A₀ cBar rho r0 g m := by rw [hab, one_mul]
      linarith
    have h2 : (1 + lam) * tailDeficitPV N A₀ cBar rho r g m =
        a * ((1 + lam) * tailDeficitPV N A₀ cBar rho r g m) +
        b * ((1 + lam) * tailDeficitPV N A₀ cBar rho r g m) := by
      calc (1 + lam) * tailDeficitPV N A₀ cBar rho r g m
          = (a + b) * ((1 + lam) * tailDeficitPV N A₀ cBar rho r g m) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [h1]; linarith
  · have h1 : a * x + b * y - cBar * A₀ - headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam) =
        a * (x - cBar * A₀ - headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) +
        b * (y - cBar * A₀ - headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) := by
      have : (a + b) * (cBar * A₀ + headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) =
          cBar * A₀ + headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam) := by rw [hab, one_mul]
      linarith
    have h2 : (1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam) =
        a * ((1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam)) +
        b * ((1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam)) := by
      calc (1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam)
          = (a + b) * ((1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam)) := by
            rw [hab, one_mul]
        _ = _ := by ring
    rw [h1]; linarith

private lemma hasDerivAt_bellmanPiece_le (N : ℕ) (A₀ cBar rho r0 r lam g : ℝ) {gT : ℝ}
    {m : ℕ} (hm : m ≤ kStar N r0 r lam) (K : ℝ) :
    HasDerivAt
      (fun K' => coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g m (K' - cBar * A₀))
      (shadowLadder r0 r lam m) K := by
  have hFun :
      (fun K' => coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g m (K' - cBar * A₀)) =
      (fun K' => coreFranchiseValue N A₀ cBar rho r g gT +
        (shadowLadder r0 r lam m * (K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) -
          (1 + lam) * tailDeficitPV N A₀ cBar rho r g m)) := by
    funext K'; unfold bellmanPiece; simp [hm]
  rw [hFun]
  have h1 : HasDerivAt (fun K' => K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g m) 1 K :=
    ((hasDerivAt_id K).sub_const _).sub_const _
  have h2 := (h1.const_mul (shadowLadder r0 r lam m)).sub_const
    ((1 + lam) * tailDeficitPV N A₀ cBar rho r g m)
  simpa using h2.const_add (coreFranchiseValue N A₀ cBar rho r g gT)

private lemma hasDerivAt_bellmanPiece_cap (N : ℕ) (A₀ cBar rho r0 r lam g gT : ℝ) (K : ℝ) :
    HasDerivAt
      (fun K' => coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (kStar N r0 r lam + 1) (K' - cBar * A₀))
      1 K := by
  have hnot : ¬ kStar N r0 r lam + 1 ≤ kStar N r0 r lam := by omega
  have hFun :
      (fun K' => coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (kStar N r0 r lam + 1) (K' - cBar * A₀)) =
      (fun K' => coreFranchiseValue N A₀ cBar rho r g gT +
        ((K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) -
          (1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam))) := by
    funext K'; unfold bellmanPiece; simp [hnot]
  rw [hFun]
  have h1 : HasDerivAt
      (fun K' => K' - cBar * A₀ - headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) 1 K :=
    ((hasDerivAt_id K).sub_const _).sub_const _
  have h2 := h1.sub_const ((1 + lam) * tailDeficitPV N A₀ cBar rho r g (kStar N r0 r lam))
  simpa using h2.const_add (coreFranchiseValue N A₀ cBar rho r g gT)

/-- Distinct left and right derivatives at a point imply non-differentiability at that point. -/
lemma not_differentiableAt_of_left_right_deriv_ne {f : ℝ → ℝ} {x sL sR : ℝ}
    (hL : HasDerivWithinAt f sL (Set.Iic x) x)
    (hR : HasDerivWithinAt f sR (Set.Ici x) x)
    (hne : sL ≠ sR) :
    ¬ DifferentiableAt ℝ f x := by
  intro hDiff
  have hEqL : sL = deriv f x :=
    UniqueDiffWithinAt.eq_deriv (Set.Iic x) (uniqueDiffWithinAt_Iic x) hL
      hDiff.hasDerivAt.hasDerivWithinAt
  have hEqR : sR = deriv f x :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici x) (uniqueDiffWithinAt_Ici x) hR
      hDiff.hasDerivAt.hasDerivWithinAt
  exact hne (hEqL.trans hEqR.symm)

/-- Theorem 5 (Exact `(k* + 2)`-Piece Concave Bellman Value Function and Geometric Shadow-Price Ladder):
under `g > R*`:
1. `V_N^*(K₀, A₀) = V_core + min_{m ∈ {0, ..., k*+1}} Φ_m(K₀ - c̄ A₀)` for every `K₀ ∈ ℝ`.
2. `K₀ ↦ V_N^*(K₀, A₀)` is continuous and concave on `ℝ`.
3. The shadow-price slopes `1 + λ = μ_0 > μ_1 > ... > μ_{k*} > 1` are strictly decreasing.
4. `V_N^*` agrees with `V_core + Φ_0` on `(-∞, c̄ A₀)`, with `V_core + Φ_{m+1}` on each
   `(c̄ A₀ + H^{(m)}, c̄ A₀ + H^{(m+1)})` (`m < k*`), and with `V_core + Φ_{k*+1}` on
   `(c̄ A₀ + H^{(k*)}, ∞)`, with exact derivatives `1 + λ`, `μ_{m+1}`, and `1`.
5. At each of the `k* + 1` strictly increasing knots `c̄ A₀ + H^{(m)}` (`m ≤ k*`), the left slope
   `μ_m` strictly exceeds the right slope (`μ_{m+1}` for `m < k*`, `1` for `m = k*`), so `V_N^*`
   is non-differentiable at every knot (yielding exact `k* + 2` maximal affine segments). -/
theorem bellman_envelope_and_shadow_ladder {N : ℕ} {A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g) :
    let ks := kStar N r0 r lam
    let V : ℝ → ℝ := fun K => optValue N K A₀ cBar rho r0 r lam g gT
    -- (1) Min-affine envelope
    (∀ K₀ : ℝ,
      V K₀ = coreFranchiseValue N A₀ cBar rho r g gT +
        (Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K₀ - cBar * A₀))) ∧
    -- (2) Global continuity and concavity
    Continuous V ∧
    ConcaveOn ℝ Set.univ V ∧
    -- (3) Strictly decreasing slope ladder
    (shadowLadder r0 r lam 0 = 1 + lam ∧
      (∀ i j : ℕ, i < j → j ≤ ks → shadowLadder r0 r lam j < shadowLadder r0 r lam i) ∧
      1 < shadowLadder r0 r lam ks) ∧
    -- (4) Exact segment formulas and interior derivatives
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
    -- (5) Exact k* + 1 strict slope kinks and non-differentiability at every knot
    (∀ m : ℕ, m ≤ ks →
      let knot := cBar * A₀ + headroomKnot A₀ cBar rho r0 g m
      let sL := shadowLadder r0 r lam m
      let sR := if m < ks then shadowLadder r0 r lam (m + 1) else 1
      HasDerivWithinAt V sL (Set.Iic knot) knot ∧
      HasDerivWithinAt V sR (Set.Ici knot) knot ∧
      sR < sL ∧
      ¬ DifferentiableAt ℝ V knot) := by
  have hP0 := hP
  rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  set ks := kStar N r0 r lam
  set V : ℝ → ℝ := fun K => optValue N K A₀ cBar rho r0 r lam g gT
  have hEnv : ∀ K₀ : ℝ,
      V K₀ = coreFranchiseValue N A₀ cBar rho r g gT +
        (Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K₀ - cBar * A₀)) :=
    fun K₀ => optValue_eq_bellman_envelope (K₀ := K₀) hP0 hgR
  have hCont : Continuous V := by
    have hEq : V = fun K => coreFranchiseValue N A₀ cBar rho r g gT +
        (Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (K - cBar * A₀)) :=
      funext hEnv
    rw [hEq]
    exact continuous_const.add
      (Continuous.finset_inf'_apply ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun m _ =>
        continuous_bellmanPiece N A₀ cBar rho r0 r lam g m)
  have hConc : ConcaveOn ℝ Set.univ V := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    rw [hEnv x, hEnv y, hEnv (a * x + b * y)]
    set Vc := coreFranchiseValue N A₀ cBar rho r g gT
    have hVc : a * Vc + b * Vc = Vc := by
      calc a * Vc + b * Vc = (a + b) * Vc := by ring
        _ = Vc := by rw [hab, one_mul]
    have hInfLe :
        a * ((Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (x - cBar * A₀))) +
        b * ((Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (y - cBar * A₀))) ≤
        (Finset.range (ks + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun m => bellmanPiece N A₀ cBar rho r0 r lam g m (a * x + b * y - cBar * A₀)) := by
      refine Finset.le_inf' _ _ fun m hm => ?_
      have hx := Finset.inf'_le (f := fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (x - cBar * A₀)) hm
      have hy := Finset.inf'_le (f := fun i => bellmanPiece N A₀ cBar rho r0 r lam g i (y - cBar * A₀)) hm
      rw [bellmanPiece_affine_comb N A₀ cBar rho r0 r lam g m x y a b hab]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    linarith
  have hLadder :
      shadowLadder r0 r lam 0 = 1 + lam ∧
      (∀ i j : ℕ, i < j → j ≤ ks → shadowLadder r0 r lam j < shadowLadder r0 r lam i) ∧
      1 < shadowLadder r0 r lam ks :=
    ⟨shadowLadder_zero r0 r lam,
      fun _ _ hij _ => shadowLadder_strictAnti hr0 hr0r hlam hij,
      one_lt_shadowLadder_kStar N hlam⟩
  have hSeg0 : ∀ K < cBar * A₀,
      V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g 0 (K - cBar * A₀) ∧
      HasDerivAt V (1 + lam) K := by
    intro K hK
    have hVal : V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g 0 (K - cBar * A₀) :=
      (hoarding_deficit_case (K₀ := K) hP0 hgR (by linarith)).2.2.1
    refine ⟨hVal, ?_⟩
    have hD := hasDerivAt_bellmanPiece_le (gT := gT) N A₀ cBar rho r0 r lam g (Nat.zero_le ks) K
    rw [shadowLadder_zero] at hD
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hK] with K' hK'
    exact (hoarding_deficit_case (K₀ := K') hP0 hgR (by linarith)).2.2.1
  have hSegMid : ∀ m : ℕ, m < ks →
      ∀ K : ℝ, cBar * A₀ + headroomKnot A₀ cBar rho r0 g m < K →
        K < cBar * A₀ + headroomKnot A₀ cBar rho r0 g (m + 1) →
        V K = coreFranchiseValue N A₀ cBar rho r g gT +
          bellmanPiece N A₀ cBar rho r0 r lam g (m + 1) (K - cBar * A₀) ∧
        HasDerivAt V (shadowLadder r0 r lam (m + 1)) K := by
    intro m hm K hlo hhi
    have hVal : V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (m + 1) (K - cBar * A₀) :=
      (hoarding_partial_case (K₀ := K) hP0 hgR hm (by linarith) (by linarith)).2.2.1
    refine ⟨hVal, ?_⟩
    have hD := hasDerivAt_bellmanPiece_le (gT := gT) N A₀ cBar rho r0 r lam g (Nat.succ_le_of_lt hm) K
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hlo hhi] with K' ⟨h1, h2⟩
    exact (hoarding_partial_case (K₀ := K') hP0 hgR hm (by linarith) (by linarith)).2.2.1
  have hSegCap : ∀ K > cBar * A₀ + headroomKnot A₀ cBar rho r0 g ks,
      V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (ks + 1) (K - cBar * A₀) ∧
      HasDerivAt V 1 K := by
    intro K hK
    have hVal : V K = coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (ks + 1) (K - cBar * A₀) :=
      (hoarding_capped_case (K₀ := K) hP0 hgR (by linarith)).2.2.1
    refine ⟨hVal, ?_⟩
    have hD := hasDerivAt_bellmanPiece_cap N A₀ cBar rho r0 r lam g gT K
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hK] with K' hK'
    exact (hoarding_capped_case (K₀ := K') hP0 hgR (by linarith)).2.2.1
  have hKinks : ∀ m : ℕ, m ≤ ks →
      let knot := cBar * A₀ + headroomKnot A₀ cBar rho r0 g m
      let sL := shadowLadder r0 r lam m
      let sR := if m < ks then shadowLadder r0 r lam (m + 1) else 1
      HasDerivWithinAt V sL (Set.Iic knot) knot ∧
      HasDerivWithinAt V sR (Set.Ici knot) knot ∧
      sR < sL ∧
      ¬ DifferentiableAt ℝ V knot := by
    intro m hm
    set knot := cBar * A₀ + headroomKnot A₀ cBar rho r0 g m
    set sL := shadowLadder r0 r lam m
    set sR := if m < ks then shadowLadder r0 r lam (m + 1) else 1
    have hKnotStrict := headroomKnot_strictMono hA hc hr0 hg hgR
    -- Left derivative on Set.Iic knot
    have hLeft : HasDerivWithinAt V sL (Set.Iic knot) knot := by
      have hD := (hasDerivAt_bellmanPiece_le (gT := gT) N A₀ cBar rho r0 r lam g hm knot).hasDerivWithinAt
        (s := Set.Iic knot)
      cases m with
      | zero =>
          have hKnotEq : knot = cBar * A₀ := by simp [knot, headroomKnot_zero]
          have hAt0 : V (cBar * A₀) = coreFranchiseValue N A₀ cBar rho r g gT +
              bellmanPiece N A₀ cBar rho r0 r lam g 0 (cBar * A₀ - cBar * A₀) := by
            dsimp only [V]
            by_cases hks0 : ks = 0
            · have hks0' : kStar N r0 r lam = 0 := hks0
              have hCap := (hoarding_capped_case (K₀ := cBar * A₀) hP0 hgR
                (by rw [hks0', headroomKnot_zero]; linarith)).2.2.1
              rw [hCap]
              have hAdj := bellmanPiece_eq_cap_at_kStar (N := N) A₀ cBar rho r0 r lam g
              rw [hks0', headroomKnot_zero] at hAdj
              simp only [sub_self]
              rw [hks0', hAdj]
            · have h0lt : 0 < kStar N r0 r lam := Nat.pos_of_ne_zero hks0
              have hPart := (hoarding_partial_case (K₀ := cBar * A₀) hP0 hgR h0lt
                (by rw [headroomKnot_zero]; linarith)
                (by linarith [headroomKnot_nonneg hA hc hr0 hg hgR 1])).2.2.1
              rw [hPart]
              have hAdj := bellmanPiece_eq_adjacent (N := N) (A₀ := A₀) (cBar := cBar)
                (rho := rho) (r0 := r0) (r := r) (lam := lam) (g := g) hr0 hr h0lt
              rw [headroomKnot_zero] at hAdj
              simp only [sub_self]
              rw [← hAdj]
          refine hD.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with K' hK'
            change K' ≤ knot at hK'
            rw [hKnotEq] at hK'
            by_cases hEq : K' = cBar * A₀
            · subst hEq; exact hAt0
            · exact (hoarding_deficit_case (K₀ := K') hP0 hgR (by linarith [lt_of_le_of_ne hK' hEq])).2.2.1
          · rw [hKnotEq]; exact hAt0
      | succ m' =>
          have hm'lt : m' < ks := Nat.lt_of_succ_le hm
          have hPrevLt : cBar * A₀ + headroomKnot A₀ cBar rho r0 g m' < knot := by
            dsimp [knot]; linarith [hKnotStrict (Nat.lt_succ_self m')]
          have hMemNhds : Set.Ioc (cBar * A₀ + headroomKnot A₀ cBar rho r0 g m') knot ∈
              nhdsWithin knot (Set.Iic knot) :=
            Ioc_mem_nhdsLE hPrevLt
          refine hD.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hMemNhds] with K' ⟨h1, h2⟩
            exact (hoarding_partial_case (K₀ := K') hP0 hgR hm'lt (by linarith) (by linarith)).2.2.1
          · exact (hoarding_partial_case (K₀ := knot) hP0 hgR hm'lt
              (by linarith [hPrevLt]) (by dsimp [knot]; linarith)).2.2.1
    -- Right derivative on Set.Ici knot
    have hRight : HasDerivWithinAt V sR (Set.Ici knot) knot := by
      by_cases hmlt : m < ks
      · have hsR : sR = shadowLadder r0 r lam (m + 1) := by simp [sR, hmlt]
        rw [hsR]
        have hNextGt : knot < cBar * A₀ + headroomKnot A₀ cBar rho r0 g (m + 1) := by
          dsimp [knot]; linarith [hKnotStrict (Nat.lt_succ_self m)]
        have hD := (hasDerivAt_bellmanPiece_le (gT := gT) N A₀ cBar rho r0 r lam g
          (Nat.succ_le_of_lt hmlt) knot).hasDerivWithinAt (s := Set.Ici knot)
        have hMemNhds : Set.Ico knot (cBar * A₀ + headroomKnot A₀ cBar rho r0 g (m + 1)) ∈
            nhdsWithin knot (Set.Ici knot) :=
          Ico_mem_nhdsGE hNextGt
        refine hD.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hMemNhds] with K' ⟨h1, h2⟩
          exact (hoarding_partial_case (K₀ := K') hP0 hgR hmlt (by linarith) (by linarith)).2.2.1
        · exact (hoarding_partial_case (K₀ := knot) hP0 hgR hmlt
            (by dsimp [knot]; linarith) (by linarith [hNextGt])).2.2.1
      · have hmEq : m = kStar N r0 r lam := le_antisymm hm (not_lt.mp hmlt)
        have hsR : sR = 1 := by simp [sR, hmlt]
        rw [hsR]
        have hD := (hasDerivAt_bellmanPiece_cap N A₀ cBar rho r0 r lam g gT knot).hasDerivWithinAt
          (s := Set.Ici knot)
        refine hD.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with K' hK'
          change knot ≤ K' at hK'
          exact (hoarding_capped_case (K₀ := K') hP0 hgR (by dsimp [knot] at hK'; rw [hmEq] at hK'; linarith)).2.2.1
        · exact (hoarding_capped_case (K₀ := knot) hP0 hgR (by dsimp [knot]; rw [hmEq]; linarith)).2.2.1
    have hStrict : sR < sL := by
      dsimp only [sR, sL]
      split_ifs with hmlt
      · exact shadowLadder_strictAnti hr0 hr0r hlam (Nat.lt_succ_self m)
      · have hmEq : m = ks := le_antisymm hm (not_lt.mp hmlt)
        rw [hmEq]
        exact one_lt_shadowLadder_kStar N hlam
    exact ⟨hLeft, hRight, hStrict,
      not_differentiableAt_of_left_right_deriv_ne hLeft hRight (ne_of_gt hStrict)⟩
  exact ⟨hEnv, hCont, hConc, hLadder, hSeg0, hSegMid, hSegCap, hKinks⟩

/-! ### 2. Monotonicity of `k*` and strictly above-par shadow premium (Corollary 6) -/

/-- Corollary 6 (Monotonicity of Hoarding Horizon and Strict Above-Par Shadow Premium):
1. `k*(λ, r_0, r, N)` is non-decreasing in `λ > 0`, non-decreasing in `r_0 ∈ [0, r)`,
   non-decreasing in `N ≥ 1`, and non-increasing in `r > r_0`.
2. `k* ≥ 1 ↔ (1 + λ)((1 + r_0)/(1 + r)) > 1 ↔ λ > (r - r_0)/(1 + r_0)`.
3. Whenever `g > R*` and `k* ≥ 1`, every dollar of initial CET1 headroom below `H^{(k*)}`
   commands a strictly above-par marginal valuation (`≥ μ_{k*} > 1` off knots, with both left
   and right one-sided slopes strictly exceeding `1` at every interior knot, left slope `μ_{k*} > 1`
   at `c̄ A₀ + H^{(k*)}`, and right slope `μ_1 > 1` at `c̄ A₀`), even though `r_0 < r`. -/
theorem hoarding_horizon_monotonicity_and_shadow_premium :
    -- (1) Comparative statics of k*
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
    -- (2) Exact threshold for k* ≥ 1
    (∀ N : ℕ, ∀ r0 r lam : ℝ,
      1 ≤ N → 0 ≤ r0 → r0 < r → 0 < lam →
      (1 ≤ kStar N r0 r lam ↔ 1 < (1 + lam) * ((1 + r0) / (1 + r))) ∧
      (1 < (1 + lam) * ((1 + r0) / (1 + r)) ↔ (r - r0) / (1 + r0) < lam)) ∧
    -- (3) Strictly above-par shadow premium below H^{(k*)}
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Non-decreasing in lam
    intro N r0 r lam₁ lam₂ hr0 hr0r hlam₁ hlam
    have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam
    have hks1 := one_lt_shadowLadder_kStar N (r0 := r0) (r := r) hlam₁
    have hPowNonneg : 0 ≤ ((1 + r0) / (1 + r)) ^ (kStar N r0 r lam₁) :=
      pow_nonneg (div_nonneg (by linarith) (by linarith)) _
    have hLe : shadowLadder r0 r lam₁ (kStar N r0 r lam₁) ≤
        shadowLadder r0 r lam₂ (kStar N r0 r lam₁) := by
      unfold shadowLadder
      exact mul_le_mul_of_nonneg_right (by linarith) hPowNonneg
    exact (one_lt_shadowLadder_iff_le_kStar N hr0 hr0r hlam₂ (kStar_le N r0 r lam₁)).mp
      (lt_of_lt_of_le hks1 hLe)
  · -- Non-decreasing in r0
    intro N r0₁ r0₂ r lam hlam hr0₁ hr0le hr0₂r
    have hr0₁r : r0₁ < r := lt_of_le_of_lt hr0le hr0₂r
    have hr0₂ : 0 ≤ r0₂ := le_trans hr0₁ hr0le
    have hks1 := one_lt_shadowLadder_kStar N (r0 := r0₁) (r := r) hlam
    have hLe : shadowLadder r0₁ r lam (kStar N r0₁ r lam) ≤
        shadowLadder r0₂ r lam (kStar N r0₁ r lam) := by
      unfold shadowLadder
      have hBase : (1 + r0₁) / (1 + r) ≤ (1 + r0₂) / (1 + r) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hBase _) (by linarith)
    exact (one_lt_shadowLadder_iff_le_kStar N hr0₂ hr0₂r hlam (kStar_le N r0₁ r lam)).mp
      (lt_of_lt_of_le hks1 hLe)
  · -- Non-decreasing in N
    intro N₁ N₂ r0 r lam _ hNle hr0 hr0r hlam
    have hks1 := one_lt_shadowLadder_kStar N₁ (r0 := r0) (r := r) hlam
    exact (one_lt_shadowLadder_iff_le_kStar N₂ hr0 hr0r hlam
      (le_trans (kStar_le N₁ r0 r lam) hNle)).mp hks1
  · -- Non-increasing in r
    intro N r0 r₁ r₂ lam hlam hr0 hr0r₁ hrle
    have hr0r₂ : r0 < r₂ := lt_of_lt_of_le hr0r₁ hrle
    have hks2 := one_lt_shadowLadder_kStar N (r0 := r0) (r := r₂) hlam
    have hLe : shadowLadder r0 r₂ lam (kStar N r0 r₂ lam) ≤
        shadowLadder r0 r₁ lam (kStar N r0 r₂ lam) := by
      unfold shadowLadder
      have hBase : (1 + r0) / (1 + r₂) ≤ (1 + r0) / (1 + r₁) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hBase _) (by linarith)
    exact (one_lt_shadowLadder_iff_le_kStar N hr0 hr0r₁ hlam (kStar_le N r0 r₂ lam)).mp
      (lt_of_lt_of_le hks2 hLe)
  · -- Exact threshold k* ≥ 1
    intro N r0 r lam hN hr0 hr0r hlam
    have h1r0 : 0 < 1 + r0 := by linarith
    have h1r : 0 < 1 + r := by linarith
    have h1 : 1 ≤ kStar N r0 r lam ↔ 1 < (1 + lam) * ((1 + r0) / (1 + r)) := by
      have h := one_lt_shadowLadder_iff_le_kStar N hr0 hr0r hlam hN
      unfold shadowLadder at h
      simpa only [pow_one] using h.symm
    have h2 : 1 < (1 + lam) * ((1 + r0) / (1 + r)) ↔ (r - r0) / (1 + r0) < lam := by
      rw [div_lt_iff₀ h1r0]
      constructor
      · intro h
        have hmul := mul_lt_mul_of_pos_right h h1r
        have hsimp : (1 + lam) * ((1 + r0) / (1 + r)) * (1 + r) = (1 + lam) * (1 + r0) := by
          field_simp [ne_of_gt h1r]
        rw [one_mul, hsimp] at hmul
        linarith
      · intro h
        have hmul : 1 + r < (1 + lam) * (1 + r0) := by linarith
        have hdiv := div_lt_div_of_pos_right hmul h1r
        rw [div_self (ne_of_gt h1r)] at hdiv
        simpa [mul_div_assoc] using hdiv
    exact ⟨h1, h2⟩
  · -- Strict above-par shadow premium
    intro N A₀ cBar rho r0 r lam g gT hP hgR hks1
    have hT5 := bellman_envelope_and_shadow_ladder hP hgR
    rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
    set ks := kStar N r0 r lam
    set V : ℝ → ℝ := fun K => optValue N K A₀ cBar rho r0 r lam g gT
    have hAnti := shadowLadder_strictAnti hr0 hr0r hlam
    have hksGt1 : 1 < shadowLadder r0 r lam ks := one_lt_shadowLadder_kStar N hlam
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro K hKlo hKhi hNotKnot
      have hbLo : 0 ≤ K - cBar * A₀ := by linarith
      have hbHi : K - cBar * A₀ < headroomKnot A₀ cBar rho r0 g ks := by linarith
      obtain ⟨m, hm, h1, h2⟩ := exists_knot_interval hbLo hbHi
      have hStrictLo : cBar * A₀ + headroomKnot A₀ cBar rho r0 g m < K := by
        cases m with
        | zero => simpa [headroomKnot_zero] using hKlo
        | succ m' =>
            have hNe := hNotKnot (m' + 1) (Nat.succ_pos m') hm
            exact lt_of_le_of_ne (by linarith) hNe.symm
      have hD := (hT5.2.2.2.2.2.1 m hm K hStrictLo (by linarith)).2
      refine ⟨shadowLadder r0 r lam (m + 1), hD, hksGt1, hAnti.antitone (Nat.succ_le_of_lt hm)⟩
    · intro m hm1 hmLt
      have hK := hT5.2.2.2.2.2.2.2 m (le_of_lt hmLt)
      simp only [hmLt, ↓reduceIte] at hK
      have hmGt1 : 1 < shadowLadder r0 r lam m :=
        lt_of_lt_of_le hksGt1 (hAnti.antitone (le_of_lt hmLt))
      have hm1Gt1 : 1 < shadowLadder r0 r lam (m + 1) :=
        lt_of_lt_of_le hksGt1 (hAnti.antitone (Nat.succ_le_of_lt hmLt))
      exact ⟨hK.1, hK.2.1, hmGt1, hm1Gt1⟩
    · have hK := hT5.2.2.2.2.2.2.2 ks le_rfl
      exact ⟨hK.1, hksGt1⟩
    · have h0lt : 0 < ks := hks1
      have hK := hT5.2.2.2.2.2.2.2 0 (Nat.zero_le ks)
      simp only [headroomKnot_zero, add_zero, h0lt, ↓reduceIte, zero_add] at hK
      have h1Gt1 : 1 < shadowLadder r0 r lam 1 :=
        lt_of_lt_of_le hksGt1 (hAnti.antitone hks1)
      exact ⟨hK.2.1, h1Gt1⟩

end CapitalConstrainedBankPbv

end
