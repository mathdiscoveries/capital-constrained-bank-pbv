/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.SelfFunding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Hoarding-Horizon Lemmas for the Deficit-Growth Regime (`CapitalConstrainedBankPbv.Hoarding`)

Proves the core deficit-growth (`g > R*`) hoarding-horizon lemmas that support Theorem 4:
the ordered-field and exact log-ceiling characterizations of `k*` (`kStar_eq_min_ceil_log`),
strict monotonicity of the knots `H^{(k)}`, the dual-feasible shadow-price sequences and their
bounds, adjacent Bellman-piece agreement, and the deficit, partial and capped hoarding cases
(including the exact boundary-tie `μ_{k*+1} = 1` optimal policy family). Theorem 4
(`hoarding_horizon_phase_transition`) and Proposition 1 (`headroom_reduction_and_homogeneity`)
are assembled in `CapitalConstrainedBankPbv.HeadroomAndHoarding`.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-! ### 1. Geometric shadow-price ladder `μ_k` and discrete hoarding horizon `k*` -/

lemma shadowLadder_zero (r0 r lam : ℝ) : shadowLadder r0 r lam 0 = 1 + lam := by
  simp [shadowLadder]

lemma shadowLadder_succ (r0 r lam : ℝ) (k : ℕ) :
    shadowLadder r0 r lam (k + 1) = shadowLadder r0 r lam k * ((1 + r0) / (1 + r)) := by
  simp [shadowLadder, pow_succ, mul_assoc]

lemma shadowLadder_pos {r0 r lam : ℝ} (hr0 : 0 ≤ r0) (hr : 0 < r) (hlam : 0 < lam) (k : ℕ) :
    0 < shadowLadder r0 r lam k := by
  unfold shadowLadder
  have h1 : 0 < 1 + lam := by linarith
  have h2 : 0 < 1 + r0 := by linarith
  have h3 : 0 < 1 + r := by linarith
  positivity

lemma shadowLadder_strictAnti {r0 r lam : ℝ} (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam) :
    StrictAnti (shadowLadder r0 r lam) := by
  intro a b hab
  unfold shadowLadder
  have h1lam : 0 < 1 + lam := by linarith
  have h1r0 : 0 < 1 + r0 := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hqPos : 0 < (1 + r0) / (1 + r) := div_pos h1r0 h1r
  have hqLt : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hqPos hqLt hab) h1lam

lemma kStar_le (N : ℕ) (r0 r lam : ℝ) : kStar N r0 r lam ≤ N := by
  unfold kStar
  refine Finset.sup_le ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact Nat.lt_succ_iff.mp hk.1

lemma mem_kStar_filter_zero (N : ℕ) {r0 r lam : ℝ} (hlam : 0 < lam) :
    0 ∈ (Finset.range (N + 1)).filter (fun k => 1 < shadowLadder r0 r lam k) := by
  simp only [Finset.mem_filter, Finset.mem_range, shadowLadder_zero]
  exact ⟨Nat.succ_pos N, by linarith⟩

lemma one_lt_shadowLadder_kStar (N : ℕ) {r0 r lam : ℝ} (hlam : 0 < lam) :
    1 < shadowLadder r0 r lam (kStar N r0 r lam) := by
  set S := (Finset.range (N + 1)).filter (fun k => 1 < shadowLadder r0 r lam k)
  have hne : S.Nonempty := ⟨0, mem_kStar_filter_zero N hlam⟩
  obtain ⟨k, hkS, hkEq⟩ := Finset.exists_mem_eq_sup S hne id
  have hkEq' : kStar N r0 r lam = k := hkEq
  rw [hkEq']
  exact (Finset.mem_filter.mp hkS).2

lemma one_lt_shadowLadder_iff_le_kStar (N : ℕ) {r0 r lam : ℝ}
    (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam) {k : ℕ} (hkN : k ≤ N) :
    1 < shadowLadder r0 r lam k ↔ k ≤ kStar N r0 r lam := by
  constructor
  · intro hlt
    have hmem : k ∈ (Finset.range (N + 1)).filter (fun j => 1 < shadowLadder r0 r lam j) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hkN, hlt⟩
    exact Finset.le_sup (f := id) hmem
  · intro hle
    have hks := one_lt_shadowLadder_kStar N (r0 := r0) (r := r) hlam
    have hge : shadowLadder r0 r lam (kStar N r0 r lam) ≤ shadowLadder r0 r lam k :=
      (shadowLadder_strictAnti hr0 hr0r hlam).antitone hle
    linarith

lemma shadowLadder_kStar_succ_le_one (N : ℕ) {r0 r lam : ℝ}
    (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam) (hlt : kStar N r0 r lam < N) :
    shadowLadder r0 r lam (kStar N r0 r lam + 1) ≤ 1 := by
  by_contra h
  push Not at h
  have hle := (one_lt_shadowLadder_iff_le_kStar N hr0 hr0r hlam (Nat.succ_le_of_lt hlt)).mp h
  omega

/-- Exact equivalence between the ordered-field definition of `k*` and the logarithmic ceiling
formula `min(N, ⌈ln(1 + λ) / ln((1 + r)/(1 + r_0))⌉ - 1)`. -/
theorem kStar_eq_min_ceil_log (N : ℕ) {r0 r lam : ℝ}
    (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam) :
    kStar N r0 r lam =
      min N (Nat.ceil (Real.log (1 + lam) / Real.log ((1 + r) / (1 + r0))) - 1) := by
  have h1r0 : 0 < 1 + r0 := by linarith
  have h1r : 0 < 1 + r := by linarith
  have h1lam : 1 < 1 + lam := by linarith
  have hRatioGt1 : 1 < (1 + r) / (1 + r0) := (one_lt_div h1r0).mpr (by linarith)
  have hRatioPos : 0 < (1 + r) / (1 + r0) := by linarith
  have hLogDenPos : 0 < Real.log ((1 + r) / (1 + r0)) := Real.log_pos hRatioGt1
  have hLogNumPos : 0 < Real.log (1 + lam) := Real.log_pos h1lam
  set L : ℝ := Real.log (1 + lam) / Real.log ((1 + r) / (1 + r0))
  have hLpos : 0 < L := div_pos hLogNumPos hLogDenPos
  have hCeilPos : 1 ≤ Nat.ceil L := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hLpos)
  have hEquiv : ∀ k : ℕ, 1 < shadowLadder r0 r lam k ↔ k ≤ Nat.ceil L - 1 := by
    intro k
    have hPowInv :
        ((1 + r0) / (1 + r)) ^ k * ((1 + r) / (1 + r0)) ^ k = 1 := by
      rw [← mul_pow]
      have hmul : ((1 + r0) / (1 + r)) * ((1 + r) / (1 + r0)) = 1 := by
        field_simp [ne_of_gt h1r0, ne_of_gt h1r]
      rw [hmul, one_pow]
    have h1 : 1 < shadowLadder r0 r lam k ↔ ((1 + r) / (1 + r0)) ^ k < 1 + lam := by
      unfold shadowLadder
      have hPowPos : 0 < ((1 + r) / (1 + r0)) ^ k := pow_pos hRatioPos k
      constructor
      · intro h
        have hmul := mul_lt_mul_of_pos_right h hPowPos
        rw [one_mul, mul_assoc, hPowInv, mul_one] at hmul
        exact hmul
      · intro h
        have hPowPos' : 0 < ((1 + r0) / (1 + r)) ^ k := pow_pos (div_pos h1r0 h1r) k
        have hmul := mul_lt_mul_of_pos_right h hPowPos'
        rw [mul_comm (((1 + r) / (1 + r0)) ^ k), hPowInv] at hmul
        exact hmul
    have h2 : ((1 + r) / (1 + r0)) ^ k < 1 + lam ↔ (k : ℝ) < L := by
      rw [← Real.log_lt_log_iff (pow_pos hRatioPos k) (by linarith), Real.log_pow]
      exact (lt_div_iff₀ hLogDenPos).symm
    have h3 : (k : ℝ) < L ↔ k < Nat.ceil L := (Nat.lt_ceil).symm
    have h4 : k < Nat.ceil L ↔ k ≤ Nat.ceil L - 1 := by omega
    exact h1.trans (h2.trans (h3.trans h4))
  apply le_antisymm
  · refine le_min (kStar_le N r0 r lam) ?_
    exact (hEquiv _).mp (one_lt_shadowLadder_kStar N hlam)
  · set m := min N (Nat.ceil L - 1)
    have hmN : m ≤ N := min_le_left _ _
    have hmC : m ≤ Nat.ceil L - 1 := min_le_right _ _
    exact (one_lt_shadowLadder_iff_le_kStar N hr0 hr0r hlam hmN).mp ((hEquiv m).mpr hmC)

/-! ### 2. Headroom knots `H^{(k)}` and tail deficit PV -/

lemma headroomKnot_zero (A₀ cBar rho r0 g : ℝ) : headroomKnot A₀ cBar rho r0 g 0 = 0 := by
  simp [headroomKnot]

lemma headroomKnot_succ (A₀ cBar rho r0 g : ℝ) (k : ℕ) :
    headroomKnot A₀ cBar rho r0 g (k + 1) =
      headroomKnot A₀ cBar rho r0 g k +
        ((cBar * g - rho) * A₀ * (1 + g) ^ k) / (1 + r0) ^ (k + 1) := by
  unfold headroomKnot
  rw [Finset.sum_range_succ]

lemma headroomKnot_strictMono {A₀ cBar rho r0 g : ℝ}
    (hA : 0 < A₀) (hc : 0 < cBar) (hr0 : 0 ≤ r0) (hg : -1 < g) (hgR : rho / cBar < g) :
    StrictMono (headroomKnot A₀ cBar rho r0 g) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [headroomKnot_succ]
  have hDef : 0 < cBar * g - rho := by
    have := (div_lt_iff₀ hc).mp hgR
    linarith
  have h1g : 0 < 1 + g := by linarith
  have h1r0 : 0 < 1 + r0 := by linarith
  have hTerm : 0 < ((cBar * g - rho) * A₀ * (1 + g) ^ k) / (1 + r0) ^ (k + 1) := by
    positivity
  linarith

lemma headroomKnot_nonneg {A₀ cBar rho r0 g : ℝ}
    (hA : 0 < A₀) (hc : 0 < cBar) (hr0 : 0 ≤ r0) (hg : -1 < g) (hgR : rho / cBar < g) (k : ℕ) :
    0 ≤ headroomKnot A₀ cBar rho r0 g k := by
  have h := (headroomKnot_strictMono hA hc hr0 hg hgR).monotone (Nat.zero_le k)
  rwa [headroomKnot_zero] at h

lemma tailDeficitPV_of_ge {N : ℕ} (A₀ cBar rho r g : ℝ) {m : ℕ} (hm : N ≤ m) :
    tailDeficitPV N A₀ cBar rho r g m = 0 := by
  unfold tailDeficitPV
  rw [Finset.Ico_eq_empty_of_le hm, Finset.sum_empty]

lemma tailDeficitPV_succ {N : ℕ} (A₀ cBar rho r g : ℝ) {m : ℕ} (hm : m < N) :
    tailDeficitPV N A₀ cBar rho r g m =
      ((cBar * g - rho) * A₀ * (1 + g) ^ m) / (1 + r) ^ (m + 1) +
        tailDeficitPV N A₀ cBar rho r g (m + 1) := by
  unfold tailDeficitPV
  rw [Finset.sum_eq_sum_Ico_succ_bot hm]

/-! ### 3. Explicit dual multipliers `hoardingDual` and exact dual-bound evaluation `V_core + Φ_m(b_0)` -/

/-- Dual shadow-price vector `q^{(m)}` for the deficit regime `g > R*`:
- `m ≤ k*`: `q_t = (1 + λ) ((1 + r_0)/(1 + r))^{m - t}` for `t < m`, else `1 + λ`.
- `m > k*`: `q_t = ((1 + r)/(1 + r_0))^t` for `t ≤ k*`, else `1 + λ`. -/
def hoardingDual (N : ℕ) (r0 r lam : ℝ) (m : ℕ) : Fin (N + 1) → ℝ :=
  fun t =>
    if m ≤ kStar N r0 r lam then
      if (t : ℕ) < m then shadowLadder r0 r lam (m - (t : ℕ)) else 1 + lam
    else
      if (t : ℕ) ≤ kStar N r0 r lam then ((1 + r) / (1 + r0)) ^ (t : ℕ) else 1 + lam

lemma hoardingDual_feasible {N : ℕ} {r0 r lam : ℝ}
    (hr0 : 0 ≤ r0) (hr0r : r0 < r) (hlam : 0 < lam) (m : ℕ) :
    IsDualFeasible r0 r lam (hoardingDual N r0 r lam m) := by
  have h1r0 : 0 < 1 + r0 := by linarith
  have h1r : 0 < 1 + r := by linarith
  have h1lam : 0 < 1 + lam := by linarith
  have hRatioLt : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
  have hInvGt : 1 < (1 + r) / (1 + r0) := (one_lt_div h1r0).mpr (by linarith)
  set ks := kStar N r0 r lam
  have hks_gt : 1 < shadowLadder r0 r lam ks := one_lt_shadowLadder_kStar N hlam
  by_cases hm : m ≤ ks
  · -- Case m ≤ ks
    refine ⟨?_, ?_⟩
    · intro t
      unfold hoardingDual
      simp only [show m ≤ kStar N r0 r lam from hm, ↓reduceIte]
      split_ifs with ht
      · have hle : m - (t : ℕ) ≤ ks := by omega
        have h1 : 1 < shadowLadder r0 r lam (m - (t : ℕ)) := by
          have hge := (shadowLadder_strictAnti hr0 hr0r hlam).antitone hle
          linarith
        have h2 : shadowLadder r0 r lam (m - (t : ℕ)) < 1 + lam := by
          rw [← shadowLadder_zero r0 r lam]
          exact shadowLadder_strictAnti hr0 hr0r hlam (by omega)
        exact ⟨h1.le, h2.le⟩
      · exact ⟨by linarith, le_rfl⟩
    · intro t
      unfold hoardingDual
      simp only [show m ≤ kStar N r0 r lam from hm, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · have hEq : m - (t : ℕ) = (m - ((t : ℕ) + 1)) + 1 := by omega
        rw [hEq, shadowLadder_succ]
        linarith
      · omega
      · have hEq : m - (t : ℕ) = 1 := by omega
        rw [hEq, shadowLadder_succ, shadowLadder_zero]
        linarith
      · have : (1 + r0) / (1 + r) * (1 + lam) < 1 + lam := by nlinarith
        exact this.le
  · -- Case m > ks (the cap dual q^{(ks+1)})
    refine ⟨?_, ?_⟩
    · intro t
      unfold hoardingDual
      simp only [show ¬ m ≤ kStar N r0 r lam from hm, ↓reduceIte]
      split_ifs with ht
      · have h1 : 1 ≤ ((1 + r) / (1 + r0)) ^ (t : ℕ) := one_le_pow₀ hInvGt.le
        have h2 : ((1 + r) / (1 + r0)) ^ (t : ℕ) < 1 + lam := by
          have hle : ((1 + r) / (1 + r0)) ^ (t : ℕ) ≤ ((1 + r) / (1 + r0)) ^ ks :=
            pow_le_pow_right₀ hInvGt.le ht
          have hksInv : ((1 + r) / (1 + r0)) ^ ks < 1 + lam := by
            have hPowPos : 0 < ((1 + r) / (1 + r0)) ^ ks := pow_pos (by linarith) ks
            have hCancel : ((1 + r0) / (1 + r)) ^ ks * ((1 + r) / (1 + r0)) ^ ks = 1 := by
              rw [← mul_pow]
              have : ((1 + r0) / (1 + r)) * ((1 + r) / (1 + r0)) = 1 := by
                field_simp [ne_of_gt h1r0, ne_of_gt h1r]
              rw [this, one_pow]
            have hmul := mul_lt_mul_of_pos_right hks_gt hPowPos
            unfold shadowLadder at hmul
            rw [one_mul, mul_assoc, hCancel, mul_one] at hmul
            exact hmul
          linarith
        exact ⟨h1, h2.le⟩
      · exact ⟨by linarith, le_rfl⟩
    · intro t
      unfold hoardingDual
      simp only [show ¬ m ≤ kStar N r0 r lam from hm, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · rw [pow_succ]
        have hEq : (1 + r0) / (1 + r) * (((1 + r) / (1 + r0)) ^ (t : ℕ) * ((1 + r) / (1 + r0))) =
            ((1 + r) / (1 + r0)) ^ (t : ℕ) := by
          field_simp [ne_of_gt h1r0, ne_of_gt h1r]
        linarith
      · omega
      · have htEq : (t : ℕ) = ks := by omega
        have hksLtN : ks < N := by rw [← htEq]; exact t.isLt
        have hNext := shadowLadder_kStar_succ_le_one N hr0 hr0r hlam hksLtN
        rw [htEq]
        have hPowPos : 0 < ((1 + r) / (1 + r0)) ^ ks := pow_pos (by linarith) ks
        have hCancel : ((1 + r0) / (1 + r)) ^ ks * ((1 + r) / (1 + r0)) ^ ks = 1 := by
          rw [← mul_pow]
          have : ((1 + r0) / (1 + r)) * ((1 + r) / (1 + r0)) = 1 := by
            field_simp [ne_of_gt h1r0, ne_of_gt h1r]
          rw [this, one_pow]
        have hmul := mul_le_mul_of_nonneg_right hNext hPowPos.le
        rw [shadowLadder_succ, one_mul] at hmul
        unfold shadowLadder at hmul
        have hEq : (1 + lam) * ((1 + r0) / (1 + r)) ^ ks * ((1 + r0) / (1 + r)) *
            ((1 + r) / (1 + r0)) ^ ks = (1 + r0) / (1 + r) * (1 + lam) := by
          calc
            (1 + lam) * ((1 + r0) / (1 + r)) ^ ks * ((1 + r0) / (1 + r)) *
                ((1 + r) / (1 + r0)) ^ ks
                = (1 + r0) / (1 + r) * (1 + lam) *
                  (((1 + r0) / (1 + r)) ^ ks * ((1 + r) / (1 + r0)) ^ ks) := by ring
            _ = (1 + r0) / (1 + r) * (1 + lam) := by rw [hCancel, mul_one]
        linarith
      · have : (1 + r0) / (1 + r) * (1 + lam) < 1 + lam := by nlinarith
        exact this.le

/-- Exact evaluation of `dualBound` at `hoardingDual m`: equals `V_core + Φ_m(b_0)` for every `m`. -/
lemma hoardingDual_bound_eq {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hr0 : 0 ≤ r0) (hr : 0 < r) (m : ℕ) :
    dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam m) =
      coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g m (K₀ - cBar * A₀) := by
  have h1r0 : 1 + r0 ≠ 0 := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  set ks := kStar N r0 r lam
  have hksN : ks ≤ N := kStar_le N r0 r lam
  unfold dualBound bellmanPiece
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, div_one, headroomSurplus, rwa]
  -- Convert Fin N sum into Finset.range N sum
  have hToRange :
      (∑ i : Fin N,
        hoardingDual N r0 r lam m i.succ / (1 + r) ^ ((i : ℕ) + 1) *
          ((rho - cBar * g) * (A₀ * (1 + g) ^ (i : ℕ)))) =
      ∑ t ∈ Finset.range N,
        (if m ≤ ks then
          if t + 1 < m then shadowLadder r0 r lam (m - (t + 1)) else 1 + lam
        else
          if t + 1 ≤ ks then ((1 + r) / (1 + r0)) ^ (t + 1) else 1 + lam) /
          (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold hoardingDual
    simp [ks]
  rw [hToRange]
  split_ifs with hm
  · -- m ≤ ks ≤ N
    have hmN : m ≤ N := le_trans hm hksN
    have hq0 : hoardingDual N r0 r lam m 0 = shadowLadder r0 r lam m := by
      unfold hoardingDual
      simp only [show m ≤ kStar N r0 r lam from hm, ↓reduceIte, Fin.val_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp [shadowLadder_zero]
      · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        simp [hpos]
    rw [hq0]
    have hSplit :
        (∑ t ∈ Finset.range N,
          (if t + 1 < m then shadowLadder r0 r lam (m - (t + 1)) else 1 + lam) /
            (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) =
        (∑ t ∈ Finset.range m,
          (if t + 1 < m then shadowLadder r0 r lam (m - (t + 1)) else 1 + lam) /
            (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) +
        (∑ t ∈ Finset.Ico m N,
          (1 + lam) / (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) := by
      rw [← Finset.sum_range_add_sum_Ico _ hmN]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hmt : m ≤ t := (Finset.mem_Ico.mp ht).1
      have hnot : ¬ t + 1 < m := by omega
      simp [hnot]
    rw [hSplit]
    have hHead :
        (∑ t ∈ Finset.range m,
          (if t + 1 < m then shadowLadder r0 r lam (m - (t + 1)) else 1 + lam) /
            (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) =
        -(shadowLadder r0 r lam m * headroomKnot A₀ cBar rho r0 g m) := by
      unfold headroomKnot
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t < m := Finset.mem_range.mp ht
      have hq :
          (if t + 1 < m then shadowLadder r0 r lam (m - (t + 1)) else 1 + lam) /
            (1 + r) ^ (t + 1) =
          shadowLadder r0 r lam m / (1 + r0) ^ (t + 1) := by
        by_cases hlt : t + 1 < m
        · simp only [hlt, ↓reduceIte, shadowLadder]
          have hpow : m = (m - (t + 1)) + (t + 1) := by omega
          conv_rhs => rw [hpow, pow_add]
          rw [div_pow, div_pow]
          field_simp [h1r0, h1r]
        · have hEq : m = t + 1 := by omega
          simp only [hlt, ↓reduceIte]
          simp only [shadowLadder, hEq, div_pow]
          field_simp [h1r0, h1r]
      rw [hq]
      ring
    have hTail :
        (∑ t ∈ Finset.Ico m N,
          (1 + lam) / (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) =
        -((1 + lam) * tailDeficitPV N A₀ cBar rho r g m) := by
      unfold tailDeficitPV
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hHead, hTail]
    ring
  · -- m > ks (cap dual)
    have hq0 : hoardingDual N r0 r lam m 0 = 1 := by
      unfold hoardingDual
      simp [show ¬ m ≤ kStar N r0 r lam from hm]
    rw [hq0]
    have hSplit :
        (∑ t ∈ Finset.range N,
          (if t + 1 ≤ ks then ((1 + r) / (1 + r0)) ^ (t + 1) else 1 + lam) /
            (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) =
        (∑ t ∈ Finset.range ks,
          (((1 + r) / (1 + r0)) ^ (t + 1)) / (1 + r) ^ (t + 1) *
            ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) +
        (∑ t ∈ Finset.Ico ks N,
          (1 + lam) / (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) := by
      rw [← Finset.sum_range_add_sum_Ico _ hksN]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htk : t + 1 ≤ ks := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
        simp [htk]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hkt : ks ≤ t := (Finset.mem_Ico.mp ht).1
        have hnot : ¬ t + 1 ≤ ks := by omega
        simp [hnot]
    rw [hSplit]
    have hHead :
        (∑ t ∈ Finset.range ks,
          (((1 + r) / (1 + r0)) ^ (t + 1)) / (1 + r) ^ (t + 1) *
            ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) =
        -headroomKnot A₀ cBar rho r0 g ks := by
      unfold headroomKnot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hq : (((1 + r) / (1 + r0)) ^ (t + 1)) / (1 + r) ^ (t + 1) =
          1 / (1 + r0) ^ (t + 1) := by
        rw [div_pow]
        field_simp [h1r0, h1r]
      rw [hq]
      ring
    have hTail :
        (∑ t ∈ Finset.Ico ks N,
          (1 + lam) / (1 + r) ^ (t + 1) * ((rho - cBar * g) * (A₀ * (1 + g) ^ t))) =
        -((1 + lam) * tailDeficitPV N A₀ cBar rho r g ks) := by
      unfold tailDeficitPV
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hHead, hTail]
    ring

/-! ### 4. Knot-matching identities between adjacent Bellman pieces -/

lemma bellmanPiece_eq_adjacent {N : ℕ} {A₀ cBar rho r0 r lam g : ℝ}
    (hr0 : 0 ≤ r0) (hr : 0 < r) {m : ℕ} (hm : m < kStar N r0 r lam) :
    bellmanPiece N A₀ cBar rho r0 r lam g m (headroomKnot A₀ cBar rho r0 g m) =
      bellmanPiece N A₀ cBar rho r0 r lam g (m + 1) (headroomKnot A₀ cBar rho r0 g m) := by
  have h1r0 : 1 + r0 ≠ 0 := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  have hksN : kStar N r0 r lam ≤ N := kStar_le N r0 r lam
  have hmN : m < N := lt_of_lt_of_le hm hksN
  have hle1 : m ≤ kStar N r0 r lam := le_of_lt hm
  have hle2 : m + 1 ≤ kStar N r0 r lam := Nat.succ_le_of_lt hm
  unfold bellmanPiece
  simp only [hle1, hle2, ↓reduceIte, sub_self, mul_zero, zero_sub]
  rw [headroomKnot_succ, tailDeficitPV_succ A₀ cBar rho r g hmN]
  have hMatch :
      shadowLadder r0 r lam (m + 1) *
        (((cBar * g - rho) * A₀ * (1 + g) ^ m) / (1 + r0) ^ (m + 1)) =
      (1 + lam) * (((cBar * g - rho) * A₀ * (1 + g) ^ m) / (1 + r) ^ (m + 1)) := by
    unfold shadowLadder
    rw [div_pow]
    field_simp [h1r0, h1r]
  linarith

lemma bellmanPiece_eq_cap_at_kStar {N : ℕ} (A₀ cBar rho r0 r lam g : ℝ) :
    bellmanPiece N A₀ cBar rho r0 r lam g (kStar N r0 r lam)
      (headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) =
    bellmanPiece N A₀ cBar rho r0 r lam g (kStar N r0 r lam + 1)
      (headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam)) := by
  unfold bellmanPiece
  simp

/-! ### 5. Primal burn-down algebra and optimality across all regimes -/

private lemma burn_step_eq (A₀ cBar rho r0 g H₀ : ℝ) (hr0 : 0 ≤ r0) (t : ℕ) :
    (1 + r0) ^ (t + 1) * (H₀ - headroomKnot A₀ cBar rho r0 g (t + 1)) -
      (1 + r0) * ((1 + r0) ^ t * (H₀ - headroomKnot A₀ cBar rho r0 g t)) =
    (rho - cBar * g) * rwa A₀ g t := by
  have h1r0 : 1 + r0 ≠ 0 := by linarith
  rw [headroomKnot_succ, rwa]
  have hpow : (1 + r0) ^ (t + 1) = (1 + r0) * (1 + r0) ^ t := by rw [pow_succ']
  have hne : (1 + r0) ^ (t + 1) ≠ 0 := pow_ne_zero _ h1r0
  field_simp [hne, h1r0]
  rw [hpow]
  ring

private lemma exhaust_step_eq (A₀ cBar rho r0 g H₀ : ℝ) (hr0 : 0 ≤ r0) (m : ℕ) :
    0 - (1 + r0) * ((1 + r0) ^ m * (H₀ - headroomKnot A₀ cBar rho r0 g m)) + 0 -
      (1 + r0) ^ (m + 1) * (headroomKnot A₀ cBar rho r0 g (m + 1) - H₀) =
    (rho - cBar * g) * rwa A₀ g m := by
  have h1r0 : 1 + r0 ≠ 0 := by linarith
  rw [headroomKnot_succ, rwa]
  have hpow : (1 + r0) ^ (m + 1) = (1 + r0) * (1 + r0) ^ m := by rw [pow_succ']
  have hne : (1 + r0) ^ (m + 1) ≠ 0 := pow_ne_zero _ h1r0
  field_simp [hne, h1r0]
  rw [hpow]
  ring

private lemma deficit_nonneg {A₀ cBar rho g : ℝ}
    (hA : 0 < A₀) (hc : 0 < cBar) (hg : -1 < g) (hgR : rho / cBar < g) (t : ℕ) :
    0 < (cBar * g - rho) * rwa A₀ g t := by
  have hDef : 0 < cBar * g - rho := by
    have := (div_lt_iff₀ hc).mp hgR
    linarith
  exact mul_pos hDef (rwa_pos hA hg t)

/-- Deficit case `b_0 < 0`: immediate recapitalization is feasible, optimal, and unique. -/
lemma hoarding_deficit_case {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g) (hb0 : K₀ - cBar * A₀ < 0) :
    let Hstar : Fin (N + 1) → ℝ := fun _ => 0
    let dstar : Fin (N + 1) → ℝ := fun _ => 0
    let estar : Fin (N + 1) → ℝ :=
      fun t => if t = 0 then -(K₀ - cBar * A₀)
        else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
    IsFeasiblePlan K₀ A₀ cBar rho r0 g Hstar dstar estar ∧
    IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g 0 (K₀ - cBar * A₀)) ∧
    optValue N K₀ A₀ cBar rho r0 r lam g gT =
      coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g 0 (K₀ - cBar * A₀) ∧
    planValue A₀ cBar rho r lam g gT Hstar dstar estar =
      optValue N K₀ A₀ cBar rho r0 r lam g gT ∧
    (∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
      planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
      H = Hstar ∧ d = dstar ∧ e = estar) := by
  rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  have h1r : 0 < 1 + r := by linarith
  have h1rne : 1 + r ≠ 0 := ne_of_gt h1r
  set Hstar : Fin (N + 1) → ℝ := fun _ => 0
  set dstar : Fin (N + 1) → ℝ := fun _ => 0
  set estar : Fin (N + 1) → ℝ :=
    fun t => if t = 0 then -(K₀ - cBar * A₀)
      else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
  have hFeas : IsFeasiblePlan K₀ A₀ cBar rho r0 g Hstar dstar estar := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      refine ⟨le_rfl, le_rfl, ?_⟩
      dsimp only [estar]
      split_ifs with ht
      · linarith
      · cases htv : (t : ℕ) with
        | zero => exact absurd (Fin.ext htv) ht
        | succ k =>
            simp only [headroomSurplus]
            have hD := deficit_nonneg hA hc hg hgR k
            linarith
    · simp [Hstar, dstar, estar, headroomSurplus]
    · intro t
      simp [Hstar, dstar, estar, Fin.succ_ne_zero]
  have hDual : IsDualFeasible r0 r lam (hoardingDual N r0 r lam 0) :=
    hoardingDual_feasible hr0 hr0r hlam 0
  have hq0 : ∀ t : Fin (N + 1), hoardingDual N r0 r lam 0 t = 1 + lam := by
    intro t; unfold hoardingDual; simp
  have hEqDual :
      planValue A₀ cBar rho r lam g gT Hstar dstar estar =
      dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam 0) := by
    apply ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDual).2.mpr
    refine ⟨fun t => by simp [Hstar], by simp [Hstar], fun t => by simp [dstar],
      fun t => by simp [hq0 t]⟩
  have hGrMain := isGreatest_optValue_of_dual (by linarith) hFeas hDual hEqDual
  have hBoundEq := hoardingDual_bound_eq (N := N) (K₀ := K₀) (A₀ := A₀) (cBar := cBar)
    (rho := rho) (r0 := r0) (r := r) (lam := lam) (g := g) (gT := gT) hr0 hr 0
  rw [hBoundEq] at hGrMain
  refine ⟨hFeas, hGrMain.1, hGrMain.2, ?_, ?_⟩
  · rw [hEqDual, hBoundEq, hGrMain.2]
  · intro H d e hF hOpt
    have hEqD : planValue A₀ cBar rho r lam g gT H d e =
        dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam 0) := by
      rw [hOpt, hGrMain.2, hBoundEq]
    have hCS := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual).2.mp hEqD
    have hH : H = Hstar := by
      funext t
      by_cases hlast : t = Fin.last N
      · subst hlast
        have h := hCS.2.1
        rw [hq0 (Fin.last N)] at h
        have hdiv : H (Fin.last N) / (1 + r) ^ N = 0 := (mul_eq_zero.mp h).resolve_right (by linarith)
        exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
      · have hlt : (t : ℕ) < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt) (fun heq =>
          hlast (Fin.ext heq))
        have h := hCS.1 ⟨(t : ℕ), hlt⟩
        rw [hq0 _, hq0 _] at h
        have hRatio : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
        have hPos : 0 < (1 + lam) - (1 + r0) / (1 + r) * (1 + lam) := by nlinarith
        have hdiv : H (Fin.castSucc ⟨(t : ℕ), hlt⟩) / (1 + r) ^ (t : ℕ) = 0 :=
          (mul_eq_zero.mp h).resolve_right (ne_of_gt hPos)
        have h0 : H (Fin.castSucc ⟨(t : ℕ), hlt⟩) = 0 :=
          (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
        simpa [Hstar, Fin.castSucc_mk] using h0
    have hd : d = dstar := by
      funext t
      have h := hCS.2.2.1 t
      rw [hq0 t] at h
      have hdiv : d t / (1 + r) ^ (t : ℕ) = 0 := (mul_eq_zero.mp h).resolve_right (by linarith)
      exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
    have he : e = estar := by
      funext t
      by_cases ht0 : t = 0
      · subst ht0
        have hb := hF.2.1
        rw [hH, hd] at hb
        simp only [Hstar, dstar, zero_add, zero_sub, headroomSurplus] at hb
        simp only [estar, ↓reduceIte]
        linarith
      · rcases Fin.eq_succ_of_ne_zero ht0 with ⟨t', rfl⟩
        have hb := hF.2.2 t'
        rw [hH, hd] at hb
        simp only [Hstar, dstar, mul_zero, sub_zero, zero_add, zero_sub] at hb
        simp only [estar, Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ]
        linarith
    exact ⟨hH, hd, he⟩

/-- Partial hoarding case `m < k*` and `H^{(m)} ≤ b_0 ≤ H^{(m+1)}`:
explicit burn-and-exhaust plan is feasible, achieves `V_core + Φ_{m+1}(b_0)`, and is strictly
unique on the entire closed interval `[H^{(m)}, H^{(m+1)}]`. -/
lemma hoarding_partial_case {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g)
    {m : ℕ} (hm : m < kStar N r0 r lam)
    (hlo : headroomKnot A₀ cBar rho r0 g m ≤ K₀ - cBar * A₀)
    (hhi : K₀ - cBar * A₀ ≤ headroomKnot A₀ cBar rho r0 g (m + 1)) :
    let b₀ := K₀ - cBar * A₀
    let Hstar : Fin (N + 1) → ℝ :=
      fun t => if (t : ℕ) ≤ m then (1 + r0) ^ (t : ℕ) * (b₀ - headroomKnot A₀ cBar rho r0 g (t : ℕ))
        else 0
    let dstar : Fin (N + 1) → ℝ := fun _ => 0
    let estar : Fin (N + 1) → ℝ :=
      fun t =>
        if (t : ℕ) ≤ m then 0
        else if (t : ℕ) = m + 1 then
          (1 + r0) ^ (m + 1) * (headroomKnot A₀ cBar rho r0 g (m + 1) - b₀)
        else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
    IsFeasiblePlan K₀ A₀ cBar rho r0 g Hstar dstar estar ∧
    IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (m + 1) b₀) ∧
    optValue N K₀ A₀ cBar rho r0 r lam g gT =
      coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (m + 1) b₀ ∧
    planValue A₀ cBar rho r lam g gT Hstar dstar estar =
      optValue N K₀ A₀ cBar rho r0 r lam g gT ∧
    (∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
      planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
      H = Hstar ∧ d = dstar ∧ e = estar) := by
  rcases hP with ⟨_, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  have h1r0 : 0 < 1 + r0 := by linarith
  have h1r : 0 < 1 + r := by linarith
  have h1rne : 1 + r ≠ 0 := ne_of_gt h1r
  have hKnotMono := (headroomKnot_strictMono hA hc hr0 hg hgR).monotone
  set b₀ : ℝ := K₀ - cBar * A₀
  set Hstar : Fin (N + 1) → ℝ :=
    fun t => if (t : ℕ) ≤ m then (1 + r0) ^ (t : ℕ) * (b₀ - headroomKnot A₀ cBar rho r0 g (t : ℕ))
      else 0
  set dstar : Fin (N + 1) → ℝ := fun _ => 0
  set estar : Fin (N + 1) → ℝ :=
    fun t =>
      if (t : ℕ) ≤ m then 0
      else if (t : ℕ) = m + 1 then
        (1 + r0) ^ (m + 1) * (headroomKnot A₀ cBar rho r0 g (m + 1) - b₀)
      else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
  have hFeas : IsFeasiblePlan K₀ A₀ cBar rho r0 g Hstar dstar estar := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      refine ⟨?_, le_rfl, ?_⟩
      · dsimp only [Hstar]
        split_ifs with ht
        · exact mul_nonneg (pow_nonneg h1r0.le _) (by linarith [hKnotMono ht])
        · exact le_rfl
      · dsimp only [estar]
        split_ifs with h1 h2
        · exact le_rfl
        · exact mul_nonneg (pow_nonneg h1r0.le _) (by linarith)
        · cases htv : (t : ℕ) with
          | zero => omega
          | succ k =>
              simp only [headroomSurplus]
              linarith [deficit_nonneg hA hc hg hgR k]
    · simp only [Hstar, dstar, estar, Fin.val_zero, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
        headroomKnot_zero, sub_zero, add_zero, headroomSurplus]
      rfl
    · intro t
      simp only [Hstar, dstar, estar, Fin.val_succ, Fin.val_castSucc, headroomSurplus]
      rcases lt_trichotomy (t : ℕ) m with hlt | heq | hgt
      · have h1 : (t : ℕ) + 1 ≤ m := hlt
        have h2 : (t : ℕ) ≤ m := le_of_lt hlt
        simp only [h1, h2, ↓reduceIte, add_zero, sub_zero]
        exact burn_step_eq A₀ cBar rho r0 g b₀ hr0 (t : ℕ)
      · rw [heq]
        have h1 : ¬ m + 1 ≤ m := by omega
        have h2 : m ≤ m := le_rfl
        simp only [h1, h2, ↓reduceIte]
        exact exhaust_step_eq A₀ cBar rho r0 g b₀ hr0 m
      · have h1 : ¬ (t : ℕ) + 1 ≤ m := by omega
        have h2 : ¬ (t : ℕ) ≤ m := by omega
        have h3 : (t : ℕ) + 1 ≠ m + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        ring
  have hDual : IsDualFeasible r0 r lam (hoardingDual N r0 r lam (m + 1)) :=
    hoardingDual_feasible hr0 hr0r hlam (m + 1)
  have hm1_le : m + 1 ≤ kStar N r0 r lam := Nat.succ_le_of_lt hm
  have hqGt1 : ∀ t : Fin (N + 1), 1 < hoardingDual N r0 r lam (m + 1) t := by
    intro t
    unfold hoardingDual
    simp only [hm1_le, ↓reduceIte]
    split_ifs with ht
    · have hle : m + 1 - (t : ℕ) ≤ kStar N r0 r lam := by omega
      have hge := (shadowLadder_strictAnti hr0 hr0r hlam).antitone hle
      linarith [one_lt_shadowLadder_kStar N (r0 := r0) (r := r) hlam]
    · linarith
  have hqLtU : ∀ t : Fin (N + 1), (t : ℕ) ≤ m → hoardingDual N r0 r lam (m + 1) t < 1 + lam := by
    intro t ht
    unfold hoardingDual
    have hlt : (t : ℕ) < m + 1 := Nat.lt_succ_of_le ht
    simp only [hm1_le, hlt, ↓reduceIte]
    rw [← shadowLadder_zero r0 r lam]
    exact shadowLadder_strictAnti hr0 hr0r hlam (by omega)
  have hqEqU : ∀ t : Fin (N + 1), m + 1 ≤ (t : ℕ) → hoardingDual N r0 r lam (m + 1) t = 1 + lam := by
    intro t ht
    unfold hoardingDual
    have hnot : ¬ (t : ℕ) < m + 1 := by omega
    simp [hm1_le, hnot]
  have hCarryZero : ∀ t : Fin N, (t : ℕ) ≤ m →
      hoardingDual N r0 r lam (m + 1) t.castSucc -
        (1 + r0) / (1 + r) * hoardingDual N r0 r lam (m + 1) t.succ = 0 := by
    intro t ht
    unfold hoardingDual
    have h1 : (t : ℕ) < m + 1 := by omega
    simp only [hm1_le, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, h1]
    by_cases h2 : (t : ℕ) + 1 < m + 1
    · simp only [h2, ↓reduceIte]
      have hEq : m + 1 - (t : ℕ) = (m + 1 - ((t : ℕ) + 1)) + 1 := by omega
      rw [hEq, shadowLadder_succ]
      ring
    · simp only [h2, ↓reduceIte]
      have hEq : m + 1 - (t : ℕ) = 1 := by omega
      rw [hEq, shadowLadder_succ, shadowLadder_zero]
      ring
  have hCarryStrict : ∀ t : Fin N, m + 1 ≤ (t : ℕ) →
      0 < hoardingDual N r0 r lam (m + 1) t.castSucc -
        (1 + r0) / (1 + r) * hoardingDual N r0 r lam (m + 1) t.succ := by
    intro t ht
    rw [hqEqU t.castSucc (by simpa using ht), hqEqU t.succ (by simp; omega)]
    have hRatio : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
    nlinarith
  have hEqDual :
      planValue A₀ cBar rho r lam g gT Hstar dstar estar =
      dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (m + 1)) := by
    apply ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDual).2.mpr
    refine ⟨?_, ?_, fun t => by simp [dstar], ?_⟩
    · intro t
      by_cases ht : (t : ℕ) ≤ m
      · rw [hCarryZero t ht, mul_zero]
      · have hH : Hstar t.castSucc = 0 := by simp [Hstar, ht]
        simp [hH]
    · have hNotLast : ¬ N ≤ m := by have := kStar_le N r0 r lam; omega
      have hH : Hstar (Fin.last N) = 0 := by simp [Hstar, hNotLast]
      simp [hH]
    · intro t
      by_cases ht : (t : ℕ) ≤ m
      · have he : estar t = 0 := by simp [estar, ht]
        simp [he]
      · rw [hqEqU t (by omega)]
        ring
  have hGrMain := isGreatest_optValue_of_dual (by linarith) hFeas hDual hEqDual
  have hBoundEq := hoardingDual_bound_eq (N := N) (K₀ := K₀) (A₀ := A₀) (cBar := cBar)
    (rho := rho) (r0 := r0) (r := r) (lam := lam) (g := g) (gT := gT) hr0 hr (m + 1)
  rw [hBoundEq] at hGrMain
  refine ⟨hFeas, hGrMain.1, hGrMain.2, ?_, ?_⟩
  · rw [hEqDual, hBoundEq, hGrMain.2]
  · intro H d e hF hOpt
    have hEqD : planValue A₀ cBar rho r lam g gT H d e =
        dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (m + 1)) := by
      rw [hOpt, hGrMain.2, hBoundEq]
    have hCS := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual).2.mp hEqD
    have hd : d = dstar := by
      funext t
      have h := hCS.2.2.1 t
      have hdiv : d t / (1 + r) ^ (t : ℕ) = 0 :=
        (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt (hqGt1 t)))
      exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
    have hE_le : ∀ t : Fin (N + 1), (t : ℕ) ≤ m → e t = 0 := by
      intro t ht
      have h := hCS.2.2.2 t
      have hdiv : e t / (1 + r) ^ (t : ℕ) = 0 :=
        (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt (hqLtU t ht)))
      exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
    have hH_ge : ∀ t : Fin (N + 1), m + 1 ≤ (t : ℕ) → H t = 0 := by
      intro t ht
      by_cases hlast : t = Fin.last N
      · subst hlast
        have h := hCS.2.1
        have hdiv : H (Fin.last N) / (1 + r) ^ N = 0 :=
          (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt (hqGt1 (Fin.last N))))
        exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
      · have hlt : (t : ℕ) < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt)
          (fun heq => hlast (Fin.ext heq))
        have h := hCS.1 ⟨(t : ℕ), hlt⟩
        have hdiv : H (Fin.castSucc ⟨(t : ℕ), hlt⟩) / (1 + r) ^ (t : ℕ) = 0 :=
          (mul_eq_zero.mp h).resolve_right (ne_of_gt (hCarryStrict ⟨(t : ℕ), hlt⟩ ht))
        have h0 : H (Fin.castSucc ⟨(t : ℕ), hlt⟩) = 0 :=
          (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
        simpa [Fin.castSucc_mk] using h0
    have hH_le : ∀ k : ℕ, (hk : k ≤ m) → ∀ (hN : k < N + 1),
        H ⟨k, hN⟩ = (1 + r0) ^ k * (b₀ - headroomKnot A₀ cBar rho r0 g k) := by
      intro k
      induction k with
      | zero =>
          intro _ hN
          have hb0 := hF.2.1
          have hd0 : d 0 = 0 := congrFun hd 0
          have he0 : e 0 = 0 := hE_le 0 (Nat.zero_le m)
          simp only [headroomSurplus] at hb0
          simp only [pow_zero, one_mul, headroomKnot_zero, sub_zero]
          change H 0 = b₀
          linarith
      | succ k ih =>
          intro hk hN
          have hkLtN : k < N := by omega
          have hPrev := ih (Nat.le_of_succ_le hk) (by omega)
          have hStep := hF.2.2 ⟨k, hkLtN⟩
          have hdS : d ⟨k + 1, hN⟩ = 0 := congrFun hd ⟨k + 1, hN⟩
          have heS : e ⟨k + 1, hN⟩ = 0 := hE_le ⟨k + 1, hN⟩ hk
          have hBurn := burn_step_eq A₀ cBar rho r0 g b₀ hr0 k
          simp only [Fin.succ_mk, Fin.castSucc_mk, headroomSurplus] at hStep
          rw [hPrev, hdS, heS] at hStep
          linarith
    have hH : H = Hstar := by
      funext t
      dsimp only [Hstar]
      split_ifs with ht
      · exact hH_le (t : ℕ) ht t.isLt
      · exact hH_ge t (by omega)
    have he : e = estar := by
      funext t
      dsimp only [estar]
      split_ifs with h1 h2
      · exact hE_le t h1
      · have hmLtN : m < N := lt_of_lt_of_le hm (kStar_le N r0 r lam)
        have hStep := hF.2.2 ⟨m, hmLtN⟩
        have htEq : t = (⟨m, hmLtN⟩ : Fin N).succ := Fin.ext (by simp [h2])
        rw [htEq]
        have hdS : d (⟨m, hmLtN⟩ : Fin N).succ = 0 := congrFun hd _
        have hHnext : H (⟨m, hmLtN⟩ : Fin N).succ = 0 := hH_ge _ (by simp)
        have hHprev : H (⟨m, hmLtN⟩ : Fin N).castSucc =
            (1 + r0) ^ m * (b₀ - headroomKnot A₀ cBar rho r0 g m) :=
          hH_le m le_rfl (by omega)
        have hExh := exhaust_step_eq A₀ cBar rho r0 g b₀ hr0 m
        simp only [headroomSurplus] at hStep
        rw [hHnext, hHprev, hdS] at hStep
        linarith
      · have hgt : m + 1 < (t : ℕ) := by omega
        rcases Fin.eq_succ_of_ne_zero (show t ≠ 0 by intro h; rw [h] at hgt; simp at hgt) with ⟨t', rfl⟩
        have hStep := hF.2.2 t'
        have ht'Ge : m + 1 ≤ (t' : ℕ) := by simp at hgt; omega
        have hH1 : H t'.succ = 0 := hH_ge t'.succ (by simp; omega)
        have hH0 : H t'.castSucc = 0 := hH_ge t'.castSucc (by simpa using ht'Ge)
        have hdS : d t'.succ = 0 := congrFun hd t'.succ
        rw [hH1, hH0, hdS] at hStep
        simp only [Fin.val_succ]
        linarith
    exact ⟨hH, hd, he⟩

/-- Capped hoarding + immediate payout case `H^{(k*)} ≤ b_0`, including the complete uniqueness
criterion and exact boundary-tie family when `k* < N` and `μ_{k*+1} = 1`. -/
lemma hoarding_capped_case {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g)
    (hb0 : headroomKnot A₀ cBar rho r0 g (kStar N r0 r lam) ≤ K₀ - cBar * A₀) :
    let b₀ := K₀ - cBar * A₀
    let ks := kStar N r0 r lam
    let Hcap : Fin (N + 1) → ℝ :=
      fun t => if (t : ℕ) ≤ ks then
        (1 + r0) ^ (t : ℕ) * (headroomKnot A₀ cBar rho r0 g ks - headroomKnot A₀ cBar rho r0 g (t : ℕ))
      else 0
    let dcap : Fin (N + 1) → ℝ :=
      fun t => if t = 0 then b₀ - headroomKnot A₀ cBar rho r0 g ks else 0
    let ecap : Fin (N + 1) → ℝ :=
      fun t => if (t : ℕ) ≤ ks then 0 else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
    IsFeasiblePlan K₀ A₀ cBar rho r0 g Hcap dcap ecap ∧
    IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (ks + 1) b₀) ∧
    optValue N K₀ A₀ cBar rho r0 r lam g gT =
      coreFranchiseValue N A₀ cBar rho r g gT +
        bellmanPiece N A₀ cBar rho r0 r lam g (ks + 1) b₀ ∧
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
              else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)))) := by
  have hP0 := hP
  rcases hP with ⟨hN, hA, hc, _, hr, hr0, hr0r, hlam, hg, _, _⟩
  have h1r0 : 0 < 1 + r0 := by linarith
  have h1r : 0 < 1 + r := by linarith
  have h1rne : 1 + r ≠ 0 := ne_of_gt h1r
  have hInvGt : 1 < (1 + r) / (1 + r0) := (one_lt_div h1r0).mpr (by linarith)
  have hKnotMono := (headroomKnot_strictMono hA hc hr0 hg hgR).monotone
  set b₀ : ℝ := K₀ - cBar * A₀
  set ks : ℕ := kStar N r0 r lam
  have hksN : ks ≤ N := kStar_le N r0 r lam
  have hks_gt : 1 < shadowLadder r0 r lam ks := one_lt_shadowLadder_kStar N hlam
  set Hcap : Fin (N + 1) → ℝ :=
    fun t => if (t : ℕ) ≤ ks then
      (1 + r0) ^ (t : ℕ) * (headroomKnot A₀ cBar rho r0 g ks - headroomKnot A₀ cBar rho r0 g (t : ℕ))
    else 0
  set dcap : Fin (N + 1) → ℝ :=
    fun t => if t = 0 then b₀ - headroomKnot A₀ cBar rho r0 g ks else 0
  set ecap : Fin (N + 1) → ℝ :=
    fun t => if (t : ℕ) ≤ ks then 0 else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)
  have hFeas : IsFeasiblePlan K₀ A₀ cBar rho r0 g Hcap dcap ecap := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [Hcap]
        split_ifs with ht
        · exact mul_nonneg (pow_nonneg h1r0.le _) (by linarith [hKnotMono ht])
        · exact le_rfl
      · dsimp only [dcap]
        split_ifs
        · linarith
        · exact le_rfl
      · dsimp only [ecap]
        split_ifs with ht
        · exact le_rfl
        · cases htv : (t : ℕ) with
          | zero => omega
          | succ k =>
              simp only [headroomSurplus]
              linarith [deficit_nonneg hA hc hg hgR k]
    · simp only [Hcap, dcap, ecap, Fin.val_zero, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
        headroomKnot_zero, sub_zero, headroomSurplus]
      ring
    · intro t
      simp only [Hcap, dcap, ecap, Fin.val_succ, Fin.val_castSucc, Fin.succ_ne_zero,
        ↓reduceIte, headroomSurplus]
      rcases lt_trichotomy (t : ℕ) ks with hlt | heq | hgt
      · have h1 : (t : ℕ) + 1 ≤ ks := hlt
        have h2 : (t : ℕ) ≤ ks := le_of_lt hlt
        simp only [h1, h2, ↓reduceIte, add_zero, sub_zero]
        exact burn_step_eq A₀ cBar rho r0 g (headroomKnot A₀ cBar rho r0 g ks) hr0 (t : ℕ)
      · rw [heq]
        have h1 : ¬ ks + 1 ≤ ks := by omega
        have h2 : ks ≤ ks := le_rfl
        simp only [h1, h2, ↓reduceIte, sub_self, mul_zero]
        ring
      · have h1 : ¬ (t : ℕ) + 1 ≤ ks := by omega
        have h2 : ¬ (t : ℕ) ≤ ks := by omega
        simp only [h1, h2, ↓reduceIte]
        ring
  have hDual : IsDualFeasible r0 r lam (hoardingDual N r0 r lam (ks + 1)) :=
    hoardingDual_feasible hr0 hr0r hlam (ks + 1)
  have hnotle : ¬ ks + 1 ≤ kStar N r0 r lam := by omega
  have hqSuccGt1 : ∀ t : Fin N, 1 < hoardingDual N r0 r lam (ks + 1) t.succ := by
    intro t
    unfold hoardingDual
    simp only [hnotle, ↓reduceIte, Fin.val_succ]
    split_ifs with ht
    · exact one_lt_pow₀ hInvGt (Nat.succ_ne_zero _)
    · linarith
  have hqLastGt1 : 1 < hoardingDual N r0 r lam (ks + 1) (Fin.last N) := by
    have hLast : Fin.last N = (⟨N - 1, Nat.sub_lt hN (by omega)⟩ : Fin N).succ := by
      ext; simp; omega
    rw [hLast]
    exact hqSuccGt1 _
  have hqLtU : ∀ t : Fin (N + 1), (t : ℕ) ≤ ks → hoardingDual N r0 r lam (ks + 1) t < 1 + lam := by
    intro t ht
    unfold hoardingDual
    have ht' : (t : ℕ) ≤ kStar N r0 r lam := ht
    simp only [hnotle, ↓reduceIte, ht']
    have hle : ((1 + r) / (1 + r0)) ^ (t : ℕ) ≤ ((1 + r) / (1 + r0)) ^ ks :=
      pow_le_pow_right₀ hInvGt.le ht
    have hksInv : ((1 + r) / (1 + r0)) ^ ks < 1 + lam := by
      have hPowPos : 0 < ((1 + r) / (1 + r0)) ^ ks := pow_pos (by linarith) ks
      have hCancel : ((1 + r0) / (1 + r)) ^ ks * ((1 + r) / (1 + r0)) ^ ks = 1 := by
        rw [← mul_pow]
        have : ((1 + r0) / (1 + r)) * ((1 + r) / (1 + r0)) = 1 := by
          field_simp [ne_of_gt h1r0, ne_of_gt h1r]
        rw [this, one_pow]
      have hmul := mul_lt_mul_of_pos_right hks_gt hPowPos
      unfold shadowLadder at hmul
      rw [one_mul, mul_assoc, hCancel, mul_one] at hmul
      exact hmul
    linarith
  have hqEqU : ∀ t : Fin (N + 1), ks < (t : ℕ) → hoardingDual N r0 r lam (ks + 1) t = 1 + lam := by
    intro t ht
    unfold hoardingDual
    have hnot : ¬ (t : ℕ) ≤ kStar N r0 r lam := by omega
    simp [hnotle, hnot]
  have hCarryZeroLt : ∀ t : Fin N, (t : ℕ) < ks →
      hoardingDual N r0 r lam (ks + 1) t.castSucc -
        (1 + r0) / (1 + r) * hoardingDual N r0 r lam (ks + 1) t.succ = 0 := by
    intro t ht
    unfold hoardingDual
    have h1 : (t : ℕ) ≤ kStar N r0 r lam := by omega
    have h2 : (t : ℕ) + 1 ≤ kStar N r0 r lam := by omega
    simp only [hnotle, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, h1, h2, pow_succ]
    field_simp [ne_of_gt h1r0, ne_of_gt h1r]
    ring
  have hCarryStrictGt : ∀ t : Fin N, ks < (t : ℕ) →
      0 < hoardingDual N r0 r lam (ks + 1) t.castSucc -
        (1 + r0) / (1 + r) * hoardingDual N r0 r lam (ks + 1) t.succ := by
    intro t ht
    rw [hqEqU t.castSucc (by simpa using ht), hqEqU t.succ (by simp; omega)]
    have hRatio : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
    nlinarith
  have hCarryAtKs : ∀ (hksLt : ks < N),
      hoardingDual N r0 r lam (ks + 1) (⟨ks, hksLt⟩ : Fin N).castSucc -
        (1 + r0) / (1 + r) * hoardingDual N r0 r lam (ks + 1) (⟨ks, hksLt⟩ : Fin N).succ =
      ((1 + r) / (1 + r0)) ^ ks * (1 - shadowLadder r0 r lam (ks + 1)) := by
    intro hksLt
    unfold hoardingDual
    have h1 : ks ≤ kStar N r0 r lam := le_rfl
    simp only [hnotle, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, h1, shadowLadder, pow_succ]
    have hCancel : ((1 + r) / (1 + r0)) ^ ks * ((1 + r0) / (1 + r)) ^ ks = 1 := by
      rw [← mul_pow]
      have : ((1 + r) / (1 + r0)) * ((1 + r0) / (1 + r)) = 1 := by
        field_simp [ne_of_gt h1r0, ne_of_gt h1r]
      rw [this, one_pow]
    calc
      ((1 + r) / (1 + r0)) ^ ks - (1 + r0) / (1 + r) * (1 + lam)
          = ((1 + r) / (1 + r0)) ^ ks -
            (((1 + r) / (1 + r0)) ^ ks * ((1 + r0) / (1 + r)) ^ ks) *
              ((1 + r0) / (1 + r) * (1 + lam)) := by rw [hCancel, one_mul]
      _ = ((1 + r) / (1 + r0)) ^ ks *
            (1 - (1 + lam) * (((1 + r0) / (1 + r)) ^ ks * ((1 + r0) / (1 + r)))) := by ring
  have hEqDual :
      planValue A₀ cBar rho r lam g gT Hcap dcap ecap =
      dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (ks + 1)) := by
    apply ((weak_duality_and_complementary_slackness (by linarith) hFeas).2 hDual).2.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      rcases lt_trichotomy (t : ℕ) ks with hlt | heq | hgt
      · rw [hCarryZeroLt t hlt, mul_zero]
      · have hH : Hcap t.castSucc = 0 := by simp [Hcap, heq]
        simp [hH]
      · have hH : Hcap t.castSucc = 0 := by
          have : ¬ (t : ℕ) ≤ ks := by omega
          simp [Hcap, this]
        simp [hH]
    · have hH : Hcap (Fin.last N) = 0 := by
        dsimp only [Hcap]
        split_ifs with h
        · have : N = ks := le_antisymm h hksN
          simp [this]
        · rfl
      simp [hH]
    · intro t
      by_cases ht : t = 0
      · subst ht
        have hq0 : hoardingDual N r0 r lam (ks + 1) 0 = 1 := by
          unfold hoardingDual; simp [hnotle]
        rw [hq0]; ring
      · have hd0 : dcap t = 0 := by simp [dcap, ht]
        simp [hd0]
    · intro t
      by_cases ht : (t : ℕ) ≤ ks
      · have he0 : ecap t = 0 := by simp [ecap, ht]
        simp [he0]
      · rw [hqEqU t (by omega)]; ring
  have hGrMain := isGreatest_optValue_of_dual (by linarith) hFeas hDual hEqDual
  have hBoundEq := hoardingDual_bound_eq (N := N) (K₀ := K₀) (A₀ := A₀) (cBar := cBar)
    (rho := rho) (r0 := r0) (r := r) (lam := lam) (g := g) (gT := gT) hr0 hr (ks + 1)
  rw [hBoundEq] at hGrMain
  -- Common structural consequences of optimality for b_0 ≥ H^{(ks)}
  have hCommon : ∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
      planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
      (∀ t : Fin N, d t.succ = 0) ∧
      (∀ t : Fin (N + 1), (t : ℕ) ≤ ks → e t = 0) ∧
      (∀ t : Fin (N + 1), ks < (t : ℕ) → H t = 0) ∧
      (∀ t : Fin (N + 1), (t : ℕ) ≤ ks →
        H t = (1 + r0) ^ (t : ℕ) * (H 0 - headroomKnot A₀ cBar rho r0 g (t : ℕ))) ∧
      d 0 = b₀ - H 0 := by
    intro H d e hF hOpt
    have hEqD : planValue A₀ cBar rho r lam g gT H d e =
        dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (ks + 1)) := by
      rw [hOpt, hGrMain.2, hBoundEq]
    have hCS := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual).2.mp hEqD
    have hdSucc : ∀ t : Fin N, d t.succ = 0 := by
      intro t
      have h := hCS.2.2.1 t.succ
      have hdiv : d t.succ / (1 + r) ^ (t.succ : ℕ) = 0 :=
        (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt (hqSuccGt1 t)))
      exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
    have hEle : ∀ t : Fin (N + 1), (t : ℕ) ≤ ks → e t = 0 := by
      intro t ht
      have h := hCS.2.2.2 t
      have hdiv : e t / (1 + r) ^ (t : ℕ) = 0 :=
        (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt (hqLtU t ht)))
      exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
    have hHgt : ∀ t : Fin (N + 1), ks < (t : ℕ) → H t = 0 := by
      intro t ht
      by_cases hlast : t = Fin.last N
      · subst hlast
        have h := hCS.2.1
        have hdiv : H (Fin.last N) / (1 + r) ^ N = 0 :=
          (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt hqLastGt1))
        exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
      · have hlt : (t : ℕ) < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt)
          (fun heq => hlast (Fin.ext heq))
        have h := hCS.1 ⟨(t : ℕ), hlt⟩
        have hdiv : H (Fin.castSucc ⟨(t : ℕ), hlt⟩) / (1 + r) ^ (t : ℕ) = 0 :=
          (mul_eq_zero.mp h).resolve_right (ne_of_gt (hCarryStrictGt ⟨(t : ℕ), hlt⟩ ht))
        have h0 : H (Fin.castSucc ⟨(t : ℕ), hlt⟩) = 0 :=
          (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
        simpa [Fin.castSucc_mk] using h0
    have hHle : ∀ k : ℕ, k ≤ ks → ∀ (hkN : k < N + 1),
        H ⟨k, hkN⟩ = (1 + r0) ^ k * (H 0 - headroomKnot A₀ cBar rho r0 g k) := by
      intro k
      induction k with
      | zero =>
          intro _ _
          simp only [pow_zero, one_mul, headroomKnot_zero, sub_zero]
          rfl
      | succ k ih =>
          intro hk hkN
          have hkLtN : k < N := by omega
          have hPrev := ih (Nat.le_of_succ_le hk) (by omega)
          have hStep := hF.2.2 ⟨k, hkLtN⟩
          have hdS := hdSucc ⟨k, hkLtN⟩
          have heS := hEle ⟨k + 1, hkN⟩ hk
          have hBurn := burn_step_eq A₀ cBar rho r0 g (H 0) hr0 k
          simp only [Fin.succ_mk, Fin.castSucc_mk, headroomSurplus] at hStep hdS
          rw [hPrev, hdS, heS] at hStep
          linarith
    have hd0 : d 0 = b₀ - H 0 := by
      have h0 := hF.2.1
      have he0 := hEle 0 (Nat.zero_le ks)
      simp only [headroomSurplus] at h0
      linarith
    exact ⟨hdSucc, hEle, hHgt, fun t ht => hHle (t : ℕ) ht t.isLt, hd0⟩
  -- Uniqueness helper once H 0 = H^{(ks)} is established
  have hEqFromH0 : ∀ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e →
      planValue A₀ cBar rho r lam g gT H d e = optValue N K₀ A₀ cBar rho r0 r lam g gT →
      H 0 = headroomKnot A₀ cBar rho r0 g ks →
      H = Hcap ∧ d = dcap ∧ e = ecap := by
    intro H d e hF hOpt hH0
    rcases hCommon H d e hF hOpt with ⟨hdSucc, hEle, hHgt, hHle, hd0⟩
    have hH : H = Hcap := by
      funext t
      dsimp only [Hcap]
      split_ifs with ht
      · rw [hHle t ht, hH0]
      · exact hHgt t (by omega)
    have hd : d = dcap := by
      funext t
      by_cases ht : t = 0
      · subst ht; simp [dcap, hd0, hH0]
      · rcases Fin.eq_succ_of_ne_zero ht with ⟨t', rfl⟩
        simp [dcap, Fin.succ_ne_zero, hdSucc t']
    have he : e = ecap := by
      funext t
      dsimp only [ecap]
      split_ifs with ht
      · exact hEle t ht
      · rcases Fin.eq_succ_of_ne_zero (show t ≠ 0 by intro h; subst h; simp at ht) with ⟨t', rfl⟩
        have hStep := hF.2.2 t'
        have hHt' : H t'.castSucc = 0 := by
          rw [hH]
          dsimp only [Hcap]
          split_ifs with h
          · simp only [Fin.val_castSucc] at h
            simp only [Fin.val_succ] at ht
            have hEq : (t' : ℕ) = ks := by omega
            simp [hEq]
          · rfl
        have hHnext : H t'.succ = 0 := hHgt t'.succ (by simp at ht ⊢; omega)
        have hdS := hdSucc t'
        rw [hHt', hHnext, hdS] at hStep
        simp only [Fin.val_succ]
        linarith
    exact ⟨hH, hd, he⟩
  refine ⟨hFeas, hGrMain.1, hGrMain.2, ?_, ?_, ?_⟩
  · rw [hEqDual, hBoundEq, hGrMain.2]
  · -- Strict uniqueness branch
    intro hUniq H d e hF hOpt
    apply hEqFromH0 H d e hF hOpt
    rcases hUniq with hbEq | hksEqN | hStrictTie
    · -- b₀ = H^{(ks)}
      by_cases hks0 : ks = 0
      · have hb0zero : b₀ = 0 := by rw [hbEq, hks0, headroomKnot_zero]
        have hDual0 : IsDualFeasible r0 r lam (hoardingDual N r0 r lam 0) :=
          hoardingDual_feasible hr0 hr0r hlam 0
        have hq0 : ∀ t : Fin (N + 1), hoardingDual N r0 r lam 0 t = 1 + lam := by
          intro t; unfold hoardingDual; simp
        have hOptEq0 : planValue A₀ cBar rho r lam g gT H d e =
            dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam 0) := by
          rw [hOpt, hGrMain.2, hoardingDual_bound_eq hr0 hr 0]
          have hbEq' : K₀ - cBar * A₀ = headroomKnot A₀ cBar rho r0 g ks := hbEq
          rw [hbEq', ← bellmanPiece_eq_cap_at_kStar]
          simp [ks, hks0]
        have hCS0 := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual0).2.mp hOptEq0
        have h0 := hCS0.1 ⟨0, hN⟩
        rw [hq0 _, hq0 _] at h0
        have hRatio : (1 + r0) / (1 + r) < 1 := (div_lt_one h1r).mpr (by linarith)
        have hPos : 0 < (1 + lam) - (1 + r0) / (1 + r) * (1 + lam) := by nlinarith
        have hH0z : H 0 = 0 := by
          have := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hPos)
          simpa using this
        rw [hks0, headroomKnot_zero]
        exact hH0z
      · -- ks ≥ 1: use partial case with m = ks - 1!
        have hmLt : ks - 1 < ks := Nat.sub_lt (Nat.pos_of_ne_zero hks0) (by omega)
        have hmSucc : ks - 1 + 1 = ks := Nat.sub_add_cancel (Nat.pos_of_ne_zero hks0)
        have hlo : headroomKnot A₀ cBar rho r0 g (ks - 1) ≤ K₀ - cBar * A₀ := by
          change headroomKnot A₀ cBar rho r0 g (ks - 1) ≤ b₀
          rw [hbEq]
          exact hKnotMono (Nat.sub_le ks 1)
        have hhi : K₀ - cBar * A₀ ≤ headroomKnot A₀ cBar rho r0 g (ks - 1 + 1) := by
          rw [hmSucc]; exact le_of_eq hbEq
        have hPart := hoarding_partial_case hP0 hgR hmLt hlo hhi
        have hUniqP := hPart.2.2.2.2 H d e hF hOpt
        have hH0 := congrFun hUniqP.1 0
        have hbEq' : K₀ - cBar * A₀ = headroomKnot A₀ cBar rho r0 g ks := hbEq
        simpa [headroomKnot_zero, hbEq'] using hH0
    · -- ks = N: H(Fin.last N) = 0 forces H 0 = H^{(ks)}
      rcases hCommon H d e hF hOpt with ⟨_, _, _, hHle, _⟩
      have hEqD : planValue A₀ cBar rho r lam g gT H d e =
          dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (ks + 1)) := by
        rw [hOpt, hGrMain.2, hBoundEq]
      have hCS := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual).2.mp hEqD
      have hHN : H (Fin.last N) = 0 := by
        have hdiv : H (Fin.last N) / (1 + r) ^ N = 0 :=
          (mul_eq_zero.mp hCS.2.1).resolve_right (sub_ne_zero.mpr (ne_of_gt hqLastGt1))
        exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
      have hForm := hHle (Fin.last N) (by simp [hksEqN])
      rw [hHN, Fin.val_last] at hForm
      have hSub0 : H 0 - headroomKnot A₀ cBar rho r0 g N = 0 :=
        (mul_eq_zero.mp hForm.symm).resolve_left (pow_ne_zero _ (ne_of_gt h1r0))
      rw [hksEqN]; linarith
    · -- ks < N and μ_{ks+1} < 1: strict carry slack at t = ks forces H(ks) = 0
      by_cases hksEqN : ks = N
      · -- already handled if ks = N
        rcases hCommon H d e hF hOpt with ⟨_, _, _, hHle, _⟩
        have hEqD : planValue A₀ cBar rho r lam g gT H d e =
            dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (ks + 1)) := by
          rw [hOpt, hGrMain.2, hBoundEq]
        have hCS := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual).2.mp hEqD
        have hHN : H (Fin.last N) = 0 := by
          have hdiv : H (Fin.last N) / (1 + r) ^ N = 0 :=
            (mul_eq_zero.mp hCS.2.1).resolve_right (sub_ne_zero.mpr (ne_of_gt hqLastGt1))
          exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
        have hForm := hHle (Fin.last N) (by simp [hksEqN])
        rw [hHN, Fin.val_last] at hForm
        have hSub0 : H 0 - headroomKnot A₀ cBar rho r0 g N = 0 :=
          (mul_eq_zero.mp hForm.symm).resolve_left (pow_ne_zero _ (ne_of_gt h1r0))
        rw [hksEqN]; linarith
      · have hksLt : ks < N := Nat.lt_of_le_of_ne hksN hksEqN
        rcases hCommon H d e hF hOpt with ⟨_, _, _, hHle, _⟩
        have hEqD : planValue A₀ cBar rho r lam g gT H d e =
            dualBound K₀ A₀ cBar rho r g gT (hoardingDual N r0 r lam (ks + 1)) := by
          rw [hOpt, hGrMain.2, hBoundEq]
        have hCS := ((weak_duality_and_complementary_slackness (by linarith) hF).2 hDual).2.mp hEqD
        have hSlack := hCS.1 ⟨ks, hksLt⟩
        rw [hCarryAtKs hksLt] at hSlack
        have hSlackPos : 0 < ((1 + r) / (1 + r0)) ^ ks * (1 - shadowLadder r0 r lam (ks + 1)) :=
          mul_pos (pow_pos (by linarith) ks) (sub_pos.mpr hStrictTie)
        have hdiv : H (⟨ks, hksLt⟩ : Fin N).castSucc / (1 + r) ^ ks = 0 :=
          (mul_eq_zero.mp hSlack).resolve_right (ne_of_gt hSlackPos)
        have hHks0 : H (⟨ks, hksLt⟩ : Fin N).castSucc = 0 :=
          (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero _ h1rne)
        have hForm := hHle (⟨ks, hksLt⟩ : Fin N).castSucc (by simp)
        rw [hHks0] at hForm
        simp only [Fin.val_castSucc] at hForm
        have hSub0 : H 0 - headroomKnot A₀ cBar rho r0 g ks = 0 :=
          (mul_eq_zero.mp hForm.symm).resolve_left (pow_ne_zero _ (ne_of_gt h1r0))
        linarith
  · -- Exact boundary tie case: b₀ > H^{(ks)}, ks < N, and μ_{ks+1} = 1
    rintro ⟨hbGt, hksLt, hTie⟩
    refine ⟨lt_min hbGt (headroomKnot_strictMono hA hc hr0 hg hgR (Nat.lt_succ_self ks)), ?_⟩
    intro H d e
    constructor
    · rintro ⟨hF, hOpt⟩
      rcases hCommon H d e hF hOpt with ⟨hdSucc, hEle, hHgt, hHle, hd0⟩
      refine ⟨H 0, ?_, ?_, ?_, ?_, ?_⟩
      · have hHksNonneg : 0 ≤ H (⟨ks, hksLt⟩ : Fin N).castSucc := (hF.1 _).1
        rw [hHle (⟨ks, hksLt⟩ : Fin N).castSucc (by simp)] at hHksNonneg
        simp only [Fin.val_castSucc] at hHksNonneg
        have hSubNonneg : 0 ≤ H 0 - headroomKnot A₀ cBar rho r0 g ks :=
          nonneg_of_mul_nonneg_right hHksNonneg (pow_pos h1r0 ks)
        linarith
      · refine le_min ?_ ?_
        · have hd0Nonneg : 0 ≤ d 0 := (hF.1 0).2.1
          linarith
        · have hStep := hF.2.2 ⟨ks, hksLt⟩
          have hHnext : H (⟨ks, hksLt⟩ : Fin N).succ = 0 := hHgt _ (by simp)
          have hHprev := hHle (⟨ks, hksLt⟩ : Fin N).castSucc (by simp)
          have hdS := hdSucc ⟨ks, hksLt⟩
          have heNonneg : 0 ≤ e (⟨ks, hksLt⟩ : Fin N).succ := (hF.1 _).2.2
          have hExh := exhaust_step_eq A₀ cBar rho r0 g (H 0) hr0 ks
          simp only [Fin.val_castSucc, headroomSurplus] at hStep hHprev
          rw [hHnext, hHprev, hdS] at hStep
          have heEq : e (⟨ks, hksLt⟩ : Fin N).succ =
              (1 + r0) ^ (ks + 1) * (headroomKnot A₀ cBar rho r0 g (ks + 1) - H 0) := by
            linarith
          rw [heEq] at heNonneg
          have hSubNonneg : 0 ≤ headroomKnot A₀ cBar rho r0 g (ks + 1) - H 0 :=
            nonneg_of_mul_nonneg_right heNonneg (pow_pos h1r0 (ks + 1))
          linarith
      · funext t
        split_ifs with ht
        · exact hHle t ht
        · exact hHgt t (by omega)
      · funext t
        by_cases ht : t = 0
        · subst ht; simp [hd0]
        · rcases Fin.eq_succ_of_ne_zero ht with ⟨t', rfl⟩
          simp [Fin.succ_ne_zero, hdSucc t']
      · funext t
        split_ifs with h1 h2
        · exact hEle t h1
        · have htEq : t = (⟨ks, hksLt⟩ : Fin N).succ := Fin.ext (by simp [h2])
          rw [htEq]
          have hStep := hF.2.2 ⟨ks, hksLt⟩
          have hHnext : H (⟨ks, hksLt⟩ : Fin N).succ = 0 := hHgt _ (by simp)
          have hHprev := hHle (⟨ks, hksLt⟩ : Fin N).castSucc (by simp)
          have hdS := hdSucc ⟨ks, hksLt⟩
          have hExh := exhaust_step_eq A₀ cBar rho r0 g (H 0) hr0 ks
          simp only [Fin.val_castSucc, headroomSurplus] at hStep hHprev
          rw [hHnext, hHprev, hdS] at hStep
          linarith
        · have hgt : ks + 1 < (t : ℕ) := by omega
          rcases Fin.eq_succ_of_ne_zero (show t ≠ 0 by intro h; rw [h] at hgt; simp at hgt) with ⟨t', rfl⟩
          have hStep := hF.2.2 t'
          have hH1 : H t'.succ = 0 := hHgt t'.succ (by simp at hgt ⊢; omega)
          have hH0 : H t'.castSucc = 0 := hHgt t'.castSucc (by simp at hgt ⊢; omega)
          have hdS := hdSucc t'
          rw [hH1, hH0, hdS] at hStep
          simp only [Fin.val_succ]
          linarith
    · rintro ⟨H₀, hH0lo, hH0hi, rfl, rfl, rfl⟩
      have hH0leb : H₀ ≤ b₀ := le_trans hH0hi (min_le_left _ _)
      have hH0leK1 : H₀ ≤ headroomKnot A₀ cBar rho r0 g (ks + 1) :=
        le_trans hH0hi (min_le_right _ _)
      have hFeasH0 : IsFeasiblePlan K₀ A₀ cBar rho r0 g
          (fun t : Fin (N + 1) => if (t : ℕ) ≤ ks then
            (1 + r0) ^ (t : ℕ) * (H₀ - headroomKnot A₀ cBar rho r0 g (t : ℕ)) else 0)
          (fun t : Fin (N + 1) => if t = 0 then b₀ - H₀ else 0)
          (fun t : Fin (N + 1) =>
            if (t : ℕ) ≤ ks then 0
            else if (t : ℕ) = ks + 1 then
              (1 + r0) ^ (ks + 1) * (headroomKnot A₀ cBar rho r0 g (ks + 1) - H₀)
            else -headroomSurplus K₀ A₀ cBar rho g (t : ℕ)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro t
          refine ⟨?_, ?_, ?_⟩
          · dsimp only
            split_ifs with ht
            · exact mul_nonneg (pow_nonneg h1r0.le _) (by linarith [hKnotMono ht])
            · exact le_rfl
          · dsimp only
            split_ifs
            · linarith
            · exact le_rfl
          · dsimp only
            split_ifs with h1 h2
            · exact le_rfl
            · exact mul_nonneg (pow_nonneg h1r0.le _) (by linarith)
            · cases htv : (t : ℕ) with
              | zero => omega
              | succ k =>
                  simp only [headroomSurplus]
                  linarith [deficit_nonneg hA hc hg hgR k]
        · simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
            headroomKnot_zero, sub_zero, headroomSurplus]
          ring
        · intro t
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.succ_ne_zero, ↓reduceIte,
            headroomSurplus]
          rcases lt_trichotomy (t : ℕ) ks with hlt | heq | hgt
          · have h1 : (t : ℕ) + 1 ≤ ks := hlt
            have h2 : (t : ℕ) ≤ ks := le_of_lt hlt
            simp only [h1, h2, ↓reduceIte, add_zero, sub_zero]
            exact burn_step_eq A₀ cBar rho r0 g H₀ hr0 (t : ℕ)
          · have h1 : ¬ ks + 1 ≤ ks := by omega
            have h2 : ks ≤ ks := le_rfl
            simp only [heq, h1, h2, ↓reduceIte]
            exact exhaust_step_eq A₀ cBar rho r0 g H₀ hr0 ks
          · have h1 : ¬ (t : ℕ) + 1 ≤ ks := by omega
            have h2 : ¬ (t : ℕ) ≤ ks := by omega
            have h3 : (t : ℕ) + 1 ≠ ks + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            ring
      refine ⟨hFeasH0, ?_⟩
      rw [hGrMain.2, ← hBoundEq]
      apply ((weak_duality_and_complementary_slackness (by linarith) hFeasH0).2 hDual).2.mpr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t
        rcases lt_trichotomy (t : ℕ) ks with hlt | heq | hgt
        · rw [hCarryZeroLt t hlt, mul_zero]
        · have htEq : t = ⟨ks, hksLt⟩ := Fin.ext heq
          rw [htEq, hCarryAtKs hksLt, hTie]
          ring
        · have hnot : ¬ (t : ℕ) ≤ ks := by omega
          simp [hnot]
      · have hnot : ¬ N ≤ ks := by omega
        simp [hnot]
      · intro t
        by_cases ht : t = 0
        · subst ht
          have hq0 : hoardingDual N r0 r lam (ks + 1) 0 = 1 := by
            unfold hoardingDual; simp [hnotle]
          rw [hq0]; ring
        · simp [ht]
      · intro t
        by_cases ht : (t : ℕ) ≤ ks
        · simp [ht]
        · rw [hqEqU t (by omega)]; ring

/-! ### 6. Knot-interval decomposition -/

/-- For any `b_0 ∈ [0, H^{(ks)})`, there exists a unique index `m < ks` with
`H^{(m)} ≤ b_0 < H^{(m+1)}`. -/
lemma exists_knot_interval {A₀ cBar rho r0 g : ℝ}
    {ks : ℕ} {b₀ : ℝ}
    (hlo : 0 ≤ b₀) (hhi : b₀ < headroomKnot A₀ cBar rho r0 g ks) :
    ∃ m : ℕ, m < ks ∧
      headroomKnot A₀ cBar rho r0 g m ≤ b₀ ∧
      b₀ < headroomKnot A₀ cBar rho r0 g (m + 1) := by
  induction ks with
  | zero =>
      rw [headroomKnot_zero] at hhi
      linarith
  | succ k ih =>
      by_cases hlt : b₀ < headroomKnot A₀ cBar rho r0 g k
      · obtain ⟨m, hmk, h1, h2⟩ := ih hlt
        exact ⟨m, Nat.lt_succ_of_lt hmk, h1, h2⟩
      · exact ⟨k, Nat.lt_succ_self k, not_lt.mp hlt, hhi⟩

end CapitalConstrainedBankPbv

end
