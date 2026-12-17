/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.Defs
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headroom Reduction, Scaling, and Weak Duality (`CapitalConstrainedBankPbv.Duality`)

Establishes the exact equivalence between raw CET1 capital evolution and the linear headroom
balance system, non-emptiness and positive scaling of feasible plans, and Proposition 2
(`weak_duality_and_complementary_slackness`).
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

lemma rwa_zero (A₀ g : ℝ) : rwa A₀ g 0 = A₀ := by
  simp [rwa]

lemma rwa_succ (A₀ g : ℝ) (t : ℕ) : rwa A₀ g (t + 1) = (1 + g) * rwa A₀ g t := by
  simp [rwa, pow_succ]
  ring

lemma rwa_pos {A₀ g : ℝ} (hA : 0 < A₀) (hg : -1 < g) (t : ℕ) : 0 < rwa A₀ g t := by
  unfold rwa
  have h1g : 0 < 1 + g := by linarith
  positivity

lemma rwa_scale (α A₀ g : ℝ) (t : ℕ) : rwa (α * A₀) g t = α * rwa A₀ g t := by
  simp [rwa, mul_assoc]

lemma coreFranchiseValue_scale (N : ℕ) (α A₀ cBar rho r g gT : ℝ) :
    coreFranchiseValue N (α * A₀) cBar rho r g gT =
      α * coreFranchiseValue N A₀ cBar rho r g gT := by
  simp only [coreFranchiseValue, rwa_scale]
  ring

lemma headroomSurplus_scale (α K₀ A₀ cBar rho g : ℝ) (t : ℕ) :
    headroomSurplus (α * K₀) (α * A₀) cBar rho g t =
      α * headroomSurplus K₀ A₀ cBar rho g t := by
  cases t with
  | zero =>
      simp only [headroomSurplus]
      ring
  | succ t =>
      simp only [headroomSurplus, rwa_scale]
      ring

/-- Exact equivalence between raw CET1 capital evolution `K_t^+ = c̄ A_t + H_t` and the linear
headroom balance system (Proposition 1, part 1). -/
theorem raw_feasible_iff_headroom_feasible {N : ℕ}
    {K₀ A₀ cBar rho r0 g : ℝ} {H d e : Fin (N + 1) → ℝ} :
    IsRawFeasiblePlan K₀ A₀ cBar rho r0 g
      (fun t => cBar * rwa A₀ g (t : ℕ) + H t) d e ↔
    IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e := by
  constructor
  · rintro ⟨hBnd, h0, hStep⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rcases hBnd t with ⟨hK, hd, he⟩
      exact ⟨by linarith, hd, he⟩
    · simp only [Fin.val_zero, rwa_zero] at h0
      simp only [headroomSurplus]
      linarith
    · intro t
      have ht := hStep t
      simp only [Fin.val_succ, Fin.val_castSucc, rwa_succ] at ht
      simp only [headroomSurplus]
      linarith
  · rintro ⟨hBnd, h0, hStep⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rcases hBnd t with ⟨hH, hd, he⟩
      exact ⟨by linarith, hd, he⟩
    · simp only [headroomSurplus] at h0
      simp only [Fin.val_zero, rwa_zero]
      linarith
    · intro t
      have ht := hStep t
      simp only [headroomSurplus] at ht
      simp only [Fin.val_succ, Fin.val_castSucc, rwa_succ]
      linarith

/-- The feasible set is always non-empty (even for `K₀ ≤ 0`): set `H_t = 0`,
`d_t = max(0, b_t)`, and `e_t = max(0, -b_t)`. -/
theorem exists_feasible_plan {N : ℕ} (K₀ A₀ cBar rho r0 g : ℝ) :
    ∃ H d e : Fin (N + 1) → ℝ, IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e := by
  refine ⟨fun _ => 0,
    fun t => max 0 (headroomSurplus K₀ A₀ cBar rho g (t : ℕ)),
    fun t => max 0 (-headroomSurplus K₀ A₀ cBar rho g (t : ℕ)), ?_, ?_, ?_⟩
  · intro t
    exact ⟨le_rfl, le_max_left _ _, le_max_left _ _⟩
  · simp only [Fin.val_zero, zero_add]
    rcases le_total 0 (headroomSurplus K₀ A₀ cBar rho g 0) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · intro t
    simp only [mul_zero, sub_zero, zero_add, Fin.val_succ]
    set x := headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1)
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Positive scaling `(K₀, A₀) ↦ (α K₀, α A₀)` preserves feasibility bijectively via
`(H, d, e) ↦ (α H, α d, α e)`. -/
lemma isFeasiblePlan_scale {N : ℕ} {α K₀ A₀ cBar rho r0 g : ℝ} (hα : 0 < α)
    {H d e : Fin (N + 1) → ℝ} :
    IsFeasiblePlan (α * K₀) (α * A₀) cBar rho r0 g
      (fun t => α * H t) (fun t => α * d t) (fun t => α * e t) ↔
    IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e := by
  have hαne : α ≠ 0 := ne_of_gt hα
  constructor
  · rintro ⟨hBnd, h0, hStep⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rcases hBnd t with ⟨hH, hd, he⟩
      exact ⟨nonneg_of_mul_nonneg_right hH hα,
        nonneg_of_mul_nonneg_right hd hα,
        nonneg_of_mul_nonneg_right he hα⟩
    · rw [headroomSurplus_scale] at h0
      exact mul_left_cancel₀ hαne (by linarith)
    · intro t
      have ht := hStep t
      rw [headroomSurplus_scale] at ht
      exact mul_left_cancel₀ hαne (by linarith)
  · rintro ⟨hBnd, h0, hStep⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rcases hBnd t with ⟨hH, hd, he⟩
      exact ⟨mul_nonneg hα.le hH, mul_nonneg hα.le hd, mul_nonneg hα.le he⟩
    · rw [headroomSurplus_scale]
      linarith [congrArg (α * ·) h0]
    · intro t
      rw [headroomSurplus_scale]
      have ht := congrArg (α * ·) (hStep t)
      linarith

/-- Objective present value is positively homogeneous of degree 1 in `(A₀, H, d, e)`. -/
lemma planValue_scale {N : ℕ} (α A₀ cBar rho r lam g gT : ℝ)
    (H d e : Fin (N + 1) → ℝ) :
    planValue (α * A₀) cBar rho r lam g gT
      (fun t => α * H t) (fun t => α * d t) (fun t => α * e t) =
    α * planValue A₀ cBar rho r lam g gT H d e := by
  unfold planValue
  rw [coreFranchiseValue_scale]
  have hsum :
      (∑ t : Fin (N + 1), (α * d t - (1 + lam) * (α * e t)) / (1 + r) ^ (t : ℕ)) =
      α * (∑ t : Fin (N + 1), (d t - (1 + lam) * e t) / (1 + r) ^ (t : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hsum]
  ring

/-- Proposition 2 (Weak-Duality Shadow-Price Invariant and Complementary Slackness):
for every feasible plan `(H, d, e)` and every real shadow-price sequence `q = (q_0, ..., q_N)`,
the exact 4-sum telescoping duality gap identity holds; whenever `q` is dual-feasible, weak
duality `V(H, d, e) ≤ dualBound(q)` holds with equality if and only if every complementary
slackness term vanishes. -/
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
  have h1r : 0 < 1 + r := by linarith
  have h1rne : 1 + r ≠ 0 := ne_of_gt h1r
  rcases hFeas with ⟨hBnd, hBal0, hBalStep⟩
  have hIdent :
      dualBound K₀ A₀ cBar rho r g gT q - planValue A₀ cBar rho r lam g gT H d e =
      (∑ t : Fin N,
        H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ)) +
      H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) +
      (∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1)) +
      (∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t)) := by
    unfold dualBound planValue
    have hDualSplit :
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * headroomSurplus K₀ A₀ cBar rho g (t : ℕ)) =
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * H t) -
        (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * ((1 + r0) * H t.castSucc)) +
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * d t) -
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * e t) := by
      rw [Fin.sum_univ_succ (f := fun t : Fin (N + 1) =>
        q t / (1 + r) ^ (t : ℕ) * headroomSurplus K₀ A₀ cBar rho g (t : ℕ))]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, div_one]
      rw [← hBal0]
      have hStepSum :
          (∑ t : Fin N,
            q t.succ / (1 + r) ^ ((t : ℕ) + 1) *
              headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1)) =
          (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * H t.succ) -
          (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * ((1 + r0) * H t.castSucc)) +
          (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * d t.succ) -
          (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * e t.succ) := by
        have hEach : ∀ t : Fin N,
            q t.succ / (1 + r) ^ ((t : ℕ) + 1) *
              headroomSurplus K₀ A₀ cBar rho g ((t : ℕ) + 1) =
            q t.succ / (1 + r) ^ ((t : ℕ) + 1) * H t.succ -
            q t.succ / (1 + r) ^ ((t : ℕ) + 1) * ((1 + r0) * H t.castSucc) +
            q t.succ / (1 + r) ^ ((t : ℕ) + 1) * d t.succ -
            q t.succ / (1 + r) ^ ((t : ℕ) + 1) * e t.succ := by
          intro t
          rw [← hBalStep t]
          ring
        simp_rw [hEach, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hStepSum]
      rw [Fin.sum_univ_succ (f := fun t : Fin (N + 1) => q t / (1 + r) ^ (t : ℕ) * H t),
          Fin.sum_univ_succ (f := fun t : Fin (N + 1) => q t / (1 + r) ^ (t : ℕ) * d t),
          Fin.sum_univ_succ (f := fun t : Fin (N + 1) => q t / (1 + r) ^ (t : ℕ) * e t)]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, div_one]
      ring
    have hHComb :
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * H t) -
        (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * ((1 + r0) * H t.castSucc)) -
        H (Fin.last N) / (1 + r) ^ N =
        (∑ t : Fin N,
          H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ)) +
        H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) := by
      rw [Fin.sum_univ_castSucc (f := fun t : Fin (N + 1) => q t / (1 + r) ^ (t : ℕ) * H t)]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hSub :
          (∑ t : Fin N, q t.castSucc / (1 + r) ^ (t : ℕ) * H t.castSucc) -
          (∑ t : Fin N, q t.succ / (1 + r) ^ ((t : ℕ) + 1) * ((1 + r0) * H t.castSucc)) =
          ∑ t : Fin N,
            H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hpow : (1 + r) ^ ((t : ℕ) + 1) = (1 + r) ^ (t : ℕ) * (1 + r) := pow_succ (1 + r) _
        rw [hpow]
        have hpowne : (1 + r) ^ (t : ℕ) ≠ 0 := pow_ne_zero _ h1rne
        field_simp [hpowne, h1rne]
      have hLast :
          q (Fin.last N) / (1 + r) ^ N * H (Fin.last N) - H (Fin.last N) / (1 + r) ^ N =
          H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) := by ring
      linarith [hSub, hLast]
    have hDEComb :
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * d t) -
        (∑ t : Fin (N + 1), q t / (1 + r) ^ (t : ℕ) * e t) -
        (∑ t : Fin (N + 1), (d t - (1 + lam) * e t) / (1 + r) ^ (t : ℕ)) =
        (∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1)) +
        (∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    linarith
  refine ⟨hIdent, ?_⟩
  rintro ⟨hBox, hCarry⟩
  have hHterm : ∀ t : Fin N,
      0 ≤ H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ) := by
    intro t
    have h1 : 0 ≤ H t.castSucc / (1 + r) ^ (t : ℕ) :=
      div_nonneg (hBnd t.castSucc).1 (pow_nonneg h1r.le _)
    have h2 : 0 ≤ q t.castSucc - (1 + r0) / (1 + r) * q t.succ := sub_nonneg.mpr (hCarry t)
    exact mul_nonneg h1 h2
  have hHNterm : 0 ≤ H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) := by
    have h1 : 0 ≤ H (Fin.last N) / (1 + r) ^ N :=
      div_nonneg (hBnd (Fin.last N)).1 (pow_nonneg h1r.le _)
    have h2 : 0 ≤ q (Fin.last N) - 1 := sub_nonneg.mpr (hBox (Fin.last N)).1
    exact mul_nonneg h1 h2
  have hDterm : ∀ t : Fin (N + 1), 0 ≤ d t / (1 + r) ^ (t : ℕ) * (q t - 1) := by
    intro t
    have h1 : 0 ≤ d t / (1 + r) ^ (t : ℕ) :=
      div_nonneg (hBnd t).2.1 (pow_nonneg h1r.le _)
    have h2 : 0 ≤ q t - 1 := sub_nonneg.mpr (hBox t).1
    exact mul_nonneg h1 h2
  have hEterm : ∀ t : Fin (N + 1), 0 ≤ e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t) := by
    intro t
    have h1 : 0 ≤ e t / (1 + r) ^ (t : ℕ) :=
      div_nonneg (hBnd t).2.2 (pow_nonneg h1r.le _)
    have h2 : 0 ≤ 1 + lam - q t := sub_nonneg.mpr (hBox t).2
    exact mul_nonneg h1 h2
  have hS1 : 0 ≤ ∑ t : Fin N,
      H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ) :=
    Finset.sum_nonneg fun t _ => hHterm t
  have hS3 : 0 ≤ ∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1) :=
    Finset.sum_nonneg fun t _ => hDterm t
  have hS4 : 0 ≤ ∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t) :=
    Finset.sum_nonneg fun t _ => hEterm t
  constructor
  · linarith
  · constructor
    · intro hEq
      have hZero :
          (∑ t : Fin N,
            H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ)) +
          H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) +
          (∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1)) +
          (∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t)) = 0 := by
        linarith
      have hS1z : (∑ t : Fin N,
          H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ)) = 0 := by
        linarith
      have hHNz : H (Fin.last N) / (1 + r) ^ N * (q (Fin.last N) - 1) = 0 := by linarith
      have hS3z : (∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1)) = 0 := by linarith
      have hS4z : (∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t)) = 0 := by linarith
      refine ⟨?_, hHNz, ?_, ?_⟩
      · intro t
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hHterm i)).mp hS1z t (Finset.mem_univ t)
      · intro t
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hDterm i)).mp hS3z t (Finset.mem_univ t)
      · intro t
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hEterm i)).mp hS4z t (Finset.mem_univ t)
    · rintro ⟨h1, h2, h3, h4⟩
      have hS1z : (∑ t : Fin N,
          H t.castSucc / (1 + r) ^ (t : ℕ) * (q t.castSucc - (1 + r0) / (1 + r) * q t.succ)) = 0 :=
        Finset.sum_eq_zero fun t _ => h1 t
      have hS3z : (∑ t : Fin (N + 1), d t / (1 + r) ^ (t : ℕ) * (q t - 1)) = 0 :=
        Finset.sum_eq_zero fun t _ => h3 t
      have hS4z : (∑ t : Fin (N + 1), e t / (1 + r) ^ (t : ℕ) * (1 + lam - q t)) = 0 :=
        Finset.sum_eq_zero fun t _ => h4 t
      linarith

/-- If a primal feasible plan `(H, d, e)` matches a dual-feasible bound `dualBound q`, then
`dualBound q` is the exact maximum (`IsGreatest`) of all feasible plan values and equals
`optValue`. -/
lemma isGreatest_optValue_of_dual {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hr : -1 < r)
    {H d e q : Fin (N + 1) → ℝ}
    (hFeas : IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e)
    (hDual : IsDualFeasible r0 r lam q)
    (hEq : planValue A₀ cBar rho r lam g gT H d e = dualBound K₀ A₀ cBar rho r g gT q) :
    IsGreatest
      {v : ℝ | ∃ H' d' e' : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H' d' e' ∧
        v = planValue A₀ cBar rho r lam g gT H' d' e'}
      (dualBound K₀ A₀ cBar rho r g gT q) ∧
    optValue N K₀ A₀ cBar rho r0 r lam g gT = dualBound K₀ A₀ cBar rho r g gT q := by
  have hGr :
      IsGreatest
        {v : ℝ | ∃ H' d' e' : Fin (N + 1) → ℝ,
          IsFeasiblePlan K₀ A₀ cBar rho r0 g H' d' e' ∧
          v = planValue A₀ cBar rho r lam g gT H' d' e'}
        (dualBound K₀ A₀ cBar rho r g gT q) := by
    refine ⟨⟨H, d, e, hFeas, hEq.symm⟩, ?_⟩
    rintro v ⟨H', d', e', hFeas', rfl⟩
    exact ((weak_duality_and_complementary_slackness hr hFeas').2 hDual).1
  exact ⟨hGr, hGr.csSup_eq⟩

/-- Positive homogeneity of `optValue` once attainment (`IsGreatest`) holds. -/
lemma optValue_pos_homog_of_isGreatest {N : ℕ} {α K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hα : 0 < α)
    (hGr : IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (optValue N K₀ A₀ cBar rho r0 r lam g gT)) :
    optValue N (α * K₀) (α * A₀) cBar rho r0 r lam g gT =
      α * optValue N K₀ A₀ cBar rho r0 r lam g gT := by
  have hGrScale :
      IsGreatest
        {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
          IsFeasiblePlan (α * K₀) (α * A₀) cBar rho r0 g H d e ∧
          v = planValue (α * A₀) cBar rho r lam g gT H d e}
        (α * optValue N K₀ A₀ cBar rho r0 r lam g gT) := by
    rcases hGr.1 with ⟨H, d, e, hFeas, hVal⟩
    refine ⟨⟨fun t => α * H t, fun t => α * d t, fun t => α * e t,
      (isFeasiblePlan_scale hα).mpr hFeas, ?_⟩, ?_⟩
    · rw [planValue_scale, ← hVal]
    · rintro v ⟨H', d', e', hFeas', rfl⟩
      have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
      have hFeas0 :
          IsFeasiblePlan K₀ A₀ cBar rho r0 g
            (fun t => α⁻¹ * H' t) (fun t => α⁻¹ * d' t) (fun t => α⁻¹ * e' t) := by
        have h := (isFeasiblePlan_scale hαinv).mpr hFeas'
        simpa [inv_mul_cancel_left₀ (ne_of_gt hα)] using h
      have hLe :
          planValue A₀ cBar rho r lam g gT
            (fun t => α⁻¹ * H' t) (fun t => α⁻¹ * d' t) (fun t => α⁻¹ * e' t) ≤
          optValue N K₀ A₀ cBar rho r0 r lam g gT :=
        hGr.2 ⟨_, _, _, hFeas0, rfl⟩
      have hEq :
          planValue (α * A₀) cBar rho r lam g gT H' d' e' =
          α * planValue A₀ cBar rho r lam g gT
            (fun t => α⁻¹ * H' t) (fun t => α⁻¹ * d' t) (fun t => α⁻¹ * e' t) := by
        have h := planValue_scale α A₀ cBar rho r lam g gT
          (fun t => α⁻¹ * H' t) (fun t => α⁻¹ * d' t) (fun t => α⁻¹ * e' t)
        simpa [mul_inv_cancel_left₀ (ne_of_gt hα)] using h
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hLe hα.le
  exact hGrScale.csSup_eq

end CapitalConstrainedBankPbv

end
