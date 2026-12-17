/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CapitalConstrainedBankPbv.Hoarding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attainment, Hoarding-Horizon Phase Transition, and Headroom Reduction (`CapitalConstrainedBankPbv.HeadroomAndHoarding`)

Assembles:
- `optValue_isGreatest`: attainment (`IsGreatest`) of `optValue` for every valid model and every `K₀ ∈ ℝ`.
- Theorem 4 (`hoarding_horizon_phase_transition`): exact discrete hoarding horizon `k*`, knot
  strict monotonicity, optimal hoarding-and-burn plans across deficit/partial/capped regimes,
  and exact uniqueness / boundary-tie optimal policy interval.
- Proposition 1 (`headroom_reduction_and_homogeneity`): raw-to-headroom feasibility equivalence,
  non-emptiness, attainment, degree-1 positive homogeneity in `(K₀, A₀)`, and 1D CET1 ratio
  P/TBV reduction.
-/

@[expose] public section

noncomputable section

namespace CapitalConstrainedBankPbv

/-- Attainment (`IsGreatest`) of `optValue` for every valid model and every `K₀ ∈ ℝ`. -/
theorem optValue_isGreatest {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT) :
    IsGreatest
      {v : ℝ | ∃ H d e : Fin (N + 1) → ℝ,
        IsFeasiblePlan K₀ A₀ cBar rho r0 g H d e ∧
        v = planValue A₀ cBar rho r lam g gT H d e}
      (optValue N K₀ A₀ cBar rho r0 r lam g gT) := by
  by_cases hgR : g ≤ rho / cBar
  · have h := selfFunding_optValue_isGreatest (K₀ := K₀) hP hgR
    rw [h.2]
    exact h.1
  · have hgGt : rho / cBar < g := not_le.mp hgR
    set b₀ : ℝ := K₀ - cBar * A₀
    set ks : ℕ := kStar N r0 r lam
    by_cases hneg : b₀ < 0
    · have h := hoarding_deficit_case hP hgGt hneg
      rw [h.2.2.1]
      exact h.2.1
    · by_cases hcap : headroomKnot A₀ cBar rho r0 g ks ≤ b₀
      · have h := hoarding_capped_case hP hgGt hcap
        rw [h.2.2.1]
        exact h.2.1
      · obtain ⟨m, hm, h1, h2⟩ := exists_knot_interval (not_lt.mp hneg) (not_le.mp hcap)
        have h := hoarding_partial_case hP hgGt hm h1 h2.le
        rw [h.2.2.1]
        exact h.2.1

/-- Theorem 4 (Exact Discrete Hoarding-Horizon Phase Transition, `g > R*`):
characterizes `k*` (ordered-field and exact log-ceiling forms), strictly increasing knots
`H^{(0)} < H^{(1)} < ...`, explicit optimal hoarding-and-burn policies in the deficit, partial,
and capped regimes, strict uniqueness for all `b_0 ≤ H^{(k*)}` and for `b_0 > H^{(k*)}` when
`k* = N` or `μ_{k*+1} < 1`, and the exact optimal policy interval `H_0 ∈ [H^{(k*)}, min(b_0, H^{(k*+1)})]`
in the boundary tie case `k* < N` and `μ_{k*+1} = 1`. -/
theorem hoarding_horizon_phase_transition {N : ℕ} {K₀ A₀ cBar rho r0 r lam g gT : ℝ}
    (hP : ValidOperatingParams N A₀ cBar rho r0 r lam g gT)
    (hgR : rho / cBar < g) :
    let b₀ := K₀ - cBar * A₀
    let ks := kStar N r0 r lam
    -- (a) Exact discrete horizon k* and knot monotonicity
    (ks ≤ N ∧
      1 < shadowLadder r0 r lam ks ∧
      (∀ k ≤ N, 1 < shadowLadder r0 r lam k ↔ k ≤ ks) ∧
      ks = min N (Nat.ceil (Real.log (1 + lam) / Real.log ((1 + r) / (1 + r0))) - 1) ∧
      headroomKnot A₀ cBar rho r0 g 0 = 0 ∧
      StrictMono (headroomKnot A₀ cBar rho r0 g)) ∧
    -- (b) Deficit regime b₀ < 0: optimal plan + strict uniqueness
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
    -- (c) Partial hoarding regime b₀ ∈ [H^{(m)}, H^{(m+1)}) for m < k*: optimal plan + strict uniqueness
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
    -- (d) Capped hoarding + immediate payout regime b₀ ≥ H^{(k*)}: optimal plan + exact uniqueness / tie family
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
  have hP0 := hP
  rcases hP with ⟨_, hA, hc, _, _, hr0, hr0r, hlam, hg, _, _⟩
  refine ⟨⟨kStar_le N r0 r lam, one_lt_shadowLadder_kStar N hlam,
      fun k hk => one_lt_shadowLadder_iff_le_kStar N hr0 hr0r hlam hk,
      kStar_eq_min_ceil_log N hr0 hr0r hlam, headroomKnot_zero A₀ cBar rho r0 g,
      headroomKnot_strictMono hA hc hr0 hg hgR⟩, ?_, ?_, ?_⟩
  · intro hb0
    have h := hoarding_deficit_case hP0 hgR hb0
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro m hm hlo hhi
    have h := hoarding_partial_case hP0 hgR hm hlo hhi.le
    have hPos : 0 < (1 + r0) ^ (m + 1) * (headroomKnot A₀ cBar rho r0 g (m + 1) - (K₀ - cBar * A₀)) :=
      mul_pos (pow_pos (by linarith) _) (sub_pos.mpr hhi)
    exact ⟨h.1, hPos, h.2.2.2.1, h.2.2.2.2⟩
  · intro hb0
    have h := hoarding_capped_case hP0 hgR hb0
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Proposition 1 (Headroom Reduction and Positive Homogeneity):
1. Raw CET1 capital feasibility is equivalent to the linear headroom balance system.
2. Under standing operating assumptions, for every `K₀ ∈ ℝ`, the feasible set is non-empty,
   `optValue` is finite and attained (`IsGreatest`), and `optValue` is positively homogeneous of
   degree 1 in `(K₀, A₀)`.
3. For every `K₀ > 0`, the justified P/TBV multiple `V_N^*(K₀, A₀) / K₀` depends on `(K₀, A₀)`
   only through the initial CET1 ratio `c₀ = K₀ / A₀`. -/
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
  have hGr := optValue_isGreatest (K₀ := K₀) hP
  have hA : 0 < A₀ := hP.2.1
  have hHomog : ∀ α : ℝ, 0 < α →
      optValue N (α * K₀) (α * A₀) cBar rho r0 r lam g gT =
        α * optValue N K₀ A₀ cBar rho r0 r lam g gT :=
    fun α hα => optValue_pos_homog_of_isGreatest hα hGr
  refine ⟨fun _ _ _ => raw_feasible_iff_headroom_feasible,
    exists_feasible_plan K₀ A₀ cBar rho r0 g, hGr, hHomog, ?_⟩
  intro hK0
  have hInv : 0 < A₀⁻¹ := inv_pos.mpr hA
  have hScaled := hHomog A₀⁻¹ hInv
  have hA1 : A₀⁻¹ * A₀ = 1 := inv_mul_cancel₀ (ne_of_gt hA)
  have hK1 : A₀⁻¹ * K₀ = K₀ / A₀ := by ring
  rw [hA1, hK1] at hScaled
  rw [hScaled]
  field_simp [ne_of_gt hA, ne_of_gt hK0]

end CapitalConstrainedBankPbv

end
