-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.WellPosed
public import NeoclassicalLaws.L2Bridge
public import NeoclassicalLaws.NemovAndFc
public import NeoclassicalLaws.Law4
public import NeoclassicalLaws.ErgodicFlow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Unconditional Passing-Orbit Lower Bound `f_c ≤ σ̂(ν)` and `O(ν⁻⁴)` Remainder for Law 4 (Theorem 6.1)

Proves two unconditional enhancements to `Law4.lean`:
1. **`law4_O_inv_fourth` (Theorem 6.1(ii) `O(ν⁻⁴)` remainder):**
   Under `Irrational S.ι`, there is an explicit constant `C ≥ 0` such that for all `ν > 0`,
   `|σ̂(ν) - (1 - ⟨(b·∇B)²⟩_ψ / (5 ν² ⟨B²⟩_ψ))| ≤ C / ν⁴`.
2. **`law4_fc_le_sigmaHat` (Theorem 6.1(i)–(ii) Unconditional `f_c` Lower Bound):**
   For EVERY smooth Boozer surface `S` and EVERY `ν > 0`, `S.f_c ≤ sigmaHat_fn S ν`,
   without assuming `lim_{ν→0⁺} σ̂(ν) = f_c` or `Irrational S.ι`!
   Proof uses:
   - Exact finite Legendre polynomial recurrence, ODE `((1 - ξ²) P'_ℓ)' = -ℓ(ℓ+1) P_ℓ`,
     orthonormality, derivative orthonormality, and tridiagonal `V_∥` matrix match with `VparLeg`.
   - Globally `C¹` passing-region test function `v(θ, ζ, ξ) = sgn(ξ) F((1 - ξ²)/B)` with
     cubic-Hermite-cutoff `F'(λ) = -ρ(λ) / ⟨√(1 - λ B)⟩_ψ` vanishing near `ξ = 0`,
     satisfying `V_∥ v ≡ 0` pointwise everywhere.
   - Finite Bessel's inequality in `ξ` for truncated odd Legendre projections `w_N ∈ PhaseSpace S`,
     giving `⟪w_N, T_0 u⟫ = 0` for all `u ∈ C_+` and letting the cutoff approach `B_max⁻¹`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

section Law4Remainder

variable (S : BoozerSurface)

/-- **Theorem 6.1(ii) — Exact `O(ν⁻⁴)` Remainder of the High-`ν` Conductivity Expansion:**
Under `Irrational S.ι`, there exists `C ≥ 0` such that for EVERY `ν > 0`,
`|σ̂(ν) - (1 - ⟨(b·∇B)²⟩_ψ / (5 ν² ⟨B²⟩_ψ))| ≤ C / ν⁴`. -/
theorem law4_O_inv_fourth (hIrr : Irrational S.ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℝ, 0 < ν →
      |sigmaHat_fn S ν - (1 - S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg))| ≤
        C / ν ^ 4 := by
  have hErg := irrationalFlowErgodic_of_irrational S hIrr
  by_cases hconst : S.IsConstB
  · refine ⟨0, le_rfl, fun ν hν => ?_⟩
    have hR0 : S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) = 0 :=
      (fsa_parDeriv_B_sq_eq_zero_iff S hErg).mpr hconst
    rw [(law4_constB_eq_one S hconst hν).2, hR0]
    simp
  · set R1 : ℝ := S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2)
    have hR1 : 0 < R1 := fsa_parDeriv_B_sq_pos S hErg hconst
    have hB2 : 0 < S.B2Avg := B2Avg_pos S
    have hM2_nn : 0 ≤ S.M2 (S.parDeriv S.B) := by
      rw [← norm_sq_T_mkVPlusP2 S (S.parDeriv S.B)
        (isSmooth2D_parDeriv S S.B_smooth) (isPeriodic2Pi_parDeriv S S.B_periodic)]
      exact sq_nonneg _
    set c : ℝ := R1 / (5 * S.B2Avg)
    set d : ℝ := 5 * S.M2 (S.parDeriv S.B) / (3 * R1)
    have hc_pos : 0 < c := by positivity
    have hd_nn : 0 ≤ d := by positivity
    refine ⟨c * d, by positivity, fun ν hν => ?_⟩
    have hνne : ν ≠ 0 := ne_of_gt hν
    have hlo := law4_rational_lower_bound S hν
    have hup := (law4_rational_upper_bound S hErg hconst hν).1
    have hrew1 : R1 / (5 * ν ^ 2 * S.B2Avg) = c / ν ^ 2 := by simp only [c]; ring
    have hrew2 : 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * R1) = d / ν ^ 2 := by simp only [d]; ring
    change |sigmaHat_fn S ν - (1 - R1 / (5 * ν ^ 2 * S.B2Avg))| ≤ c * d / ν ^ 4
    rw [hrew1] at hlo hup ⊢
    rw [hrew2] at hup
    rw [abs_le]
    constructor
    · -- Lower bound: (1 + c/ν²)⁻¹ ≥ 1 - c/ν², so σ̂ - (1 - c/ν²) ≥ 0 ≥ -(c*d)/ν⁴!
      have h1' : 1 - c / ν ^ 2 ≤ (1 + c / ν ^ 2)⁻¹ := by
        have hden : 0 < 1 + c / ν ^ 2 := by positivity
        have hmul : (1 - c / ν ^ 2) * (1 + c / ν ^ 2) ≤ 1 := by nlinarith [sq_nonneg (c / ν ^ 2)]
        have hdiv := (le_div_iff₀ hden).mpr hmul
        rwa [one_div] at hdiv
      have hnn : 0 ≤ c * d / ν ^ 4 := by positivity
      linarith
    · -- Upper bound: 1 - (c/ν²)/(1 + d/ν²) - (1 - c/ν²) = (c*d/ν⁴)/(1 + d/ν²) ≤ c*d/ν⁴!
      have hden : 1 ≤ 1 + d / ν ^ 2 := by linarith [div_nonneg hd_nn (sq_nonneg ν)]
      have hden_pos : 0 < 1 + d / ν ^ 2 := by linarith
      have halg : (1 - (c / ν ^ 2) / (1 + d / ν ^ 2)) - (1 - c / ν ^ 2) =
          (c * d / ν ^ 4) / (1 + d / ν ^ 2) := by
        field_simp [hνne, ne_of_gt hden_pos]; ring
      have hle : (c * d / ν ^ 4) / (1 + d / ν ^ 2) ≤ c * d / ν ^ 4 :=
        div_le_self (by positivity) hden
      linarith

end Law4Remainder

section LegendrePolynomials

open Polynomial

/-- Standard Legendre polynomials `P_n(X) ∈ ℝ[X]` defined by the 3-term recurrence. -/
noncomputable def legPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 =>
      C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * X * legPoly (n + 1) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legPoly n

private lemma legPoly_recurrence (n : ℕ) :
    C ((n : ℝ) + 2) * legPoly (n + 2) =
      C (2 * (n : ℝ) + 3) * X * legPoly (n + 1) - C ((n : ℝ) + 1) * legPoly n := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [legPoly]
  have h1 : C ((n : ℝ) + 2) * C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) = C (2 * (n : ℝ) + 3) := by
    rw [← map_mul, mul_div_cancel₀ _ hn]
  have h2 : C ((n : ℝ) + 2) * C (((n : ℝ) + 1) / ((n : ℝ) + 2)) = C ((n : ℝ) + 1) := by
    rw [← map_mul, mul_div_cancel₀ _ hn]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, ← mul_assoc, h2]

/-- Simultaneous derivative recurrences `B(n)` and `A(n+1)` for `legPoly`. -/
private lemma legPoly_deriv_recurrences (n : ℕ) :
    ((legPoly (n + 1)).derivative - X * (legPoly n).derivative = C ((n : ℝ) + 1) * legPoly n) ∧
    ((1 - X ^ 2) * (legPoly (n + 1)).derivative =
      C ((n : ℝ) + 1) * (legPoly n - X * legPoly (n + 1))) := by
  induction n with
  | zero =>
    simp [legPoly, derivative_one, derivative_X, sq]
  | succ n ih =>
    rcases ih with ⟨hB, hA⟩
    have hrec := legPoly_recurrence n
    have hC : (legPoly n).derivative =
        X * (legPoly (n + 1)).derivative - C ((n : ℝ) + 1) * legPoly (n + 1) := by
      have hXeq : X * ((legPoly n).derivative -
          (X * (legPoly (n + 1)).derivative - C ((n : ℝ) + 1) * legPoly (n + 1))) = 0 := by
        linear_combination hA - hB
      have hXne : (X : Polynomial ℝ) ≠ 0 := X_ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp hXeq).resolve_left hXne)
    -- Differentiate hrec to get B(n+1):
    have hdrec := congrArg Polynomial.derivative hrec
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X] at hdrec
    have hB_next : (legPoly (n + 2)).derivative - X * (legPoly (n + 1)).derivative =
        C (((n + 1 : ℕ) : ℝ) + 1) * legPoly (n + 1) := by
      have hmul : C ((n : ℝ) + 2) *
          ((legPoly (n + 2)).derivative - X * (legPoly (n + 1)).derivative -
            C ((n : ℝ) + 2) * legPoly (n + 1)) = 0 := by
        have hC1 : C (2 * (n : ℝ) + 3) - C ((n : ℝ) + 1) = C ((n : ℝ) + 2) := by
          rw [← map_sub]; congr 1; ring
        have hC2 : C (2 * (n : ℝ) + 3) + C ((n : ℝ) + 1) * C ((n : ℝ) + 1) =
            C ((n : ℝ) + 2) * C ((n : ℝ) + 2) := by
          rw [← map_mul, ← map_add, ← map_mul]; congr 1; ring
        rw [hC] at hdrec
        linear_combination hdrec + X * (legPoly (n + 1)).derivative * hC1 + legPoly (n + 1) * hC2
      have hCne : C ((n : ℝ) + 2) ≠ (0 : Polynomial ℝ) := by
        rw [Ne, C_eq_zero]; positivity
      have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hCne)
      have hCn2 : C (((n + 1 : ℕ) : ℝ) + 1) = C ((n : ℝ) + 2) := by push_cast; congr 1; ring
      rw [hCn2]; exact h0
    -- Deduce A(n+2) from hB_next, hA, and hrec!
    have hA_next : (1 - X ^ 2) * (legPoly (n + 2)).derivative =
        C (((n + 1 : ℕ) : ℝ) + 1) * (legPoly (n + 1) - X * legPoly (n + 2)) := by
      have hCn2 : C (((n + 1 : ℕ) : ℝ) + 1) = C ((n : ℝ) + 2) := by push_cast; congr 1; ring
      rw [hCn2] at hB_next ⊢
      have hCsub : C (2 * (n : ℝ) + 3) - C ((n : ℝ) + 1) = C ((n : ℝ) + 2) := by
        rw [← map_sub]; congr 1; ring
      linear_combination (1 - X ^ 2) * hB_next + X * hA + X * hrec +
        X ^ 2 * legPoly (n + 1) * hCsub
    exact ⟨hB_next, hA_next⟩

/-- Exact Legendre ODE `((1 - X²) P'_n)' = -n (n + 1) P_n` in `ℝ[X]`. -/
private lemma legPoly_ode (n : ℕ) :
    ((1 - X ^ 2) * (legPoly n).derivative).derivative =
      -C ((n : ℝ) * ((n : ℝ) + 1)) * legPoly n := by
  cases n with
  | zero => simp [legPoly]
  | succ n =>
    rcases legPoly_deriv_recurrences n with ⟨hB, hA⟩
    have hC : (legPoly n).derivative =
        X * (legPoly (n + 1)).derivative - C ((n : ℝ) + 1) * legPoly (n + 1) := by
      have hXeq : X * ((legPoly n).derivative -
          (X * (legPoly (n + 1)).derivative - C ((n : ℝ) + 1) * legPoly (n + 1))) = 0 := by
        linear_combination hA - hB
      exact sub_eq_zero.mp ((mul_eq_zero.mp hXeq).resolve_left X_ne_zero)
    have hd := congrArg Polynomial.derivative hA
    rw [hd]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_X, one_mul]
    rw [hC]
    have hCmul : -C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) =
        -(C ((n : ℝ) + 1) * (C ((n : ℝ) + 1) + 1)) := by
      push_cast; rw [← map_one C, ← map_add, ← map_mul]
    rw [hCmul]; ring

/-- Alternate first-derivative relation `(1 - X²) P'_n = (n + 1)(X P_n - P_{n+1})`. -/
private lemma legPoly_A_prime (n : ℕ) :
    (1 - X ^ 2) * (legPoly n).derivative =
      C ((n : ℝ) + 1) * (X * legPoly n - legPoly (n + 1)) := by
  cases n with
  | zero => simp [legPoly]
  | succ n =>
    have hA := (legPoly_deriv_recurrences n).2
    have hrec := legPoly_recurrence n
    have hCsub : C (2 * (n : ℝ) + 3) - C ((n : ℝ) + 1) = C ((n : ℝ) + 2) := by
      rw [← map_sub]; congr 1; ring
    have hCn : C (((n + 1 : ℕ) : ℝ) + 1) = C ((n : ℝ) + 2) := by push_cast; congr 1; ring
    rw [hCn]
    linear_combination hA + hrec + X * legPoly (n + 1) * hCsub

/-- Orthogonality `∫_{-1}^1 P_m(ξ) P_n(ξ) dξ = 0` for `m ≠ n`. -/
private lemma legPoly_orth {m n : ℕ} (hmn : m ≠ n) :
    ∫ ξ in (-1 : ℝ)..1, (legPoly m).eval ξ * (legPoly n).eval ξ = 0 := by
  set F : ℝ → ℝ := fun ξ =>
    (1 - ξ ^ 2) * ((legPoly m).eval ξ * (legPoly n).derivative.eval ξ -
      (legPoly m).derivative.eval ξ * (legPoly n).eval ξ)
  have hF_deriv : ∀ ξ : ℝ, HasDerivAt F
      (((m : ℝ) * ((m : ℝ) + 1) - (n : ℝ) * ((n : ℝ) + 1)) *
        ((legPoly m).eval ξ * (legPoly n).eval ξ)) ξ := by
    intro ξ
    have hode_m := congrArg (fun p => p.eval ξ) (legPoly_ode m)
    have hode_n := congrArg (fun p => p.eval ξ) (legPoly_ode n)
    have h1 : HasDerivAt (fun x => ((1 - X ^ 2) * (legPoly n).derivative).eval x)
        (((1 - X ^ 2) * (legPoly n).derivative).derivative.eval ξ) ξ :=
      ((1 - X ^ 2) * (legPoly n).derivative).hasDerivAt ξ
    have h2 : HasDerivAt (fun x => ((1 - X ^ 2) * (legPoly m).derivative).eval x)
        (((1 - X ^ 2) * (legPoly m).derivative).derivative.eval ξ) ξ :=
      ((1 - X ^ 2) * (legPoly m).derivative).hasDerivAt ξ
    have hF_eq : F = fun x =>
        (legPoly m).eval x * ((1 - X ^ 2) * (legPoly n).derivative).eval x -
        ((1 - X ^ 2) * (legPoly m).derivative).eval x * (legPoly n).eval x := by
      ext x; simp [F, eval_mul, eval_sub, eval_one, eval_pow, eval_X]; ring
    rw [hF_eq]
    have hd := ((legPoly m).hasDerivAt ξ |>.mul h1).sub (h2.mul ((legPoly n).hasDerivAt ξ))
    refine hd.congr_deriv ?_
    rw [hode_m, hode_n]
    simp only [eval_mul, eval_neg, eval_C, eval_sub, eval_one, eval_pow, eval_X]
    ring
  have hint : IntervalIntegrable
      (fun ξ => ((m : ℝ) * ((m : ℝ) + 1) - (n : ℝ) * ((n : ℝ) + 1)) *
        ((legPoly m).eval ξ * (legPoly n).eval ξ))
      MeasureTheory.volume (-1 : ℝ) 1 :=
    (continuous_const.mul ((legPoly m).continuous.mul (legPoly n).continuous)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hF_deriv ξ) hint
  have hF1 : F 1 = 0 := by simp [F]
  have hFm1 : F (-1) = 0 := by simp [F]
  rw [hF1, hFm1, sub_self, intervalIntegral.integral_const_mul] at hftc
  have hne : (m : ℝ) * ((m : ℝ) + 1) - (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by
    intro h0
    have hfac : ((m : ℝ) - (n : ℝ)) * ((m : ℝ) + (n : ℝ) + 1) = 0 := by linarith
    have hpos : (0 : ℝ) < (m : ℝ) + (n : ℝ) + 1 := by positivity
    have heq : (m : ℝ) = (n : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
    exact hmn (Nat.cast_injective heq)
  exact (mul_eq_zero.mp hftc).resolve_left hne

/-- Normalization `∫_{-1}^1 P_n(ξ)² dξ = 2 / (2 n + 1)`. -/
private lemma legPoly_norm_sq (n : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, ((legPoly n).eval ξ) ^ 2 = 2 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero =>
    simp [legPoly]; norm_num
  | succ n ih =>
    have hrec2 := legPoly_recurrence n
    have h2 : (2 * (n : ℝ) + 3) * ∫ ξ in (-1 : ℝ)..1,
        ξ * (legPoly (n + 1)).eval ξ * (legPoly n).eval ξ =
        ((n : ℝ) + 1) * ∫ ξ in (-1 : ℝ)..1, ((legPoly n).eval ξ) ^ 2 := by
      have hpt : ∀ ξ : ℝ,
          ((n : ℝ) + 2) * ((legPoly (n + 2)).eval ξ * (legPoly n).eval ξ) =
          (2 * (n : ℝ) + 3) * (ξ * (legPoly (n + 1)).eval ξ * (legPoly n).eval ξ) -
          ((n : ℝ) + 1) * ((legPoly n).eval ξ) ^ 2 := by
        intro ξ
        have h := congrArg (fun p => p.eval ξ) hrec2
        simp only [eval_mul, eval_sub, eval_C, eval_X] at h
        linear_combination (legPoly n).eval ξ * h
      have hi1 : IntervalIntegrable (fun ξ => (2 * (n : ℝ) + 3) * (ξ * (legPoly (n + 1)).eval ξ * (legPoly n).eval ξ))
          MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul ((continuous_id.mul (legPoly (n + 1)).continuous).mul (legPoly n).continuous)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun ξ => ((n : ℝ) + 1) * ((legPoly n).eval ξ) ^ 2)
          MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul ((legPoly n).continuous.pow 2)).intervalIntegrable _ _
      have hint0 : ∫ ξ in (-1 : ℝ)..1, ((n : ℝ) + 2) * ((legPoly (n + 2)).eval ξ * (legPoly n).eval ξ) = 0 := by
        rw [intervalIntegral.integral_const_mul, legPoly_orth (by omega : n + 2 ≠ n), mul_zero]
      simp_rw [hpt] at hint0
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hint0
      exact sub_eq_zero.mp hint0
    cases n with
    | zero =>
      simp only [legPoly, eval_X]
      have hftc : ∫ ξ in (-1 : ℝ)..1, ξ ^ 2 = 2 / 3 := by
        have hd : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (ξ ^ 2) ξ := fun ξ _ => by
          have := (hasDerivAt_pow 3 ξ).div_const 3; convert this using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_id.pow 2).intervalIntegrable _ _)]
        norm_num
      rw [hftc]; norm_num
    | succ m =>
      have hrec1 := legPoly_recurrence m
      have h1 : ((m : ℝ) + 2) * ∫ ξ in (-1 : ℝ)..1, ((legPoly (m + 2)).eval ξ) ^ 2 =
          (2 * (m : ℝ) + 3) * ∫ ξ in (-1 : ℝ)..1, ξ * (legPoly (m + 2)).eval ξ * (legPoly (m + 1)).eval ξ := by
        have hpt : ∀ ξ : ℝ,
            ((m : ℝ) + 2) * ((legPoly (m + 2)).eval ξ) ^ 2 =
            (2 * (m : ℝ) + 3) * (ξ * (legPoly (m + 2)).eval ξ * (legPoly (m + 1)).eval ξ) -
            ((m : ℝ) + 1) * ((legPoly m).eval ξ * (legPoly (m + 2)).eval ξ) := by
          intro ξ
          have h := congrArg (fun p => p.eval ξ) hrec1
          simp only [eval_mul, eval_sub, eval_C, eval_X] at h
          linear_combination (legPoly (m + 2)).eval ξ * h
        have hi1 : IntervalIntegrable (fun ξ => (2 * (m : ℝ) + 3) * (ξ * (legPoly (m + 2)).eval ξ * (legPoly (m + 1)).eval ξ))
            MeasureTheory.volume (-1) 1 :=
          (continuous_const.mul ((continuous_id.mul (legPoly (m + 2)).continuous).mul (legPoly (m + 1)).continuous)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun ξ => ((m : ℝ) + 1) * ((legPoly m).eval ξ * (legPoly (m + 2)).eval ξ))
            MeasureTheory.volume (-1) 1 :=
          (continuous_const.mul ((legPoly m).continuous.mul (legPoly (m + 2)).continuous)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul]
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, legPoly_orth (by omega : m ≠ m + 2), mul_zero, sub_zero]
      push_cast at h2 ih ⊢
      have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
      have h2m5 : 2 * (m : ℝ) + 5 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hcross : ∫ ξ in (-1 : ℝ)..1, ξ * (legPoly (m + 2)).eval ξ * (legPoly (m + 1)).eval ξ =
          ((m : ℝ) + 2) / (2 * (m : ℝ) + 5) * (2 / (2 * (m : ℝ) + 3)) := by
        have h2' : (2 * ((m : ℝ) + 1) + 3) *
            ∫ ξ in (-1 : ℝ)..1, ξ * (legPoly (m + 2)).eval ξ * (legPoly (m + 1)).eval ξ =
            (((m : ℝ) + 1) + 1) * (2 / (2 * ((m : ℝ) + 1) + 1)) := by
          rw [← ih]; exact h2
        have h2'' : (2 * (m : ℝ) + 5) *
            ∫ ξ in (-1 : ℝ)..1, ξ * (legPoly (m + 2)).eval ξ * (legPoly (m + 1)).eval ξ =
            ((m : ℝ) + 2) * (2 / (2 * (m : ℝ) + 3)) := by
          convert h2' using 1 <;> ring
        field_simp [h2m5, h2m3] at h2'' ⊢
        linarith
      rw [hcross] at h1
      field_simp [hm2, h2m3, h2m5] at h1 ⊢
      linarith

/-- Derivative orthogonality `∫_{-1}^1 (1 - ξ²) P'_m P'_n dξ = δ_{mn} 2 m(m+1)/(2m+1)`. -/
private lemma legPoly_deriv_orth (m n : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (legPoly m).derivative.eval ξ * (legPoly n).derivative.eval ξ =
      if m = n then 2 * (m : ℝ) * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) else 0 := by
  set F : ℝ → ℝ := fun ξ => (legPoly m).eval ξ * ((1 - X ^ 2) * (legPoly n).derivative).eval ξ
  have hF_deriv : ∀ ξ : ℝ, HasDerivAt F
      ((1 - ξ ^ 2) * (legPoly m).derivative.eval ξ * (legPoly n).derivative.eval ξ -
        (n : ℝ) * ((n : ℝ) + 1) * ((legPoly m).eval ξ * (legPoly n).eval ξ)) ξ := by
    intro ξ
    have h1 := ((legPoly m).hasDerivAt ξ).mul (((1 - X ^ 2) * (legPoly n).derivative).hasDerivAt ξ)
    refine h1.congr_deriv ?_
    have hode := congrArg (fun p => p.eval ξ) (legPoly_ode n)
    rw [hode]
    simp only [eval_mul, eval_neg, eval_C, eval_sub, eval_one, eval_pow, eval_X]
    ring
  have hi1 : IntervalIntegrable
      (fun ξ => (1 - ξ ^ 2) * (legPoly m).derivative.eval ξ * (legPoly n).derivative.eval ξ)
      MeasureTheory.volume (-1) 1 :=
    (((continuous_const.sub (continuous_id.pow 2)).mul (legPoly m).derivative.continuous).mul
      (legPoly n).derivative.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun ξ => (n : ℝ) * ((n : ℝ) + 1) * ((legPoly m).eval ξ * (legPoly n).eval ξ))
      MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul ((legPoly m).continuous.mul (legPoly n).continuous)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hF_deriv ξ) (hi1.sub hi2)
  have hF1 : F 1 = 0 := by simp [F, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  have hFm1 : F (-1) = 0 := by simp [F, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  rw [hF1, hFm1, sub_self, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul] at hftc
  have heq : ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (legPoly m).derivative.eval ξ * (legPoly n).derivative.eval ξ =
      (n : ℝ) * ((n : ℝ) + 1) * ∫ ξ in (-1 : ℝ)..1, (legPoly m).eval ξ * (legPoly n).eval ξ := by
    linarith
  rw [heq]
  split_ifs with hmn
  · subst hmn
    have hsq : (fun ξ => (legPoly m).eval ξ * (legPoly m).eval ξ) = fun ξ => ((legPoly m).eval ξ) ^ 2 := by
      ext ξ; ring
    rw [hsq, legPoly_norm_sq m]; ring
  · rw [legPoly_orth hmn, mul_zero]

/-- Orthonormal Legendre basis `Phat ℓ ξ := √(2 ℓ + 1) P_ℓ(ξ)`. -/
noncomputable def Phat (ℓ : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * (ℓ : ℝ) + 1) * (legPoly ℓ).eval ξ

/-- Derivative `Phat' ℓ ξ := √(2 ℓ + 1) P'_ℓ(ξ)`. -/
noncomputable def PhatDeriv (ℓ : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * (ℓ : ℝ) + 1) * (legPoly ℓ).derivative.eval ξ

private lemma hasDerivAt_Phat (ℓ : ℕ) (ξ : ℝ) :
    HasDerivAt (Phat ℓ) (PhatDeriv ℓ ξ) ξ :=
  ((legPoly ℓ).hasDerivAt ξ).const_mul _

/-- Exact tridiagonal multiplication identity for `Phat`. -/
private lemma Phat_tridiag_mul (ℓ : ℕ) (ξ : ℝ) :
    ξ * Phat ℓ ξ =
      legCoeff (ℓ + 1) * Phat (ℓ + 1) ξ +
        if ℓ = 0 then 0 else legCoeff ℓ * Phat (ℓ - 1) ξ := by
  cases ℓ with
  | zero =>
    simp [Phat, legPoly, legCoeff]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have h2p1 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h21, h2p1, Real.sqrt_one]
    field_simp [h3]
  | succ m =>
    have hrec := congrArg (fun p => p.eval ξ) (legPoly_recurrence m)
    simp only [eval_mul, eval_sub, eval_C, eval_X] at hrec
    have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    have h5 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
    have hs1 : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
    have hs3 : Real.sqrt (2 * (m : ℝ) + 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h3)
    have hs5 : Real.sqrt (2 * (m : ℝ) + 5) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h5)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Phat, legCoeff]
    push_cast
    have hsq1 : Real.sqrt ((2 * ((m : ℝ) + 1 + 1) - 1) * (2 * ((m : ℝ) + 1 + 1) + 1)) =
        Real.sqrt (2 * (m : ℝ) + 3) * Real.sqrt (2 * (m : ℝ) + 5) := by
      rw [← Real.sqrt_mul (le_of_lt h3)]; congr 1; ring
    have hsq2 : Real.sqrt ((2 * ((m : ℝ) + 1) - 1) * (2 * ((m : ℝ) + 1) + 1)) =
        Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 3) := by
      rw [← Real.sqrt_mul (le_of_lt h1)]; congr 1; ring
    have hsq3 : Real.sqrt (2 * ((m : ℝ) + 1) + 1) = Real.sqrt (2 * (m : ℝ) + 3) := by congr 1; ring
    have hsq4 : Real.sqrt (2 * ((m : ℝ) + 1 + 1) + 1) = Real.sqrt (2 * (m : ℝ) + 5) := by congr 1; ring
    rw [hsq1, hsq2, hsq3, hsq4]
    have h3sq : Real.sqrt (2 * (m : ℝ) + 3) ^ 2 = 2 * (m : ℝ) + 3 := Real.sq_sqrt (le_of_lt h3)
    field_simp [hs1, hs3, hs5]
    rw [h3sq]
    linear_combination -hrec

/-- Exact tridiagonal mirror-derivative identity for `Phat`. -/
private lemma Phat_tridiag_deriv (ℓ : ℕ) (ξ : ℝ) :
    -(1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv ℓ ξ =
      legCoeff (ℓ + 1) * (((ℓ : ℝ) / 2) * Phat (ℓ + 1) ξ) -
        if ℓ = 0 then 0 else legCoeff ℓ * ((((ℓ : ℝ) + 1) / 2) * Phat (ℓ - 1) ξ) := by
  cases ℓ with
  | zero =>
    simp [PhatDeriv, Phat, legPoly, legCoeff]
  | succ m =>
    have hA := congrArg (fun p => p.eval ξ) (legPoly_deriv_recurrences m).2
    have hAp := congrArg (fun p => p.eval ξ) (legPoly_A_prime (m + 1))
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at hA hAp
    -- Combine hA and hAp to eliminate X * P_{m+1}:
    -- (m+2) * hA + (m+1) * hAp gives (2m+3) (1 - ξ²) P'_{m+1} = (m+1)(m+2) (P_m - P_{m+2})!
    have hcomb : (2 * (m : ℝ) + 3) * ((1 - ξ ^ 2) * (legPoly (m + 1)).derivative.eval ξ) =
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((legPoly m).eval ξ - (legPoly (m + 2)).eval ξ) := by
      push_cast at hAp
      linear_combination ((m : ℝ) + 2) * hA + ((m : ℝ) + 1) * hAp
    have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    have h5 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
    have hs1 : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
    have hs3 : Real.sqrt (2 * (m : ℝ) + 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h3)
    have hs5 : Real.sqrt (2 * (m : ℝ) + 5) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h5)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      PhatDeriv, Phat, legCoeff]
    push_cast
    have hsq1 : Real.sqrt ((2 * ((m : ℝ) + 1 + 1) - 1) * (2 * ((m : ℝ) + 1 + 1) + 1)) =
        Real.sqrt (2 * (m : ℝ) + 3) * Real.sqrt (2 * (m : ℝ) + 5) := by
      rw [← Real.sqrt_mul (le_of_lt h3)]; congr 1; ring
    have hsq2 : Real.sqrt ((2 * ((m : ℝ) + 1) - 1) * (2 * ((m : ℝ) + 1) + 1)) =
        Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 3) := by
      rw [← Real.sqrt_mul (le_of_lt h1)]; congr 1; ring
    have hsq3 : Real.sqrt (2 * ((m : ℝ) + 1) + 1) = Real.sqrt (2 * (m : ℝ) + 3) := by congr 1; ring
    have hsq4 : Real.sqrt (2 * ((m : ℝ) + 1 + 1) + 1) = Real.sqrt (2 * (m : ℝ) + 5) := by congr 1; ring
    rw [hsq1, hsq2, hsq3, hsq4]
    have h3sq : Real.sqrt (2 * (m : ℝ) + 3) ^ 2 = 2 * (m : ℝ) + 3 := Real.sq_sqrt (le_of_lt h3)
    field_simp [hs1, hs3, hs5]
    rw [h3sq]
    linear_combination -hcomb

end LegendrePolynomials

section UnconditionalFcLowerBound

variable (S : BoozerSurface)

private lemma my_continuous_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma my_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert d u hd ihu =>
      simp_rw [Finset.sum_insert hd]
      exact (ht d (Finset.mem_insert_self d u)).add (ihu fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := hsum_int s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma my_measure_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, MeasureTheory.Integrable (f i) μ) →
      MeasureTheory.Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert d u hd ihu =>
      simp_rw [Finset.sum_insert hd]
      exact (ht d (Finset.mem_insert_self d u)).add (ihu fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := hsum_int s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Globally `C¹` cubic Hermite cutoff ramp: `1` on `(-∞, b₁]`, `0` on `[b₀, ∞)`,
taking values in `[0, 1]`. -/
private noncomputable def hermiteRamp (b₁ b₀ t : ℝ) : ℝ :=
  if t ≤ b₁ then 1
  else if b₀ ≤ t then 0
  else
    let s := (b₀ - t) / (b₀ - b₁)
    s ^ 2 * (3 - 2 * s)

private lemma hermiteRamp_bounds {b₁ b₀ : ℝ} (_h : b₁ < b₀) (t : ℝ) :
    0 ≤ hermiteRamp b₁ b₀ t ∧ hermiteRamp b₁ b₀ t ≤ 1 := by
  unfold hermiteRamp
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1 h2
    set s := (b₀ - t) / (b₀ - b₁)
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨by nlinarith [sq_nonneg s], ?_⟩
    have hdiff : 1 - s ^ 2 * (3 - 2 * s) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    nlinarith [sq_nonneg (1 - s)]

private lemma continuous_hermiteRamp {b₁ b₀ : ℝ} (h : b₁ < b₀) :
    Continuous (hermiteRamp b₁ b₀) := by
  have hne : b₀ - b₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  have hmid : Continuous (fun t : ℝ => ((b₀ - t) / (b₀ - b₁)) ^ 2 * (3 - 2 * ((b₀ - t) / (b₀ - b₁)))) := by
    fun_prop
  have h2 : Continuous (fun t : ℝ => if b₀ ≤ t then (0 : ℝ)
      else ((b₀ - t) / (b₀ - b₁)) ^ 2 * (3 - 2 * ((b₀ - t) / (b₀ - b₁)))) := by
    refine Continuous.if_le continuous_const hmid continuous_const continuous_id fun t ht => ?_
    rw [ht]; simp
  refine Continuous.if_le continuous_const h2 continuous_id continuous_const fun t ht => ?_
  rw [ht]; simp only [not_le.mpr h, ↓reduceIte, div_self hne]; norm_num

/-- Finite Bessel's inequality for `(1 - ξ²)^{1/2} Phat'_{2k+1}` on `[-1, 1]`. -/
private lemma finite_bessel_odd_legendre {v v' : ℝ → ℝ}
    (hv_d : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt v (v' ξ) ξ)
    (hv'_c : ContinuousOn v' (Set.Icc (-1 : ℝ) 1)) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      (legEigSqrt (2 * k + 1) * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, v ξ * Phat (2 * k + 1) ξ)) ^ 2 ≤
    (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (v' ξ) ^ 2 := by
  have hv_c : ContinuousOn v (Set.Icc (-1 : ℝ) 1) :=
    fun ξ hξ => (hv_d ξ hξ).continuousAt.continuousWithinAt
  -- For each k, define c_k := legEigSqrt (2k+1) * (1/2) ∫ v Phat(2k+1)
  -- and ψ_k(ξ) := PhatDeriv (2k+1) ξ / √(2 (2k+1)(2k+2)).
  -- Show (1) c_k = (1/2) * (1/√(2 (2k+1)(2k+2))) * ∫ (1 - ξ²) v' PhatDeriv(2k+1) by IBP using legPoly_ode!
  set lam : ℕ → ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 1)
  have hlam_pos : ∀ k, 0 < lam k := fun k => by simp only [lam]; positivity
  have hcoeff : ∀ k : ℕ,
      legEigSqrt (2 * k + 1) * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, v ξ * Phat (2 * k + 1) ξ) =
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
        (1 - ξ ^ 2) * v' ξ * (PhatDeriv (2 * k + 1) ξ / Real.sqrt (2 * lam k)) := by
    intro k
    set ℓ : ℕ := 2 * k + 1
    set F : ℝ → ℝ := fun ξ => v ξ * ((1 - ξ ^ 2) * PhatDeriv ℓ ξ)
    have hF_d : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ - lam k * (v ξ * Phat ℓ ξ)) ξ := by
      intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
      have hpoly_d : HasDerivAt (fun x => (1 - x ^ 2) * PhatDeriv ℓ x) (-lam k * Phat ℓ ξ) ξ := by
        have hode := congrArg (fun p => p.eval ξ) (legPoly_ode ℓ)
        have hd := (((1 - Polynomial.X ^ 2) * (legPoly ℓ).derivative).hasDerivAt ξ).const_mul
          (Real.sqrt (2 * (ℓ : ℝ) + 1))
        have hfun : (fun x => Real.sqrt (2 * (ℓ : ℝ) + 1) * ((1 - Polynomial.X ^ 2) * (legPoly ℓ).derivative).eval x) =
            fun x => (1 - x ^ 2) * PhatDeriv ℓ x := by
          ext x; simp [PhatDeriv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X]; ring
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        rw [hode]
        simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Phat, lam, ℓ]
        ring
      have hprod := (hv_d ξ hξ).mul hpoly_d
      refine hprod.congr_deriv ?_; ring
    have hi1 : IntervalIntegrable (fun ξ => (1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ) MeasureTheory.volume (-1) 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact (((continuousOn_const.sub (continuousOn_id.pow 2)).mul hv'_c).mul
          (continuous_const.mul (legPoly ℓ).derivative.continuous).continuousOn))
    have hi2 : IntervalIntegrable (fun ξ => lam k * (v ξ * Phat ℓ ξ)) MeasureTheory.volume (-1) 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact continuousOn_const.mul (hv_c.mul (continuous_const.mul (legPoly ℓ).continuous).continuousOn))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hi1.sub hi2)
    have hF1 : F 1 = 0 := by simp [F]
    have hFm1 : F (-1) = 0 := by simp [F]
    rw [hF1, hFm1, sub_self, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul] at hftc
    have hibp : ∫ ξ in (-1 : ℝ)..1, v ξ * Phat ℓ ξ =
        (lam k)⁻¹ * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ := by
      have hne := ne_of_gt (hlam_pos k)
      field_simp [hne]; linarith
    rw [hibp]
    have hpull : ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * (PhatDeriv ℓ ξ / Real.sqrt (2 * lam k)) =
        (Real.sqrt (2 * lam k))⁻¹ * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext ξ; ring
    rw [hpull]
    have hleg : legEigSqrt ℓ * (lam k)⁻¹ = (Real.sqrt (2 * lam k))⁻¹ := by
      unfold legEigSqrt
      have hl : 0 < lam k := hlam_pos k
      have h1 : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 = lam k / 2 := rfl
      rw [h1, Real.sqrt_div (le_of_lt hl), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsl : Real.sqrt (lam k) ≠ 0 := by positivity
      have hlsq : Real.sqrt (lam k) ^ 2 = lam k := Real.sq_sqrt (le_of_lt hl)
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [hs2, hsl, ne_of_gt hl]
      rw [hlsq]
    calc legEigSqrt ℓ * ((1 / 2 : ℝ) * ((lam k)⁻¹ * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ))
        = (1 / 2 : ℝ) * ((legEigSqrt ℓ * (lam k)⁻¹) * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ) := by ring
      _ = (1 / 2 : ℝ) * ((Real.sqrt (2 * lam k))⁻¹ * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * PhatDeriv ℓ ξ) := by rw [hleg]
  -- Now apply finite Bessel: 0 ≤ ∫_{-1}^1 (1 - ξ²) (v'(ξ) - ∑_{k=0}^N a_k ψ_k(ξ))² dξ!
  set a : ℕ → ℝ := fun k =>
    ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * (PhatDeriv (2 * k + 1) ξ / Real.sqrt (2 * lam k))
  set ψ : ℕ → ℝ → ℝ := fun k ξ => PhatDeriv (2 * k + 1) ξ / Real.sqrt (2 * lam k)
  have hψ_orth : ∀ j k : ℕ,
      ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * ψ j ξ * ψ k ξ = if j = k then 1 else 0 := by
    intro j k
    have hrew : (fun ξ => (1 - ξ ^ 2) * ψ j ξ * ψ k ξ) =
        fun ξ => (Real.sqrt (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) * Real.sqrt (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) /
          (Real.sqrt (2 * lam j) * Real.sqrt (2 * lam k))) *
          ((1 - ξ ^ 2) * (legPoly (2 * j + 1)).derivative.eval ξ * (legPoly (2 * k + 1)).derivative.eval ξ) := by
      ext ξ; simp only [ψ, PhatDeriv]; ring
    rw [hrew, intervalIntegral.integral_const_mul, legPoly_deriv_orth]
    split_ifs with hjk hjk2
    · have hjkeq : j = k := by omega
      subst hjkeq
      have h2j3 : (0 : ℝ) < 2 * ((2 * j + 1 : ℕ) : ℝ) + 1 := by positivity
      have h2lam : (0 : ℝ) < 2 * lam j := by have := hlam_pos j; positivity
      rw [Real.mul_self_sqrt (le_of_lt h2j3), Real.mul_self_sqrt (le_of_lt h2lam)]
      simp only [lam]
      field_simp [ne_of_gt h2j3, ne_of_gt (hlam_pos j)]
    · omega
    · omega
    · rw [mul_zero]
  have hnonneg : 0 ≤ ∫ ξ in (-1 : ℝ)..1,
      (1 - ξ ^ 2) * (v' ξ - ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun ξ hξ => ?_
    have h1 : 0 ≤ 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    exact mul_nonneg h1 (sq_nonneg _)
  -- Expand the nonnegative integral:
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k =>
    (continuous_const.mul (legPoly (2 * k + 1)).derivative.continuous).div_const _
  have hsum_cont : Continuous (fun ξ => ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) :=
    my_continuous_finset_sum _ _ fun k _ => continuous_const.mul (hψ_cont k)
  have hi_v2 : IntervalIntegrable (fun ξ => (1 - ξ ^ 2) * (v' ξ) ^ 2) MeasureTheory.volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (continuousOn_const.sub (continuousOn_id.pow 2)).mul (hv'_c.pow 2))
  have hi_cross : IntervalIntegrable (fun ξ => 2 * ((1 - ξ ^ 2) * v' ξ * ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ))
      MeasureTheory.volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact continuousOn_const.mul (((continuousOn_const.sub (continuousOn_id.pow 2)).mul hv'_c).mul
        hsum_cont.continuousOn))
  have hi_sq : IntervalIntegrable (fun ξ => (1 - ξ ^ 2) * (∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2)
      MeasureTheory.volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (continuousOn_const.sub (continuousOn_id.pow 2)).mul (hsum_cont.continuousOn.pow 2))
  have hexp : (fun ξ => (1 - ξ ^ 2) * (v' ξ - ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2) =
      fun ξ => ((1 - ξ ^ 2) * (v' ξ) ^ 2 -
        2 * ((1 - ξ ^ 2) * v' ξ * ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ)) +
        (1 - ξ ^ 2) * (∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2 := by
    ext ξ; ring
  rw [hexp, intervalIntegral.integral_add (hi_v2.sub hi_cross) hi_sq,
    intervalIntegral.integral_sub hi_v2 hi_cross, intervalIntegral.integral_const_mul] at hnonneg
  have hcross_eq : ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * v' ξ * ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ =
      ∑ k ∈ Finset.range (N + 1), (a k) ^ 2 := by
    have hfun : (fun ξ => (1 - ξ ^ 2) * v' ξ * ∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) =
        fun ξ => ∑ k ∈ Finset.range (N + 1), a k * ((1 - ξ ^ 2) * v' ξ * ψ k ξ) := by
      ext ξ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun, my_intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]; simp only [a, ψ, sq]
    · intro k _
      exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact continuousOn_const.mul (((continuousOn_const.sub (continuousOn_id.pow 2)).mul hv'_c).mul
          (hψ_cont k).continuousOn))
  have hsq_eq : ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (a k) ^ 2 := by
    have hfun : (fun ξ => (1 - ξ ^ 2) * (∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2) =
        fun ξ => ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          (a j * a k) * ((1 - ξ ^ 2) * ψ j ξ * ψ k ξ) := by
      ext ξ
      have hsq1 : (∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) ^ 2 =
          (∑ j ∈ Finset.range (N + 1), a j * ψ j ξ) * (∑ k ∈ Finset.range (N + 1), a k * ψ k ξ) := sq _
      rw [hsq1, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun, my_intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [my_intervalIntegral_finset_sum]
      · simp_rw [intervalIntegral.integral_const_mul, hψ_orth, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp only [hj, ↓reduceIte, sq]
      · intro k _
        exact ((continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).mul (hψ_cont j)).mul
          (hψ_cont k))).intervalIntegrable _ _)
    · intro j _
      exact (my_continuous_finset_sum _ _ fun k _ =>
        continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).mul (hψ_cont j)).mul
          (hψ_cont k))).intervalIntegrable _ _
  rw [hcross_eq, hsq_eq] at hnonneg
  have hsum_le : ∑ k ∈ Finset.range (N + 1), (a k) ^ 2 ≤
      ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (v' ξ) ^ 2 := by linarith
  have hrew : ∑ k ∈ Finset.range (N + 1),
      (legEigSqrt (2 * k + 1) * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, v ξ * Phat (2 * k + 1) ξ)) ^ 2 =
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range (N + 1), (a k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoeff k]; simp only [a]; ring
  rw [hrew]
  linarith

private lemma ae_mem_torusBox_fsaMeasure_fc (S : BoozerSurface) :
    ∀ᵐ p ∂(fsaMeasure S), p ∈ torusBox := by
  unfold fsaMeasure
  have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
  rw [MeasureTheory.ae_withDensity_iff hw_meas]
  exact (MeasureTheory.ae_restrict_mem torusBox_measurableSet).mono fun p hp _ => hp

/-- **Theorem 6.1(i)–(ii) — Unconditional Passing-Orbit Lower Bound `f_c ≤ σ̂(ν)`:**
For EVERY smooth Boozer surface `S` and EVERY `ν > 0`, `S.f_c ≤ sigmaHat_fn S ν`. -/
theorem law4_fc_le_sigmaHat {ν : ℝ} (hν : 0 < ν) :
    S.f_c ≤ sigmaHat_fn S ν := by
  have hB := Bmin_pos_and_le S
  have hBmax_pos : 0 < S.Bmax := lt_of_lt_of_le hB.1 (le_trans (hB.2.1 0 0) (hB.2.2 0 0))
  have hB2 : 0 < S.B2Avg := B2Avg_pos S
  set w : ℝ → ℝ := fun lam => S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))
  have hw_cont : Continuous w := by
    unfold w BoozerSurface.fsa torusIntegral
    refine continuous_const.mul ?_
    have h2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ζ : ℝ) =>
        Real.sqrt (1 - p.1 * S.B p.2 ζ) / (S.B p.2 ζ) ^ 2) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.comp continuous_fst |>.mul
        (S.B_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).div
        ((S.B_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).pow 2)
        (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _)))
    have hinner : Continuous (Function.uncurry fun (lam : ℝ) (θ : ℝ) =>
        ∫ ζ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 - lam * S.B θ ζ) / (S.B θ ζ) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) h2 0 (2 * Real.pi)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hinner 0 (2 * Real.pi)
  -- Core step: for every 0 < b₁ < b₀ < (S.Bmax)⁻¹ and every smooth graph pair (a, b),
  -- (3/4) ⟨B²⟩ ∫_0^{b₁} (λ / w(λ)) dλ ≤ (3 / ⟨B²⟩) ‖σ_3 - b‖²!
  have hcut : ∀ (b₁ b₀ : ℝ), 0 < b₁ → b₁ < b₀ → b₀ < (S.Bmax)⁻¹ →
      ∀ (a b : PhaseSpace S), IsGraphPair0 S a b →
        (3 / 4 : ℝ) * S.B2Avg * ∫ lam in (0 : ℝ)..b₁, lam / w lam ≤
          (3 / S.B2Avg) * ‖sigma3L2 S - b‖ ^ 2 := by
    intro b₁ b₀ hb1 hb10 hb0 a b ⟨N, u, hu_sm, _, hb_eq⟩
    -- Define globally continuous g(lam) := if lam ≤ b₀ then hermiteRamp b₁ b₀ lam / w lam else 0
    have hw_pos_le : ∀ lam ≤ b₀, 0 < w lam := fun lam hlam => by
      by_cases h0 : 0 ≤ lam
      · exact fsa_sqrt_pos S h0 (lt_of_le_of_lt hlam hb0)
      · push Not at h0
        have hge : S.fsa (fun _ _ => (1 : ℝ)) ≤ w lam := by
          have hsub : 0 ≤ S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ) - 1) :=
            fsa_nonneg S (fun θ ζ => sub_nonneg.mpr
              (le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt (by nlinarith [S.B_pos θ ζ, h0]))))
          have hc : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - lam * S.B p.1 p.2)) :=
            Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul S.B_smooth.continuous))
          rw [fsa_sub S hc continuous_const] at hsub; linarith
        rw [fsa_const] at hge; linarith
    have hξ₀_pos : 0 < Real.sqrt (1 - b₀ * S.Bmax) := by
      apply Real.sqrt_pos.mpr
      have := mul_lt_mul_of_pos_right hb0 hBmax_pos
      rw [inv_mul_cancel₀ (ne_of_gt hBmax_pos)] at this
      linarith
    set g : ℝ → ℝ := fun lam => hermiteRamp b₁ b₀ lam / w (min lam b₀)
    have hg_cont : Continuous g :=
      (continuous_hermiteRamp hb10).div (hw_cont.comp (continuous_id.min continuous_const))
        (fun t => ne_of_gt (hw_pos_le _ (min_le_right _ _)))
    have hg_nn : ∀ t, 0 ≤ g t := fun t =>
      div_nonneg (hermiteRamp_bounds hb10 t).1 (le_of_lt (hw_pos_le _ (min_le_right _ _)))
    have hg_zero_ge : ∀ t, b₀ ≤ t → g t = 0 := fun t ht => by
      simp only [g, hermiteRamp, not_le.mpr (lt_of_lt_of_le hb10 ht), ht, ↓reduceIte, zero_div]
    have hg_eq_inv : ∀ t, t ≤ b₁ → g t = (w t)⁻¹ := fun t ht => by
      have htb0 : t ≤ b₀ := le_trans ht (le_of_lt hb10)
      simp only [g, hermiteRamp, ht, ↓reduceIte, min_eq_left htb0, one_div]
    -- Define F(lam) := ∫ t in lam..b₀, g t (globally C¹, F' = -g, F(lam) = 0 for lam ≥ b₀)
    set F : ℝ → ℝ := fun lam => ∫ t in lam..b₀, g t
    have hF_deriv : ∀ lam : ℝ, HasDerivAt F (-g lam) lam := fun lam =>
      intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable lam b₀)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hF_zero_ge : ∀ lam, b₀ ≤ lam → F lam = 0 := fun lam hlam => by
      simp only [F]
      rw [intervalIntegral.integral_symm, neg_eq_zero]
      have h0 : ∫ t in b₀..lam, (0 : ℝ) = 0 := intervalIntegral.integral_zero
      rw [← h0]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hlam] at ht
      exact hg_zero_ge t ht.1
    -- Define v(θ, ζ, ξ) := sgn(ξ) * F((1 - ξ²) / B(θ, ζ)), vanishing on |ξ| ≤ ξ₀ = √(1 - b₀ Bmax) > 0!
    set ξ₀ : ℝ := Real.sqrt (1 - b₀ * S.Bmax)
    set v : ℝ → ℝ → ℝ → ℝ := fun θ ζ ξ =>
      if 0 ≤ ξ then F ((1 - ξ ^ 2) / S.B θ ζ) else -F ((1 - ξ ^ 2) / S.B θ ζ)
    have hv_zero_strip : ∀ θ ζ ξ : ℝ, |ξ| ≤ ξ₀ → v θ ζ ξ = 0 := by
      intro θ ζ ξ hξ
      have hsq : ξ ^ 2 ≤ 1 - b₀ * S.Bmax := by
        have h1 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
        rw [sq_abs, Real.sq_sqrt (by
          have := mul_lt_mul_of_pos_right hb0 hBmax_pos
          rw [inv_mul_cancel₀ (ne_of_gt hBmax_pos)] at this; linarith)] at h1
        exact h1
      have hlam_ge : b₀ ≤ (1 - ξ ^ 2) / S.B θ ζ := by
        rw [le_div_iff₀ (S.B_pos θ ζ)]
        nlinarith [hB.2.2 θ ζ, lt_trans hb1 hb10]
      simp only [v, hF_zero_ge _ hlam_ge, neg_zero, ite_self]
    have hv_odd : ∀ θ ζ ξ : ℝ, v θ ζ (-ξ) = -v θ ζ ξ := by
      intro θ ζ ξ
      by_cases h0 : ξ = 0
      · subst h0; simp [hv_zero_strip θ ζ 0 (by simpa using le_of_lt hξ₀_pos)]
      · by_cases hp : 0 ≤ ξ
        · have hlt : 0 < ξ := lt_of_le_of_ne hp (Ne.symm h0)
          simp [v, hp, not_le.mpr (neg_lt_zero.mpr hlt)]
        · push Not at hp
          simp [v, not_le.mpr hp, le_of_lt (neg_pos.mpr hp)]
    -- Derivatives of v in ξ, θ, ζ (smoothly matching 0 across |ξ| < ξ₀):
    set vξ : ℝ → ℝ → ℝ → ℝ := fun θ ζ ξ =>
      if 0 ≤ ξ then (2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)
      else -(2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)
    have hvξ_zero_strip : ∀ θ ζ ξ : ℝ, |ξ| ≤ ξ₀ → vξ θ ζ ξ = 0 := by
      intro θ ζ ξ hξ
      have hsq : ξ ^ 2 ≤ 1 - b₀ * S.Bmax := by
        have h1 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
        rw [sq_abs, Real.sq_sqrt (by
          have := mul_lt_mul_of_pos_right hb0 hBmax_pos
          rw [inv_mul_cancel₀ (ne_of_gt hBmax_pos)] at this; linarith)] at h1
        exact h1
      have hlam_ge : b₀ ≤ (1 - ξ ^ 2) / S.B θ ζ := by
        rw [le_div_iff₀ (S.B_pos θ ζ)]
        nlinarith [hB.2.2 θ ζ, lt_trans hb1 hb10]
      simp only [vξ, hg_zero_ge _ hlam_ge, mul_zero, ite_self]
    have hv_hasDeriv_ξ : ∀ θ ζ ξ : ℝ, HasDerivAt (fun x => v θ ζ x) (vξ θ ζ ξ) ξ := by
      intro θ ζ ξ
      have hlam_d : HasDerivAt (fun x : ℝ => (1 - x ^ 2) / S.B θ ζ) (-(2 * ξ) / S.B θ ζ) ξ := by
        have h1 := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)).div_const (S.B θ ζ)
        refine h1.congr_deriv ?_; ring
      have hF_comp : HasDerivAt (fun x : ℝ => F ((1 - x ^ 2) / S.B θ ζ))
          ((2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)) ξ := by
        have h := (hF_deriv ((1 - ξ ^ 2) / S.B θ ζ)).comp ξ hlam_d
        refine h.congr_deriv ?_; ring
      by_cases hp : 0 < ξ
      · have hev : (fun x => v θ ζ x) =ᶠ[nhds ξ] fun x => F ((1 - x ^ 2) / S.B θ ζ) := by
          filter_upwards [lt_mem_nhds hp] with x hx
          simp [v, le_of_lt hx]
        have h := hF_comp.congr_of_eventuallyEq hev
        simpa [vξ, le_of_lt hp] using h
      · by_cases hn : ξ < 0
        · have hev : (fun x => v θ ζ x) =ᶠ[nhds ξ] fun x => -F ((1 - x ^ 2) / S.B θ ζ) := by
            filter_upwards [gt_mem_nhds hn] with x hx
            simp [v, not_le.mpr hx]
          have h := hF_comp.neg.congr_of_eventuallyEq hev
          have hrew : -((2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)) =
              -(2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ) := by ring
          rw [hrew] at h
          simpa [vξ, not_le.mpr hn] using h
        · have h0 : ξ = 0 := by linarith
          subst h0
          have hev : (fun x => v θ ζ x) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hξ₀_pos] with x hx
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
            exact hv_zero_strip θ ζ x (le_of_lt hx)
          have h := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
          simpa [hvξ_zero_strip θ ζ 0 (by simpa using le_of_lt hξ₀_pos)] using h
    have hv_hasDeriv_θ : ∀ θ ζ ξ : ℝ,
        HasDerivAt (fun t => v t ζ ξ)
          ((if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * dθ S.B θ ζ / (S.B θ ζ) ^ 2) *
            g ((1 - ξ ^ 2) / S.B θ ζ)) θ := by
      intro θ ζ ξ
      have hlam_d : HasDerivAt (fun t : ℝ => (1 - ξ ^ 2) / S.B t ζ)
          (-((1 - ξ ^ 2) * dθ S.B θ ζ / (S.B θ ζ) ^ 2)) θ := by
        have h1 := (hasDerivAt_const θ (1 - ξ ^ 2)).div (hasDerivAt_dθ S.B_smooth θ ζ)
          (ne_of_gt (S.B_pos θ ζ))
        refine h1.congr_deriv ?_; ring
      have hF_comp := (hF_deriv ((1 - ξ ^ 2) / S.B θ ζ)).comp θ hlam_d
      by_cases hξ : 0 ≤ ξ
      · simp only [v, hξ, ↓reduceIte]
        refine hF_comp.congr_deriv ?_; ring
      · simp only [v, hξ, ↓reduceIte]
        refine hF_comp.neg.congr_deriv ?_; ring
    have hv_hasDeriv_ζ : ∀ θ ζ ξ : ℝ,
        HasDerivAt (fun z => v θ z ξ)
          ((if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * dζ S.B θ ζ / (S.B θ ζ) ^ 2) *
            g ((1 - ξ ^ 2) / S.B θ ζ)) ζ := by
      intro θ ζ ξ
      have hlam_d : HasDerivAt (fun z : ℝ => (1 - ξ ^ 2) / S.B θ z)
          (-((1 - ξ ^ 2) * dζ S.B θ ζ / (S.B θ ζ) ^ 2)) ζ := by
        have h1 := (hasDerivAt_const ζ (1 - ξ ^ 2)).div (hasDerivAt_dζ S.B_smooth θ ζ)
          (ne_of_gt (S.B_pos θ ζ))
        refine h1.congr_deriv ?_; ring
      have hF_comp := (hF_deriv ((1 - ξ ^ 2) / S.B θ ζ)).comp ζ hlam_d
      by_cases hξ : 0 ≤ ξ
      · simp only [v, hξ, ↓reduceIte]
        refine hF_comp.congr_deriv ?_; ring
      · simp only [v, hξ, ↓reduceIte]
        refine hF_comp.neg.congr_deriv ?_; ring
    -- Key PDE identity: V_∥ v = 0 identically everywhere!
    have hv_Vpar0 : ∀ θ ζ ξ : ℝ,
        ξ * S.parDeriv (fun t z => v t z ξ) θ ζ -
          (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * vξ θ ζ ξ = 0 := by
      intro θ ζ ξ
      unfold BoozerSurface.parDeriv dθ dζ
      have hd1 : deriv (fun t => v t ζ ξ) θ =
          (if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * deriv (fun t => S.B t ζ) θ / (S.B θ ζ) ^ 2) *
            g ((1 - ξ ^ 2) / S.B θ ζ) := (hv_hasDeriv_θ θ ζ ξ).deriv
      have hd2 : deriv (fun z => v θ z ξ) ζ =
          (if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * deriv (fun z => S.B θ z) ζ / (S.B θ ζ) ^ 2) *
            g ((1 - ξ ^ 2) / S.B θ ζ) := (hv_hasDeriv_ζ θ ζ ξ).deriv
      rw [hd1, hd2]
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
      by_cases hξ : 0 ≤ ξ
      · simp only [vξ, hξ, ↓reduceIte]; field_simp [hBne, hCB]; ring
      · simp only [vξ, hξ, ↓reduceIte]; field_simp [hBne, hCB]; ring
    -- Continuity of v and vξ on (ℝ × ℝ) × ℝ:
    have hv_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => v p.1.1 p.1.2 p.2) := by
      have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
      have hF_comp : Continuous (fun p : (ℝ × ℝ) × ℝ => F ((1 - p.2 ^ 2) / S.B p.1.1 p.1.2)) :=
        hF_cont.comp ((continuous_const.sub (continuous_snd.pow 2)).div
          (S.B_smooth.continuous.comp continuous_fst) (fun p => ne_of_gt (S.B_pos _ _)))
      refine Continuous.if_le hF_comp hF_comp.neg continuous_const continuous_snd fun p hp => ?_
      have h0 : p.2 = 0 := hp.symm
      have hlam_ge : b₀ ≤ (1 - p.2 ^ 2) / S.B p.1.1 p.1.2 := by
        rw [h0, zero_pow two_ne_zero, sub_zero, le_div_iff₀ (S.B_pos _ _)]
        have := mul_lt_mul_of_pos_right hb0 hBmax_pos
        rw [inv_mul_cancel₀ (ne_of_gt hBmax_pos)] at this
        nlinarith [hB.2.2 p.1.1 p.1.2, lt_trans hb1 hb10]
      rw [hF_zero_ge _ hlam_ge, neg_zero]
    have hvξ_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => vξ p.1.1 p.1.2 p.2) := by
      have hpos_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          (2 * p.2 / S.B p.1.1 p.1.2) * g ((1 - p.2 ^ 2) / S.B p.1.1 p.1.2)) :=
        ((continuous_const.mul continuous_snd).div (S.B_smooth.continuous.comp continuous_fst)
          (fun p => ne_of_gt (S.B_pos _ _))).mul
          (hg_cont.comp ((continuous_const.sub (continuous_snd.pow 2)).div
            (S.B_smooth.continuous.comp continuous_fst) (fun p => ne_of_gt (S.B_pos _ _))))
      refine Continuous.if_le hpos_c (by simpa [neg_mul] using hpos_c.neg) continuous_const continuous_snd fun p hp => ?_
      have h0 : p.2 = 0 := hp.symm
      simp [h0]
    -- Define odd Legendre moments v_hat ℓ θ ζ := (1/2) ∫_{-1}^1 v θ ζ ξ * Phat ℓ ξ dξ
    set vhat : ℕ → ℝ → ℝ → ℝ := fun ℓ θ ζ =>
      (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, v θ ζ ξ * Phat ℓ ξ
    have hvhat_cont : ∀ ℓ, Continuous (fun p : ℝ × ℝ => vhat ℓ p.1 p.2) := fun ℓ => by
      have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ξ : ℝ) => v p.1 p.2 ξ * Phat ℓ ξ) :=
        hv_cont.mul ((continuous_const.mul (legPoly ℓ).continuous).comp continuous_snd)
      exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) h1 (-1) 1)
    -- Define finite test vector w_N ∈ PhaseSpace S:
    set wN : PhaseSpace S := ∑ k ∈ Finset.range (N + 1),
      singleMode S (2 * k + 1) (toL2 S (fun θ ζ => legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ))
    -- 1. Orthogonality ⟪wN, b⟫ = 0 via single-mode IBP + V_∥ v = 0!
    have hsingle_ibp : ∀ (f : ℝ → ℝ → ℝ) (j : ℕ), IsSmooth2D f → IsPeriodic2Pi f →
        S.fsa (fun θ ζ => (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
          v θ ζ ξ * (ξ * Phat j ξ * S.parDeriv f θ ζ -
            (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv j ξ * f θ ζ)) = 0 := by
      intro f j hf_sm hf_per
      -- Swap fsa and ∫_{-1}^1 via Fubini on torusBox × [-1, 1]:
      have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hm11 : (-1 : ℝ) ≤ 1 := by norm_num
      set Φ : (ℝ × ℝ) → ℝ → ℝ := fun p ξ =>
        v p.1 p.2 ξ * (ξ * Phat j ξ * S.parDeriv f p.1 p.2 -
          (1 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * (1 - ξ ^ 2) * PhatDeriv j ξ * f p.1 p.2)
      have hΦ_cont : Continuous (Function.uncurry Φ) := by
        have hP : Continuous (fun ξ : ℝ => Phat j ξ) := continuous_const.mul (legPoly j).continuous
        have hPd : Continuous (fun ξ : ℝ => PhatDeriv j ξ) :=
          continuous_const.mul (legPoly j).derivative.continuous
        exact hv_cont.mul
          (((continuous_snd.mul (hP.comp continuous_snd)).mul
            ((isSmooth2D_parDeriv S hf_sm).continuous.comp continuous_fst)).sub
           ((((continuous_const.mul (((isSmooth2D_parDeriv S S.B_smooth).continuous.div
              S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _))).comp continuous_fst)).mul
              ((continuous_const.sub (continuous_snd.pow 2)))).mul
              (hPd.comp continuous_snd)).mul (hf_sm.continuous.comp continuous_fst)))
      -- First prove fsa-IBP at each fixed ξ ∈ [-1, 1]:
      have hfsa_ibp_ξ : ∀ ξ : ℝ,
          S.fsa (fun θ ζ => v θ ζ ξ * S.parDeriv f θ ζ) =
          -S.fsa (fun θ ζ => f θ ζ * S.parDeriv (fun t z => v t z ξ) θ ζ) +
            S.fsa (fun θ ζ => v θ ζ ξ * f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) := by
        intro ξ
        have hvθ_c : Continuous (fun p : ℝ × ℝ => dθ (fun t z => v t z ξ) p.1 p.2) := by
          have hfun : (fun p : ℝ × ℝ => dθ (fun t z => v t z ξ) p.1 p.2) =
              fun p => (if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * dθ S.B p.1 p.2 / (S.B p.1 p.2) ^ 2) *
                g ((1 - ξ ^ 2) / S.B p.1 p.2) := by
            ext p; unfold dθ; exact (hv_hasDeriv_θ p.1 p.2 ξ).deriv
          rw [hfun]
          exact (continuous_const.mul ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).div
            (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))).mul
            (hg_cont.comp (continuous_const.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _))))
        have hvζ_c : Continuous (fun p : ℝ × ℝ => dζ (fun t z => v t z ξ) p.1 p.2) := by
          have hfun : (fun p : ℝ × ℝ => dζ (fun t z => v t z ξ) p.1 p.2) =
              fun p => (if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * dζ S.B p.1 p.2 / (S.B p.1 p.2) ^ 2) *
                g ((1 - ξ ^ 2) / S.B p.1 p.2) := by
            ext p; unfold dζ; exact (hv_hasDeriv_ζ p.1 p.2 ξ).deriv
          rw [hfun]
          exact (continuous_const.mul ((continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous).div
            (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))).mul
            (hg_cont.comp (continuous_const.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _))))
        have hv_cξ : Continuous (fun p : ℝ × ℝ => v p.1 p.2 ξ) :=
          hv_cont.comp (continuous_id.prodMk continuous_const)
        have hpar_v_c : Continuous (fun p : ℝ × ℝ => S.parDeriv (fun t z => v t z ξ) p.1 p.2) := by
          unfold BoozerSurface.parDeriv
          exact (S.B_smooth.continuous.div_const _).mul ((continuous_const.mul hvθ_c).add hvζ_c)
        have hv_per : IsPeriodic2Pi (fun t z => v t z ξ) := fun θ ζ =>
          ⟨by simp [v, (S.B_periodic θ ζ).1], by simp [v, (S.B_periodic θ ζ).2]⟩
        -- Show torusIntegral of (ι ∂_θ + ∂_ζ)(v * f / B) = 0 by FTC!
        have hθ0 : torusIntegral (fun θ ζ =>
            dθ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
            v θ ζ ξ * (dθ f θ ζ * S.B θ ζ - f θ ζ * dθ S.B θ ζ) / (S.B θ ζ) ^ 2) = 0 := by
          have hc : Continuous (fun p : ℝ × ℝ =>
              dθ (fun t z => v t z ξ) p.1 p.2 * (f p.1 p.2 / S.B p.1 p.2) +
              v p.1 p.2 ξ * (dθ f p.1 p.2 * S.B p.1 p.2 - f p.1 p.2 * dθ S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) :=
            (hvθ_c.mul (hf_sm.continuous.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _)))).add
              ((hv_cξ.mul (((isSmooth2D_dθ hf_sm).continuous.mul S.B_smooth.continuous).sub
                (hf_sm.continuous.mul (isSmooth2D_dθ S.B_smooth).continuous))).div
                (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))
          rw [torusIntegral_swap hc]
          have hin : ∀ ζ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (dθ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
                v θ ζ ξ * (dθ f θ ζ * S.B θ ζ - f θ ζ * dθ S.B θ ζ) / (S.B θ ζ) ^ 2) = 0 := by
            intro ζ
            have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
                HasDerivAt (fun t => v t ζ ξ * (f t ζ / S.B t ζ))
                  (dθ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
                    v θ ζ ξ * (dθ f θ ζ * S.B θ ζ - f θ ζ * dθ S.B θ ζ) / (S.B θ ζ) ^ 2) θ := by
              intro θ _
              have h1 : HasDerivAt (fun t => v t ζ ξ) (dθ (fun t z => v t z ξ) θ ζ) θ := by
                have h := hv_hasDeriv_θ θ ζ ξ
                change HasDerivAt (fun t => v t ζ ξ) (deriv (fun t => v t ζ ξ) θ) θ
                rwa [h.deriv]
              have h2 := (hasDerivAt_dθ hf_sm θ ζ).div (hasDerivAt_dθ S.B_smooth θ ζ) (ne_of_gt (S.B_pos θ ζ))
              have h3 := h1.mul h2
              refine h3.congr_deriv ?_; simp only [Pi.div_apply]; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
            have h1 := (hv_per 0 ζ).1; have h2 := (hf_per 0 ζ).1; have h3 := (S.B_periodic 0 ζ).1
            rw [zero_add] at h1 h2 h3
            dsimp only at h1
            change v (2 * Real.pi) ζ ξ * (f (2 * Real.pi) ζ / S.B (2 * Real.pi) ζ) -
              v 0 ζ ξ * (f 0 ζ / S.B 0 ζ) = 0
            rw [h1, h2, h3, sub_self]
          simp [hin]
        have hζ0 : torusIntegral (fun θ ζ =>
            dζ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
            v θ ζ ξ * (dζ f θ ζ * S.B θ ζ - f θ ζ * dζ S.B θ ζ) / (S.B θ ζ) ^ 2) = 0 := by
          have hc : Continuous (fun p : ℝ × ℝ =>
              dζ (fun t z => v t z ξ) p.1 p.2 * (f p.1 p.2 / S.B p.1 p.2) +
              v p.1 p.2 ξ * (dζ f p.1 p.2 * S.B p.1 p.2 - f p.1 p.2 * dζ S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) :=
            (hvζ_c.mul (hf_sm.continuous.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _)))).add
              ((hv_cξ.mul (((isSmooth2D_dζ hf_sm).continuous.mul S.B_smooth.continuous).sub
                (hf_sm.continuous.mul (isSmooth2D_dζ S.B_smooth).continuous))).div
                (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))
          unfold torusIntegral
          have hin : ∀ θ : ℝ, ∫ ζ in (0 : ℝ)..(2 * Real.pi),
              (dζ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
                v θ ζ ξ * (dζ f θ ζ * S.B θ ζ - f θ ζ * dζ S.B θ ζ) / (S.B θ ζ) ^ 2) = 0 := by
            intro θ
            have hd : ∀ ζ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
                HasDerivAt (fun z => v θ z ξ * (f θ z / S.B θ z))
                  (dζ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
                    v θ ζ ξ * (dζ f θ ζ * S.B θ ζ - f θ ζ * dζ S.B θ ζ) / (S.B θ ζ) ^ 2) ζ := by
              intro ζ _
              have h1 : HasDerivAt (fun z => v θ z ξ) (dζ (fun t z => v t z ξ) θ ζ) ζ := by
                have h := hv_hasDeriv_ζ θ ζ ξ
                change HasDerivAt (fun z => v θ z ξ) (deriv (fun z => v θ z ξ) ζ) ζ
                rwa [h.deriv]
              have h2 := (hasDerivAt_dζ hf_sm θ ζ).div (hasDerivAt_dζ S.B_smooth θ ζ) (ne_of_gt (S.B_pos θ ζ))
              have h3 := h1.mul h2
              refine h3.congr_deriv ?_; simp only [Pi.div_apply]; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
            have h1 := (hv_per θ 0).2; have h2 := (hf_per θ 0).2; have h3 := (S.B_periodic θ 0).2
            rw [zero_add] at h1 h2 h3
            dsimp only at h1
            change v θ (2 * Real.pi) ξ * (f θ (2 * Real.pi) / S.B θ (2 * Real.pi)) -
              v θ 0 ξ * (f θ 0 / S.B θ 0) = 0
            rw [h1, h2, h3, sub_self]
          simp [hin]
        have hsum_eq : (fun θ ζ =>
            (v θ ζ ξ * S.parDeriv f θ ζ + f θ ζ * S.parDeriv (fun t z => v t z ξ) θ ζ -
              v θ ζ ξ * f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) / (S.B θ ζ) ^ 2) =
            fun θ ζ => (S.ι / S.C_B) * (dθ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
                v θ ζ ξ * (dθ f θ ζ * S.B θ ζ - f θ ζ * dθ S.B θ ζ) / (S.B θ ζ) ^ 2) +
              (1 / S.C_B) * (dζ (fun t z => v t z ξ) θ ζ * (f θ ζ / S.B θ ζ) +
                v θ ζ ξ * (dζ f θ ζ * S.B θ ζ - f θ ζ * dζ S.B θ ζ) / (S.B θ ζ) ^ 2) := by
          ext θ ζ; unfold BoozerSurface.parDeriv
          have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
          have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
          field_simp [hBne, hCB]; ring
        have hfsa0 : S.fsa (fun θ ζ =>
            v θ ζ ξ * S.parDeriv f θ ζ + f θ ζ * S.parDeriv (fun t z => v t z ξ) θ ζ -
              v θ ζ ξ * f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) = 0 := by
          unfold BoozerSurface.fsa
          rw [hsum_eq]
          have hc1 : Continuous (fun p : ℝ × ℝ => (S.ι / S.C_B) *
              (dθ (fun t z => v t z ξ) p.1 p.2 * (f p.1 p.2 / S.B p.1 p.2) +
                v p.1 p.2 ξ * (dθ f p.1 p.2 * S.B p.1 p.2 - f p.1 p.2 * dθ S.B p.1 p.2) / (S.B p.1 p.2) ^ 2)) :=
            continuous_const.mul ((hvθ_c.mul (hf_sm.continuous.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _)))).add
              ((hv_cξ.mul (((isSmooth2D_dθ hf_sm).continuous.mul S.B_smooth.continuous).sub
                (hf_sm.continuous.mul (isSmooth2D_dθ S.B_smooth).continuous))).div
                (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _)))))
          have hc2 : Continuous (fun p : ℝ × ℝ => (1 / S.C_B) *
              (dζ (fun t z => v t z ξ) p.1 p.2 * (f p.1 p.2 / S.B p.1 p.2) +
                v p.1 p.2 ξ * (dζ f p.1 p.2 * S.B p.1 p.2 - f p.1 p.2 * dζ S.B p.1 p.2) / (S.B p.1 p.2) ^ 2)) :=
            continuous_const.mul ((hvζ_c.mul (hf_sm.continuous.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _)))).add
              ((hv_cξ.mul (((isSmooth2D_dζ hf_sm).continuous.mul S.B_smooth.continuous).sub
                (hf_sm.continuous.mul (isSmooth2D_dζ S.B_smooth).continuous))).div
                (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _)))))
          rw [torusIntegral_add hc1 hc2, torusIntegral_const_mul, torusIntegral_const_mul,
            hθ0, hζ0]; ring
        have h1_c : Continuous (fun p : ℝ × ℝ => v p.1 p.2 ξ * S.parDeriv f p.1 p.2) :=
          hv_cξ.mul (isSmooth2D_parDeriv S hf_sm).continuous
        have h2_c : Continuous (fun p : ℝ × ℝ => f p.1 p.2 * S.parDeriv (fun t z => v t z ξ) p.1 p.2) :=
          hf_sm.continuous.mul hpar_v_c
        have h3_c : Continuous (fun p : ℝ × ℝ => v p.1 p.2 ξ * f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2)) :=
          (hv_cξ.mul hf_sm.continuous).mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.div
            S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _)))
        rw [fsa_sub S (h1_c.add h2_c) h3_c, fsa_add S h1_c h2_c] at hfsa0
        linarith
      -- Now swap fsa and ∫_{-1}^1 via fsaMeasure_integral_eq + Fubini!
      have : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := fsaMeasure_isFiniteMeasure S
      set μξ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
      have hμξ_fin : MeasureTheory.IsFiniteMeasure μξ :=
        ⟨by simp [μξ, Real.volume_Ioc]⟩
      have hΦ_int : MeasureTheory.Integrable (Function.uncurry Φ) ((fsaMeasure S).prod μξ) := by
        have hcomp : IsCompact ((Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (-1 : ℝ) 1) :=
          (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
        rcases hcomp.exists_bound_of_continuousOn hΦ_cont.continuousOn with ⟨M, hM⟩
        refine MeasureTheory.Integrable.of_bound hΦ_cont.aestronglyMeasurable M ?_
        have hae1 : ∀ᵐ p ∂(fsaMeasure S), p ∈ torusBox := ae_mem_torusBox_fsaMeasure_fc S
        have hae2 : ∀ᵐ ξ ∂μξ, ξ ∈ Set.Ioc (-1 : ℝ) 1 := MeasureTheory.ae_restrict_mem measurableSet_Ioc
        filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hae1,
          MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hae2] with ⟨p, ξ⟩ hp hξ
        exact hM (p, ξ) ⟨Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self hp,
          Set.Ioc_subset_Icc_self hξ⟩
      have hLHS_cont : Continuous (fun p : ℝ × ℝ => (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, Φ p ξ) :=
        continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := MeasureTheory.volume) hΦ_cont (-1) 1)
      rw [← fsaMeasure_integral_eq S (f := fun θ ζ => (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, Φ (θ, ζ) ξ) hLHS_cont,
        MeasureTheory.integral_const_mul]
      have hrew1 : ∫ p, (∫ ξ in (-1 : ℝ)..1, Φ p ξ) ∂(fsaMeasure S) =
          ∫ ξ, (∫ p, Φ p ξ ∂(fsaMeasure S)) ∂μξ := by
        simp_rw [intervalIntegral.integral_of_le hm11]
        exact MeasureTheory.integral_integral_swap hΦ_int
      rw [hrew1]
      -- Simplify inner fsa integral for each ξ using hfsa_ibp_ξ, then swap back and do ξ-IBP!
      have hinner_eq : ∀ ξ : ℝ,
          ∫ p, Φ p ξ ∂(fsaMeasure S) =
          ∫ p, (-f p.1 p.2 * Phat j ξ * (ξ * S.parDeriv (fun t z => v t z ξ) p.1 p.2) +
            f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) *
              (ξ * Phat j ξ * v p.1 p.2 ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v p.1 p.2 ξ))
            ∂(fsaMeasure S) := by
        intro ξ
        have hcA : Continuous (fun p : ℝ × ℝ => v p.1 p.2 ξ * S.parDeriv f p.1 p.2) :=
          (hv_cont.comp (continuous_id.prodMk continuous_const)).mul (isSmooth2D_parDeriv S hf_sm).continuous
        have hcB : Continuous (fun p : ℝ × ℝ =>
            (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * f p.1 p.2 * v p.1 p.2 ξ) :=
          (((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
            (fun p => ne_of_gt (S.B_pos _ _))).mul hf_sm.continuous).mul
            (hv_cont.comp (continuous_id.prodMk continuous_const))
        have hΦξ : (fun p : ℝ × ℝ => Φ p ξ) =
            fun p => (ξ * Phat j ξ) * (v p.1 p.2 ξ * S.parDeriv f p.1 p.2) -
              ((1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ) *
                ((S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * f p.1 p.2 * v p.1 p.2 ξ) := by
          ext p; simp only [Φ]; ring
        have hvθ_c : Continuous (fun p : ℝ × ℝ => dθ (fun t z => v t z ξ) p.1 p.2) := by
          have hfun : (fun p : ℝ × ℝ => dθ (fun t z => v t z ξ) p.1 p.2) =
              fun p => (if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * dθ S.B p.1 p.2 / (S.B p.1 p.2) ^ 2) *
                g ((1 - ξ ^ 2) / S.B p.1 p.2) := by
            ext p; unfold dθ; exact (hv_hasDeriv_θ p.1 p.2 ξ).deriv
          rw [hfun]
          exact (continuous_const.mul ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).div
            (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))).mul
            (hg_cont.comp (continuous_const.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _))))
        have hvζ_c : Continuous (fun p : ℝ × ℝ => dζ (fun t z => v t z ξ) p.1 p.2) := by
          have hfun : (fun p : ℝ × ℝ => dζ (fun t z => v t z ξ) p.1 p.2) =
              fun p => (if 0 ≤ ξ then 1 else -1) * ((1 - ξ ^ 2) * dζ S.B p.1 p.2 / (S.B p.1 p.2) ^ 2) *
                g ((1 - ξ ^ 2) / S.B p.1 p.2) := by
            ext p; unfold dζ; exact (hv_hasDeriv_ζ p.1 p.2 ξ).deriv
          rw [hfun]
          exact (continuous_const.mul ((continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous).div
            (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))).mul
            (hg_cont.comp (continuous_const.div S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _))))
        have hpar_v_c : Continuous (fun p : ℝ × ℝ => S.parDeriv (fun t z => v t z ξ) p.1 p.2) := by
          unfold BoozerSurface.parDeriv
          exact (S.B_smooth.continuous.div_const _).mul ((continuous_const.mul hvθ_c).add hvζ_c)
        have hΦξ_c : Continuous (fun p : ℝ × ℝ => Φ p ξ) :=
          hΦ_cont.comp (continuous_id.prodMk continuous_const)
        have hRHS_c : Continuous (fun p : ℝ × ℝ =>
            -f p.1 p.2 * Phat j ξ * (ξ * S.parDeriv (fun t z => v t z ξ) p.1 p.2) +
            f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) *
              (ξ * Phat j ξ * v p.1 p.2 ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v p.1 p.2 ξ)) :=
          (((hf_sm.continuous.neg.mul continuous_const).mul (continuous_const.mul hpar_v_c)).add
            ((hf_sm.continuous.mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
              (fun p => ne_of_gt (S.B_pos _ _)))).mul
              ((continuous_const.mul (hv_cont.comp (continuous_id.prodMk continuous_const))).sub
                (continuous_const.mul (hv_cont.comp (continuous_id.prodMk continuous_const))))))
        rw [fsaMeasure_integral_eq S (f := fun θ ζ => Φ (θ, ζ) ξ) hΦξ_c,
          fsaMeasure_integral_eq S (f := fun θ ζ =>
            -f θ ζ * Phat j ξ * (ξ * S.parDeriv (fun t z => v t z ξ) θ ζ) +
            f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ) *
              (ξ * Phat j ξ * v θ ζ ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v θ ζ ξ)) hRHS_c]
        have hL : S.fsa (fun θ ζ => Φ (θ, ζ) ξ) =
            (ξ * Phat j ξ) * S.fsa (fun θ ζ => v θ ζ ξ * S.parDeriv f θ ζ) -
            ((1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ) *
              S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ / S.B θ ζ) * f θ ζ * v θ ζ ξ) := by
          have hf1 : (fun θ ζ => Φ (θ, ζ) ξ) = fun θ ζ =>
              (ξ * Phat j ξ) * (v θ ζ ξ * S.parDeriv f θ ζ) -
              ((1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ) *
                ((S.parDeriv S.B θ ζ / S.B θ ζ) * f θ ζ * v θ ζ ξ) := funext fun θ => funext fun ζ => by
            simp only [Φ]; ring
          rw [hf1, fsa_sub S (continuous_const.mul hcA) (continuous_const.mul hcB),
            fsa_const_mul, fsa_const_mul]
        have hR : S.fsa (fun θ ζ =>
            -f θ ζ * Phat j ξ * (ξ * S.parDeriv (fun t z => v t z ξ) θ ζ) +
            f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ) *
              (ξ * Phat j ξ * v θ ζ ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v θ ζ ξ)) =
            -(ξ * Phat j ξ) * S.fsa (fun θ ζ => f θ ζ * S.parDeriv (fun t z => v t z ξ) θ ζ) +
            (ξ * Phat j ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ) *
              S.fsa (fun θ ζ => v θ ζ ξ * f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) := by
          have hf2 : (fun θ ζ =>
              -f θ ζ * Phat j ξ * (ξ * S.parDeriv (fun t z => v t z ξ) θ ζ) +
              f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ) *
                (ξ * Phat j ξ * v θ ζ ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v θ ζ ξ)) =
              fun θ ζ => (-(ξ * Phat j ξ)) * (f θ ζ * S.parDeriv (fun t z => v t z ξ) θ ζ) +
                (ξ * Phat j ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ) *
                  (v θ ζ ξ * f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) := by ext θ ζ; ring
          have hc1 : Continuous (fun p : ℝ × ℝ => f p.1 p.2 * S.parDeriv (fun t z => v t z ξ) p.1 p.2) :=
            hf_sm.continuous.mul hpar_v_c
          have hc2 : Continuous (fun p : ℝ × ℝ => v p.1 p.2 ξ * f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2)) :=
            ((hv_cont.comp (continuous_id.prodMk continuous_const)).mul hf_sm.continuous).mul
              ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
                (fun p => ne_of_gt (S.B_pos _ _)))
          rw [hf2, fsa_add S (continuous_const.mul hc1) (continuous_const.mul hc2),
            fsa_const_mul, fsa_const_mul]
        have hcomm_B : S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ / S.B θ ζ) * f θ ζ * v θ ζ ξ) =
            S.fsa (fun θ ζ => v θ ζ ξ * f θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) := by
          congr 1; ext θ ζ; ring
        rw [hL, hR, hfsa_ibp_ξ ξ, hcomm_B]; ring
      simp_rw [hinner_eq]
      -- Swap back to ∫_p (∫_{-1}^1 ... dξ) and use ξ-IBP + hv_Vpar0!
      set Ψ : (ℝ × ℝ) → ℝ → ℝ := fun p ξ =>
        -f p.1 p.2 * Phat j ξ * (ξ * S.parDeriv (fun t z => v t z ξ) p.1 p.2) +
        f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) *
          (ξ * Phat j ξ * v p.1 p.2 ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v p.1 p.2 ξ)
      have hΨ_eq : ∀ p ξ, Ψ p ξ =
          -f p.1 p.2 * Phat j ξ *
            ((1 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * (1 - ξ ^ 2) * vξ p.1 p.2 ξ) +
          f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) *
            (ξ * Phat j ξ * v p.1 p.2 ξ - (1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv j ξ * v p.1 p.2 ξ) := by
        intro p ξ
        have h0 := hv_Vpar0 p.1 p.2 ξ
        have heq : ξ * S.parDeriv (fun t z => v t z ξ) p.1 p.2 =
            (1 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * (1 - ξ ^ 2) * vξ p.1 p.2 ξ := by
          linarith
        simp only [Ψ, heq]
      have hΨ_cont : Continuous (Function.uncurry Ψ) := by
        have hP : Continuous (fun ξ : ℝ => Phat j ξ) := continuous_const.mul (legPoly j).continuous
        have hPd : Continuous (fun ξ : ℝ => PhatDeriv j ξ) :=
          continuous_const.mul (legPoly j).derivative.continuous
        have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            -f q.1.1 q.1.2 * Phat j q.2 *
              ((1 / 2 : ℝ) * (S.parDeriv S.B q.1.1 q.1.2 / S.B q.1.1 q.1.2) * (1 - q.2 ^ 2) * vξ q.1.1 q.1.2 q.2) +
            f q.1.1 q.1.2 * (S.parDeriv S.B q.1.1 q.1.2 / S.B q.1.1 q.1.2) *
              (q.2 * Phat j q.2 * v q.1.1 q.1.2 q.2 -
                (1 / 2 : ℝ) * (1 - q.2 ^ 2) * PhatDeriv j q.2 * v q.1.1 q.1.2 q.2)) := by
          have hf1 : Continuous (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2) :=
            hf_sm.continuous.comp continuous_fst
          have hr1 : Continuous (fun q : (ℝ × ℝ) × ℝ => S.parDeriv S.B q.1.1 q.1.2 / S.B q.1.1 q.1.2) :=
            ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
              (fun p => ne_of_gt (S.B_pos _ _))).comp continuous_fst
          have hP1 : Continuous (fun q : (ℝ × ℝ) × ℝ => Phat j q.2) := hP.comp continuous_snd
          have hPd1 : Continuous (fun q : (ℝ × ℝ) × ℝ => PhatDeriv j q.2) := hPd.comp continuous_snd
          have h1m : Continuous (fun q : (ℝ × ℝ) × ℝ => (1 : ℝ) - q.2 ^ 2) :=
            continuous_const.sub (continuous_snd.pow 2)
          exact (((hf1.neg.mul hP1).mul (((continuous_const.mul hr1).mul h1m).mul hvξ_cont)).add
            ((hf1.mul hr1).mul (((continuous_snd.mul hP1).mul hv_cont).sub
              (((continuous_const.mul h1m).mul hPd1).mul hv_cont))))
        exact hc.congr fun q => (hΨ_eq q.1 q.2).symm
      have hΨ_int : MeasureTheory.Integrable (Function.uncurry Ψ) ((fsaMeasure S).prod μξ) := by
        have hcomp : IsCompact ((Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (-1 : ℝ) 1) :=
          (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
        rcases hcomp.exists_bound_of_continuousOn hΨ_cont.continuousOn with ⟨M, hM⟩
        refine MeasureTheory.Integrable.of_bound hΨ_cont.aestronglyMeasurable M ?_
        have hae1 : ∀ᵐ p ∂(fsaMeasure S), p ∈ torusBox := ae_mem_torusBox_fsaMeasure_fc S
        have hae2 : ∀ᵐ ξ ∂μξ, ξ ∈ Set.Ioc (-1 : ℝ) 1 := MeasureTheory.ae_restrict_mem measurableSet_Ioc
        filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hae1,
          MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hae2] with ⟨p, ξ⟩ hp hξ
        exact hM (p, ξ) ⟨Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self hp,
          Set.Ioc_subset_Icc_self hξ⟩
      rw [← MeasureTheory.integral_integral_swap hΨ_int]
      have hξ0 : ∀ p : ℝ × ℝ, ∫ ξ, Ψ p ξ ∂μξ = 0 := by
        intro p
        rw [← intervalIntegral.integral_of_le hm11]
        -- Ψ p ξ = -(f p * (b·∇B/B)) * (1/2) * d/dξ ((1 - ξ²) * Phat j ξ * v p ξ)!
        set G : ℝ → ℝ := fun ξ =>
          -(1 / 2 : ℝ) * f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) *
            ((1 - ξ ^ 2) * Phat j ξ * v p.1 p.2 ξ)
        have hG_d : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (Ψ p ξ) ξ := by
          intro ξ _
          have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * ξ)) ξ := by
            have := (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)
            refine this.congr_deriv ?_; ring
          have hprod := ((h1.mul (hasDerivAt_Phat j ξ)).mul (hv_hasDeriv_ξ p.1 p.2 ξ)).const_mul
            (-(1 / 2 : ℝ) * f p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2))
          refine hprod.congr_deriv ?_
          simp only [Pi.mul_apply]; rw [hΨ_eq p ξ]; ring
        have hint : IntervalIntegrable (fun ξ => Ψ p ξ) MeasureTheory.volume (-1) 1 :=
          (hΨ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d hint]
        simp [G]
      simp [hξ0]
    have hwN_b : ⟪wN, b⟫_ℝ = 0 := by
      simp only [wN, sum_inner]
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ⟪singleMode S (2 * k + 1) (toL2 S (fun θ ζ => legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ)), b⟫_ℝ =
          S.fsa (fun θ ζ => vhat (2 * k + 1) θ ζ * VparLeg S u (2 * k + 1) θ ζ) := by
        intro k _
        rw [singleMode_inner_left, hb_eq (2 * k + 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hc1 : Continuous (fun p : ℝ × ℝ => legEigSqrt (2 * k + 1) * vhat (2 * k + 1) p.1 p.2) :=
          continuous_const.mul (hvhat_cont (2 * k + 1))
        have hc2 : Continuous (fun p : ℝ × ℝ => (legEigSqrt (2 * k + 1))⁻¹ * VparLeg S u (2 * k + 1) p.1 p.2) := by
          unfold VparLeg
          have hpar_c : ∀ ℓ, Continuous (fun p : ℝ × ℝ => S.parDeriv (u ℓ) p.1 p.2) := fun ℓ =>
            (isSmooth2D_parDeriv S (hu_sm.1 ℓ).1).continuous
          have hu_c : ∀ ℓ, Continuous (fun p : ℝ × ℝ => u ℓ p.1 p.2) := fun ℓ => (hu_sm.1 ℓ).1.continuous
          have hB_c := (isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
            (fun p => ne_of_gt (S.B_pos _ _))
          exact continuous_const.mul
            ((continuous_const.mul ((hpar_c _).sub ((continuous_const.mul hB_c).mul (hu_c _)))).add
              (continuous_const.mul ((hpar_c _).add ((continuous_const.mul hB_c).mul (hu_c _)))))
        rw [toL2_inner_eq_fsa S hc1 hc2]
        congr 1; ext θ ζ
        have hpos : 0 < legEigSqrt (2 * k + 1) := by unfold legEigSqrt; positivity
        field_simp [ne_of_gt hpos]
      rw [Finset.sum_congr rfl hterm]
      -- Rewrite ∑_{k=0}^N fsa (vhat (2k+1) * VparLeg u (2k+1)) as ∑_{m=0}^N (single-mode IBP of u (2m)) = 0!
      have hreidx : ∀ θ ζ ξ : ℝ,
          ∑ k ∈ Finset.range (N + 1), VparLeg S u (2 * k + 1) θ ζ * Phat (2 * k + 1) ξ =
          ∑ m ∈ Finset.range (N + 1),
            (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) θ ζ -
              (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) θ ζ) := by
        intro θ ζ ξ
        have hmode : ∀ m : ℕ,
            ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) θ ζ -
              (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) θ ζ =
            legCoeff (2 * m + 1) *
              (S.parDeriv (u (2 * m)) θ ζ + ((2 * m : ℕ) : ℝ) / 2 * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (2 * m) θ ζ) *
              Phat (2 * m + 1) ξ +
            if m = 0 then 0 else
              legCoeff (2 * m) *
                (S.parDeriv (u (2 * m)) θ ζ - (((2 * m : ℕ) : ℝ) + 1) / 2 * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (2 * m) θ ζ) *
                Phat (2 * m - 1) ξ := by
          intro m
          have hm1 := Phat_tridiag_mul (2 * m) ξ
          have hm2 := Phat_tridiag_deriv (2 * m) ξ
          cases m with
          | zero =>
            simp only [mul_zero, ↓reduceIte, add_zero] at hm1 hm2 ⊢
            calc ξ * Phat 0 ξ * S.parDeriv (u 0) θ ζ -
                  1 / 2 * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv 0 ξ * u 0 θ ζ
                = (legCoeff 1 * Phat 1 ξ) * S.parDeriv (u 0) θ ζ +
                  (S.parDeriv S.B θ ζ / S.B θ ζ) * u 0 θ ζ * (-(1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv 0 ξ) := by
                  rw [← hm1]; ring
              _ = _ := by rw [hm2]; ring
          | succ m =>
            have hne : 2 * (m + 1) ≠ 0 := by omega
            simp only [hne, ↓reduceIte, Nat.succ_ne_zero] at hm1 hm2 ⊢
            have h1 : -(1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) *
                PhatDeriv (2 * (m + 1)) ξ * u (2 * (m + 1)) θ ζ =
                (S.parDeriv S.B θ ζ / S.B θ ζ) * u (2 * (m + 1)) θ ζ *
                  (-(1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv (2 * (m + 1)) ξ) := by ring
            calc ξ * Phat (2 * (m + 1)) ξ * S.parDeriv (u (2 * (m + 1))) θ ζ -
                  1 / 2 * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * (m + 1)) ξ * u (2 * (m + 1)) θ ζ
                = (legCoeff (2 * (m + 1) + 1) * Phat (2 * (m + 1) + 1) ξ +
                    legCoeff (2 * (m + 1)) * Phat (2 * (m + 1) - 1) ξ) * S.parDeriv (u (2 * (m + 1))) θ ζ +
                  (S.parDeriv S.B θ ζ / S.B θ ζ) * u (2 * (m + 1)) θ ζ *
                    (-(1 / 2 : ℝ) * (1 - ξ ^ 2) * PhatDeriv (2 * (m + 1)) ξ) := by rw [← hm1]; ring
              _ = _ := by rw [hm2]; ring
        simp_rw [hmode, Finset.sum_add_distrib]
        -- Reindex the second sum (m = k + 1 for k ∈ range N) and combine with first sum!
        have htop0 : u (2 * N + 2) θ ζ = 0 := hu_sm.2.2 (2 * N + 2) (by omega) θ ζ
        have htop_par0 : S.parDeriv (u (2 * N + 2)) θ ζ = 0 := by
          have hfun : u (2 * N + 2) = fun _ _ => 0 := by
            ext t z; exact hu_sm.2.2 (2 * N + 2) (by omega) t z
          unfold BoozerSurface.parDeriv dθ dζ; rw [hfun]; simp
        have hsum2 : ∑ m ∈ Finset.range (N + 1),
            (if m = 0 then (0 : ℝ) else
              legCoeff (2 * m) *
                (S.parDeriv (u (2 * m)) θ ζ - (((2 * m : ℕ) : ℝ) + 1) / 2 * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (2 * m) θ ζ) *
                Phat (2 * m - 1) ξ) =
            ∑ k ∈ Finset.range (N + 1),
              legCoeff (2 * k + 2) *
                (S.parDeriv (u (2 * k + 2)) θ ζ - (((2 * k + 1 : ℕ) : ℝ) + 2) / 2 * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (2 * k + 2) θ ζ) *
                Phat (2 * k + 1) ξ := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ]
          simp only [↓reduceIte, add_zero, htop0, htop_par0, mul_zero, sub_zero, zero_mul,
            Nat.succ_ne_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
          have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [h2, h1]; push_cast; ring
        rw [hsum2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold VparLeg
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [h1]; push_cast; ring
      -- Pull sum into fsa and ∫_{-1}^1, apply hreidx, and pull out to ∑_{m=0}^N hsingle_ibp = 0!
      have hpull : ∑ k ∈ Finset.range (N + 1), S.fsa (fun θ ζ => vhat (2 * k + 1) θ ζ * VparLeg S u (2 * k + 1) θ ζ) =
          ∑ m ∈ Finset.range (N + 1),
            S.fsa (fun θ ζ => (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
              v θ ζ ξ * (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) θ ζ -
                (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) θ ζ)) := by
        have : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := fsaMeasure_isFiniteMeasure S
        have hfsa_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ),
            (∀ i ∈ s, Continuous (fun p : ℝ × ℝ => F i p.1 p.2)) →
            ∑ i ∈ s, S.fsa (F i) = S.fsa (fun θ ζ => ∑ i ∈ s, F i θ ζ) := by
          intro ι s F hFc
          have hL : ∀ i ∈ s, S.fsa (F i) = ∫ p : ℝ × ℝ, F i p.1 p.2 ∂(fsaMeasure S) := fun i hi =>
            (fsaMeasure_integral_eq S (hFc i hi)).symm
          rw [Finset.sum_congr rfl hL]
          rw [← my_measure_integral_finset_sum s (fun i (p : ℝ × ℝ) => F i p.1 p.2)
            (fun i hi => (memLp_of_continuous S (f := F i) (hFc i hi)).integrable one_le_two)]
          exact fsaMeasure_integral_eq S (f := fun θ ζ => ∑ i ∈ s, F i θ ζ)
            (my_continuous_finset_sum s (fun i (p : ℝ × ℝ) => F i p.1 p.2) hFc)
        have hVL_c : ∀ k, Continuous (fun p : ℝ × ℝ => VparLeg S u (2 * k + 1) p.1 p.2) := fun k => by
          unfold VparLeg
          have hpar_c : ∀ ℓ, Continuous (fun p : ℝ × ℝ => S.parDeriv (u ℓ) p.1 p.2) := fun ℓ =>
            (isSmooth2D_parDeriv S (hu_sm.1 ℓ).1).continuous
          have hu_c : ∀ ℓ, Continuous (fun p : ℝ × ℝ => u ℓ p.1 p.2) := fun ℓ => (hu_sm.1 ℓ).1.continuous
          have hB_c := (isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
            (fun p => ne_of_gt (S.B_pos _ _))
          exact (continuous_const.mul ((hpar_c _).sub ((continuous_const.mul hB_c).mul (hu_c _)))).add
            (continuous_const.mul ((hpar_c _).add ((continuous_const.mul hB_c).mul (hu_c _))))
        have hmode_c : ∀ m, Continuous (fun p : ℝ × ℝ =>
            (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
              v p.1 p.2 ξ * (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) p.1 p.2 -
                (1 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) p.1 p.2)) := by
          intro m
          have hP : Continuous (fun ξ : ℝ => Phat (2 * m) ξ) := continuous_const.mul (legPoly (2 * m)).continuous
          have hPd : Continuous (fun ξ : ℝ => PhatDeriv (2 * m) ξ) :=
            continuous_const.mul (legPoly (2 * m)).derivative.continuous
          have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (ξ : ℝ) =>
              v p.1 p.2 ξ * (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) p.1 p.2 -
                (1 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) p.1 p.2)) :=
            hv_cont.mul
              (((continuous_snd.mul (hP.comp continuous_snd)).mul
                ((isSmooth2D_parDeriv S (hu_sm.1 (2 * m)).1).continuous.comp continuous_fst)).sub
               ((((continuous_const.mul (((isSmooth2D_parDeriv S S.B_smooth).continuous.div
                  S.B_smooth.continuous (fun p => ne_of_gt (S.B_pos _ _))).comp continuous_fst)).mul
                  (continuous_const.sub (continuous_snd.pow 2))).mul
                  (hPd.comp continuous_snd)).mul ((hu_sm.1 (2 * m)).1.continuous.comp continuous_fst)))
          exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := MeasureTheory.volume) h1 (-1) 1)
        rw [hfsa_sum _ _ (fun k _ => (hvhat_cont (2 * k + 1)).mul (hVL_c k)),
          hfsa_sum _ _ (fun m _ => hmode_c m)]
        congr 1; ext θ ζ
        have hL_pt : ∑ k ∈ Finset.range (N + 1), vhat (2 * k + 1) θ ζ * VparLeg S u (2 * k + 1) θ ζ =
            (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
              v θ ζ ξ * ∑ k ∈ Finset.range (N + 1), VparLeg S u (2 * k + 1) θ ζ * Phat (2 * k + 1) ξ := by
          simp_rw [vhat, mul_assoc, ← Finset.mul_sum]
          congr 1
          have h1 : ∀ k, (∫ ξ in (-1 : ℝ)..1, v θ ζ ξ * Phat (2 * k + 1) ξ) * VparLeg S u (2 * k + 1) θ ζ =
              ∫ ξ in (-1 : ℝ)..1, v θ ζ ξ * (VparLeg S u (2 * k + 1) θ ζ * Phat (2 * k + 1) ξ) := fun k => by
            rw [← intervalIntegral.integral_mul_const]; congr 1; ext ξ; ring
          simp_rw [h1]
          rw [← my_intervalIntegral_finset_sum (Finset.range (N + 1)) (-1) 1
            (fun k ξ => v θ ζ ξ * (VparLeg S u (2 * k + 1) θ ζ * Phat (2 * k + 1) ξ))
            (fun k _ =>
              ((hv_cont.comp ((continuous_const (y := (θ, ζ))).prodMk continuous_id)).mul
                (continuous_const.mul (continuous_const.mul (legPoly (2 * k + 1)).continuous))).intervalIntegrable _ _)]
          congr 1; ext ξ; rw [Finset.mul_sum]
        have hR_pt : ∑ m ∈ Finset.range (N + 1),
            (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
              v θ ζ ξ * (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) θ ζ -
                (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) θ ζ) =
            (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
              v θ ζ ξ * ∑ m ∈ Finset.range (N + 1),
                (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) θ ζ -
                  (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) θ ζ) := by
          rw [← Finset.mul_sum]; congr 1
          rw [← my_intervalIntegral_finset_sum (Finset.range (N + 1)) (-1) 1
            (fun m ξ => v θ ζ ξ * (ξ * Phat (2 * m) ξ * S.parDeriv (u (2 * m)) θ ζ -
              (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) * PhatDeriv (2 * m) ξ * u (2 * m) θ ζ))
            (fun m _ =>
              ((hv_cont.comp ((continuous_const (y := (θ, ζ))).prodMk continuous_id)).mul
                (((continuous_id.mul (continuous_const.mul (legPoly (2 * m)).continuous)).mul continuous_const).sub
                 (((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).mul
                   (continuous_const.mul (legPoly (2 * m)).derivative.continuous)).mul continuous_const))).intervalIntegrable _ _)]
          congr 1; ext ξ; rw [Finset.mul_sum]
        rw [hL_pt, hR_pt]
        congr 2; ext ξ; rw [hreidx θ ζ ξ]
      rw [hpull]
      exact Finset.sum_eq_zero fun m _ => hsingle_ibp (u (2 * m)) (2 * m) (hu_sm.1 (2 * m)).1 (hu_sm.1 (2 * m)).2
    -- 2. Compute ⟪wN, sigma3L2 S⟫ = (S.B2Avg / 2) * ∫_0^{b₀} lam * g lam dlam!
    have hwN_sig : ⟪wN, sigma3L2 S⟫_ℝ = (S.B2Avg / 2) * ∫ lam in (0 : ℝ)..b₀, lam * g lam := by
      have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      simp only [wN, sum_inner]
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ⟪singleMode S (2 * k + 1) (toL2 S (fun θ ζ => legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ)),
            sigma3L2 S⟫_ℝ =
          if k = 0 then S.fsa (fun θ ζ => vhat 1 θ ζ * (S.B θ ζ / Real.sqrt 3)) else 0 := by
        intro k _
        unfold sigma3L2
        by_cases hk : k = 0
        · subst hk; simp only [mul_zero, zero_add, ↓reduceIte]
          rw [singleMode_inner_same, toL2_inner_eq_fsa S
            (continuous_const.mul (hvhat_cont 1)) (S.B_smooth.continuous.div_const _)]
          have hl1 : legEigSqrt 1 = 1 := by unfold legEigSqrt; norm_num
          simp [hl1]
        · simp only [hk, ↓reduceIte]
          exact singleMode_inner_ne S (by omega : 2 * k + 1 ≠ 1) _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp only [h0mem, ↓reduceIte]
      -- Compute vhat 1 θ ζ = (√3 * B / 2) * ∫_0^{b₀} lam * g lam dlam via substitution lam = (1 - ξ²)/B + IBP!
      have hvhat1 : ∀ θ ζ : ℝ, vhat 1 θ ζ = (Real.sqrt 3 * S.B θ ζ / 2) * ∫ lam in (0 : ℝ)..b₀, lam * g lam := by
        intro θ ζ
        have hP1 : ∀ ξ, Phat 1 ξ = Real.sqrt 3 * ξ := fun ξ => by
          unfold Phat legPoly; norm_num
        have heven : ∫ ξ in (-1 : ℝ)..1, v θ ζ ξ * (Real.sqrt 3 * ξ) =
            2 * ∫ ξ in (0 : ℝ)..1, F ((1 - ξ ^ 2) / S.B θ ζ) * (Real.sqrt 3 * ξ) := by
          have hc_v : Continuous (fun ξ : ℝ => v θ ζ ξ * (Real.sqrt 3 * ξ)) :=
            (hv_cont.comp ((continuous_const (y := (θ, ζ))).prodMk continuous_id)).mul
              (continuous_const.mul continuous_id)
          have h1 : ∫ ξ in (-1 : ℝ)..1, v θ ζ ξ * (Real.sqrt 3 * ξ) =
              (∫ ξ in (-1 : ℝ)..0, v θ ζ ξ * (Real.sqrt 3 * ξ)) +
              (∫ ξ in (0 : ℝ)..1, v θ ζ ξ * (Real.sqrt 3 * ξ)) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hc_v.intervalIntegrable (-1) 0) (hc_v.intervalIntegrable 0 1)).symm
          have hneg : ∫ ξ in (-1 : ℝ)..0, v θ ζ ξ * (Real.sqrt 3 * ξ) =
              ∫ ξ in (0 : ℝ)..1, v θ ζ ξ * (Real.sqrt 3 * ξ) := by
            have h := intervalIntegral.integral_comp_neg (fun ξ => v θ ζ ξ * (Real.sqrt 3 * ξ)) (a := (0 : ℝ)) (b := 1)
            simp only [neg_zero] at h
            rw [← h]
            refine intervalIntegral.integral_congr fun ξ _ => ?_
            rw [hv_odd]; ring
          have hpos_eq : ∫ ξ in (0 : ℝ)..1, v θ ζ ξ * (Real.sqrt 3 * ξ) =
              ∫ ξ in (0 : ℝ)..1, F ((1 - ξ ^ 2) / S.B θ ζ) * (Real.sqrt 3 * ξ) :=
            intervalIntegral.integral_congr fun ξ hξ => by
              rw [Set.uIcc_of_le zero_le_one] at hξ
              simp [v, hξ.1]
          rw [h1, hneg, hpos_eq]; ring
        -- Substitution u(ξ) = (1 - ξ²) / B(θ, ζ) from 0 to 1:
        have hsub : ∫ ξ in (0 : ℝ)..1, F ((1 - ξ ^ 2) / S.B θ ζ) * (Real.sqrt 3 * ξ) =
            (Real.sqrt 3 * S.B θ ζ / 2) * ∫ lam in (0 : ℝ)..(S.B θ ζ)⁻¹, F lam := by
          have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
          have hu_d : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun x : ℝ => (1 - x ^ 2) / S.B θ ζ) (-(2 * ξ / S.B θ ζ)) ξ := fun ξ _ => by
            have h := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)).div_const (S.B θ ζ)
            refine h.congr_deriv ?_; ring
          have hcomp := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
            (f := fun x : ℝ => (1 - x ^ 2) / S.B θ ζ) (f' := fun x : ℝ => -(2 * x / S.B θ ζ))
            (g := F) hu_d
            ((continuous_const.mul continuous_id |>.div_const _ |>.neg).continuousOn)
            hF_c
          simp only [zero_pow two_ne_zero, sub_zero, one_pow, sub_self, zero_div, one_div] at hcomp
          rw [intervalIntegral.integral_symm (0 : ℝ) (S.B θ ζ)⁻¹] at hcomp
          have hrew : ∫ ξ in (0 : ℝ)..1, F ((1 - ξ ^ 2) / S.B θ ζ) * (Real.sqrt 3 * ξ) =
              (-(Real.sqrt 3 * S.B θ ζ / 2)) *
                ∫ ξ in (0 : ℝ)..1, F ((1 - ξ ^ 2) / S.B θ ζ) * (-(2 * ξ / S.B θ ζ)) := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext ξ; field_simp [ne_of_gt (S.B_pos θ ζ)]
          rw [hrew, show ∫ ξ in (0 : ℝ)..1, F ((1 - ξ ^ 2) / S.B θ ζ) * (-(2 * ξ / S.B θ ζ)) =
              -(∫ lam in (0 : ℝ)..(S.B θ ζ)⁻¹, F lam) from hcomp]; ring
        -- Truncate ∫_0^{B⁻¹} F to ∫_0^{b₀} F and integrate by parts:
        have hb0_le_invB : b₀ ≤ (S.B θ ζ)⁻¹ :=
          le_trans (le_of_lt hb0) (inv_anti₀ (S.B_pos θ ζ) (hB.2.2 θ ζ))
        have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
        have htrunc : ∫ lam in (0 : ℝ)..(S.B θ ζ)⁻¹, F lam = ∫ lam in (0 : ℝ)..b₀, F lam := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hF_c.intervalIntegrable (μ := MeasureTheory.volume) 0 b₀)
            (hF_c.intervalIntegrable (μ := MeasureTheory.volume) b₀ (S.B θ ζ)⁻¹)
          have htail : ∫ lam in b₀..(S.B θ ζ)⁻¹, F lam = 0 := by
            rw [← intervalIntegral.integral_zero (a := b₀) (b := (S.B θ ζ)⁻¹)]
            refine intervalIntegral.integral_congr fun lam hlam => ?_
            rw [Set.uIcc_of_le hb0_le_invB] at hlam
            exact hF_zero_ge lam hlam.1
          linarith
        have hibp : ∫ lam in (0 : ℝ)..b₀, F lam = ∫ lam in (0 : ℝ)..b₀, lam * g lam := by
          have hprod : ∀ lam ∈ Set.uIcc (0 : ℝ) b₀,
              HasDerivAt (fun t => t * F t) (F lam - lam * g lam) lam := fun lam _ => by
            have h := (hasDerivAt_id' lam).mul (hF_deriv lam)
            refine h.congr_deriv ?_; ring
          have hi1 : IntervalIntegrable F MeasureTheory.volume 0 b₀ :=
            hF_c.intervalIntegrable (μ := MeasureTheory.volume) 0 b₀
          have hi2 : IntervalIntegrable (fun lam : ℝ => lam * g lam) MeasureTheory.volume 0 b₀ :=
            (continuous_id.mul hg_cont).intervalIntegrable (μ := MeasureTheory.volume) 0 b₀
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.sub hi2)
          rw [hF_zero_ge b₀ le_rfl, mul_zero, zero_mul, sub_self, intervalIntegral.integral_sub hi1 hi2] at hftc
          linarith
        simp only [vhat, hP1, heven, hsub, htrunc, hibp]; ring
      have hfun : (fun θ ζ => vhat 1 θ ζ * (S.B θ ζ / Real.sqrt 3)) =
          fun θ ζ => ((1 / 2 : ℝ) * ∫ lam in (0 : ℝ)..b₀, lam * g lam) * (S.B θ ζ) ^ 2 := by
        ext θ ζ; rw [hvhat1 θ ζ]; have h3 : Real.sqrt 3 ≠ 0 := by positivity
        field_simp [h3]
      rw [hfun, fsa_const_mul]
      change ((1 / 2 : ℝ) * ∫ lam in (0 : ℝ)..b₀, lam * g lam) * S.B2Avg = _
      ring
    -- 3. Bound ‖wN‖² ≤ ∫_0^{b₀} lam * w lam * (g lam)² dlam ≤ ∫_0^{b₀} lam * g lam dlam!
    have hwN_norm : ‖wN‖ ^ 2 ≤ ∫ lam in (0 : ℝ)..b₀, lam * g lam := by
      -- First compute ‖wN‖² = ∑_{k=0}^N S.fsa ((legEigSqrt (2k+1) * vhat (2k+1))²) by orthogonality of singleMode:
      have horth_sum : ‖wN‖ ^ 2 = ∑ k ∈ Finset.range (N + 1),
          S.fsa (fun θ ζ => (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [wN, sum_inner, inner_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hinner : ∀ k ∈ Finset.range (N + 1),
            ⟪singleMode S (2 * k + 1) (toL2 S (fun θ ζ => legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ)),
             singleMode S (2 * j + 1) (toL2 S (fun θ ζ => legEigSqrt (2 * j + 1) * vhat (2 * j + 1) θ ζ))⟫_ℝ =
            if k = j then S.fsa (fun θ ζ => (legEigSqrt (2 * j + 1) * vhat (2 * j + 1) θ ζ) ^ 2) else 0 := by
          intro k _
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; rw [singleMode_inner_same, real_inner_self_eq_norm_sq,
              toL2_norm_sq_eq_fsa S (continuous_const.mul (hvhat_cont (2 * k + 1)))]
          · simp only [hkj, ↓reduceIte]; exact singleMode_inner_ne S (by omega : 2 * k + 1 ≠ 2 * j + 1) _ _
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp only [hj, ↓reduceIte]
      rw [horth_sum]
      -- Pull finite sum inside S.fsa and apply finite_bessel_odd_legendre pointwise at each (θ, ζ)!
      have : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := fsaMeasure_isFiniteMeasure S
      have hsum_fsa : ∑ k ∈ Finset.range (N + 1),
          S.fsa (fun θ ζ => (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2) =
          S.fsa (fun θ ζ => ∑ k ∈ Finset.range (N + 1), (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2) := by
        have hL : ∀ k ∈ Finset.range (N + 1),
            S.fsa (fun θ ζ => (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2) =
            ∫ p : ℝ × ℝ, (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) p.1 p.2) ^ 2 ∂(fsaMeasure S) := fun k _ =>
          (fsaMeasure_integral_eq S ((continuous_const.mul (hvhat_cont (2 * k + 1))).pow 2)).symm
        rw [Finset.sum_congr rfl hL]
        rw [← my_measure_integral_finset_sum (Finset.range (N + 1))
          (fun k (p : ℝ × ℝ) => (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) p.1 p.2) ^ 2)
          (fun k _ => (memLp_of_continuous S (f := fun θ ζ => (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2)
            ((continuous_const.mul (hvhat_cont (2 * k + 1))).pow 2)).integrable one_le_two)]
        exact fsaMeasure_integral_eq S
          (f := fun θ ζ => ∑ k ∈ Finset.range (N + 1), (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2)
          (my_continuous_finset_sum _ _ fun k _ => (continuous_const.mul (hvhat_cont (2 * k + 1))).pow 2)
      rw [hsum_fsa]
      -- Pointwise Bessel bound + evaluation of (1/4) ∫_{-1}^1 (1 - ξ²) (vξ θ ζ ξ)² dξ = ∫_0^{b₀} lam √(1 - lam B) g(lam)² dlam!
      have hpt_eval : ∀ θ ζ : ℝ,
          (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2 =
          ∫ lam in (0 : ℝ)..b₀, lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2 := by
        intro θ ζ
        have hvξ_even : ∀ ξ : ℝ, (1 - (-ξ) ^ 2) * (vξ θ ζ (-ξ)) ^ 2 = (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2 := by
          intro ξ
          have hodd : vξ θ ζ (-ξ) = vξ θ ζ ξ := by
            by_cases h0 : ξ = 0
            · subst h0; simp
            · by_cases hp : 0 ≤ ξ
              · have hlt : 0 < ξ := lt_of_le_of_ne hp (Ne.symm h0)
                simp only [vξ, neg_sq, hp, not_le.mpr (neg_lt_zero.mpr hlt), ↓reduceIte]; ring
              · push Not at hp
                simp only [vξ, neg_sq, not_le.mpr hp, le_of_lt (neg_pos.mpr hp), ↓reduceIte]; ring
          rw [hodd, neg_sq]
        have hhalf : (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2 =
            (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..1, (1 - ξ ^ 2) * ((2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)) ^ 2 := by
          have hc : Continuous (fun ξ : ℝ => (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2) :=
            (continuous_const.sub (continuous_id.pow 2)).mul
              ((hvξ_cont.comp ((continuous_const (y := (θ, ζ))).prodMk continuous_id)).pow 2)
          have h1 := (intervalIntegral.integral_add_adjacent_intervals
            (hc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
            (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)).symm
          have hneg : ∫ ξ in (-1 : ℝ)..0, (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2 =
              ∫ ξ in (0 : ℝ)..1, (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2 := by
            have h := intervalIntegral.integral_comp_neg (fun ξ => (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2) (a := (0 : ℝ)) (b := 1)
            simp only [neg_zero] at h
            rw [← h]; exact intervalIntegral.integral_congr fun ξ _ => hvξ_even ξ
          have hpos_eq : ∫ ξ in (0 : ℝ)..1, (1 - ξ ^ 2) * (vξ θ ζ ξ) ^ 2 =
              ∫ ξ in (0 : ℝ)..1, (1 - ξ ^ 2) * ((2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)) ^ 2 :=
            intervalIntegral.integral_congr fun ξ hξ => by
              rw [Set.uIcc_of_le zero_le_one] at hξ; simp [vξ, hξ.1]
          rw [h1, hneg, hpos_eq]; ring
        rw [hhalf]
        -- Substitution lam = (1 - ξ²) / B(θ, ζ) from 0 to 1:
        have hu_d : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => (1 - x ^ 2) / S.B θ ζ) (-(2 * ξ / S.B θ ζ)) ξ := fun ξ _ => by
          have h := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_pow 2 ξ)).div_const (S.B θ ζ)
          refine h.congr_deriv ?_; ring
        have hG_c : Continuous (fun lam : ℝ => lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2) :=
          (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.mul continuous_const)))).mul
            (hg_cont.pow 2)
        have hcomp := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
          (f := fun x : ℝ => (1 - x ^ 2) / S.B θ ζ) (f' := fun x : ℝ => -(2 * x / S.B θ ζ))
          (g := fun lam => lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2) hu_d
          ((continuous_const.mul continuous_id |>.div_const _ |>.neg).continuousOn)
          hG_c
        simp only [zero_pow two_ne_zero, sub_zero, one_pow, sub_self, zero_div, one_div] at hcomp
        rw [intervalIntegral.integral_symm (0 : ℝ) (S.B θ ζ)⁻¹] at hcomp
        have hrew : (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..1, (1 - ξ ^ 2) * ((2 * ξ / S.B θ ζ) * g ((1 - ξ ^ 2) / S.B θ ζ)) ^ 2 =
            -(∫ ξ in (0 : ℝ)..1,
              (((1 - ξ ^ 2) / S.B θ ζ) * Real.sqrt (1 - ((1 - ξ ^ 2) / S.B θ ζ) * S.B θ ζ) *
                (g ((1 - ξ ^ 2) / S.B θ ζ)) ^ 2) * (-(2 * ξ / S.B θ ζ))) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun ξ hξ => ?_
          rw [Set.uIcc_of_le zero_le_one] at hξ
          have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
          have hsq : 1 - ((1 - ξ ^ 2) / S.B θ ζ) * S.B θ ζ = ξ ^ 2 := by field_simp [hBne]; ring
          rw [hsq, Real.sqrt_sq hξ.1]
          field_simp [hBne]
        rw [hrew, show ∫ ξ in (0 : ℝ)..1,
            (((1 - ξ ^ 2) / S.B θ ζ) * Real.sqrt (1 - ((1 - ξ ^ 2) / S.B θ ζ) * S.B θ ζ) *
              (g ((1 - ξ ^ 2) / S.B θ ζ)) ^ 2) * (-(2 * ξ / S.B θ ζ)) =
            -(∫ lam in (0 : ℝ)..(S.B θ ζ)⁻¹, lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2) from hcomp,
          neg_neg]
        have hb0_le_invB : b₀ ≤ (S.B θ ζ)⁻¹ :=
          le_trans (le_of_lt hb0) (inv_anti₀ (S.B_pos θ ζ) (hB.2.2 θ ζ))
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hG_c.intervalIntegrable (μ := MeasureTheory.volume) 0 b₀)
          (hG_c.intervalIntegrable (μ := MeasureTheory.volume) b₀ (S.B θ ζ)⁻¹)
        have htail : ∫ lam in b₀..(S.B θ ζ)⁻¹, lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2 = 0 := by
          rw [← intervalIntegral.integral_zero (a := b₀) (b := (S.B θ ζ)⁻¹)]
          refine intervalIntegral.integral_congr fun lam hlam => ?_
          rw [Set.uIcc_of_le hb0_le_invB] at hlam
          rw [hg_zero_ge lam hlam.1]; ring
        linarith
      -- Compare S.fsa of LHS with S.fsa of RHS = ∫_0^{b₀} lam * w(lam) * g(lam)² dlam ≤ ∫_0^{b₀} lam * g(lam) dlam!
      have hcL : Continuous (fun p : ℝ × ℝ =>
          ∑ k ∈ Finset.range (N + 1), (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) p.1 p.2) ^ 2) :=
        my_continuous_finset_sum _ _ fun k _ => (continuous_const.mul (hvhat_cont (2 * k + 1))).pow 2
      have hG_unc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (lam : ℝ) =>
          lam * Real.sqrt (1 - lam * S.B p.1 p.2) * (g lam) ^ 2) :=
        (continuous_snd.mul (Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_snd.mul (S.B_smooth.continuous.comp continuous_fst))))).mul
          ((hg_cont.comp continuous_snd).pow 2)
      have hcR : Continuous (fun p : ℝ × ℝ =>
          ∫ lam in (0 : ℝ)..b₀, lam * Real.sqrt (1 - lam * S.B p.1 p.2) * (g lam) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := MeasureTheory.volume) hG_unc 0 b₀
      have hfsa_le : S.fsa (fun θ ζ => ∑ k ∈ Finset.range (N + 1), (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2) ≤
          S.fsa (fun θ ζ => ∫ lam in (0 : ℝ)..b₀, lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2) := by
        have hsub : 0 ≤ S.fsa (fun θ ζ =>
            (∫ lam in (0 : ℝ)..b₀, lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2) -
            ∑ k ∈ Finset.range (N + 1), (legEigSqrt (2 * k + 1) * vhat (2 * k + 1) θ ζ) ^ 2) :=
          fsa_nonneg S fun θ ζ => sub_nonneg.mpr (by
            rw [← hpt_eval θ ζ]
            exact finite_bessel_odd_legendre (fun ξ _ => hv_hasDeriv_ξ θ ζ ξ)
              (hvξ_cont.comp ((continuous_const (y := (θ, ζ))).prodMk continuous_id)).continuousOn N)
        rw [fsa_sub S hcR hcL] at hsub; linarith
      -- Swap S.fsa and ∫_0^{b₀} on RHS via Fubini:
      have hb0_pos : 0 < b₀ := lt_trans hb1 hb10
      have hR_swap : S.fsa (fun θ ζ => ∫ lam in (0 : ℝ)..b₀, lam * Real.sqrt (1 - lam * S.B θ ζ) * (g lam) ^ 2) =
          ∫ lam in (0 : ℝ)..b₀, lam * w lam * (g lam) ^ 2 := by
        set μlam : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) b₀)
        have hμlam_fin : MeasureTheory.IsFiniteMeasure μlam :=
          ⟨by simp [μlam, Real.volume_Ioc]⟩
        have hint_G : MeasureTheory.Integrable
            (Function.uncurry fun (p : ℝ × ℝ) (lam : ℝ) =>
              lam * Real.sqrt (1 - lam * S.B p.1 p.2) * (g lam) ^ 2)
            ((fsaMeasure S).prod μlam) := by
          have hcomp : IsCompact ((Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Set.Icc (0 : ℝ) b₀) :=
            (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
          rcases hcomp.exists_bound_of_continuousOn hG_unc.continuousOn with ⟨M, hM⟩
          refine MeasureTheory.Integrable.of_bound hG_unc.aestronglyMeasurable M ?_
          have hae1 : ∀ᵐ p ∂(fsaMeasure S), p ∈ torusBox := ae_mem_torusBox_fsaMeasure_fc S
          have hae2 : ∀ᵐ lam ∂μlam, lam ∈ Set.Ioc (0 : ℝ) b₀ := MeasureTheory.ae_restrict_mem measurableSet_Ioc
          filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hae1,
            MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hae2] with ⟨p, lam⟩ hp hlam
          exact hM (p, lam) ⟨Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self hp,
            Set.Ioc_subset_Icc_self hlam⟩
        rw [← fsaMeasure_integral_eq S hcR]
        simp_rw [intervalIntegral.integral_of_le (le_of_lt hb0_pos)]
        rw [MeasureTheory.integral_integral_swap hint_G]
        congr 1; ext lam
        have h1 : (fun p : ℝ × ℝ => lam * Real.sqrt (1 - lam * S.B p.1 p.2) * (g lam) ^ 2) =
            fun p => (lam * (g lam) ^ 2) * Real.sqrt (1 - lam * S.B p.1 p.2) := by ext p; ring
        rw [h1, MeasureTheory.integral_const_mul,
          fsaMeasure_integral_eq S (f := fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))
            (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul S.B_smooth.continuous)))]
        simp only [w]; ring
      -- Finally, since ρ ≤ 1, w(lam) * g(lam)² = ρ(lam)² / w(lam) ≤ ρ(lam) / w(lam) = g(lam)!
      have hwg_le : ∫ lam in (0 : ℝ)..b₀, lam * w lam * (g lam) ^ 2 ≤ ∫ lam in (0 : ℝ)..b₀, lam * g lam := by
        refine intervalIntegral.integral_mono_on (le_of_lt hb0_pos)
          (((continuous_id.mul hw_cont).mul (hg_cont.pow 2)).intervalIntegrable _ _)
          ((continuous_id.mul hg_cont).intervalIntegrable _ _) fun lam hlam => ?_
        have hρ := hermiteRamp_bounds hb10 lam
        have hwp : 0 < w lam := hw_pos_le lam hlam.2
        have hgeq : g lam = hermiteRamp b₁ b₀ lam / w lam := by simp [g, min_eq_left hlam.2]
        rw [hgeq]
        have hrew : lam * w lam * (hermiteRamp b₁ b₀ lam / w lam) ^ 2 =
            lam * (hermiteRamp b₁ b₀ lam) ^ 2 / w lam := by field_simp [ne_of_gt hwp]
        have hrew2 : lam * (hermiteRamp b₁ b₀ lam / w lam) =
            lam * hermiteRamp b₁ b₀ lam / w lam := by ring
        rw [hrew, hrew2]
        have hsq : (hermiteRamp b₁ b₀ lam) ^ 2 ≤ hermiteRamp b₁ b₀ lam := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq hlam.1
        exact div_le_div_of_nonneg_right hmul (le_of_lt hwp)
      linarith
    -- 4. Combine Cauchy–Schwarz on ⟪sigma3L2 S - b, wN⟫ with hwN_b, hwN_sig, hwN_norm!
    set J : ℝ := ∫ lam in (0 : ℝ)..b₀, lam * g lam
    have hJ_ge : ∫ lam in (0 : ℝ)..b₁, lam / w lam ≤ J := by
      have hlg_c : Continuous (fun lam : ℝ => lam * g lam) := continuous_id.mul hg_cont
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hlg_c.intervalIntegrable (μ := MeasureTheory.volume) 0 b₁)
        (hlg_c.intervalIntegrable (μ := MeasureTheory.volume) b₁ b₀)
      have htail_nn : 0 ≤ ∫ lam in b₁..b₀, lam * g lam :=
        intervalIntegral.integral_nonneg (le_of_lt hb10) fun lam hlam =>
          mul_nonneg (le_trans (le_of_lt hb1) hlam.1) (hg_nn lam)
      have hhead : ∫ lam in (0 : ℝ)..b₁, lam * g lam = ∫ lam in (0 : ℝ)..b₁, lam / w lam :=
        intervalIntegral.integral_congr fun lam hlam => by
          rw [Set.uIcc_of_le (le_of_lt hb1)] at hlam
          rw [hg_eq_inv lam hlam.2, div_eq_mul_inv]
      linarith
    have hJ_pos : 0 < J := by
      have hpos1 : 0 < ∫ lam in (0 : ℝ)..b₁, lam / w lam := by
        have hc : ContinuousOn (fun lam => lam / w lam) (Set.Icc 0 b₁) :=
          continuousOn_id.div hw_cont.continuousOn fun lam hlam =>
            ne_of_gt (hw_pos_le lam (le_trans hlam.2 (le_of_lt hb10)))
        have hnn : ∀ lam ∈ Set.Icc (0 : ℝ) b₁, 0 ≤ lam / w lam := fun lam hlam =>
          div_nonneg hlam.1 (le_of_lt (hw_pos_le lam (le_trans hlam.2 (le_of_lt hb10))))
        have hmid_pos : 0 < (b₁ / 2) / w (b₁ / 2) :=
          div_pos (by linarith) (hw_pos_le (b₁ / 2) (by linarith))
        exact intervalIntegral.integral_pos hb1 hc (fun lam hlam => hnn lam (Set.Ioc_subset_Icc_self hlam))
          ⟨b₁ / 2, ⟨by linarith, by linarith⟩, hmid_pos⟩
      linarith
    have hpair : ⟪sigma3L2 S - b, wN⟫_ℝ = (S.B2Avg / 2) * J := by
      rw [inner_sub_left, real_inner_comm wN (sigma3L2 S), real_inner_comm wN b, hwN_b, sub_zero, hwN_sig]
    have hcs : ((S.B2Avg / 2) * J) ^ 2 ≤ ‖sigma3L2 S - b‖ ^ 2 * J := by
      have habs := abs_real_inner_le_norm (sigma3L2 S - b) wN
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, hpair] at hsq
      exact le_trans hsq (mul_le_mul_of_nonneg_left hwN_norm (sq_nonneg _))
    have hbound_J : (3 / 4 : ℝ) * S.B2Avg * J ≤ (3 / S.B2Avg) * ‖sigma3L2 S - b‖ ^ 2 := by
      have h1 : (S.B2Avg / 2) ^ 2 * J ≤ ‖sigma3L2 S - b‖ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 / S.B2Avg)
      have hrew : (3 / S.B2Avg) * ((S.B2Avg / 2) ^ 2 * J) = (3 / 4 : ℝ) * S.B2Avg * J := by
        field_simp [ne_of_gt hB2]; ring
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hJ_ge (by positivity)) hbound_J
  -- Extend hcut from IsGraphPair0 to ALL u ∈ V_plus S (IsGraphPair0 is already a submodule!)
  have hcut_Vplus : ∀ (b₁ b₀ : ℝ), 0 < b₁ → b₁ < b₀ → b₀ < (S.Bmax)⁻¹ →
      ∀ u : V_plus S,
        (3 / 4 : ℝ) * S.B2Avg * ∫ lam in (0 : ℝ)..b₁, lam / w lam ≤
          (3 / S.B2Avg) * ‖sigma3L2 S - T_op u‖ ^ 2 := by
    intro b₁ b₀ hb1 hb10 hb0 u
    -- First show IsGraphPair0 is closed under 0, +, and smul, so span {IsGraphPair0} ⊆ {IsGraphPair0}!
    have hzero : IsGraphPair0 S 0 0 := by
      refine ⟨0, fun _ _ _ => 0, ⟨fun _ => ⟨contDiff_const, fun _ _ => ⟨rfl, rfl⟩⟩,
        fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun ℓ => ?_, fun ℓ => ?_⟩
      · simp [toL2_zero]
      · have h0 : (fun θ ζ => if ℓ = 0 then (0 : ℝ) else (legEigSqrt ℓ)⁻¹ * VparLeg S (fun _ _ _ => 0) ℓ θ ζ) =
            fun _ _ => 0 := by
          ext θ ζ; unfold VparLeg BoozerSurface.parDeriv dθ dζ; simp
        rw [h0, toL2_zero]; rfl
    have hadd : ∀ {p q : GraphAmbient S}, IsGraphPair0 S p.fst p.snd → IsGraphPair0 S q.fst q.snd →
        IsGraphPair0 S (p + q).fst (p + q).snd := by
      rintro p q ⟨N1, u1, h1, ha1, hb1'⟩ ⟨N2, u2, h2, ha2, hb2'⟩
      refine ⟨max N1 N2, fun ℓ θ ζ => u1 ℓ θ ζ + u2 ℓ θ ζ, ?_, fun ℓ => ?_, fun ℓ => ?_⟩
      · refine ⟨fun ℓ => ⟨(h1.1 ℓ).1.add (h2.1 ℓ).1, fun θ ζ =>
            ⟨by simp [((h1.1 ℓ).2 θ ζ).1, ((h2.1 ℓ).2 θ ζ).1],
             by simp [((h1.1 ℓ).2 θ ζ).2, ((h2.1 ℓ).2 θ ζ).2]⟩⟩,
          fun k θ ζ => by simp [h1.2.1 k θ ζ, h2.2.1 k θ ζ],
          fun ℓ hℓ θ ζ => by
            have hℓ1 : 2 * N1 < ℓ := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (le_max_left N1 N2)) hℓ
            have hℓ2 : 2 * N2 < ℓ := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (le_max_right N1 N2)) hℓ
            simp [h1.2.2 ℓ hℓ1 θ ζ, h2.2.2 ℓ hℓ2 θ ζ]⟩
      · change p.fst ℓ + q.fst ℓ = _
        rw [ha1 ℓ, ha2 ℓ, ← toL2_add S (continuous_const.mul (h1.1 ℓ).1.continuous)
          (continuous_const.mul (h2.1 ℓ).1.continuous)]
        apply toL2_congr; intro θ ζ; ring
      · change p.snd ℓ + q.snd ℓ = _
        have hVadd : ∀ ℓ θ ζ, VparLeg S (fun k t z => u1 k t z + u2 k t z) ℓ θ ζ =
            VparLeg S u1 ℓ θ ζ + VparLeg S u2 ℓ θ ζ := by
          intro ℓ θ ζ
          have hpar_add : ∀ k, S.parDeriv (fun t z => u1 k t z + u2 k t z) θ ζ =
              S.parDeriv (u1 k) θ ζ + S.parDeriv (u2 k) θ ζ := fun k => by
            unfold BoozerSurface.parDeriv
            have hθ : dθ (fun t z => u1 k t z + u2 k t z) θ ζ = dθ (u1 k) θ ζ + dθ (u2 k) θ ζ :=
              ((hasDerivAt_dθ (h1.1 k).1 θ ζ).add (hasDerivAt_dθ (h2.1 k).1 θ ζ)).deriv
            have hζ : dζ (fun t z => u1 k t z + u2 k t z) θ ζ = dζ (u1 k) θ ζ + dζ (u2 k) θ ζ :=
              ((hasDerivAt_dζ (h1.1 k).1 θ ζ).add (hasDerivAt_dζ (h2.1 k).1 θ ζ)).deriv
            rw [hθ, hζ]; ring
          unfold VparLeg
          by_cases hℓ : ℓ = 0
          · subst hℓ; simp [hpar_add]; ring
          · simp [hℓ, hpar_add]; ring
        have hcV : ∀ (v' : ℕ → ℝ → ℝ → ℝ), (∀ k, IsSmooth2D (v' k)) →
            Continuous (fun p : ℝ × ℝ => if ℓ = 0 then (0 : ℝ) else (legEigSqrt ℓ)⁻¹ * VparLeg S v' ℓ p.1 p.2) := by
          intro v' hv'
          by_cases hℓ : ℓ = 0
          · simp [hℓ]; exact continuous_const
          · simp only [VparLeg, hℓ, ↓reduceIte]
            have hB_c := (isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
              (fun p => ne_of_gt (S.B_pos _ _))
            exact continuous_const.mul
              ((continuous_const.mul ((isSmooth2D_parDeriv S (hv' _)).continuous.sub
                ((continuous_const.mul hB_c).mul (hv' _).continuous))).add
               (continuous_const.mul ((isSmooth2D_parDeriv S (hv' _)).continuous.add
                ((continuous_const.mul hB_c).mul (hv' _).continuous))))
        rw [hb1' ℓ, hb2' ℓ, ← toL2_add S (hcV u1 fun k => (h1.1 k).1) (hcV u2 fun k => (h2.1 k).1)]
        apply toL2_congr; intro θ ζ
        by_cases hℓ : ℓ = 0
        · simp [hℓ]
        · simp [hℓ, hVadd]; ring
    have hsmul : ∀ (c : ℝ) {p : GraphAmbient S}, IsGraphPair0 S p.fst p.snd →
        IsGraphPair0 S (c • p).fst (c • p).snd := by
      rintro c p ⟨N1, u1, h1, ha1, hb1'⟩
      refine ⟨N1, fun ℓ θ ζ => c * u1 ℓ θ ζ, ?_, fun ℓ => ?_, fun ℓ => ?_⟩
      · refine ⟨fun ℓ => ⟨contDiff_const.mul (h1.1 ℓ).1, fun θ ζ =>
            ⟨by simp [((h1.1 ℓ).2 θ ζ).1], by simp [((h1.1 ℓ).2 θ ζ).2]⟩⟩,
          fun k θ ζ => by simp [h1.2.1 k θ ζ],
          fun ℓ hℓ θ ζ => by simp [h1.2.2 ℓ hℓ θ ζ]⟩
      · change c • p.fst ℓ = _
        rw [ha1 ℓ, ← toL2_smul S c (continuous_const.mul (h1.1 ℓ).1.continuous)]
        apply toL2_congr; intro θ ζ; ring
      · change c • p.snd ℓ = _
        have hVsm : ∀ ℓ θ ζ, VparLeg S (fun k t z => c * u1 k t z) ℓ θ ζ =
            c * VparLeg S u1 ℓ θ ζ := by
          intro ℓ θ ζ
          have hpar_sm : ∀ k, S.parDeriv (fun t z => c * u1 k t z) θ ζ =
              c * S.parDeriv (u1 k) θ ζ := fun k => by
            unfold BoozerSurface.parDeriv
            have hθ : dθ (fun t z => c * u1 k t z) θ ζ = c * dθ (u1 k) θ ζ :=
              ((hasDerivAt_dθ (h1.1 k).1 θ ζ).const_mul c).deriv
            have hζ : dζ (fun t z => c * u1 k t z) θ ζ = c * dζ (u1 k) θ ζ :=
              ((hasDerivAt_dζ (h1.1 k).1 θ ζ).const_mul c).deriv
            rw [hθ, hζ]; ring
          unfold VparLeg
          by_cases hℓ : ℓ = 0
          · subst hℓ; simp [hpar_sm]; ring
          · simp [hℓ, hpar_sm]; ring
        have hcV : Continuous (fun p : ℝ × ℝ => if ℓ = 0 then (0 : ℝ) else (legEigSqrt ℓ)⁻¹ * VparLeg S u1 ℓ p.1 p.2) := by
          by_cases hℓ : ℓ = 0
          · simp [hℓ]; exact continuous_const
          · simp only [VparLeg, hℓ, ↓reduceIte]
            have hB_c := (isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
              (fun p => ne_of_gt (S.B_pos _ _))
            exact continuous_const.mul
              ((continuous_const.mul ((isSmooth2D_parDeriv S (h1.1 _).1).continuous.sub
                ((continuous_const.mul hB_c).mul (h1.1 _).1.continuous))).add
               (continuous_const.mul ((isSmooth2D_parDeriv S (h1.1 _).1).continuous.add
                ((continuous_const.mul hB_c).mul (h1.1 _).1.continuous))))
        rw [hb1' ℓ, ← toL2_smul S c hcV]
        apply toL2_congr; intro θ ζ
        by_cases hℓ : ℓ = 0
        · simp [hℓ]
        · simp [hℓ, hVsm]; ring
    have hspan_sub : ∀ p ∈ Submodule.span ℝ { q : GraphAmbient S | IsGraphPair0 S q.fst q.snd },
        IsGraphPair0 S p.fst p.snd := by
      intro p hp
      refine Submodule.span_induction (fun q hq => hq) hzero
        (fun x y _ _ hx hy => hadd hx hy) (fun c x _ hx => hsmul c hx) hp
    set Cval : ℝ := (3 / 4 : ℝ) * S.B2Avg * ∫ lam in (0 : ℝ)..b₁, lam / w lam
    have hclosed : IsClosed { p : GraphAmbient S | Cval ≤ (3 / S.B2Avg) * ‖sigma3L2 S - p.snd‖ ^ 2 } :=
      isClosed_le continuous_const
        (continuous_const.mul (((continuous_const.sub
          (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous)).norm).pow 2))
    have hsub_cl : (V_plus S : Set (GraphAmbient S)) ⊆
        { p : GraphAmbient S | Cval ≤ (3 / S.B2Avg) * ‖sigma3L2 S - p.snd‖ ^ 2 } := by
      unfold V_plus
      rw [Submodule.topologicalClosure_coe]
      exact closure_minimal (fun p hp => hcut b₁ b₀ hb1 hb10 hb0 p.fst p.snd (hspan_sub p hp)) hclosed
    exact hsub_cl u.2
  -- Hence (3/4) ⟨B²⟩ ∫_0^{b₁} (lam / w lam) dlam ≤ sigmaHat_fn S ν for EVERY 0 < b₁ < (S.Bmax)⁻¹!
  have hle_b1 : ∀ b₁ : ℝ, 0 < b₁ → b₁ < (S.Bmax)⁻¹ →
      (3 / 4 : ℝ) * S.B2Avg * ∫ lam in (0 : ℝ)..b₁, lam / w lam ≤ sigmaHat_fn S ν := by
    intro b₁ hb1 hb1_lt
    set b₀ : ℝ := (b₁ + (S.Bmax)⁻¹) / 2
    have hb10 : b₁ < b₀ := by simp only [b₀]; linarith
    have hb0 : b₀ < (S.Bmax)⁻¹ := by simp only [b₀]; linarith
    have h1 := hcut_Vplus b₁ b₀ hb1 hb10 hb0 (g3p_fn S ν)
    rw [(law4_primal_variational S hν).1]
    have hnn : 0 ≤ (3 / S.B2Avg) * (ν ^ 2 * ‖C_op (g3p_fn S ν)‖ ^ 2) := by positivity
    linarith
  -- Let b₁ ↑ (S.Bmax)⁻¹ by monotone/dominated convergence of ∫_0^{b₁} (lam / w lam) dlam!
  have hBmax_inv_pos : 0 < (S.Bmax)⁻¹ := inv_pos.mpr hBmax_pos
  have hint_fc : IntervalIntegrable (fun lam => lam / w lam) MeasureTheory.volume 0 (S.Bmax)⁻¹ := by
    have hdom_int : IntervalIntegrable (fun lam : ℝ => (S.Bmax)⁻¹ * (1 - lam * S.Bmax) ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume 0 (S.Bmax)⁻¹ := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
        have h := (h1.comp_sub_left 1).symm
        simpa using h
      have h3 : IntervalIntegrable (fun lam : ℝ => (1 - lam * S.Bmax) ^ (-(1 / 2 : ℝ)))
          MeasureTheory.volume 0 (S.Bmax)⁻¹ := by
        have h := h2.comp_mul_right (c := S.Bmax)
        simpa [zero_div, one_div] using h
      exact h3.const_mul (S.Bmax)⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hBmax_inv_pos)] at hdom_int ⊢
    refine hdom_int.mono' (measurable_id.div hw_cont.measurable).aestronglyMeasurable ?_
    have hsing : ∀ᵐ lam ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (S.Bmax)⁻¹)),
        lam ≠ (S.Bmax)⁻¹ := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hae0 : ∀ᵐ lam : ℝ ∂MeasureTheory.volume, lam ≠ (S.Bmax)⁻¹ := by
        rw [MeasureTheory.ae_iff]; simp
      exact hae0.mono fun lam hlam _ => hlam
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hsing] with lam hlam hne
    have hlt : lam < (S.Bmax)⁻¹ := lt_of_le_of_ne hlam.2 hne
    have h1m : 0 < 1 - lam * S.Bmax := by
      have := mul_lt_mul_of_pos_right hlt hBmax_pos
      rw [inv_mul_cancel₀ (ne_of_gt hBmax_pos)] at this; linarith
    have hw_ge : Real.sqrt (1 - lam * S.Bmax) ≤ w lam := by
      have hsub : 0 ≤ S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ) - Real.sqrt (1 - lam * S.Bmax)) :=
        fsa_nonneg S fun θ ζ => sub_nonneg.mpr
          (Real.sqrt_le_sqrt (by nlinarith [hB.2.2 θ ζ, hlam.1]))
      have hc : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - lam * S.B p.1 p.2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul S.B_smooth.continuous))
      rw [fsa_sub S (f := fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ)) (g := fun _ _ => Real.sqrt (1 - lam * S.Bmax))
        hc continuous_const, fsa_const] at hsub
      linarith
    have hsq_pos : 0 < Real.sqrt (1 - lam * S.Bmax) := Real.sqrt_pos.mpr h1m
    have hw_pos : 0 < w lam := lt_of_lt_of_le hsq_pos hw_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_of_lt hlam.1) (le_of_lt hw_pos))]
    have hrpow : (S.Bmax)⁻¹ * (1 - lam * S.Bmax) ^ (-(1 / 2 : ℝ)) =
        (S.Bmax)⁻¹ / Real.sqrt (1 - lam * S.Bmax) := by
      rw [Real.rpow_neg (le_of_lt h1m), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hrpow]
    exact div_le_div₀ (inv_nonneg.mpr (le_of_lt hBmax_pos)) hlam.2 hsq_pos hw_ge
  -- Continuity of the primitive b ↦ ∫_0^b (lam / w lam) dlam on [0, Bmax⁻¹] gives the limit!
  have hprim_cont : ContinuousOn (fun b => ∫ lam in (0 : ℝ)..b, lam / w lam) (Set.Icc 0 (S.Bmax)⁻¹) := by
    have hint_uIcc : MeasureTheory.IntegrableOn (fun lam => lam / w lam) (Set.uIcc 0 (S.Bmax)⁻¹) MeasureTheory.volume := by
      rw [Set.uIcc_of_le (le_of_lt hBmax_inv_pos)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hBmax_inv_pos)).mp hint_fc
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := (S.Bmax)⁻¹) hint_uIcc
    rwa [Set.uIcc_of_le (le_of_lt hBmax_inv_pos)] at h
  have htend : Filter.Tendsto (fun b => (3 / 4 : ℝ) * S.B2Avg * ∫ lam in (0 : ℝ)..b, lam / w lam)
      (nhdsWithin (S.Bmax)⁻¹ (Set.Ioo 0 (S.Bmax)⁻¹)) (nhds S.f_c) := by
    have hc_at := (hprim_cont (S.Bmax)⁻¹ ⟨le_of_lt hBmax_inv_pos, le_rfl⟩).mono Set.Ioo_subset_Icc_self
    exact tendsto_const_nhds.mul hc_at
  have : Filter.NeBot (nhdsWithin (S.Bmax)⁻¹ (Set.Ioo 0 (S.Bmax)⁻¹)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (ne_of_lt hBmax_inv_pos)]; exact ⟨le_of_lt hBmax_inv_pos, le_rfl⟩)
  exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun b hb => hle_b1 b hb.1 hb.2)

/-- **Theorem 6.1(i) — Unconditional Zero-Collisionality `f_c` Bound & Improper Sum Rule:**
Without assuming `lim_{ν→0⁺} σ̂(ν) = f_c`, proves unconditionally:
1. `S.f_c ≤ L₀` where `L₀ = (3 / ⟨B²⟩_ψ) inf_{u ∈ V_+} ‖σ_3 - T u‖² = lim_{ν→0⁺} σ̂(ν)`,
2. `(6 ν / ⟨B²⟩_ψ) ‖C g_3^+(ν)‖²` is Lebesgue integrable on `(0, ∞)`,
3. `∫ ν in (0, ∞), (6 ν / ⟨B²⟩_ψ) ‖C g_3^+(ν)‖² = 1 - L₀ ≤ S.f_t`. -/
theorem law4_sum_rule_uncond :
    let L0 : ℝ := (3 / S.B2Avg) * sInf { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 }
    S.f_c ≤ L0 ∧
    MeasureTheory.IntegrableOn
      (fun ν : ℝ => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    (∫ ν in Set.Ioi (0 : ℝ), (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) = 1 - L0 ∧
    1 - L0 ≤ S.f_t := by
  intro L0
  have hlim0 : Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0)) (nhds L0) :=
    law4_tendsto_zero_eq_inf S
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hfc_le_L0 : S.f_c ≤ L0 :=
    ge_of_tendsto hlim0 (Filter.eventually_of_mem self_mem_nhdsWithin fun ν hν =>
      law4_fc_le_sigmaHat S hν)
  set f : ℝ → ℝ := fun ν => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2
  set g : ℝ → ℝ := fun ν => if ν ≤ 0 then L0 else sigmaHat_fn S ν
  have hg_cont : ContinuousWithinAt g (Set.Ici (0 : ℝ)) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim0
    rcases hlim0 ε hε with ⟨δ, hδ, hδ_prop⟩
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    have hg0 : g 0 = L0 := by simp [g]
    rw [hg0]
    by_cases hx0 : x = 0
    · rw [hx0, hg0, dist_self]; exact hε
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hgx : g x = sigmaHat_fn S x := by simp [g, not_le.mpr hx_pos]
      rw [hgx]
      exact hδ_prop hx_pos hdist
  have hg_deriv : ∀ ν ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f ν) ν := by
    intro ν hν
    have heq : g =ᶠ[nhds ν] sigmaHat_fn S := by
      filter_upwards [isOpen_Ioi.mem_nhds hν] with t ht
      simp [g, not_le.mpr ht]
    exact (law4_hasDerivAt_sigmaHat S hν).congr_of_eventuallyEq heq
  have hf_nn : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ f ν := by
    intro ν hν
    have hν_pos : 0 < ν := hν
    have := B2Avg_pos S
    positivity
  have hg_top : Filter.Tendsto g Filter.atTop (nhds 1) := by
    refine (law4_tendsto_atTop S).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    simp [g, not_le.mpr ht]
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hf_nn hg_top
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hf_nn hg_top
  have hg0 : g 0 = L0 := by simp [g]
  rw [hg0] at hval
  exact ⟨hfc_le_L0, hint, hval, by unfold BoozerSurface.f_t; linarith⟩

end UnconditionalFcLowerBound

end NeoclassicalLaws
