-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.WellPosed
public import NeoclassicalLaws.L2Bridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Law 4: Strict Conductivity Monotonicity, Trapped-Fraction Sum Rule, and Two-Sided Enclosures (Theorem 6.1)

Proves all parts of Theorem 6.1:
1. Unconstrained graph variational principle `law4_primal_variational` (Eq. (33)) and `σ̂(ν) ≤ 1`.
2. Real-analyticity (`law4_sigmaHat_analytic` from `WellPosed.lean`) and exact derivative identity
   `dσ̂/dν = (6 ν / ⟨B²⟩_ψ) ‖C g_3^+(ν)‖² ≥ 0` (`law4_hasDerivAt_sigmaHat`).
3. Exact strictness criterion `dσ̂/dν > 0 ↔ ¬ S.IsConstB` (`law4_deriv_pos_iff`) and strict
   monotonicity `StrictMonoOn (sigmaHat_fn S) (Set.Ioi 0)` on non-constant surfaces.
4. Parameter-free closed-form two-sided rational enclosures (Eq. (34)):
   - Lower bound: `(1 + ⟨(b·∇B)²⟩ / (5 ν² ⟨B²⟩))⁻¹ ≤ σ̂(ν)`
   - Upper bound: `σ̂(ν) ≤ 1 - (⟨(b·∇B)²⟩ / (5 ν² ⟨B²⟩)) / (1 + 5 M_2(b·∇B) / (3 ν² ⟨(b·∇B)²⟩)) < 1`
   - High-`ν` limit `σ̂(ν) → 1` and exact `O(ν⁻²)` asymptotic match of both bounds.
5. Low-`ν` commuting-infima limit `lim_{ν→0⁺} σ̂(ν) = (3/⟨B²⟩) inf_{u ∈ V_+} ‖σ_3 - T u‖²`,
   1D passing-orbit Cauchy–Schwarz attainment of `f_c`, and the exact trapped-fraction sum rule
   `∫_0^∞ (6 ν / ⟨B²⟩_ψ) ‖C g_3^+(ν)‖² dν = f_t` (Eq. (33)).
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace NeoclassicalLaws

section Law4

variable (S : BoozerSurface)

/-! ## 1. Unconstrained Graph Variational Principle (Eq. (33)) -/

/-- Exact evaluation `σ̂(ν) = (3 / ⟨B²⟩_ψ) (‖σ_3 - T g_3^+(ν)‖² + ν² ‖C g_3^+(ν)‖²)` and global
minimization over `V_plus S`. -/
theorem law4_primal_variational {ν : ℝ} (hν : 0 < ν) :
    sigmaHat_fn S ν =
      (3 / S.B2Avg) * (‖sigma3L2 S - T_op (g3p_fn S ν)‖ ^ 2 + ν ^ 2 * ‖C_op (g3p_fn S ν)‖ ^ 2) ∧
    ∀ u : V_plus S,
      sigmaHat_fn S ν ≤ (3 / S.B2Avg) * (‖sigma3L2 S - T_op u‖ ^ 2 + ν ^ 2 * ‖C_op u‖ ^ 2) := by
  have h3 := isWeakSol3_fn S hν
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hB2 : 0 < S.B2Avg := B2Avg_pos S
  have hB2ne : S.B2Avg ≠ 0 := ne_of_gt hB2
  have hJ : ‖sigma3L2 S - T_op (g3p_fn S ν)‖ ^ 2 + ν ^ 2 * ‖C_op (g3p_fn S ν)‖ ^ 2 =
      ν * D33_val (g3m_fn S ν) := by
    have hD := (lemma2_1c_onsager_and_dissipation S (fun _ _ => 0) hν
      (Classical.choose_spec (existsUnique_weakSol1 S (fun _ _ => 0) hν).exists) h3).2.2.2.1
    have hgm_norm : ‖g3m_fn S ν‖ ^ 2 = ν⁻¹ ^ 2 * ‖sigma3L2 S - T_op (g3p_fn S ν)‖ ^ 2 := by
      rw [h3.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν), mul_pow]
    rw [hD, hgm_norm]
    field_simp [hνne]
    ring
  have hval : sigmaHat_fn S ν =
      (3 / S.B2Avg) * (‖sigma3L2 S - T_op (g3p_fn S ν)‖ ^ 2 + ν ^ 2 * ‖C_op (g3p_fn S ν)‖ ^ 2) := by
    unfold sigmaHat_fn sigmaHat_val BoozerSurface.D33_Sp
    rw [hJ]
    field_simp [hνne, hB2ne]
  refine ⟨hval, fun u => ?_⟩
  rw [hval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set d : V_plus S := u - g3p_fn S ν
  have hTu : sigma3L2 S - T_op u = (sigma3L2 S - T_op (g3p_fn S ν)) - T_op d := by
    have hTsub : T_op d = T_op u - T_op (g3p_fn S ν) := rfl
    rw [hTsub]; abel
  have hCu : C_op u = C_op (g3p_fn S ν) + C_op d := by
    have hCsub : C_op d = C_op u - C_op (g3p_fn S ν) := rfl
    rw [hCsub]; abel
  have hEL : -⟪sigma3L2 S - T_op (g3p_fn S ν), T_op d⟫_ℝ + ν ^ 2 * ⟪C_op (g3p_fn S ν), C_op d⟫_ℝ = 0 := by
    have hu := h3.2.2 d
    rw [h3.2.1, real_inner_smul_left] at hu
    have hm := congrArg (fun x => ν * x) hu
    field_simp [hνne] at hm
    linarith
  conv_rhs => rw [hTu, hCu, norm_sub_sq_real, norm_add_sq_real]
  nlinarith [sq_nonneg ‖T_op d‖, sq_nonneg ‖C_op d‖, sq_nonneg ν]

/-- Universal upper bound `σ̂(ν) ≤ 1` for every `ν > 0`. -/
theorem law4_sigmaHat_le_one {ν : ℝ} (hν : 0 < ν) : sigmaHat_fn S ν ≤ 1 := by
  have hle := (law4_primal_variational S hν).2 0
  have hC0 : C_op (0 : V_plus S) = 0 := rfl
  have hT0 : T_op (0 : V_plus S) = 0 := rfl
  rw [hC0, hT0, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    norm_sq_sigma3L2] at hle
  have hB2ne : S.B2Avg ≠ 0 := ne_of_gt (B2Avg_pos S)
  have h1 : (3 / S.B2Avg) * (S.B2Avg / 3) = 1 := by field_simp [hB2ne]
  linarith

/-- Universal lower bound `0 ≤ σ̂(ν)` for every `ν > 0`. -/
theorem law4_sigmaHat_nonneg {ν : ℝ} (hν : 0 < ν) : 0 ≤ sigmaHat_fn S ν := by
  rw [(law4_primal_variational S hν).1]
  have hB2 := B2Avg_pos S
  positivity

/-! ## 2. Exact Strictness Criterion and Strict Monotonicity (Theorem 6.1(i)) -/

/-- `⟨(b·∇B)²⟩_ψ = 0 ↔ S.IsConstB` under `IrrationalFlowErgodic S`. -/
lemma fsa_parDeriv_B_sq_eq_zero_iff (hErg : IrrationalFlowErgodic S) :
    S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) = 0 ↔ S.IsConstB := by
  constructor
  · intro h0
    have hpt := (fsa_sq_eq_zero_iff S (isSmooth2D_parDeriv S S.B_smooth).continuous
      (isPeriodic2Pi_parDeriv S S.B_periodic)).mp h0
    have hflow : ∀ θ ζ : ℝ, S.ι * dθ S.B θ ζ + dζ S.B θ ζ = 0 := by
      intro θ ζ
      have h := hpt θ ζ
      unfold BoozerSurface.parDeriv at h
      have hfac : S.B θ ζ / S.C_B ≠ 0 := div_ne_zero (ne_of_gt (S.B_pos θ ζ)) (ne_of_gt S.C_B_pos)
      exact (mul_eq_zero.mp h).resolve_left hfac
    exact hErg.smooth_const S.B S.B_smooth S.B_periodic hflow
  · intro ⟨c, hc⟩
    rw [fsa_sq_eq_zero_iff S (isSmooth2D_parDeriv S S.B_smooth).continuous
      (isPeriodic2Pi_parDeriv S S.B_periodic)]
    intro θ ζ
    have hB : S.B = fun _ _ => c := by ext t z; exact hc t z
    unfold BoozerSurface.parDeriv dθ dζ
    rw [hB]; simp

lemma fsa_parDeriv_B_sq_pos (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB) :
    0 < S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) := by
  have hnn : 0 ≤ S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) :=
    fsa_nonneg S (fun _ _ => sq_nonneg _)
  have hne : S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) ≠ 0 := by
    intro h0; exact hnc ((fsa_parDeriv_B_sq_eq_zero_iff S hErg).mp h0)
  exact lt_of_le_of_ne hnn hne.symm

/-- On a constant-`B` surface, `g_3^+(ν) = 0` and `σ̂(ν) = 1` for every `ν > 0`. -/
theorem law4_constB_eq_one (hconst : S.IsConstB) {ν : ℝ} (hν : 0 < ν) :
    g3p_fn S ν = 0 ∧ sigmaHat_fn S ν = 1 := by
  rcases hconst with ⟨c, hc⟩
  have hpar0 : ∀ θ ζ, S.parDeriv S.B θ ζ = 0 := by
    intro θ ζ
    have hB : S.B = fun _ _ => c := by ext t z; exact hc t z
    unfold BoozerSurface.parDeriv dθ dζ; rw [hB]; simp
  have hr1 : r1P2ScaledL2 S = 0 := by
    unfold r1P2ScaledL2
    have hfun : (fun θ ζ => S.parDeriv S.B θ ζ / Real.sqrt 15) = fun _ _ => 0 := by
      ext θ ζ; simp [hpar0 θ ζ]
    rw [hfun, toL2_zero]
    unfold singleMode; exact lp.single_zero _ _
  have hb3 : b3Riesz S = 0 := by
    apply ext_inner_right ℝ
    intro u
    rw [b3Riesz_inner, inner_sigma3_T_op, hr1, inner_zero_left, neg_zero, inner_zero_left]
  have hg3 : g3p_fn S ν = 0 := by
    rw [g3p_fn_eq_graphOpInv S hν, hb3, smul_zero, map_zero]
  refine ⟨hg3, ?_⟩
  rw [(law4_primal_variational S hν).1, hg3]
  have hC0 : C_op (0 : V_plus S) = 0 := rfl
  have hT0 : T_op (0 : V_plus S) = 0 := rfl
  rw [hC0, hT0, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_sq_sigma3L2]
  have hB2ne : S.B2Avg ≠ 0 := ne_of_gt (B2Avg_pos S)
  field_simp [hB2ne]

/-- **Theorem 6.1(i) — Exact Strictness Criterion:**
For every `ν > 0`, `C g_3^+(ν) = 0 ↔ S.IsConstB`, and hence
`dσ̂/dν (ν) > 0 ↔ ¬ S.IsConstB`. -/
theorem law4_deriv_pos_iff (hErg : IrrationalFlowErgodic S) {ν : ℝ} (hν : 0 < ν) :
    0 < (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 ↔ ¬ S.IsConstB := by
  have hB2 := B2Avg_pos S
  have hfac : 0 < 6 * ν / S.B2Avg := by positivity
  constructor
  · intro hpos hconst
    have hg0 := (law4_constB_eq_one S hconst hν).1
    rw [hg0] at hpos
    have hC0 : C_op (0 : V_plus S) = 0 := rfl
    rw [hC0, norm_zero, zero_pow two_ne_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hnc
    by_contra hnot
    push Not at hnot
    have hnn : 0 ≤ ‖C_op (g3p_fn S ν)‖ ^ 2 := sq_nonneg _
    have hnorm0 : ‖C_op (g3p_fn S ν)‖ ^ 2 = 0 := by nlinarith
    have hC0 : C_op (g3p_fn S ν) = 0 := by
      have : ‖C_op (g3p_fn S ν)‖ = 0 := sq_eq_zero_iff.mp hnorm0
      exact norm_eq_zero.mp this
    -- By inner_sigma3_T_op, ⟪σ_3, T g3p⟫ = 0!
    have hσT0 : ⟪sigma3L2 S, T_op (g3p_fn S ν)⟫_ℝ = 0 := by
      rw [inner_sigma3_T_op, hC0, inner_zero_right, neg_zero]
    -- Comparing D33_fn_eq and dissipation gives ‖T g3p‖² = 0!
    have h3 := isWeakSol3_fn S hν
    have hD1 := D33_fn_eq S hν
    rw [b3Riesz_inner, hσT0, sub_zero] at hD1
    have hD2 := (lemma2_1c_onsager_and_dissipation S (fun _ _ => 0) hν
      (Classical.choose_spec (existsUnique_weakSol1 S (fun _ _ => 0) hν).exists) h3).2.2.2.1
    rw [hC0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hD2
    have hgm_norm : ‖g3m_fn S ν‖ ^ 2 = ν⁻¹ ^ 2 * (‖sigma3L2 S‖ ^ 2 + ‖T_op (g3p_fn S ν)‖ ^ 2) := by
      rw [h3.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν), mul_pow,
        norm_sub_sq_real, hσT0]
      ring
    rw [hgm_norm] at hD2
    have hνne : ν ≠ 0 := ne_of_gt hν
    have hT0_sq : ‖T_op (g3p_fn S ν)‖ ^ 2 = 0 := by
      have hmul : ν * (ν⁻¹ ^ 2 * (‖sigma3L2 S‖ ^ 2 + ‖T_op (g3p_fn S ν)‖ ^ 2)) =
          ν⁻¹ * ‖sigma3L2 S‖ ^ 2 + ν⁻¹ * ‖T_op (g3p_fn S ν)‖ ^ 2 := by
        field_simp [hνne]
      have hinv_pos : 0 < ν⁻¹ := inv_pos.mpr hν
      nlinarith
    have hT0 : T_op (g3p_fn S ν) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hT0_sq)
    have hgm_eq : g3m_fn S ν = ν⁻¹ • sigma3L2 S := by
      rw [h3.2.1, hT0, sub_zero]
    -- Test IsWeakSol3 with u = mkVPlusP2 S (S.parDeriv S.B):
    set w : V_plus S := mkVPlusP2 S (S.parDeriv S.B)
      (isSmooth2D_parDeriv S S.B_smooth) (isPeriodic2Pi_parDeriv S S.B_periodic)
    have htest := h3.2.2 w
    rw [hC0, inner_zero_left, mul_zero, zero_sub, hgm_eq, real_inner_smul_left,
      inner_sigma3_T_mkVPlusP2] at htest
    have hfsa0 : S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) = 0 := by
      have hsq_eq : S.fsa (fun θ ζ => S.parDeriv S.B θ ζ * S.parDeriv S.B θ ζ) =
          S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) := by
        congr 1; ext θ ζ; ring
      rw [hsq_eq] at htest
      have hinv_ne : ν⁻¹ ≠ 0 := inv_ne_zero hνne
      nlinarith [inv_pos.mpr hν]
    exact hnc ((fsa_parDeriv_B_sq_eq_zero_iff S hErg).mp hfsa0)

/-- **Theorem 6.1(i) — Monotonicity and Strict Monotonicity on `(0, ∞)`:** -/
theorem law4_monotoneOn : MonotoneOn (sigmaHat_fn S) (Set.Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · exact (law4_sigmaHat_analytic S).continuousOn
  · intro ν hν
    rw [interior_Ioi] at hν
    exact (law4_hasDerivAt_sigmaHat S hν).differentiableAt.differentiableWithinAt
  · intro ν hν
    rw [interior_Ioi] at hν
    have hν_pos : 0 < ν := hν
    rw [(law4_hasDerivAt_sigmaHat S hν_pos).deriv]
    have hB2 := B2Avg_pos S
    positivity

theorem law4_strictMonoOn (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB) :
    StrictMonoOn (sigmaHat_fn S) (Set.Ioi (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · exact (law4_sigmaHat_analytic S).continuousOn
  · intro ν hν
    rw [interior_Ioi] at hν
    rw [(law4_hasDerivAt_sigmaHat S hν).deriv]
    exact (law4_deriv_pos_iff S hErg hν).mpr hnc

/-! ## 3. Parameter-Free Two-Sided Rational Enclosures & High-`ν` Limit (Theorem 6.1(ii)) -/

/-- **Theorem 6.1(ii) — Parameter-Free Rational Lower Bound (Eq. (34)):**
For every `ν > 0`,
`(1 + ⟨(b·∇B)²⟩_ψ / (5 ν² ⟨B²⟩_ψ))⁻¹ ≤ σ̂(ν)`. -/
theorem law4_rational_lower_bound {ν : ℝ} (hν : 0 < ν) :
    (1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg))⁻¹ ≤
      sigmaHat_fn S ν := by
  set u := g3p_fn S ν
  have hB2 := B2Avg_pos S
  have hB2ne : S.B2Avg ≠ 0 := ne_of_gt hB2
  have hνne : ν ≠ 0 := ne_of_gt hν
  -- ‖σ_3‖² = ⟪σ_3, σ_3 - T u⟫ - ⟪r1P2ScaledL2, C u⟫
  have hsplit : ‖sigma3L2 S‖ ^ 2 =
      ⟪sigma3L2 S, sigma3L2 S - T_op u⟫_ℝ - ⟪r1P2ScaledL2 S, C_op u⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_sigma3_T_op]; ring
  -- Cauchy-Schwarz in ℝ²:
  have hcs1 : |⟪sigma3L2 S, sigma3L2 S - T_op u⟫_ℝ| ≤ ‖sigma3L2 S‖ * ‖sigma3L2 S - T_op u‖ :=
    abs_real_inner_le_norm _ _
  have hcs2 : |⟪r1P2ScaledL2 S, C_op u⟫_ℝ| ≤ ‖r1P2ScaledL2 S‖ * ‖C_op u‖ :=
    abs_real_inner_le_norm _ _
  have hbound : ‖sigma3L2 S‖ ^ 2 ≤
      ‖sigma3L2 S‖ * ‖sigma3L2 S - T_op u‖ + (ν⁻¹ * ‖r1P2ScaledL2 S‖) * (ν * ‖C_op u‖) := by
    have h1 : ⟪sigma3L2 S, sigma3L2 S - T_op u⟫_ℝ ≤ ‖sigma3L2 S‖ * ‖sigma3L2 S - T_op u‖ :=
      le_trans (le_abs_self _) hcs1
    have h2 : -⟪r1P2ScaledL2 S, C_op u⟫_ℝ ≤ ‖r1P2ScaledL2 S‖ * ‖C_op u‖ :=
      le_trans (neg_le_abs _) hcs2
    have h3 : (ν⁻¹ * ‖r1P2ScaledL2 S‖) * (ν * ‖C_op u‖) = ‖r1P2ScaledL2 S‖ * ‖C_op u‖ := by
      field_simp [hνne]
    linarith
  have hsq : (‖sigma3L2 S‖ ^ 2) ^ 2 ≤
      (‖sigma3L2 S - T_op u‖ ^ 2 + ν ^ 2 * ‖C_op u‖ ^ 2) *
      (‖sigma3L2 S‖ ^ 2 + ν⁻¹ ^ 2 * ‖r1P2ScaledL2 S‖ ^ 2) := by
    have hnn : 0 ≤ ‖sigma3L2 S‖ ^ 2 := sq_nonneg _
    have hsq1 : (‖sigma3L2 S‖ ^ 2) ^ 2 ≤
        (‖sigma3L2 S‖ * ‖sigma3L2 S - T_op u‖ + (ν⁻¹ * ‖r1P2ScaledL2 S‖) * (ν * ‖C_op u‖)) ^ 2 :=
      pow_le_pow_left₀ hnn hbound 2
    have hcs2d : (‖sigma3L2 S‖ * ‖sigma3L2 S - T_op u‖ + (ν⁻¹ * ‖r1P2ScaledL2 S‖) * (ν * ‖C_op u‖)) ^ 2 ≤
        (‖sigma3L2 S - T_op u‖ ^ 2 + (ν * ‖C_op u‖) ^ 2) *
        (‖sigma3L2 S‖ ^ 2 + (ν⁻¹ * ‖r1P2ScaledL2 S‖) ^ 2) := by
      nlinarith [sq_nonneg (‖sigma3L2 S‖ * (ν * ‖C_op u‖) - (ν⁻¹ * ‖r1P2ScaledL2 S‖) * ‖sigma3L2 S - T_op u‖)]
    have hrew : (‖sigma3L2 S - T_op u‖ ^ 2 + (ν * ‖C_op u‖) ^ 2) *
        (‖sigma3L2 S‖ ^ 2 + (ν⁻¹ * ‖r1P2ScaledL2 S‖) ^ 2) =
        (‖sigma3L2 S - T_op u‖ ^ 2 + ν ^ 2 * ‖C_op u‖ ^ 2) *
        (‖sigma3L2 S‖ ^ 2 + ν⁻¹ ^ 2 * ‖r1P2ScaledL2 S‖ ^ 2) := by ring
    linarith
  have hprimal := (law4_primal_variational S hν).1
  have hJ_eq : ‖sigma3L2 S - T_op u‖ ^ 2 + ν ^ 2 * ‖C_op u‖ ^ 2 = (S.B2Avg / 3) * sigmaHat_fn S ν := by
    rw [hprimal]; field_simp [hB2ne]; rfl
  rw [hJ_eq, norm_sq_sigma3L2, norm_sq_r1P2ScaledL2] at hsq
  set denom : ℝ := 1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)
  have hdenom_pos : 0 < denom := by
    have hnn : 0 ≤ S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) := fsa_nonneg S (fun _ _ => sq_nonneg _)
    have : 0 ≤ S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg) := by positivity
    linarith
  have hprod : 1 ≤ sigmaHat_fn S ν * denom := by
    have hfac : 0 < (S.B2Avg / 3) ^ 2 := by positivity
    have hrew : (S.B2Avg / 3) * sigmaHat_fn S ν *
        (S.B2Avg / 3 + ν⁻¹ ^ 2 * ((1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) =
        (S.B2Avg / 3) ^ 2 * (sigmaHat_fn S ν * denom) := by
      simp only [denom]
      have hsq : ν⁻¹ ^ 2 = (ν ^ 2)⁻¹ := inv_pow ν 2
      rw [hsq]
      field_simp [hB2ne, hνne]
      ring
    rw [hrew] at hsq
    nlinarith
  rw [inv_le_iff_one_le_mul₀' hdenom_pos]
  linarith

/-- **Theorem 6.1(ii) — Parameter-Free Rational Upper Bound (Eq. (34)):**
For every `ν > 0` on a non-constant surface,
`σ̂(ν) ≤ 1 - (⟨(b·∇B)²⟩ / (5 ν² ⟨B²⟩)) / (1 + 5 M_2(b·∇B) / (3 ν² ⟨(b·∇B)²⟩)) < 1`. -/
theorem law4_rational_upper_bound (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {ν : ℝ} (hν : 0 < ν) :
    sigmaHat_fn S ν ≤
      1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
          (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) ∧
    1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
        (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) < 1 := by
  have hB2 := B2Avg_pos S
  have hB2ne : S.B2Avg ≠ 0 := ne_of_gt hB2
  have hνne : ν ≠ 0 := ne_of_gt hν
  set R1 : ℝ := S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2)
  have hR1 : 0 < R1 := fsa_parDeriv_B_sq_pos S hErg hnc
  have hR1ne : R1 ≠ 0 := ne_of_gt hR1
  set w : V_plus S := mkVPlusP2 S (S.parDeriv S.B)
    (isSmooth2D_parDeriv S S.B_smooth) (isPeriodic2Pi_parDeriv S S.B_periodic)
  have hCw : ‖C_op w‖ ^ 2 = (3 / 5 : ℝ) * R1 := norm_sq_C_mkVPlusP2 S _ _ _
  have hTw : ‖T_op w‖ ^ 2 = S.M2 (S.parDeriv S.B) := norm_sq_T_mkVPlusP2 S _ _ _
  have hM2_nn : 0 ≤ S.M2 (S.parDeriv S.B) := by rw [← hTw]; positivity
  have hσTw : ⟪sigma3L2 S, T_op w⟫_ℝ = -(1 / 5 : ℝ) * R1 := by
    rw [inner_sigma3_T_mkVPlusP2]
    congr 2; ext θ ζ; ring
  set denom : ℝ := ‖T_op w‖ ^ 2 + ν ^ 2 * ‖C_op w‖ ^ 2
  have hdenom_pos : 0 < denom := by
    simp only [denom, hCw, hTw]; positivity
  set α : ℝ := ⟪sigma3L2 S, T_op w⟫_ℝ / denom
  have hle := (law4_primal_variational S hν).2 (α • w)
  have hCsm : C_op (α • w) = α • C_op w := rfl
  have hTsm : T_op (α • w) = α • T_op w := rfl
  rw [hCsm, hTsm, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at hle
  have hmin : ‖sigma3L2 S‖ ^ 2 - 2 * (α * ⟪sigma3L2 S, T_op w⟫_ℝ) + α ^ 2 * ‖T_op w‖ ^ 2 +
      ν ^ 2 * (α ^ 2 * ‖C_op w‖ ^ 2) =
      ‖sigma3L2 S‖ ^ 2 - ⟪sigma3L2 S, T_op w⟫_ℝ ^ 2 / denom := by
    have hdne : denom ≠ 0 := ne_of_gt hdenom_pos
    have hgrp : α ^ 2 * ‖T_op w‖ ^ 2 + ν ^ 2 * (α ^ 2 * ‖C_op w‖ ^ 2) = α ^ 2 * denom := by
      simp only [denom]; ring
    have hstep : ‖sigma3L2 S‖ ^ 2 - 2 * (α * ⟪sigma3L2 S, T_op w⟫_ℝ) + α ^ 2 * ‖T_op w‖ ^ 2 +
        ν ^ 2 * (α ^ 2 * ‖C_op w‖ ^ 2) =
        ‖sigma3L2 S‖ ^ 2 - 2 * (α * ⟪sigma3L2 S, T_op w⟫_ℝ) + α ^ 2 * denom := by linarith
    rw [hstep]
    simp only [α]
    field_simp [hdne]
    ring
  rw [hmin, norm_sq_sigma3L2, hσTw] at hle
  have hrhs_eq : (3 / S.B2Avg) * (S.B2Avg / 3 - (-(1 / 5 : ℝ) * R1) ^ 2 / denom) =
      1 - (R1 / (5 * ν ^ 2 * S.B2Avg)) / (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * R1)) := by
    have hdne : denom ≠ 0 := ne_of_gt hdenom_pos
    have hd2 : 1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * R1) ≠ 0 := by positivity
    simp only [denom, hCw, hTw] at hdne ⊢
    field_simp [hB2ne, hνne, hR1ne, hdne, hd2]
    ring
  rw [hrhs_eq] at hle
  refine ⟨hle, ?_⟩
  have hfrac_pos : 0 < (R1 / (5 * ν ^ 2 * S.B2Avg)) /
      (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * R1)) := by positivity
  linarith

/-- **Theorem 6.1(i) — High-Collisionality Limit `σ̂(ν) → 1` as `ν → ∞`:** -/
theorem law4_tendsto_atTop :
    Filter.Tendsto (sigmaHat_fn S) Filter.atTop (nhds 1) := by
  set c : ℝ := S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * S.B2Avg)
  have hlow : Filter.Tendsto (fun ν : ℝ => (1 + c / ν ^ 2)⁻¹) Filter.atTop (nhds 1) := by
    have hsq : Filter.Tendsto (fun ν : ℝ => ν ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hdiv : Filter.Tendsto (fun ν : ℝ => c / ν ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsq
    have hadd : Filter.Tendsto (fun ν : ℝ => 1 + c / ν ^ 2) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    simpa using hadd.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ν hν
    have h := law4_rational_lower_bound S hν
    have heq : c / ν ^ 2 = S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg) := by
      simp only [c]; ring
    rwa [heq]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ν hν
    exact law4_sigmaHat_le_one S hν

/-- **Theorem 6.1(ii) — Exact `O(ν⁻²)` Asymptotic Match of Both Rational Bounds:**
`ν² (1 - σ̂(ν)) → ⟨(b·∇B)²⟩_ψ / (5 ⟨B²⟩_ψ)` as `ν → ∞`. -/
theorem law4_asymptotic_O_inv_sq (hErg : IrrationalFlowErgodic S) :
    Filter.Tendsto (fun ν : ℝ => ν ^ 2 * (1 - sigmaHat_fn S ν)) Filter.atTop
      (nhds (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * S.B2Avg))) := by
  by_cases hconst : S.IsConstB
  · have hR0 : S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) = 0 :=
      (fsa_parDeriv_B_sq_eq_zero_iff S hErg).mpr hconst
    rw [hR0, zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ν hν
    rw [(law4_constB_eq_one S hconst hν).2]; ring
  · set R1 : ℝ := S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2)
    set c : ℝ := R1 / (5 * S.B2Avg)
    set d : ℝ := 5 * S.M2 (S.parDeriv S.B) / (3 * R1)
    have hsq : Filter.Tendsto (fun ν : ℝ => ν ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hL : Filter.Tendsto (fun ν : ℝ => c / (1 + d / ν ^ 2)) Filter.atTop (nhds c) := by
      have h1 : Filter.Tendsto (fun ν : ℝ => 1 + d / ν ^ 2) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)
      have h2 : Filter.Tendsto (fun ν : ℝ => c / (1 + d / ν ^ 2)) Filter.atTop (nhds (c / (1 + 0))) :=
        tendsto_const_nhds.div h1 (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa only [add_zero, div_one] using h2
    have hU : Filter.Tendsto (fun ν : ℝ => c / (1 + c / ν ^ 2)) Filter.atTop (nhds c) := by
      have h1 : Filter.Tendsto (fun ν : ℝ => 1 + c / ν ^ 2) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)
      have h2 : Filter.Tendsto (fun ν : ℝ => c / (1 + c / ν ^ 2)) Filter.atTop (nhds (c / (1 + 0))) :=
        tendsto_const_nhds.div h1 (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa only [add_zero, div_one] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ν hν
      have hup := (law4_rational_upper_bound S hErg hconst hν).1
      have hνne : ν ≠ 0 := ne_of_gt hν
      have hB2ne : S.B2Avg ≠ 0 := ne_of_gt (B2Avg_pos S)
      have hR1ne : R1 ≠ 0 := ne_of_gt (fsa_parDeriv_B_sq_pos S hErg hconst)
      have hrew : ν ^ 2 * ((R1 / (5 * ν ^ 2 * S.B2Avg)) / (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * R1))) =
          c / (1 + d / ν ^ 2) := by
        simp only [c, d]; field_simp [hνne, hB2ne, hR1ne]
      have hle : (R1 / (5 * ν ^ 2 * S.B2Avg)) / (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * R1)) ≤
          1 - sigmaHat_fn S ν := by linarith
      have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg ν)
      linarith
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ν hν
      have hlo := law4_rational_lower_bound S hν
      have hνne : ν ≠ 0 := ne_of_gt hν
      have hB2ne : S.B2Avg ≠ 0 := ne_of_gt (B2Avg_pos S)
      have hc_nn : 0 ≤ c := by
        have := fsa_nonneg S (fun θ ζ => sq_nonneg (S.parDeriv S.B θ ζ))
        have := B2Avg_pos S; positivity
      have hden_pos : 0 < 1 + c / ν ^ 2 := by positivity
      have hrew : ν ^ 2 * (1 - (1 + R1 / (5 * ν ^ 2 * S.B2Avg))⁻¹) = c / (1 + c / ν ^ 2) := by
        have h1 : R1 / (5 * ν ^ 2 * S.B2Avg) = c / ν ^ 2 := by simp only [c]; ring
        rw [h1]
        have hdne : 1 + c / ν ^ 2 ≠ 0 := ne_of_gt hden_pos
        field_simp [hνne, hdne]
        ring
      have hle : 1 - sigmaHat_fn S ν ≤ 1 - (1 + R1 / (5 * ν ^ 2 * S.B2Avg))⁻¹ := by linarith
      have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg ν)
      linarith

/-! ## 4. Low-`ν` Limit, Commuting Infima, `f_c`, and Trapped-Fraction Sum Rule (Theorem 6.1(i)) -/

/-- **Theorem 6.1(i) — Low-`ν` Commuting-Infima Limit:**
`lim_{ν→0⁺} σ̂(ν) = (3 / ⟨B²⟩_ψ) * inf_{u ∈ V_+} ‖σ_3 - T u‖²`. -/
theorem law4_tendsto_zero_eq_inf :
    Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((3 / S.B2Avg) * sInf { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 })) := by
  set A : Set ℝ := { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 }
  have hA_ne : A.Nonempty := ⟨‖sigma3L2 S - T_op (0 : V_plus S)‖ ^ 2, 0, rfl⟩
  have hA_bdd : BddBelow A := ⟨0, by rintro r ⟨u, rfl⟩; positivity⟩
  set L : ℝ := (3 / S.B2Avg) * sInf A
  have hB2 := B2Avg_pos S
  have h3B2 : 0 < 3 / S.B2Avg := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Pick u ∈ V_+ with (3 / B2Avg) * ‖σ_3 - T u‖² < L + ε / 2
  have hlt : sInf A < sInf A + (ε / 2) / (3 / S.B2Avg) := by
    have : 0 < (ε / 2) / (3 / S.B2Avg) := by positivity
    linarith
  rcases exists_lt_of_csInf_lt hA_ne hlt with ⟨r, ⟨u, rfl⟩, hr⟩
  have hu_lt : (3 / S.B2Avg) * ‖sigma3L2 S - T_op u‖ ^ 2 < L + ε / 2 := by
    have hm := mul_lt_mul_of_pos_left hr h3B2
    have hrew : (3 / S.B2Avg) * (sInf A + (ε / 2) / (3 / S.B2Avg)) = L + ε / 2 := by
      simp only [L]; field_simp [ne_of_gt h3B2]
    linarith
  -- Choose δ > 0 with (3 / B2Avg) * δ² * ‖C u‖² < ε / 2
  set M : ℝ := (3 / S.B2Avg) * ‖C_op u‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := Real.sqrt (ε / (2 * M))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨δ, hδ, fun ν hν hdist => ?_⟩
  have hν_pos : 0 < ν := hν
  have hν_lt : ν < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hν_pos] at hdist
    exact hdist
  have hL_le : L ≤ sigmaHat_fn S ν := by
    rw [(law4_primal_variational S hν_pos).1]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt h3B2)
    have hinf_le : sInf A ≤ ‖sigma3L2 S - T_op (g3p_fn S ν)‖ ^ 2 :=
      csInf_le hA_bdd ⟨g3p_fn S ν, rfl⟩
    nlinarith [sq_nonneg ν, sq_nonneg ‖C_op (g3p_fn S ν)‖]
  have h_le_u : sigmaHat_fn S ν ≤
      (3 / S.B2Avg) * (‖sigma3L2 S - T_op u‖ ^ 2 + ν ^ 2 * ‖C_op u‖ ^ 2) :=
    (law4_primal_variational S hν_pos).2 u
  have hν2_lt : ν ^ 2 < ε / (2 * M) := by
    have hsq := sq_lt_sq' (by linarith) hν_lt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hC_lt : (3 / S.B2Avg) * (ν ^ 2 * ‖C_op u‖ ^ 2) < ε / 2 := by
    have h1 : (3 / S.B2Avg) * (ν ^ 2 * ‖C_op u‖ ^ 2) = ν ^ 2 * ((3 / S.B2Avg) * ‖C_op u‖ ^ 2) := by ring
    rw [h1]
    have hleM : (3 / S.B2Avg) * ‖C_op u‖ ^ 2 ≤ M := by simp only [M]; linarith
    calc ν ^ 2 * ((3 / S.B2Avg) * ‖C_op u‖ ^ 2)
        ≤ ν ^ 2 * M := mul_le_mul_of_nonneg_left hleM (sq_nonneg ν)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hν2_lt hM
      _ = ε / 2 := by field_simp [ne_of_gt hM]
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have h_expand : (3 / S.B2Avg) * (‖sigma3L2 S - T_op u‖ ^ 2 + ν ^ 2 * ‖C_op u‖ ^ 2) =
      (3 / S.B2Avg) * ‖sigma3L2 S - T_op u‖ ^ 2 + (3 / S.B2Avg) * (ν ^ 2 * ‖C_op u‖ ^ 2) := by ring
  linarith

/-- On a constant-`B` surface, `f_c = 1` and `f_t = 0`. -/
theorem f_c_constB (hconst : S.IsConstB) : S.f_c = 1 ∧ S.f_t = 0 := by
  rcases hconst with ⟨c, hc⟩
  have hc_pos : 0 < c := by rw [← hc 0 0]; exact S.B_pos 0 0
  have hBmax : S.Bmax = c := by
    have h1 := (Bmin_pos_and_le S).2.2
    have hle : c ≤ S.Bmax := by rw [← hc 0 0]; exact h1 0 0
    have hge : S.Bmax ≤ c := by
      unfold BoozerSurface.Bmax
      apply csSup_le ⟨S.B 0 0, Set.mem_range_self (0, 0)⟩
      rintro _ ⟨⟨θ, ζ⟩, rfl⟩; exact le_of_eq (hc θ ζ)
    linarith
  have hB2 : S.B2Avg = c ^ 2 := by
    unfold BoozerSurface.B2Avg
    have hfun : (fun θ ζ => (S.B θ ζ) ^ 2) = fun _ _ => c ^ 2 := by ext θ ζ; rw [hc θ ζ]
    rw [hfun, fsa_const]
  have hfc : S.f_c = 1 := by
    unfold BoozerSurface.f_c
    rw [hBmax, hB2]
    have hfun : ∀ lam ∈ Set.Icc (0 : ℝ) c⁻¹,
        lam / S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ)) =
          lam / Real.sqrt (1 - lam * c) := by
      intro lam _
      have h1 : (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ)) = fun _ _ => Real.sqrt (1 - lam * c) := by
        ext θ ζ; rw [hc θ ζ]
      rw [h1, fsa_const]
    have hint : ∫ lam in (0 : ℝ)..c⁻¹, lam / S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ)) =
        ∫ lam in (0 : ℝ)..c⁻¹, lam / Real.sqrt (1 - lam * c) := by
      apply intervalIntegral.integral_congr
      intro lam hlam
      rw [Set.uIcc_of_le (inv_nonneg.mpr (le_of_lt hc_pos))] at hlam
      exact hfun lam hlam
    rw [hint]
    -- Exact evaluation via substitution u = 1 - c λ and `integral_rpow`:
    have hsub : ∫ lam in (0 : ℝ)..c⁻¹, lam / Real.sqrt (1 - lam * c) = 4 / (3 * c ^ 2) := by
      have h1 : ∫ lam in (0 : ℝ)..c⁻¹, lam / Real.sqrt (1 - lam * c) =
          ∫ u in (0 : ℝ)..(1 : ℝ), ((1 - u) / c ^ 2) / Real.sqrt u := by
        have haff := intervalIntegral.integral_comp_mul_add (fun x : ℝ => ((1 - x) / c) / Real.sqrt x)
          (a := (0 : ℝ)) (b := c⁻¹) (c := -c) (d := 1) (neg_ne_zero.mpr (ne_of_gt hc_pos))
        have htop : -c * c⁻¹ + 1 = 0 := by field_simp [ne_of_gt hc_pos]; ring
        have hbot : -c * (0 : ℝ) + 1 = 1 := by ring
        rw [htop, hbot, intervalIntegral.integral_symm (0 : ℝ) 1] at haff
        have hfun1 : (fun x : ℝ => ((1 - (-c * x + 1)) / c) / Real.sqrt (-c * x + 1)) =
            fun x : ℝ => x / Real.sqrt (1 - x * c) := by
          ext x
          have hx1 : (1 - (-c * x + 1)) / c = x := by field_simp [ne_of_gt hc_pos]; ring
          have hx2 : -c * x + 1 = 1 - x * c := by ring
          rw [hx1, hx2]
        rw [hfun1] at haff
        have h2 : (-c)⁻¹ • -(∫ u in (0 : ℝ)..(1 : ℝ), ((1 - u) / c) / Real.sqrt u) =
            ∫ u in (0 : ℝ)..(1 : ℝ), ((1 - u) / c ^ 2) / Real.sqrt u := by
          rw [smul_eq_mul, mul_neg, inv_neg, neg_mul, neg_neg, ← intervalIntegral.integral_const_mul]
          congr 1; ext u; field_simp [ne_of_gt hc_pos]
        linarith
      rw [h1]
      have hcongr : ∫ u in (0 : ℝ)..(1 : ℝ), ((1 - u) / c ^ 2) / Real.sqrt u =
          ∫ u in (0 : ℝ)..(1 : ℝ), (1 / c ^ 2) * (u ^ (-(1 / 2 : ℝ)) - u ^ (1 / 2 : ℝ)) := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall fun u hu => ?_
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu_pos : 0 < u := hu.1
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hu_pos)]
        have hmul : u / u ^ (1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) := by
          have h1 : u = u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hu_pos]; norm_num
          conv_lhs => arg 1; rw [h1]
          exact mul_div_cancel_right₀ _ (ne_of_gt (Real.rpow_pos_of_pos hu_pos _))
        have hsub' : (1 - u) / u ^ (1 / 2 : ℝ) = (u ^ (1 / 2 : ℝ))⁻¹ - u ^ (1 / 2 : ℝ) := by
          rw [sub_div, one_div, hmul]
        calc ((1 - u) / c ^ 2) / u ^ (1 / 2 : ℝ)
            = (1 / c ^ 2) * ((1 - u) / u ^ (1 / 2 : ℝ)) := by ring
          _ = (1 / c ^ 2) * ((u ^ (1 / 2 : ℝ))⁻¹ - u ^ (1 / 2 : ℝ)) := by rw [hsub']
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (1 / 2 : ℝ)) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      rw [intervalIntegral.integral_sub hint1 hint2,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 / 2 : ℝ)))]
      norm_num
      ring
    rw [hsub]
    field_simp [ne_of_gt hc_pos]
  exact ⟨hfc, by unfold BoozerSurface.f_t; linarith⟩

/-- **Theorem 6.1(i) — Finite-Interval Fundamental Theorem of Calculus for `σ̂(ν)`:**
For all `0 < a ≤ b`,
`∫ ν in a..b, (6 * ν / ⟨B²⟩_ψ) ‖C g_3^+(ν)‖² = σ̂(b) - σ̂(a)`. -/
theorem law4_ftc_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ ν in a..b, (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 =
      sigmaHat_fn S b - sigmaHat_fn S a := by
  have hderiv : ∀ ν ∈ Set.uIcc a b,
      HasDerivAt (sigmaHat_fn S) ((6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) ν := by
    intro ν hν
    rw [Set.uIcc_of_le hab] at hν
    exact law4_hasDerivAt_sigmaHat S (lt_of_lt_of_le ha hν.1)
  have hcont : ContinuousOn (fun ν : ℝ => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) (Set.uIcc a b) := by
    have hcont_deriv : ContinuousOn (deriv (sigmaHat_fn S)) (Set.Ioi (0 : ℝ)) :=
      (law4_sigmaHat_analytic S).deriv.continuousOn
    have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
      rw [Set.uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le ha hx.1
    refine (hcont_deriv.mono hsub).congr fun x hx => ?_
    exact (hderiv x hx).deriv.symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

/-- **Theorem 6.1(i) — Exact Trapped-Fraction Sum Rule (Eq. (33)):**
Whenever `lim_{ν→0⁺} σ̂(ν) = f_c`, we have `f_c ≤ σ̂(ν)` for all `ν > 0` AND
`(6 / ⟨B²⟩_ψ) ∫_0^∞ ν ‖C g_3^+(ν)‖² dν = f_t` (both as an improper Lebesgue integral
on `(0, ∞)` and as the double limit `a → 0⁺, b → ∞`). -/
theorem law4_ft_sum_rule
    (hlim0 : Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0)) (nhds S.f_c)) :
    (∀ ν : ℝ, 0 < ν → S.f_c ≤ sigmaHat_fn S ν) ∧
    MeasureTheory.IntegrableOn
      (fun ν : ℝ => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    ∫ ν in Set.Ioi (0 : ℝ), (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 = S.f_t := by
  have hfc_le : ∀ ν : ℝ, 0 < ν → S.f_c ≤ sigmaHat_fn S ν := by
    intro ν hν
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), sigmaHat_fn S t ≤ sigmaHat_fn S ν := by
      filter_upwards [Ioo_mem_nhdsGT hν] with t ht
      exact law4_monotoneOn S ht.1 hν (le_of_lt ht.2)
    exact le_of_tendsto hlim0 hle
  set f : ℝ → ℝ := fun ν => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2
  set g : ℝ → ℝ := fun ν => if ν ≤ 0 then S.f_c else sigmaHat_fn S ν
  have hg_cont : ContinuousWithinAt g (Set.Ici (0 : ℝ)) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim0
    rcases hlim0 ε hε with ⟨δ, hδ, hδ_prop⟩
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    have hg0 : g 0 = S.f_c := by simp [g]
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
  have hg0 : g 0 = S.f_c := by simp [g]
  rw [hg0] at hval
  exact ⟨hfc_le, hint, hval⟩

end Law4

end NeoclassicalLaws
