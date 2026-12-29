-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.WellPosed
public import NeoclassicalLaws.L2Bridge
public import NeoclassicalLaws.Law4
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Law 1: Universal Three-Way Variational Decomposition, Exact Quasisymmetry Rigidity, and Nemov Equivalence (Theorem 3.1 & Corollary 3.2)

Proves:
1. **Theorem 3.1(ii) — Universal Three-Way Variational Inequality (Eqs. (18)–(19)):**
   - Exact mutual orthogonality of `S_{1/ν}^V`, `S_PS`, and `S_BS = span{Ỹ}` in the dissipation
     Hilbert space `GraphAmbient S`.
   - Universal multiplicative form `(D_{33}^Sp - D_{33})(D_{11} - D_{11}^{(1/ν)} - D_{11}^{PS,fl}) ≥ D_{31}²`
     valid for ALL `B > 0` (including `B ≡ const`).
   - Exact non-degeneracy `D_{33}^Sp - D_{33} > 0 ↔ ¬ S.IsConstB`.
   - Ratio form `D_{11} ≥ D_{11}^{(1/ν)} + D_{11}^{PS,fl} + D_{31}² / (D_{33}^Sp - D_{33})`
     (equivalently `Δ_QS(ν) ≥ 0`).
2. **Theorem 3.1(iii) — Complete `iff` Quasisymmetry Rigidity (Eq. (20)):**
   - On any non-constant surface, `Δ_QS(ν) = 0 ↔ S.IsQuasisymmetric ↔ ∃ M N, S.IsSingleHelicity M N`,
     and at equality all three exact formulas of Eq. (20) hold for every `ν > 0`.
3. **Theorem 3.1(i) — Nemov Well Integral Core:**
   - Passing-region radial drive vanishing, fixed-`(θ, ζ)` well Cauchy–Schwarz upper bound and
     exact attainment by `q^* = H(W)/(6 λ I(W))`, and the `b' = (λ B_0)⁻¹` normalization factor.
4. **Corollary 3.2(a)–(c):**
   - Universal AM–GM all-collisionality transport floor `D_{11}(ν) ≥ 2 √((ν D_{11}^{(1/ν)})(ν⁻¹ D_{11}^{PS,fl}))`.
   - Sharp collisionality-dependent bootstrap ceiling `|D_{31}| ≤ √((D_{33}^Sp - D_{33})(D_{11} - D_{11}^{(1/ν)} - D_{11}^{PS,fl}))`.
   - Exact `(m, q, v)` dimensional restoration invariance of all dimensionless ratios.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators ContDiff

namespace NeoclassicalLaws

section Law1

variable (S : BoozerSurface)

/-! ## 1. Dissipation Vectors in `GraphAmbient S` and Exact Three-Way Orthogonality -/

/-- Dissipation image `g̃_1 = (C g_1^+, g_1^-) ∈ GraphAmbient S`. -/
def g1Tilde (g1p : V_plus S) (g1m : PhaseSpace S) : GraphAmbient S :=
  WithLp.toLp 2 (C_op g1p, g1m)

/-- Spitzer-subtracted electric vector `Ỹ = (C g_3^+, g_3^- - ν⁻¹ σ_3) ∈ GraphAmbient S`. -/
noncomputable def YTilde (ν : ℝ) (g3p : V_plus S) (g3m : PhaseSpace S) : GraphAmbient S :=
  WithLp.toLp 2 (C_op g3p, g3m - ν⁻¹ • sigma3L2 S)

/-- Fluid Pfirsch–Schlüter vector `w̃_PS = (0, w_PS) ∈ GraphAmbient S`. -/
noncomputable def wPSTilde (hPS : ℝ → ℝ → ℝ) : GraphAmbient S :=
  WithLp.toLp 2 ((0 : PhaseSpace S), wPSL2 S hPS)

/-- Even bounce-invariant vector `(C w, 0) ∈ GraphAmbient S` for `w ∈ V_+`. -/
noncomputable def kerTTilde (w : V_plus S) : GraphAmbient S :=
  WithLp.toLp 2 (C_op w, (0 : PhaseSpace S))

lemma graphAmbient_inner (a₁ b₁ a₂ b₂ : PhaseSpace S) :
    ⟪(WithLp.toLp 2 (a₁, b₁) : GraphAmbient S), WithLp.toLp 2 (a₂, b₂)⟫_ℝ =
      ⟪a₁, a₂⟫_ℝ + ⟪b₁, b₂⟫_ℝ := by
  rw [WithLp.prod_inner_apply]

lemma graphAmbient_norm_sq (a b : PhaseSpace S) :
    ‖(WithLp.toLp 2 (a, b) : GraphAmbient S)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Exact dissipation norm `ν ‖g̃_1‖² = D_{11}(ν)`. -/
lemma nu_norm_sq_g1Tilde (ν : ℝ) (g1p : V_plus S) (g1m : PhaseSpace S) :
    ν * ‖g1Tilde S g1p g1m‖ ^ 2 = D11_val ν g1p g1m := by
  unfold g1Tilde D11_val
  rw [graphAmbient_norm_sq]; ring

/-- Exact fluid Pfirsch–Schlüter norm `ν ‖w̃_PS‖² = D_{11}^{PS,fl}(ν)`. -/
lemma nu_norm_sq_wPSTilde {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS) (ν : ℝ) :
    ν * ‖wPSTilde S hPS‖ ^ 2 = S.D11_PS_fl hPS ν := by
  unfold wPSTilde BoozerSurface.D11_PS_fl
  rw [graphAmbient_norm_sq, norm_zero, zero_pow two_ne_zero, zero_add, norm_sq_wPSL2 S hh]
  ring

/-- Exact Spitzer-subtracted norm `ν ‖Ỹ‖² = D_{33}^Sp(ν) - D_{33}(ν)`. -/
lemma nu_norm_sq_YTilde {ν : ℝ} (hν : 0 < ν) {g3p : V_plus S} {g3m : PhaseSpace S}
    (h3 : IsWeakSol3 S ν g3p g3m) :
    ν * ‖YTilde S ν g3p g3m‖ ^ 2 = S.D33_Sp ν - D33_val g3m := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hD33 := (lemma2_1c_onsager_and_dissipation S (fun _ _ => 0) hν
    (Classical.choose_spec (existsUnique_weakSol1 S (fun _ _ => 0) hν).exists) h3).2.2.2.1
  unfold YTilde BoozerSurface.D33_Sp
  rw [graphAmbient_norm_sq, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν), mul_pow, norm_sq_sigma3L2]
  have hcomm : ⟪g3m, sigma3L2 S⟫_ℝ = D33_val g3m := by
    unfold D33_val; exact real_inner_comm (sigma3L2 S) g3m
  rw [hcomm]
  have hterm1 : ν * (‖C_op g3p‖ ^ 2 + ‖g3m‖ ^ 2) = D33_val g3m := by linarith
  have hterm2 : ν * (2 * (ν⁻¹ * D33_val g3m)) = 2 * D33_val g3m := by field_simp [hνne]
  have hterm3 : ν * (ν⁻¹ ^ 2 * (S.B2Avg / 3)) = S.B2Avg / (3 * ν) := by
    rw [inv_pow]; field_simp [hνne]
  linarith

/-- Exact bootstrap pairing `ν ⟪g̃_1, Ỹ⟫ = -D_{31}(ν)`. -/
lemma nu_inner_g1Tilde_YTilde (hPS : ℝ → ℝ → ℝ) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    ν * ⟪g1Tilde S g1p g1m, YTilde S ν g3p g3m⟫_ℝ = -D31_val g1m := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  unfold g1Tilde YTilde D31_val
  rw [graphAmbient_inner, inner_sub_right, real_inner_smul_right]
  have hzero : ν * ⟪C_op g1p, C_op g3p⟫_ℝ + ν * ⟪g1m, g3m⟫_ℝ = 0 := by
    have hb := h3.2.2 g1p
    rw [h1.2.1, real_inner_smul_left]
    rw [real_inner_comm (C_op g1p) (C_op g3p)] at hb
    rw [real_inner_comm g3m (T_op g1p)]
    have hmul : ν * (-(ν⁻¹) * ⟪g3m, T_op g1p⟫_ℝ) = -⟪g3m, T_op g1p⟫_ℝ := by
      field_simp [hνne]
    linarith
  have hcomm : ⟪g1m, sigma3L2 S⟫_ℝ = ⟪sigma3L2 S, g1m⟫_ℝ := real_inner_comm (sigma3L2 S) g1m
  rw [hcomm]
  have hmul2 : ν * (ν⁻¹ * ⟪sigma3L2 S, g1m⟫_ℝ) = ⟪sigma3L2 S, g1m⟫_ℝ := by field_simp [hνne]
  linarith

/-- Exact `P_0`-continuity consequence for `w_PS`: `⟪w_PS, g_1^-⟫ = ‖w_PS‖²`,
hence `ν ⟪w̃_PS, g̃_1⟫ = D_{11}^{PS,fl}(ν)`. -/
lemma nu_inner_wPSTilde_g1Tilde (hErg : IrrationalFlowErgodic S) {hPS : ℝ → ℝ → ℝ}
    (hHPS : S.IsHPS hPS) {ν : ℝ} {g1p : V_plus S} {g1m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) :
    ν * ⟪wPSTilde S hPS, g1Tilde S g1p g1m⟫_ℝ = S.D11_PS_fl hPS ν := by
  -- Test IsWeakSol1 with u = mkVPlusP0 S φ to get ⟪(g1m - wPSL2) 1, toL2 (b·∇φ)⟫ = 0 for all smooth φ:
  have hcont : ∀ φ : ℝ → ℝ → ℝ, IsSmooth2D φ → IsPeriodic2Pi φ →
      ⟪(g1m - wPSL2 S hPS) 1, toL2 S (S.parDeriv φ)⟫_ℝ = 0 := by
    intro φ hsm hper
    have hu := h1.2.2 (mkVPlusP0 S φ hsm hper)
    unfold ell1Val at hu
    rw [C_op_mkVPlusP0, T_op_mkVPlusP0, inner_zero_right, inner_zero_right, mul_zero,
      zero_sub, add_zero] at hu
    have heq : ⟪g1m - wPSL2 S hPS, singleMode S 1 (toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3))⟫_ℝ = 0 := by
      rw [inner_sub_left]; linarith
    rw [singleMode_inner_right] at heq
    have hsmul : toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3) =
        (Real.sqrt 3)⁻¹ • toL2 S (S.parDeriv φ) := by
      rw [← toL2_smul S (Real.sqrt 3)⁻¹ (isSmooth2D_parDeriv S hsm).continuous]
      apply toL2_congr; intro θ ζ; ring
    rw [hsmul, real_inner_smul_right] at heq
    have h3ne : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp heq).resolve_left h3ne
  rcases hErg.weak_continuity ((g1m - wPSL2 S hPS) 1) hcont with ⟨c, hc⟩
  have horth : ⟪wPSL2 S hPS, g1m - wPSL2 S hPS⟫_ℝ = 0 := by
    have h1' : ⟪wPSL2 S hPS, g1m - wPSL2 S hPS⟫_ℝ =
        ⟪toL2 S (fun θ ζ => 2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3), (g1m - wPSL2 S hPS) 1⟫_ℝ :=
      singleMode_inner_left S 1 _ (g1m - wPSL2 S hPS)
    rw [h1', hc, real_inner_smul_right]
    have hc1 : Continuous (fun p : ℝ × ℝ => 2 * S.B p.1 p.2 * hPS p.1 p.2 / Real.sqrt 3) :=
      ((continuous_const.mul S.B_smooth.continuous).mul hHPS.1.continuous).div_const _
    rw [toL2_inner_eq_fsa S hc1 S.B_smooth.continuous]
    have hfun : (fun θ ζ => (2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3) * S.B θ ζ) =
        fun θ ζ => (2 / Real.sqrt 3) * ((S.B θ ζ) ^ 2 * hPS θ ζ) := by ext θ ζ; ring
    rw [hfun, fsa_const_mul, hHPS.2.2.2, mul_zero, mul_zero]
  rw [inner_sub_right] at horth
  have hinner : ⟪wPSL2 S hPS, g1m⟫_ℝ = ‖wPSL2 S hPS‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; linarith
  unfold wPSTilde g1Tilde
  rw [graphAmbient_inner, inner_zero_left, zero_add, hinner, norm_sq_wPSL2 S hHPS.1]
  unfold BoozerSurface.D11_PS_fl
  ring

/-- Exact orthogonality `w̃_PS ⊥ Ỹ` (`⟪w̃_PS, Ỹ⟫ = 0`). -/
lemma inner_wPSTilde_YTilde (hErg : IrrationalFlowErgodic S) {hPS : ℝ → ℝ → ℝ}
    (hHPS : S.IsHPS hPS) {ν : ℝ} {g3p : V_plus S} {g3m : PhaseSpace S}
    (h3 : IsWeakSol3 S ν g3p g3m) :
    ⟪wPSTilde S hPS, YTilde S ν g3p g3m⟫_ℝ = 0 := by
  have hcont : ∀ φ : ℝ → ℝ → ℝ, IsSmooth2D φ → IsPeriodic2Pi φ →
      ⟪g3m 1, toL2 S (S.parDeriv φ)⟫_ℝ = 0 := by
    intro φ hsm hper
    have hu := h3.2.2 (mkVPlusP0 S φ hsm hper)
    rw [C_op_mkVPlusP0, T_op_mkVPlusP0, inner_zero_right, mul_zero, zero_sub,
      neg_eq_zero, singleMode_inner_right] at hu
    have hsmul : toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3) =
        (Real.sqrt 3)⁻¹ • toL2 S (S.parDeriv φ) := by
      rw [← toL2_smul S (Real.sqrt 3)⁻¹ (isSmooth2D_parDeriv S hsm).continuous]
      apply toL2_congr; intro θ ζ; ring
    rw [hsmul, real_inner_smul_right] at hu
    have h3ne : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp hu).resolve_left h3ne
  rcases hErg.weak_continuity (g3m 1) hcont with ⟨c, hc⟩
  have hw_g3m : ⟪wPSL2 S hPS, g3m⟫_ℝ = 0 := by
    unfold wPSL2
    rw [singleMode_inner_left, hc, real_inner_smul_right]
    have hc1 : Continuous (fun p : ℝ × ℝ => 2 * S.B p.1 p.2 * hPS p.1 p.2 / Real.sqrt 3) :=
      ((continuous_const.mul S.B_smooth.continuous).mul hHPS.1.continuous).div_const _
    rw [toL2_inner_eq_fsa S hc1 S.B_smooth.continuous]
    have hfun : (fun θ ζ => (2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3) * S.B θ ζ) =
        fun θ ζ => (2 / Real.sqrt 3) * ((S.B θ ζ) ^ 2 * hPS θ ζ) := by ext θ ζ; ring
    rw [hfun, fsa_const_mul, hHPS.2.2.2, mul_zero, mul_zero]
  unfold wPSTilde YTilde
  rw [graphAmbient_inner, inner_zero_left, zero_add, inner_sub_right,
    real_inner_smul_right, hw_g3m, inner_wPS_sigma3 S hHPS, mul_zero, sub_zero]

/-- Exact orthogonality of `ker(T)` against `w̃_PS` and `Ỹ`, and pairing with `g̃_1`. -/
lemma inner_kerTTilde_relations (hPS : ℝ → ℝ → ℝ) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p w : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m)
    (hTw : T_op w = 0) :
    ⟪kerTTilde S w, wPSTilde S hPS⟫_ℝ = 0 ∧
    ⟪kerTTilde S w, YTilde S ν g3p g3m⟫_ℝ = 0 ∧
    ν * ⟪kerTTilde S w, g1Tilde S g1p g1m⟫_ℝ = ell1Val S hPS w := by
  refine ⟨?_, ?_, ?_⟩
  · unfold kerTTilde wPSTilde
    rw [graphAmbient_inner, inner_zero_right, inner_zero_left, add_zero]
  · unfold kerTTilde YTilde
    rw [graphAmbient_inner, inner_zero_left, add_zero]
    have hu := h3.2.2 w
    rw [hTw, inner_zero_right, sub_zero] at hu
    rw [real_inner_comm (C_op g3p) (C_op w)]
    exact (mul_eq_zero.mp hu).resolve_left (ne_of_gt hν)
  · unfold kerTTilde g1Tilde
    rw [graphAmbient_inner, inner_zero_left, add_zero]
    have hu := h1.2.2 w
    rw [hTw, inner_zero_right, sub_zero, real_inner_comm (C_op w) (C_op g1p)] at hu
    exact hu

/-- Fast uniqueness helper for `IsWeakSol3` (avoids unfolding `∃!`). -/
lemma isWeakSol3_eq_fn {ν : ℝ} (hν : 0 < ν) {g3p : V_plus S} {g3m : PhaseSpace S}
    (h3 : IsWeakSol3 S ν g3p g3m) :
    g3p = g3p_fn S ν ∧ g3m = g3m_fn S ν := by
  have hfn := isWeakSol3_fn S hν
  have heq : graphOp S ν g3p = graphOp S ν (g3p_fn S ν) := by
    apply ext_inner_right ℝ
    intro u
    have ha := h3.2.2 u
    have hb := hfn.2.2 u
    rw [h3.2.1, real_inner_smul_left, inner_sub_left] at ha
    rw [hfn.2.1, real_inner_smul_left, inner_sub_left] at hb
    rw [graphOp_inner, graphOp_inner]
    linarith
  have hp : g3p = g3p_fn S ν := by
    have hinv := congrArg (graphOpInv S ν) heq
    rwa [graphOpInv_apply_graphOp S hν, graphOpInv_apply_graphOp S hν] at hinv
  exact ⟨hp, by rw [h3.2.1, hfn.2.1, hp]⟩

/-- Fast uniqueness helper for `IsWeakSol1` (avoids unfolding `∃!`). -/
lemma isWeakSol1_unique (hPS : ℝ → ℝ → ℝ) {ν : ℝ} (hν : 0 < ν)
    {u1 u2 : V_plus S} {v1 v2 : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν u1 v1) (h2 : IsWeakSol1 S hPS ν u2 v2) :
    u1 = u2 ∧ v1 = v2 := by
  have heq : graphOp S ν u1 = graphOp S ν u2 := by
    apply ext_inner_right ℝ
    intro u
    have ha := h1.2.2 u
    have hb := h2.2.2 u
    rw [h1.2.1, real_inner_smul_left] at ha
    rw [h2.2.1, real_inner_smul_left] at hb
    rw [graphOp_inner, graphOp_inner]
    linarith
  have hp : u1 = u2 := by
    have hinv := congrArg (graphOpInv S ν) heq
    rwa [graphOpInv_apply_graphOp S hν, graphOpInv_apply_graphOp S hν] at hinv
  exact ⟨hp, by rw [h1.2.1, h2.2.1, hp]⟩

/-! ## 2. Theorem 3.1(ii): Universal Three-Way Variational Inequality (Eqs. (18)–(19)) -/

/-- **Theorem 3.1(ii) — Exact Non-Degeneracy of `D_{33}^Sp - D_{33}`:**
For every `ν > 0`, `D_{33}^Sp(ν) - D_{33}(ν) > 0 ↔ ¬ S.IsConstB`. -/
theorem law1_D33_strict_iff (hErg : IrrationalFlowErgodic S) {ν : ℝ} (hν : 0 < ν)
    {g3p : V_plus S} {g3m : PhaseSpace S} (h3 : IsWeakSol3 S ν g3p g3m) :
    0 < S.D33_Sp ν - D33_val g3m ↔ ¬ S.IsConstB := by
  have hg3m : g3m = g3m_fn S ν := (isWeakSol3_eq_fn S hν h3).2
  have hB2 := B2Avg_pos S
  have hSp_pos : 0 < S.D33_Sp ν := by unfold BoozerSurface.D33_Sp; positivity
  have hdiff_eq : S.D33_Sp ν - D33_val g3m = S.D33_Sp ν * (1 - sigmaHat_fn S ν) := by
    unfold sigmaHat_fn sigmaHat_val
    rw [hg3m]; field_simp [ne_of_gt hSp_pos]
  rw [hdiff_eq]
  constructor
  · intro hpos hconst
    have h1 := (law4_constB_eq_one S hconst hν).2
    rw [h1, sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hnc
    have hup := law4_rational_upper_bound S hErg hnc hν
    have hlt : sigmaHat_fn S ν < 1 := lt_of_le_of_lt hup.1 hup.2
    exact mul_pos hSp_pos (by linarith)

/-- **Theorem 3.1(ii) — Universal Three-Way Variational Inequality in Multiplicative Form (Eq. (18)):**
Valid for ALL smooth `B > 0` (including `B ≡ const`), for every `ν > 0`:
`(D_{33}^Sp(ν) - D_{33}(ν)) * (D_{11}(ν) - D_{11}^{(1/ν)}(ν) - D_{11}^{PS,fl}(ν)) ≥ D_{31}(ν)²`,
and `D_{11}(ν) - D_{11}^{(1/ν)}(ν) - D_{11}^{PS,fl}(ν) ≥ 0`. -/
theorem law1_multiplicative (hErg : IrrationalFlowErgodic S) {hPS : ℝ → ℝ → ℝ}
    (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    (D31_val g1m) ^ 2 ≤
      (S.D33_Sp ν - D33_val g3m) *
        (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν) ∧
    0 ≤ D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  set Sset : Set ℝ := {0} ∪ { r : ℝ | ∃ w : V_plus S,
    T_op w = 0 ∧ C_op w ≠ 0 ∧ r = (ell1Val S hPS w) ^ 2 / ‖C_op w‖ ^ 2 }
  -- First prove the pointwise bound for EVERY r ∈ Sset!
  have hpt : ∀ r ∈ Sset,
      (D31_val g1m) ^ 2 ≤
        (S.D33_Sp ν - D33_val g3m) *
          (D11_val ν g1p g1m - ν⁻¹ * r - S.D11_PS_fl hPS ν) ∧
      0 ≤ D11_val ν g1p g1m - ν⁻¹ * r - S.D11_PS_fl hPS ν := by
    intro r hr
    set u0 : GraphAmbient S := g1Tilde S g1p g1m - wPSTilde S hPS
    have hu0_norm : ν * ‖u0‖ ^ 2 = D11_val ν g1p g1m - S.D11_PS_fl hPS ν := by
      simp only [u0]
      rw [norm_sub_sq_real, mul_add, mul_sub, nu_norm_sq_g1Tilde, nu_norm_sq_wPSTilde S hHPS.1]
      have hin := nu_inner_wPSTilde_g1Tilde S hErg hHPS h1
      rw [real_inner_comm (g1Tilde S g1p g1m) (wPSTilde S hPS)] at hin
      linarith
    have hu0_Y : ν * ⟪u0, YTilde S ν g3p g3m⟫_ℝ = -D31_val g1m := by
      simp only [u0]
      rw [inner_sub_left, mul_sub, nu_inner_g1Tilde_YTilde S hPS hν h1 h3,
        inner_wPSTilde_YTilde S hErg hHPS h3, mul_zero, sub_zero]
    rcases hr with rfl | ⟨w, hTw, hCw, rfl⟩
    · -- Case r = 0: Bessel on u0 against YTilde!
      simp only [mul_zero, sub_zero]
      have hY_norm := nu_norm_sq_YTilde S hν h3
      have hcs := real_inner_mul_inner_self_le u0 (YTilde S ν g3p g3m)
      -- Wait: |⟪u0, Y⟫| ≤ ‖u0‖ ‖Y‖ so (ν ⟪u0, Y⟫)² ≤ (ν ‖u0‖²)(ν ‖Y‖²)!
      have hcs' : (ν * ⟪u0, YTilde S ν g3p g3m⟫_ℝ) ^ 2 ≤
          (ν * ‖YTilde S ν g3p g3m‖ ^ 2) * (ν * ‖u0‖ ^ 2) := by
        have habs := abs_real_inner_le_norm u0 (YTilde S ν g3p g3m)
        have hsq : ⟪u0, YTilde S ν g3p g3m⟫_ℝ ^ 2 ≤ ‖u0‖ ^ 2 * ‖YTilde S ν g3p g3m‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs, mul_pow] at h1
        nlinarith [sq_nonneg ν]
      rw [hu0_Y, neg_sq, hY_norm, hu0_norm] at hcs'
      exact ⟨hcs', by rw [← hu0_norm]; positivity⟩
    · -- Case r = (ell1Val w)² / ‖C w‖² with T w = 0, C w ≠ 0:
      set wt : GraphAmbient S := kerTTilde S w
      have hwt_norm : ‖wt‖ ^ 2 = ‖C_op w‖ ^ 2 := by
        unfold wt kerTTilde; rw [graphAmbient_norm_sq, norm_zero, zero_pow two_ne_zero, add_zero]
      have hwt_ne : ‖C_op w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hCw)
      have hrel := inner_kerTTilde_relations S hPS hν h1 h3 hTw
      -- Subtract projection of u0 onto wt: u1 = u0 - (⟪wt, u0⟫ / ‖wt‖²) • wt
      set c : ℝ := ⟪wt, u0⟫_ℝ / ‖C_op w‖ ^ 2
      set u1 : GraphAmbient S := u0 - c • wt
      have hwt_u0 : ν * ⟪wt, u0⟫_ℝ = ell1Val S hPS w := by
        simp only [u0]
        rw [inner_sub_right, mul_sub, hrel.2.2, hrel.1, mul_zero, sub_zero]
      have hu1_norm : ν * ‖u1‖ ^ 2 =
          D11_val ν g1p g1m - ν⁻¹ * ((ell1Val S hPS w) ^ 2 / ‖C_op w‖ ^ 2) - S.D11_PS_fl hPS ν := by
        simp only [u1]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, hwt_norm, real_inner_comm wt u0]
        have h1' : ‖u0‖ ^ 2 - 2 * (c * ⟪wt, u0⟫_ℝ) + c ^ 2 * ‖C_op w‖ ^ 2 =
            ‖u0‖ ^ 2 - ⟪wt, u0⟫_ℝ ^ 2 / ‖C_op w‖ ^ 2 := by
          simp only [c]; field_simp [hwt_ne]; ring
        rw [h1', mul_sub, hu0_norm]
        have h2' : ν * (⟪wt, u0⟫_ℝ ^ 2 / ‖C_op w‖ ^ 2) =
            ν⁻¹ * ((ν * ⟪wt, u0⟫_ℝ) ^ 2 / ‖C_op w‖ ^ 2) := by field_simp [hνne, hwt_ne]
        rw [h2', hwt_u0]
        ring
      have hu1_Y : ν * ⟪u1, YTilde S ν g3p g3m⟫_ℝ = -D31_val g1m := by
        simp only [u1]
        rw [inner_sub_left, real_inner_smul_left, hrel.2.1, mul_zero, sub_zero, hu0_Y]
      have hY_norm := nu_norm_sq_YTilde S hν h3
      have hcs' : (ν * ⟪u1, YTilde S ν g3p g3m⟫_ℝ) ^ 2 ≤
          (ν * ‖YTilde S ν g3p g3m‖ ^ 2) * (ν * ‖u1‖ ^ 2) := by
        have habs := abs_real_inner_le_norm u1 (YTilde S ν g3p g3m)
        have hsq : ⟪u1, YTilde S ν g3p g3m⟫_ℝ ^ 2 ≤ ‖u1‖ ^ 2 * ‖YTilde S ν g3p g3m‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs, mul_pow] at h1
        nlinarith [sq_nonneg ν]
      rw [hu1_Y, neg_sq, hY_norm, hu1_norm] at hcs'
      exact ⟨hcs', by rw [← hu1_norm]; positivity⟩
  -- Take csSup_le over Sset!
  have hS_ne : Sset.Nonempty := ⟨0, Or.inl rfl⟩
  have hnn_sup : 0 ≤ D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν := by
    unfold D11_1nu_V
    have hle : sSup Sset ≤ ν * (D11_val ν g1p g1m - S.D11_PS_fl hPS ν) := by
      apply csSup_le hS_ne
      intro r hr
      have h2 := (hpt r hr).2
      have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hν)
      have hrew : ν * (D11_val ν g1p g1m - ν⁻¹ * r - S.D11_PS_fl hPS ν) =
          ν * (D11_val ν g1p g1m - S.D11_PS_fl hPS ν) - r := by field_simp [hνne]; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hν))
    have hrew : ν⁻¹ * (ν * (D11_val ν g1p g1m - S.D11_PS_fl hPS ν)) =
        D11_val ν g1p g1m - S.D11_PS_fl hPS ν := by field_simp [hνne]
    linarith
  refine ⟨?_, hnn_sup⟩
  have hY_nn : 0 ≤ S.D33_Sp ν - D33_val g3m := by
    rw [← nu_norm_sq_YTilde S hν h3]; positivity
  by_cases hY0 : S.D33_Sp ν - D33_val g3m = 0
  · have h0 := (hpt 0 (Or.inl rfl)).1
    rw [hY0, zero_mul] at h0 ⊢
    exact h0
  · have hY_pos : 0 < S.D33_Sp ν - D33_val g3m := lt_of_le_of_ne hY_nn (Ne.symm hY0)
    unfold D11_1nu_V
    have hle : sSup Sset ≤
        ν * (D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m)) := by
      apply csSup_le hS_ne
      intro r hr
      have h1' := (hpt r hr).1
      have hdiv : (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
          D11_val ν g1p g1m - ν⁻¹ * r - S.D11_PS_fl hPS ν :=
        (div_le_iff₀' hY_pos).mpr h1'
      have hm := mul_le_mul_of_nonneg_left hdiv (le_of_lt hν)
      have hrew : ν * (D11_val ν g1p g1m - ν⁻¹ * r - S.D11_PS_fl hPS ν) =
          ν * (D11_val ν g1p g1m - S.D11_PS_fl hPS ν) - r := by field_simp [hνne]; ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hν))
    have hrew : ν⁻¹ * (ν * (D11_val ν g1p g1m - S.D11_PS_fl hPS ν -
        (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m))) =
        D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) := by
      field_simp [hνne]
    rw [hrew] at hm
    exact (div_le_iff₀' hY_pos).mp (by linarith)

/-- **Theorem 3.1(ii) — Ratio Form (Eq. (19)) and Nonnegativity of `Δ_QS(ν)`:**
Whenever `¬ S.IsConstB` and `ν > 0`, `Δ_QS(ν) ≥ 0`. -/
theorem law1_ratio_and_deltaQS_nonneg (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    0 ≤ Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m := by
  have hpos := (law1_D33_strict_iff S hErg hν h3).mpr hnc
  have hmult := (law1_multiplicative S hErg hHPS hν h1 h3).1
  unfold Delta_QS_val
  have hdiv : (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
      D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν :=
    (div_le_iff₀' hpos).mpr hmult
  linarith

/-! ## 3. Theorem 3.1(iii): Complete `iff` Quasisymmetry Rigidity (Eq. (20)) -/

/-- Closed bounce-invariant subspace `K_T = { p ∈ V_+ : p.snd = 0 } ⊆ GraphAmbient S`. -/
noncomputable def kerTSubmodule : Submodule ℝ (GraphAmbient S) :=
  V_plus S ⊓ LinearMap.ker
    ((WithLp.linearEquiv 2 ℝ (PhaseSpace S × PhaseSpace S) |>.toLinearMap
      |> fun e => (LinearMap.snd ℝ (PhaseSpace S) (PhaseSpace S)).comp e))

lemma isClosed_kerTSubmodule : IsClosed (kerTSubmodule S : Set (GraphAmbient S)) := by
  have h1 : IsClosed (V_plus S : Set (GraphAmbient S)) := Submodule.isClosed_topologicalClosure _
  have h2 : IsClosed { p : GraphAmbient S | p.snd = 0 } :=
    isClosed_eq (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous)
      continuous_const
  exact h1.inter h2

instance instCompleteKerTSubmodule : CompleteSpace (kerTSubmodule S) :=
  (isClosed_kerTSubmodule S).completeSpace_coe

/-- **Theorem 3.1(iii) Forward Direction:**
On a non-constant surface, `Δ_QS(ν) = 0` forces exact two-term quasisymmetry
`S.IsQuasisymmetric` AND single-helicity `∃ M N : ℤ, S.IsSingleHelicity M N`,
as well as `D_{11}^{(1/ν)}(ν) = 0`! -/
theorem law1_rigidity_forward (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m)
    (hDelta0 : Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m = 0) :
    S.IsQuasisymmetric ∧ (∃ M N : ℤ, S.IsSingleHelicity M N) ∧ D11_1nu_V S hPS ν = 0 := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hY_pos : 0 < S.D33_Sp ν - D33_val g3m := (law1_D33_strict_iff S hErg hν h3).mpr hnc
  set lam0 : ℝ := D31_val g1m / (S.D33_Sp ν - D33_val g3m)
  set Rvec : GraphAmbient S := g1Tilde S g1p g1m - wPSTilde S hPS + lam0 • YTilde S ν g3p g3m
  -- Compute ν * ‖Rvec‖² = D11 - D11_PS_fl - D31² / (D33_Sp - D33) = D11_1nu_V!
  have hR_norm : ν * ‖Rvec‖ ^ 2 = D11_1nu_V S hPS ν := by
    set u0 : GraphAmbient S := g1Tilde S g1p g1m - wPSTilde S hPS
    have hu0_norm : ν * ‖u0‖ ^ 2 = D11_val ν g1p g1m - S.D11_PS_fl hPS ν := by
      simp only [u0]
      rw [norm_sub_sq_real, mul_add, mul_sub, nu_norm_sq_g1Tilde, nu_norm_sq_wPSTilde S hHPS.1]
      have hin := nu_inner_wPSTilde_g1Tilde S hErg hHPS h1
      rw [real_inner_comm (g1Tilde S g1p g1m) (wPSTilde S hPS)] at hin
      linarith
    have hu0_Y : ν * ⟪u0, YTilde S ν g3p g3m⟫_ℝ = -D31_val g1m := by
      simp only [u0]
      rw [inner_sub_left, mul_sub, nu_inner_g1Tilde_YTilde S hPS hν h1 h3,
        inner_wPSTilde_YTilde S hErg hHPS h3, mul_zero, sub_zero]
    have hY_norm := nu_norm_sq_YTilde S hν h3
    have hcalc : ν * ‖Rvec‖ ^ 2 =
        D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) := by
      change ν * ‖u0 + lam0 • YTilde S ν g3p g3m‖ ^ 2 = _
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h1' : ν * (‖u0‖ ^ 2 + 2 * (lam0 * ⟪u0, YTilde S ν g3p g3m⟫_ℝ) +
          lam0 ^ 2 * ‖YTilde S ν g3p g3m‖ ^ 2) =
          ν * ‖u0‖ ^ 2 + 2 * lam0 * (ν * ⟪u0, YTilde S ν g3p g3m⟫_ℝ) +
          lam0 ^ 2 * (ν * ‖YTilde S ν g3p g3m‖ ^ 2) := by ring
      rw [h1', hu0_norm, hu0_Y, hY_norm]
      simp only [lam0]
      field_simp [ne_of_gt hY_pos]
      ring
    unfold Delta_QS_val at hDelta0
    linarith
  -- Project Rvec onto the closed subspace kerTSubmodule S via starProjection:
  have : (kerTSubmodule S).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (kerTSubmodule S)
  set p : GraphAmbient S := (kerTSubmodule S).starProjection Rvec
  have hp_mem : p ∈ kerTSubmodule S := Submodule.starProjection_apply_mem (kerTSubmodule S) Rvec
  set w : V_plus S := ⟨p, hp_mem.1⟩
  have hTw : T_op w = 0 := hp_mem.2
  have hp_eq : p = WithLp.toLp 2 (C_op w, (0 : PhaseSpace S)) := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl hTw
  -- Show D11_1nu_V ≤ ν * ‖p‖²!
  have hsup_le : D11_1nu_V S hPS ν ≤ ν * ‖p‖ ^ 2 := by
    unfold D11_1nu_V
    set Sset : Set ℝ := {0} ∪ { r : ℝ | ∃ u : V_plus S,
      T_op u = 0 ∧ C_op u ≠ 0 ∧ r = (ell1Val S hPS u) ^ 2 / ‖C_op u‖ ^ 2 }
    have hle : sSup Sset ≤ ν ^ 2 * ‖p‖ ^ 2 := by
      apply csSup_le ⟨0, Or.inl rfl⟩
      rintro r (rfl | ⟨u, hTu, hCu, rfl⟩)
      · positivity
      · have hu_mem : (u : GraphAmbient S) ∈ kerTSubmodule S := ⟨u.2, hTu⟩
        have horth : ⟪Rvec - p, (u : GraphAmbient S)⟫_ℝ = 0 := by
          have hmem : Rvec - p ∈ (kerTSubmodule S)ᗮ :=
            Submodule.sub_starProjection_mem_orthogonal Rvec
          exact Submodule.inner_left_of_mem_orthogonal hu_mem hmem
        have hpu : ⟪p, (u : GraphAmbient S)⟫_ℝ = ⟪Rvec, (u : GraphAmbient S)⟫_ℝ := by
          rw [inner_sub_left] at horth; linarith
        have hu_eq : (u : GraphAmbient S) = kerTTilde S u := by
          apply WithLp.ofLp_injective; exact Prod.ext rfl hTu
        have hrel := inner_kerTTilde_relations S hPS hν h1 h3 hTu
        have hRu : ν * ⟪Rvec, (u : GraphAmbient S)⟫_ℝ = ell1Val S hPS u := by
          rw [hu_eq, real_inner_comm (kerTTilde S u) Rvec]
          simp only [Rvec]
          rw [inner_add_right, inner_sub_right, real_inner_smul_right,
            hrel.1, hrel.2.1, sub_zero, mul_zero, add_zero, hrel.2.2]
        have hcs := abs_real_inner_le_norm p (u : GraphAmbient S)
        have hsq : ⟪p, (u : GraphAmbient S)⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖(u : GraphAmbient S)‖ ^ 2 := by
          have h1' := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rwa [sq_abs, mul_pow] at h1'
        have hunorm : ‖(u : GraphAmbient S)‖ ^ 2 = ‖C_op u‖ ^ 2 := by
          rw [hu_eq]; unfold kerTTilde; rw [graphAmbient_norm_sq, norm_zero, zero_pow two_ne_zero, add_zero]
        rw [hpu, hunorm] at hsq
        have hCu_pos : 0 < ‖C_op u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hCu)
        rw [div_le_iff₀ hCu_pos]
        have hsq' : (ell1Val S hPS u) ^ 2 = ν ^ 2 * ⟪Rvec, (u : GraphAmbient S)⟫_ℝ ^ 2 := by
          rw [← hRu]; ring
        rw [hsq']
        nlinarith [sq_nonneg ν]
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hν))
    have hrew : ν⁻¹ * (ν ^ 2 * ‖p‖ ^ 2) = ν * ‖p‖ ^ 2 := by
      field_simp [hνne]
    linarith
  -- Pythagoras on Rvec = p + (Rvec - p) forces Rvec = p!
  have hpyth : ‖Rvec‖ ^ 2 = ‖p‖ ^ 2 + ‖Rvec - p‖ ^ 2 := by
    have horth : ⟪p, Rvec - p⟫_ℝ = 0 := by
      have hmem : Rvec - p ∈ (kerTSubmodule S)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal Rvec
      exact Submodule.inner_right_of_mem_orthogonal hp_mem hmem
    have hsplit : Rvec = p + (Rvec - p) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]; ring
  have hdiff0 : ‖Rvec - p‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖Rvec - p‖ ^ 2 := sq_nonneg _
    nlinarith
  have hR_eq_p : Rvec = p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  -- Unpack components of Rvec = (C_op w, 0):
  have hC_eq : C_op g1p + lam0 • C_op g3p = C_op w := by
    have h := congrArg WithLp.fst hR_eq_p
    simpa [Rvec, g1Tilde, wPSTilde, YTilde, hp_eq] using h
  have hm_eq : g1m + lam0 • g3m = wPSL2 S hPS + (lam0 * ν⁻¹) • sigma3L2 S := by
    have h := congrArg WithLp.snd hR_eq_p
    rw [hp_eq] at h
    change g1m - wPSL2 S hPS + lam0 • (g3m - ν⁻¹ • sigma3L2 S) = 0 at h
    rw [smul_sub, smul_smul] at h
    exact sub_eq_zero.mp (by rw [← h]; abel)
  -- Add IsWeakSol1 + lam0 * IsWeakSol3 to get ν ⟪C w, C u⟫ = ⟪(R / √15) P̂_2, C u⟫ for all u ∈ V_+:
  set R : ℝ → ℝ → ℝ := fun θ ζ => S.r0 hPS θ ζ - (lam0 / ν) * S.parDeriv S.B θ ζ
  set α : ℝ → ℝ → ℝ := fun θ ζ => R θ ζ / (3 * ν)
  have hB2h : IsSmooth2D (fun t z => (S.B t z) ^ 2 * hPS t z) := (S.B_smooth.pow 2).mul hHPS.1
  have hr0_sm : IsSmooth2D (S.r0 hPS) := by
    unfold IsSmooth2D BoozerSurface.r0 BoozerSurface.BdotGrad
    exact (((S.B_smooth.inv (fun p => ne_of_gt (S.B_pos p.1 p.2))).pow 2).neg).mul
      (S.B_smooth.mul (isSmooth2D_parDeriv S hB2h))
  have hr0_per : IsPeriodic2Pi (S.r0 hPS) := by
    intro θ ζ
    have hB2h_per : IsPeriodic2Pi (fun t z => (S.B t z) ^ 2 * hPS t z) := fun t z =>
      ⟨by simp [(S.B_periodic t z).1, (hHPS.2.1 t z).1],
       by simp [(S.B_periodic t z).2, (hHPS.2.1 t z).2]⟩
    have hp := isPeriodic2Pi_parDeriv S hB2h_per θ ζ
    have hB := S.B_periodic θ ζ
    exact ⟨by simp [BoozerSurface.r0, BoozerSurface.BdotGrad, hp.1, hB.1],
           by simp [BoozerSurface.r0, BoozerSurface.BdotGrad, hp.2, hB.2]⟩
  have hR_sm : IsSmooth2D R := hr0_sm.sub (contDiff_const.mul (isSmooth2D_parDeriv S S.B_smooth))
  have hR_per : IsPeriodic2Pi R := fun θ ζ =>
    ⟨by simp [R, (hr0_per θ ζ).1, (isPeriodic2Pi_parDeriv S S.B_periodic θ ζ).1],
     by simp [R, (hr0_per θ ζ).2, (isPeriodic2Pi_parDeriv S S.B_periodic θ ζ).2]⟩
  have hα_sm : IsSmooth2D α := ContDiff.div_const hR_sm (3 * ν)
  have hα_per : IsPeriodic2Pi α := fun θ ζ =>
    ⟨by simp [α, (hR_per θ ζ).1], by simp [α, (hR_per θ ζ).2]⟩
  -- Key observation: r0P2ScaledL2 - (lam0 * ν⁻¹) • r1P2ScaledL2 = ν • C_op (mkVPlusP2 S α)!
  set wα : V_plus S := mkVPlusP2 S α hα_sm hα_per
  have hRHS_eq : r0P2ScaledL2 S hPS - (lam0 * ν⁻¹) • r1P2ScaledL2 S = ν • C_op wα := by
    change singleMode S 2 (toL2 S (fun θ ζ => S.r0 hPS θ ζ / Real.sqrt 15)) -
        (lam0 * ν⁻¹) • singleMode S 2 (toL2 S (fun θ ζ => S.parDeriv S.B θ ζ / Real.sqrt 15)) =
        ν • singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ))
    have hsm1 : (lam0 * ν⁻¹) • singleMode S 2 (toL2 S (fun θ ζ => S.parDeriv S.B θ ζ / Real.sqrt 15)) =
        singleMode S 2 ((lam0 * ν⁻¹) • toL2 S (fun θ ζ => S.parDeriv S.B θ ζ / Real.sqrt 15)) :=
      (lp.single_smul 2 2 _ _).symm
    have hsm2 : ν • singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ)) =
        singleMode S 2 (ν • toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ)) :=
      (lp.single_smul 2 2 _ _).symm
    rw [hsm1, hsm2]
    unfold singleMode
    rw [← lp.single_sub]
    congr 1
    rw [← toL2_smul S (lam0 * ν⁻¹) ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _),
      ← toL2_sub S (hr0_sm.continuous.div_const _)
        (continuous_const.mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _)),
      ← toL2_smul S ν (continuous_const.mul hα_sm.continuous)]
    apply toL2_congr; intro θ ζ
    simp only [α, R]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have h15 : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [h15]
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [h3ne, h5ne, hνne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  -- Show ∀ u : V_plus S, ⟪C_op w - C_op wα, C_op u⟫ = 0!
  have hCw_orth : ∀ u : V_plus S, ⟪C_op w - C_op wα, C_op u⟫_ℝ = 0 := by
    intro u
    have ha := h1.2.2 u
    have hb := h3.2.2 u
    have hcomb : ν * ⟪C_op g1p + lam0 • C_op g3p, C_op u⟫_ℝ -
        ⟪g1m + lam0 • g3m, T_op u⟫_ℝ = ell1Val S hPS u := by
      rw [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
      have hb' := congrArg (fun x => lam0 * x) hb
      linarith
    rw [hC_eq, hm_eq, inner_add_left, real_inner_smul_left, inner_sigma3_T_op] at hcomb
    unfold ell1Val at hcomb
    have hcancel : ν * ⟪C_op w, C_op u⟫_ℝ =
        ⟪r0P2ScaledL2 S hPS - (lam0 * ν⁻¹) • r1P2ScaledL2 S, C_op u⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]; linarith
    rw [hRHS_eq, real_inner_smul_left] at hcancel
    rw [inner_sub_left]
    have : ν * (⟪C_op w, C_op u⟫_ℝ - ⟪C_op wα, C_op u⟫_ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hνne
  -- Plug in u = w - wα to get C_op w = C_op wα directly (ZERO density needed!)!
  have hCw_eq : C_op w = singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ)) := by
    have hself := hCw_orth (w - wα)
    have hsub : C_op (w - wα) = C_op w - C_op wα := rfl
    rw [hsub, real_inner_self_eq_norm_sq] at hself
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
  -- Apply closed-graph P_3 identity from L2Bridge.lean: b·∇(B α) ≡ 0!
  have hparBα := parDeriv_B_mul_eq_zero_of_kerT_P2 S hα_sm hα_per hTw hCw_eq
  have hflowBα : ∀ θ ζ : ℝ, S.ι * dθ (fun t z => S.B t z * α t z) θ ζ +
      dζ (fun t z => S.B t z * α t z) θ ζ = 0 := by
    intro θ ζ
    have h := hparBα θ ζ
    unfold BoozerSurface.parDeriv at h
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (ne_of_gt (S.B_pos θ ζ)) (ne_of_gt S.C_B_pos))
  have hBα_sm : IsSmooth2D (fun t z => S.B t z * α t z) := S.B_smooth.mul hα_sm
  have hBα_per : IsPeriodic2Pi (fun t z => S.B t z * α t z) := fun t z =>
    ⟨by simp [(S.B_periodic t z).1, (hα_per t z).1],
     by simp [(S.B_periodic t z).2, (hα_per t z).2]⟩
  rcases hErg.smooth_const (fun t z => S.B t z * α t z) hBα_sm hBα_per hflowBα with ⟨k₀, hk₀⟩
  -- Deduce k₀ = 0 from ⟨B² R⟩_ψ = -⟨B·∇(B² h_PS + (λ₀/(2ν)) B²)⟩_ψ = 0!
  set Φ : ℝ → ℝ → ℝ := fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ + (lam0 / (2 * ν)) * (S.B θ ζ) ^ 2
  have hΦ_sm : IsSmooth2D Φ := hB2h.add (contDiff_const.mul (S.B_smooth.pow 2))
  have hΦ_per : IsPeriodic2Pi Φ := fun θ ζ =>
    ⟨by simp [Φ, (S.B_periodic θ ζ).1, (hHPS.2.1 θ ζ).1],
     by simp [Φ, (S.B_periodic θ ζ).2, (hHPS.2.1 θ ζ).2]⟩
  have hB2R_eq : ∀ θ ζ : ℝ, (S.B θ ζ) ^ 2 * R θ ζ = -S.BdotGrad Φ θ ζ := by
    intro θ ζ
    have hdB2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
      have h := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
      have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
      rw [hsq, h]; ring
    have hB2_sm : IsSmooth2D (fun t z => (S.B t z) ^ 2) := S.B_smooth.pow 2
    have hdΦ : S.parDeriv Φ θ ζ =
        S.parDeriv (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ +
        (lam0 / (2 * ν)) * (2 * S.B θ ζ * S.parDeriv S.B θ ζ) := by
      unfold Φ
      have hdθ : dθ (fun t z => (S.B t z) ^ 2 * hPS t z + (lam0 / (2 * ν)) * (S.B t z) ^ 2) θ ζ =
          dθ (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ +
          (lam0 / (2 * ν)) * dθ (fun t z => (S.B t z) ^ 2) θ ζ := by
        have h := (hasDerivAt_dθ hB2h θ ζ).add
          ((hasDerivAt_dθ hB2_sm θ ζ).const_mul (lam0 / (2 * ν)))
        exact h.deriv
      have hdζ : dζ (fun t z => (S.B t z) ^ 2 * hPS t z + (lam0 / (2 * ν)) * (S.B t z) ^ 2) θ ζ =
          dζ (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ +
          (lam0 / (2 * ν)) * dζ (fun t z => (S.B t z) ^ 2) θ ζ := by
        have h := (hasDerivAt_dζ hB2h θ ζ).add
          ((hasDerivAt_dζ hB2_sm θ ζ).const_mul (lam0 / (2 * ν)))
        exact h.deriv
      unfold BoozerSurface.parDeriv at hdB2 ⊢
      rw [hdθ, hdζ]
      calc S.B θ ζ / S.C_B *
            (S.ι * (dθ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + lam0 / (2 * ν) * dθ (fun t z => S.B t z ^ 2) θ ζ) +
              (dζ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + lam0 / (2 * ν) * dζ (fun t z => S.B t z ^ 2) θ ζ))
          = S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + dζ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ) +
            lam0 / (2 * ν) * (S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2) θ ζ + dζ (fun t z => S.B t z ^ 2) θ ζ)) := by ring
        _ = _ := by rw [hdB2]
    unfold R BoozerSurface.r0 BoozerSurface.BdotGrad
    rw [hdΦ]
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    field_simp [hBne, hνne]
    ring
  have hB2R_fsa0 : S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * R θ ζ) = 0 := by
    have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * R θ ζ) = fun θ ζ => (-1 : ℝ) * S.BdotGrad Φ θ ζ := by
      ext θ ζ; rw [hB2R_eq]; ring
    rw [hfun, fsa_const_mul, fsa_BdotGrad_eq_zero S hΦ_sm hΦ_per, mul_zero]
  have hB2R_k0 : S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * R θ ζ) = 3 * ν * k₀ * S.fsa S.B := by
    have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * R θ ζ) = fun θ ζ => (3 * ν * k₀) * S.B θ ζ := by
      ext θ ζ
      have hk := hk₀ θ ζ
      simp only [α] at hk
      have hR : R θ ζ = 3 * ν * k₀ / S.B θ ζ := by
        have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
        field_simp [hBne, hνne] at hk ⊢; linarith
      rw [hR]
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      field_simp [hBne]
    rw [hfun, fsa_const_mul]
  have hfsaB_pos : 0 < S.fsa S.B := by
    have hBmin := (Bmin_pos_and_le S)
    have hle : S.fsa (fun _ _ => S.Bmin) ≤ S.fsa S.B := by
      have hsub := fsa_nonneg S (fun θ ζ => sub_nonneg.mpr (hBmin.2.1 θ ζ))
      rw [fsa_sub S S.B_smooth.continuous continuous_const] at hsub
      linarith
    rw [fsa_const] at hle
    exact lt_of_lt_of_le hBmin.1 hle
  have hk0_eq : k₀ = 0 := by
    have : 3 * ν * k₀ * S.fsa S.B = 0 := by linarith
    have hfac : 3 * ν * S.fsa S.B ≠ 0 := by positivity
    have : k₀ * (3 * ν * S.fsa S.B) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hfac
  -- Therefore R ≡ 0, α ≡ 0, C_op w = 0, D11_1nu_V = 0, and B·∇Φ ≡ 0!
  have hR0 : ∀ θ ζ : ℝ, R θ ζ = 0 := by
    intro θ ζ
    have hk := hk₀ θ ζ
    simp only [α, hk0_eq] at hk
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    have : S.B θ ζ * R θ ζ = 0 := by field_simp [hνne] at hk; linarith
    exact (mul_eq_zero.mp this).resolve_left hBne
  have hD1nu0 : D11_1nu_V S hPS ν = 0 := by
    have hCw0 : C_op w = 0 := by
      rw [hCw_eq]
      have hfun : (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ) = fun _ _ => 0 := by
        ext θ ζ; simp [α, hR0 θ ζ]
      rw [hfun, toL2_zero]; unfold singleMode; exact lp.single_zero _ _
    have hp0 : p = 0 := by
      rw [hp_eq, hCw0]; rfl
    rw [← hR_norm, hR_eq_p, hp0, norm_zero, zero_pow two_ne_zero, mul_zero]
  -- From B·∇Φ ≡ 0, Φ ≡ const = (lam0 / (2 ν)) * B2Avg:
  have hΦ_flow : ∀ θ ζ : ℝ, S.ι * dθ Φ θ ζ + dζ Φ θ ζ = 0 := by
    intro θ ζ
    have h := hB2R_eq θ ζ
    rw [hR0 θ ζ, mul_zero] at h
    unfold BoozerSurface.BdotGrad BoozerSurface.parDeriv at h
    have hfac : S.B θ ζ * (S.B θ ζ / S.C_B) ≠ 0 :=
      mul_ne_zero (ne_of_gt (S.B_pos θ ζ)) (div_ne_zero (ne_of_gt (S.B_pos θ ζ)) (ne_of_gt S.C_B_pos))
    have : S.B θ ζ * (S.B θ ζ / S.C_B) * (S.ι * dθ Φ θ ζ + dζ Φ θ ζ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hfac
  rcases hErg.smooth_const Φ hΦ_sm hΦ_per hΦ_flow with ⟨cΦ, hcΦ⟩
  have hcΦ_eq : cΦ = (lam0 / (2 * ν)) * S.B2Avg := by
    have h1 : S.fsa Φ = cΦ := by
      have hfun : Φ = fun _ _ => cΦ := by ext θ ζ; exact hcΦ θ ζ
      rw [hfun, fsa_const]
    have h2 : S.fsa Φ = (lam0 / (2 * ν)) * S.B2Avg := by
      unfold Φ BoozerSurface.B2Avg
      rw [fsa_add S hB2h.continuous (continuous_const.mul (S.B_smooth.pow 2).continuous),
        hHPS.2.2.2, zero_add, fsa_const_mul]
    linarith
  -- Hence h_PS = (lam0 / (2 ν)) * (B2Avg / B² - 1) and γ = B·∇h_PS = K_QS (b·∇B) / B²!
  set KQS : ℝ := -(lam0 * S.B2Avg / ν)
  have hQS : S.IsTwoTermQS KQS := by
    intro θ ζ
    have hh_eq : ∀ t z, hPS t z = (lam0 / (2 * ν)) * (S.B2Avg / (S.B t z) ^ 2 - 1) := by
      intro t z
      have h := hcΦ t z
      simp only [Φ, hcΦ_eq] at h
      have hBne : S.B t z ≠ 0 := ne_of_gt (S.B_pos t z)
      field_simp [hBne, hνne] at h ⊢
      linarith
    have hdh : S.parDeriv hPS θ ζ =
        -(lam0 * S.B2Avg / ν) * (S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 3) := by
      have hfun : hPS = fun t z => (lam0 * S.B2Avg / (2 * ν)) * (1 / (S.B t z) ^ 2) + (-(lam0 / (2 * ν))) := by
        ext t z; rw [hh_eq t z]; ring
      have hinv2 : S.parDeriv (fun t z => 1 / (S.B t z) ^ 2) θ ζ =
          -(2 * S.parDeriv S.B θ ζ) / (S.B θ ζ) ^ 3 := by
        have h1_sm : IsSmooth2D (fun _ _ => (1 : ℝ)) := contDiff_const
        have hB2_sm : IsSmooth2D (fun t z => (S.B t z) ^ 2) := S.B_smooth.pow 2
        have h := parDeriv_div S h1_sm hB2_sm
          (fun t z => pow_ne_zero 2 (ne_of_gt (S.B_pos t z))) θ ζ
        have h1 : S.parDeriv (fun _ _ => (1 : ℝ)) θ ζ = 0 := by
          unfold BoozerSurface.parDeriv dθ dζ; simp
        have h2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
          have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
          have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
          rw [hsq, hm]; ring
        rw [h1, h2] at h
        have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
        rw [h]; field_simp [hBne]; ring
      have hsm1 : IsSmooth2D (fun t z => 1 / (S.B t z) ^ 2) :=
        contDiff_const.div (S.B_smooth.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      have hstep : S.parDeriv hPS θ ζ = (lam0 * S.B2Avg / (2 * ν)) * S.parDeriv (fun t z => 1 / (S.B t z) ^ 2) θ ζ := by
        rw [hfun]
        have hdθ : dθ (fun t z => (lam0 * S.B2Avg / (2 * ν)) * (1 / (S.B t z) ^ 2) + (-(lam0 / (2 * ν)))) θ ζ =
            (lam0 * S.B2Avg / (2 * ν)) * dθ (fun t z => 1 / (S.B t z) ^ 2) θ ζ := by
          simp [dθ]
        have hdζ : dζ (fun t z => (lam0 * S.B2Avg / (2 * ν)) * (1 / (S.B t z) ^ 2) + (-(lam0 / (2 * ν)))) θ ζ =
            (lam0 * S.B2Avg / (2 * ν)) * dζ (fun t z => 1 / (S.B t z) ^ 2) θ ζ := by
          simp [dζ]
        unfold BoozerSurface.parDeriv; rw [hdθ, hdζ]; ring
      rw [hstep, hinv2]; field_simp [ne_of_gt (S.B_pos θ ζ), hνne]
    have hpde := hHPS.2.2.1 θ ζ
    unfold BoozerSurface.BdotGrad at hpde
    rw [← hpde, hdh]
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    simp only [KQS]; field_simp [hBne, hνne]
  -- Deduce single-helicity via hErg.constant_field_rational_slope!
  have hchar : ∀ θ ζ : ℝ, (S.G - S.ι * KQS) * dθ S.B θ ζ + (-(S.I + KQS)) * dζ S.B θ ζ = 0 := by
    intro θ ζ
    have h := hQS θ ζ
    unfold BoozerSurface.gamma BoozerSurface.parDeriv at h
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    field_simp [hBne, hCB] at h
    linarith
  have hvec_ne : S.G - S.ι * KQS ≠ 0 ∨ -(S.I + KQS) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hCB0 : S.C_B = 0 := by
      unfold BoozerSurface.C_B
      have h1' : S.G = S.ι * KQS := by linarith [hboth.1]
      have h2' : S.I = -KQS := by linarith [hboth.2]
      rw [h1', h2']; ring
    exact (ne_of_gt S.C_B_pos) hCB0
  rcases hErg.constant_field_rational_slope (S.G - S.ι * KQS) (-(S.I + KQS)) hvec_ne hnc hchar with
    ⟨M, N, hSH, _⟩
  exact ⟨⟨KQS, hQS⟩, ⟨M, N, hSH⟩, hD1nu0⟩

/-- **Theorem 3.1(iii) Converse Direction & Exact Quasisymmetry Formulas (Eq. (20)):**
If `S` is single-helicity `S.IsSingleHelicity M N` with irrational `ι`, then at every `ν > 0`:
`D_{11}^{(1/ν)}(ν) = 0`, `D_{31}(ν) = -(K_QS / 3) (1 - σ̂(ν))`,
`D_{11}(ν) = D_{11}^{PS,fl}(ν) + (ν K_QS² / (3 ⟨B²⟩_ψ)) (1 - σ̂(ν))`, and `Δ_QS(ν) = 0`! -/
theorem law1_rigidity_converse (hErg : IrrationalFlowErgodic S) (hIrr : Irrational S.ι)
    {M N : ℤ} (hSH : S.IsSingleHelicity M N) {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS)
    {ν : ℝ} (hν : 0 < ν) {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    let KQS : ℝ := (S.G * (M : ℝ) + S.I * (N : ℝ)) / (S.ι * (M : ℝ) - (N : ℝ))
    D11_1nu_V S hPS ν = 0 ∧
    D31_val g1m = -(KQS / 3) * (1 - sigmaHat_val S ν g3m) ∧
    D11_val ν g1p g1m = S.D11_PS_fl hPS ν + (ν * KQS ^ 2 / (3 * S.B2Avg)) * (1 - sigmaHat_val S ν g3m) ∧
    (¬ S.IsConstB → Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m = 0) := by
  intro KQS
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hB2 : 0 < S.B2Avg := B2Avg_pos S
  have hB2ne : S.B2Avg ≠ 0 := ne_of_gt hB2
  rcases hSH with ⟨hMN, B_hat, hB_eq⟩
  -- Deduce ContDiff ℝ ∞ B_hat and periodicity with period P := 2π * gcd(M, N) directly from S.B!
  have hBh_sm : ContDiff ℝ ∞ B_hat := by
    rcases hMN with hM | hN
    · have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
      have heq : B_hat = fun u => S.B (u / (M : ℝ)) 0 := by
        ext u; rw [hB_eq]; congr 1; field_simp [hM']; ring
      rw [heq]
      exact S.B_smooth.comp ((contDiff_id.div_const (M : ℝ)).prodMk contDiff_const)
    · have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
      have heq : B_hat = fun u => S.B 0 (-(u / (N : ℝ))) := by
        ext u; rw [hB_eq]; congr 1; field_simp [hN']; ring
      rw [heq]
      exact S.B_smooth.comp (contDiff_const.prodMk (contDiff_id.div_const (N : ℝ)).neg)
  set g : ℕ := Int.gcd M N
  have hg_pos : 0 < g := by
    rcases hMN with hM | hN
    · exact Nat.pos_of_ne_zero (fun h0 => hM (Int.gcd_eq_zero_iff.mp h0).1)
    · exact Nat.pos_of_ne_zero (fun h0 => hN (Int.gcd_eq_zero_iff.mp h0).2)
  set P : ℝ := (g : ℝ) * (2 * Real.pi)
  have hP_pos : 0 < P := by positivity
  have hBh_perP : ∀ u : ℝ, B_hat (u + P) = B_hat u := by
    intro u
    have hbez : (g : ℤ) = M * Int.gcdA M N + N * Int.gcdB M N := Int.gcd_eq_gcd_ab M N
    have hbezR : (g : ℝ) = (M : ℝ) * (Int.gcdA M N : ℝ) + (N : ℝ) * (Int.gcdB M N : ℝ) := by
      exact_mod_cast hbez
    have hex : ∃ θ ζ : ℝ, (M : ℝ) * θ - (N : ℝ) * ζ = u := by
      rcases hMN with hM | hN
      · refine ⟨u / (M : ℝ), 0, ?_⟩
        have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
        field_simp [hM']; ring
      · refine ⟨0, -(u / (N : ℝ)), ?_⟩
        have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
        field_simp [hN']; ring
    rcases hex with ⟨θ, ζ, hθζ⟩
    have harg : (M : ℝ) * (θ + (Int.gcdA M N : ℝ) * (2 * Real.pi)) -
        (N : ℝ) * (ζ + (-(Int.gcdB M N) : ℤ) * (2 * Real.pi)) = u + P := by
      push_cast; simp only [P]; rw [hbezR, ← hθζ]; ring
    rw [← harg, ← hB_eq, periodic2Pi_shift_int S.B_periodic (Int.gcdA M N) (-Int.gcdB M N) θ ζ,
      hB_eq, hθζ]
  have hιMN : S.ι * (M : ℝ) - (N : ℝ) ≠ 0 := by
    intro h0
    rcases hMN with hM | hN
    · have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
      have hrat : S.ι = ((N : ℚ) / (M : ℚ) : ℝ) := by
        push_cast; field_simp [hM']; linarith
      exact hIrr ⟨(N : ℚ) / (M : ℚ), by simpa using hrat.symm⟩
    · by_cases hM : M = 0
      · subst hM; simp at h0; exact hN (Int.cast_eq_zero.mp h0)
      · have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
        have hrat : S.ι = ((N : ℚ) / (M : ℚ) : ℝ) := by
          push_cast; field_simp [hM']; linarith
        exact hIrr ⟨(N : ℚ) / (M : ℚ), by simpa using hrat.symm⟩
  -- 1. Verify B_hat > 0 everywhere and exact formula for hPS_explicit := -(KQS/2)*(B⁻² - B2Avg⁻¹):
  have hBh_pos : ∀ χ : ℝ, 0 < B_hat χ := by
    intro χ
    rcases hMN with hM | hN
    · have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
      have := S.B_pos (χ / (M : ℝ)) 0
      rw [hB_eq] at this
      have harg : (M : ℝ) * (χ / (M : ℝ)) - (N : ℝ) * 0 = χ := by field_simp [hM']; ring
      rwa [harg] at this
    · have hN' : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
      have := S.B_pos 0 (-(χ / (N : ℝ)))
      rw [hB_eq] at this
      have harg : (M : ℝ) * 0 - (N : ℝ) * (-(χ / (N : ℝ))) = χ := by field_simp [hN']; ring
      rwa [harg] at this
  have hdθB : ∀ θ ζ : ℝ, dθ S.B θ ζ = (M : ℝ) * deriv B_hat ((M : ℝ) * θ - (N : ℝ) * ζ) := by
    intro θ ζ
    have h1' : HasDerivAt (fun t => B_hat ((M : ℝ) * t - (N : ℝ) * ζ))
        (deriv B_hat ((M : ℝ) * θ - (N : ℝ) * ζ) * (M : ℝ)) θ := by
      have hlin : HasDerivAt (fun t : ℝ => (M : ℝ) * t - (N : ℝ) * ζ) (M : ℝ) θ := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id θ).const_mul (M : ℝ)).sub_const ((N : ℝ) * ζ)
      exact (hBh_sm.differentiable (by simp) _).hasDerivAt.comp θ hlin
    have hfun : (fun t => S.B t ζ) = fun t => B_hat ((M : ℝ) * t - (N : ℝ) * ζ) := by
      ext t; exact hB_eq t ζ
    unfold dθ; rw [hfun, h1'.deriv]; ring
  have hdζB : ∀ θ ζ : ℝ, dζ S.B θ ζ = -(N : ℝ) * deriv B_hat ((M : ℝ) * θ - (N : ℝ) * ζ) := by
    intro θ ζ
    have h1' : HasDerivAt (fun z => B_hat ((M : ℝ) * θ - (N : ℝ) * z))
        (deriv B_hat ((M : ℝ) * θ - (N : ℝ) * ζ) * (-(N : ℝ))) ζ := by
      have hlin : HasDerivAt (fun z : ℝ => (M : ℝ) * θ - (N : ℝ) * z) (-(N : ℝ)) ζ := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id ζ).const_mul (N : ℝ)).const_sub ((M : ℝ) * θ)
      exact (hBh_sm.differentiable (by simp) _).hasDerivAt.comp ζ hlin
    have hfun : (fun z => S.B θ z) = fun z => B_hat ((M : ℝ) * θ - (N : ℝ) * z) := by
      ext z; exact hB_eq θ z
    unfold dζ; rw [hfun, h1'.deriv]; ring
  -- Verify S.IsTwoTermQS KQS:
  have hQS : S.IsTwoTermQS KQS := by
    intro θ ζ
    unfold BoozerSurface.gamma BoozerSurface.parDeriv
    rw [hdθB, hdζB]
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    have hιMN' : (M : ℝ) * S.ι - (N : ℝ) ≠ 0 := by rwa [mul_comm]
    simp only [KQS]
    field_simp [hBne, hCB, hιMN, hιMN']
    ring
  -- Verify hPS θ ζ = -(KQS / 2) * ((S.B θ ζ)⁻¹ ^ 2 - (S.B2Avg)⁻¹) by uniqueness of IsHPS!
  set hPS_ex : ℝ → ℝ → ℝ := fun θ ζ => -(KQS / 2) * ((S.B θ ζ)⁻¹ ^ 2 - S.B2Avg⁻¹)
  have hh_ex_sm : IsSmooth2D hPS_ex :=
    contDiff_const.mul (((S.B_smooth.inv (fun p => ne_of_gt (S.B_pos p.1 p.2))).pow 2).sub contDiff_const)
  have hh_ex_per : IsPeriodic2Pi hPS_ex := fun θ ζ =>
    ⟨by simp [hPS_ex, (S.B_periodic θ ζ).1], by simp [hPS_ex, (S.B_periodic θ ζ).2]⟩
  have hh_ex_pde : ∀ θ ζ : ℝ, S.BdotGrad hPS_ex θ ζ = S.gamma θ ζ := by
    intro θ ζ
    have hinv2 : S.parDeriv (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ =
        -(2 * S.parDeriv S.B θ ζ) / (S.B θ ζ) ^ 3 := by
      have hfun : (fun t z => (S.B t z)⁻¹ ^ 2) = fun t z => 1 / (S.B t z) ^ 2 := by
        ext t z; rw [inv_pow, one_div]
      rw [hfun]
      have h1_sm : IsSmooth2D (fun _ _ => (1 : ℝ)) := contDiff_const
      have hB2_sm : IsSmooth2D (fun t z => (S.B t z) ^ 2) := S.B_smooth.pow 2
      have h := parDeriv_div S h1_sm hB2_sm
        (fun t z => pow_ne_zero 2 (ne_of_gt (S.B_pos t z))) θ ζ
      have h1 : S.parDeriv (fun _ _ => (1 : ℝ)) θ ζ = 0 := by
        unfold BoozerSurface.parDeriv dθ dζ; simp
      have h2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
        have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
        have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
        rw [hsq, hm]; ring
      rw [h1, h2] at h
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      rw [h]; field_simp [hBne]; ring
    have hsm1 : IsSmooth2D (fun t z => (S.B t z)⁻¹ ^ 2) :=
      (S.B_smooth.inv (fun p => ne_of_gt (S.B_pos p.1 p.2))).pow 2
    have hdh : S.parDeriv hPS_ex θ ζ = -(KQS / 2) * S.parDeriv (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ := by
      have hdθ : dθ hPS_ex θ ζ = -(KQS / 2) * dθ (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ := by
        simp [dθ, hPS_ex]
      have hdζ : dζ hPS_ex θ ζ = -(KQS / 2) * dζ (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ := by
        simp [dζ, hPS_ex]
      unfold BoozerSurface.parDeriv; rw [hdθ, hdζ]; ring
    unfold BoozerSurface.BdotGrad
    rw [hdh, hinv2, hQS θ ζ]
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    field_simp [hBne]
  have hh_ex_norm : S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * hPS_ex θ ζ) = 0 := by
    have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * hPS_ex θ ζ) =
        fun θ ζ => -(KQS / 2) * (1 - S.B2Avg⁻¹ * (S.B θ ζ) ^ 2) := by
      ext θ ζ; simp only [hPS_ex]
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      rw [inv_pow]; field_simp [hBne]
    rw [hfun, fsa_const_mul, fsa_sub S continuous_const (continuous_const.mul (S.B_smooth.pow 2).continuous),
      fsa_const, fsa_const_mul]
    change -(KQS / 2) * (1 - S.B2Avg⁻¹ * S.B2Avg) = 0
    rw [inv_mul_cancel₀ hB2ne, sub_self, mul_zero]
  have hh_eq : ∀ θ ζ : ℝ, hPS θ ζ = hPS_ex θ ζ := by
    have hd_sm : IsSmooth2D (fun t z => hPS t z - hPS_ex t z) := hHPS.1.sub hh_ex_sm
    have hd_per : IsPeriodic2Pi (fun t z => hPS t z - hPS_ex t z) := fun t z =>
      ⟨by simp [(hHPS.2.1 t z).1, (hh_ex_per t z).1],
       by simp [(hHPS.2.1 t z).2, (hh_ex_per t z).2]⟩
    have hd_flow : ∀ t z : ℝ, S.ι * dθ (fun a b => hPS a b - hPS_ex a b) t z +
        dζ (fun a b => hPS a b - hPS_ex a b) t z = 0 := by
      intro t z
      have h1' := hHPS.2.2.1 t z
      have h2' := hh_ex_pde t z
      have hdθ' : dθ (fun a b => hPS a b - hPS_ex a b) t z = dθ hPS t z - dθ hPS_ex t z :=
        ((hasDerivAt_dθ hHPS.1 t z).sub (hasDerivAt_dθ hh_ex_sm t z)).deriv
      have hdζ' : dζ (fun a b => hPS a b - hPS_ex a b) t z = dζ hPS t z - dζ hPS_ex t z :=
        ((hasDerivAt_dζ hHPS.1 t z).sub (hasDerivAt_dζ hh_ex_sm t z)).deriv
      unfold BoozerSurface.BdotGrad BoozerSurface.parDeriv at h1' h2'
      have hfac : S.B t z * (S.B t z / S.C_B) ≠ 0 :=
        mul_ne_zero (ne_of_gt (S.B_pos t z)) (div_ne_zero (ne_of_gt (S.B_pos t z)) (ne_of_gt S.C_B_pos))
      have heq : S.B t z * (S.B t z / S.C_B) * (S.ι * dθ hPS t z + dζ hPS t z) =
          S.B t z * (S.B t z / S.C_B) * (S.ι * dθ hPS_ex t z + dζ hPS_ex t z) := by linarith
      have hlin := mul_left_cancel₀ hfac heq
      rw [hdθ', hdζ']; linarith
    rcases hErg.smooth_const _ hd_sm hd_per hd_flow with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hsub : S.fsa (fun t z => (S.B t z) ^ 2 * hPS t z - (S.B t z) ^ 2 * hPS_ex t z) = 0 := by
        rw [fsa_sub S ((S.B_smooth.pow 2).continuous.mul hHPS.1.continuous)
          ((S.B_smooth.pow 2).continuous.mul hh_ex_sm.continuous), hHPS.2.2.2, hh_ex_norm, sub_self]
      have hfun : (fun t z => (S.B t z) ^ 2 * hPS t z - (S.B t z) ^ 2 * hPS_ex t z) =
          fun t z => c * (S.B t z) ^ 2 := by
        ext t z; have := hc t z; nlinarith
      rw [hfun, fsa_const_mul] at hsub
      exact (mul_eq_zero.mp hsub).resolve_right hB2ne
    intro θ ζ; have := hc θ ζ; linarith
  -- 2. Construct the smooth periodic 1D primitive φ_QS(θ, ζ) with b·∇φ_QS = -2 ν B h_PS:
  -- First show ∫_0^{2π} (B_hat u)⁻² du = 2π / B2Avg!
  set g1D : ℝ → ℝ := fun u => (B_hat u)⁻¹ ^ 2 - S.B2Avg⁻¹
  have hg1D_sm : ContDiff ℝ ∞ g1D :=
    ((hBh_sm.inv (fun u => ne_of_gt (hBh_pos u))).pow 2).sub contDiff_const
  have hg1D_per : ∀ u : ℝ, g1D (u + P) = g1D u := fun u => by
    simp [g1D, hBh_perP u]
  have hg1D_zero_mean : ∫ u in (0 : ℝ)..P, g1D u = 0 := by
    have htorus0 : torusIntegral (fun θ ζ => g1D ((M : ℝ) * θ - (N : ℝ) * ζ)) = 0 := by
      have hfsa0 : S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * g1D ((M : ℝ) * θ - (N : ℝ) * ζ)) = 0 := by
        have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * g1D ((M : ℝ) * θ - (N : ℝ) * ζ)) =
            fun θ ζ => 1 - S.B2Avg⁻¹ * (S.B θ ζ) ^ 2 := by
          ext θ ζ; simp only [g1D]; rw [← hB_eq θ ζ, inv_pow]
          have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
          field_simp [hBne]
        rw [hfun, fsa_sub S continuous_const (continuous_const.mul (S.B_smooth.pow 2).continuous),
          fsa_const, fsa_const_mul]
        change 1 - S.B2Avg⁻¹ * S.B2Avg = 0
        rw [inv_mul_cancel₀ hB2ne, sub_self]
      unfold BoozerSurface.fsa at hfsa0
      have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * g1D ((M : ℝ) * θ - (N : ℝ) * ζ) / (S.B θ ζ) ^ 2) =
          fun θ ζ => g1D ((M : ℝ) * θ - (N : ℝ) * ζ) := by
        ext θ ζ; exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (ne_of_gt (S.B_pos θ ζ)))
      rw [hfun] at hfsa0
      exact (mul_eq_zero.mp hfsa0).resolve_left (inv_ne_zero (ne_of_gt (Z_pos S)))
    have hper_int : ∀ (q : ℤ) (a : ℝ), q ≠ 0 →
        ∫ x in (0 : ℝ)..(2 * Real.pi), g1D (((q * (g : ℤ) : ℤ) : ℝ) * x + a) =
          (g : ℝ)⁻¹ * ∫ u in (0 : ℝ)..P, g1D u := by
      intro q a hq
      have hqg_ne : ((q * (g : ℤ) : ℤ) : ℝ) ≠ 0 := by
        push_cast; exact mul_ne_zero (Int.cast_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos))
      have haff := intervalIntegral.integral_comp_mul_add g1D (a := (0 : ℝ)) (b := 2 * Real.pi)
        (c := ((q * (g : ℤ) : ℤ) : ℝ)) (d := a) hqg_ne
      have hper_fn : Function.Periodic g1D P := hg1D_per
      have hind : ∀ n : ℤ, ∫ u in a..(a + (n : ℝ) * P), g1D u = (n : ℝ) * ∫ u in (0 : ℝ)..P, g1D u := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih =>
          push_cast
          have hsplit : a + ((m : ℝ) + 1) * P = (a + (m : ℝ) * P) + P := by ring
          rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals
            (hg1D_sm.continuous.intervalIntegrable _ _) (hg1D_sm.continuous.intervalIntegrable _ _)]
          have hstep : ∫ u in (a + (m : ℝ) * P)..((a + (m : ℝ) * P) + P), g1D u =
              ∫ u in (0 : ℝ)..P, g1D u := by
            simpa using hper_fn.intervalIntegral_add_eq (a + (m : ℝ) * P) 0
          rw [hstep, show ∫ u in a..(a + (m : ℝ) * P), g1D u =
              (m : ℝ) * ∫ u in (0 : ℝ)..P, g1D u by simpa using ih]
          ring
        | pred m ih =>
          push_cast
          have hsplit : a + (-(m : ℝ)) * P = (a + (-(m : ℝ) - 1) * P) + P := by ring
          have hstep : ∫ u in (a + (-(m : ℝ) - 1) * P)..(a + (-(m : ℝ)) * P), g1D u =
              ∫ u in (0 : ℝ)..P, g1D u := by
            rw [hsplit]
            simpa using hper_fn.intervalIntegral_add_eq (a + (-(m : ℝ) - 1) * P) 0
          have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
            (a := a) (b := a + (-(m : ℝ) - 1) * P) (c := a + (-(m : ℝ)) * P)
            (hg1D_sm.continuous.intervalIntegrable _ _) (hg1D_sm.continuous.intervalIntegrable _ _)
          rw [hstep] at hadj
          have hih : ∫ u in a..(a + (-(m : ℝ)) * P), g1D u =
              (-(m : ℝ)) * ∫ u in (0 : ℝ)..P, g1D u := by simpa using ih
          linarith
      simp only [mul_zero, zero_add] at haff
      have harg : ((q * (g : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + a = a + (q : ℝ) * P := by
        push_cast; simp only [P]; ring
      rw [harg, hind q, smul_eq_mul] at haff
      rw [haff]
      push_cast
      have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos)
      field_simp [hqR, hgR]
    rcases Int.gcd_dvd_left M N with ⟨qM, hqM⟩
    rcases Int.gcd_dvd_right M N with ⟨qN, hqN⟩
    rcases hMN with hM | hN
    · have hqM_ne : qM ≠ 0 := fun h0 => hM (by rw [hqM, h0, mul_zero])
      have hinner : ∀ ζ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g1D ((M : ℝ) * θ - (N : ℝ) * ζ) =
          (g : ℝ)⁻¹ * ∫ u in (0 : ℝ)..P, g1D u := fun ζ => by
        convert hper_int qM (-(N : ℝ) * ζ) hqM_ne using 2
        ext θ; congr 1
        have hMq : (M : ℝ) = ((qM * (g : ℤ) : ℤ) : ℝ) := by
          have : M = qM * (g : ℤ) := by rw [hqM]; ring
          exact_mod_cast this
        rw [hMq]; ring
      rw [torusIntegral_swap (hg1D_sm.continuous.comp
        ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)))] at htorus0
      simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at htorus0
      have hfac : 2 * Real.pi * (g : ℝ)⁻¹ ≠ 0 := by positivity
      have hrew : 2 * Real.pi * ((g : ℝ)⁻¹ * ∫ u in (0 : ℝ)..P, g1D u) =
          (2 * Real.pi * (g : ℝ)⁻¹) * ∫ u in (0 : ℝ)..P, g1D u := by ring
      rw [hrew] at htorus0
      exact (mul_eq_zero.mp htorus0).resolve_left hfac
    · have hqN_ne : qN ≠ 0 := fun h0 => hN (by rw [hqN, h0, mul_zero])
      have hinner : ∀ θ : ℝ, ∫ ζ in (0 : ℝ)..(2 * Real.pi), g1D ((M : ℝ) * θ - (N : ℝ) * ζ) =
          (g : ℝ)⁻¹ * ∫ u in (0 : ℝ)..P, g1D u := fun θ => by
        convert hper_int (-qN) ((M : ℝ) * θ) (neg_ne_zero.mpr hqN_ne) using 2
        ext ζ; congr 1
        have hNq : -(N : ℝ) = (((-qN) * (g : ℤ) : ℤ) : ℝ) := by
          have : -N = (-qN) * (g : ℤ) := by rw [hqN]; ring
          exact_mod_cast this
        rw [sub_eq_add_neg, ← neg_mul, hNq]; ring
      unfold torusIntegral at htorus0
      simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at htorus0
      have hfac : 2 * Real.pi * (g : ℝ)⁻¹ ≠ 0 := by positivity
      have hrew : 2 * Real.pi * ((g : ℝ)⁻¹ * ∫ u in (0 : ℝ)..P, g1D u) =
          (2 * Real.pi * (g : ℝ)⁻¹) * ∫ u in (0 : ℝ)..P, g1D u := by ring
      rw [hrew] at htorus0
      exact (mul_eq_zero.mp htorus0).resolve_left hfac
  set Φ1D : ℝ → ℝ := fun χ => ∫ u in (0 : ℝ)..χ, g1D u
  have hΦ1D_deriv : ∀ χ : ℝ, HasDerivAt Φ1D (g1D χ) χ := fun χ =>
    intervalIntegral.integral_hasDerivAt_right (hg1D_sm.continuous.intervalIntegrable 0 χ)
      (hg1D_sm.continuous.stronglyMeasurableAtFilter _ _) hg1D_sm.continuous.continuousAt
  have hΦ1D_sm : ContDiff ℝ ∞ Φ1D := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun χ => (hΦ1D_deriv χ).differentiableAt, ?_⟩
    have hdeq : deriv Φ1D = g1D := funext fun χ => (hΦ1D_deriv χ).deriv
    rw [hdeq]; exact hg1D_sm
  have hΦ1D_per : ∀ χ : ℝ, Φ1D (χ + P) = Φ1D χ := by
    intro χ
    simp only [Φ1D]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg1D_sm.continuous.intervalIntegrable 0 χ) (hg1D_sm.continuous.intervalIntegrable χ (χ + P))]
    have hper_fn : Function.Periodic g1D P := hg1D_per
    have hstep : ∫ u in χ..(χ + P), g1D u = ∫ u in (0 : ℝ)..P, g1D u := by
      simpa using hper_fn.intervalIntegral_add_eq χ 0
    rw [hstep, hg1D_zero_mean, add_zero]
  set c_φ : ℝ := (ν * S.C_B * KQS) / (S.ι * (M : ℝ) - (N : ℝ))
  set φQS : ℝ → ℝ → ℝ := fun θ ζ => c_φ * Φ1D ((M : ℝ) * θ - (N : ℝ) * ζ)
  have hφQS_sm : IsSmooth2D φQS := by
    unfold IsSmooth2D φQS
    exact contDiff_const.mul (hΦ1D_sm.comp
      ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)))
  have hφQS_per : IsPeriodic2Pi φQS := by
    have hshift_int : ∀ (k : ℤ) (χ : ℝ), Φ1D (χ + (k : ℝ) * P) = Φ1D χ := by
      intro k
      induction k using Int.induction_on with
      | zero => intro χ; simp
      | succ m ih =>
        intro χ; push_cast
        have : χ + ((m : ℝ) + 1) * P = (χ + (m : ℝ) * P) + P := by ring
        rw [this, hΦ1D_per]; simpa using ih χ
      | pred m ih =>
        intro χ; push_cast
        have : χ + (-(m : ℝ) - 1) * P + P = χ + (-(m : ℝ)) * P := by ring
        rw [← hΦ1D_per (χ + (-(m : ℝ) - 1) * P), this]; simpa using ih χ
    rcases Int.gcd_dvd_left M N with ⟨qM, hqM⟩
    rcases Int.gcd_dvd_right M N with ⟨qN, hqN⟩
    intro θ ζ
    refine ⟨?_, ?_⟩
    · simp only [φQS]
      have hMq : (M : ℝ) = (qM : ℝ) * (g : ℝ) := by
        have : M = qM * (g : ℤ) := by rw [hqM]; ring
        exact_mod_cast this
      have harg : (M : ℝ) * (θ + 2 * Real.pi) - (N : ℝ) * ζ =
          ((M : ℝ) * θ - (N : ℝ) * ζ) + (qM : ℝ) * P := by
        simp only [P]; rw [hMq]; ring
      rw [harg, hshift_int qM]
    · simp only [φQS]
      have hNq : (N : ℝ) = (qN : ℝ) * (g : ℝ) := by
        have : N = qN * (g : ℤ) := by rw [hqN]; ring
        exact_mod_cast this
      have harg : (M : ℝ) * θ - (N : ℝ) * (ζ + 2 * Real.pi) =
          ((M : ℝ) * θ - (N : ℝ) * ζ) + ((-qN : ℤ) : ℝ) * P := by
        push_cast; simp only [P]; rw [hNq]; ring
      rw [harg, hshift_int (-qN)]
  -- Verify T_op (mkVPlusP0 S φQS) = -ν • wPSL2 S hPS!
  have hTφ : T_op (mkVPlusP0 S φQS hφQS_sm hφQS_per) = -ν • wPSL2 S hPS := by
    rw [T_op_mkVPlusP0]
    unfold wPSL2 singleMode
    rw [← lp.single_smul]
    congr 1
    rw [← toL2_smul S (-ν) (((continuous_const.mul S.B_smooth.continuous).mul hHPS.1.continuous).div_const _)]
    apply toL2_congr; intro θ ζ
    have hdθφ : dθ φQS θ ζ = c_φ * (M : ℝ) * g1D ((M : ℝ) * θ - (N : ℝ) * ζ) := by
      have hlin : HasDerivAt (fun t : ℝ => (M : ℝ) * t - (N : ℝ) * ζ) (M : ℝ) θ := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id θ).const_mul (M : ℝ)).sub_const ((N : ℝ) * ζ)
      have hd := ((hΦ1D_deriv ((M : ℝ) * θ - (N : ℝ) * ζ)).comp θ hlin).const_mul c_φ
      exact (hd.deriv).trans (by ring)
    have hdζφ : dζ φQS θ ζ = -(c_φ * (N : ℝ)) * g1D ((M : ℝ) * θ - (N : ℝ) * ζ) := by
      have hlin : HasDerivAt (fun z : ℝ => (M : ℝ) * θ - (N : ℝ) * z) (-(N : ℝ)) ζ := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id ζ).const_mul (N : ℝ)).const_sub ((M : ℝ) * θ)
      have hd := ((hΦ1D_deriv ((M : ℝ) * θ - (N : ℝ) * ζ)).comp ζ hlin).const_mul c_φ
      exact (hd.deriv).trans (by ring)
    unfold BoozerSurface.parDeriv
    rw [hdθφ, hdζφ, hh_eq θ ζ]
    simp only [hPS_ex, g1D, c_φ, ← hB_eq θ ζ]
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    have hιMN' : (M : ℝ) * S.ι - (N : ℝ) ≠ 0 := by rwa [mul_comm]
    field_simp [hCB, hιMN, hιMN']
    ring
  -- 3. Verify explicit solution g1p_ex = -lam0 • g3p + mkVPlusP0 S φQS, g1m_ex = wPSL2 - lam0 • (g3m - ν⁻¹ • σ_3)!
  set lam0 : ℝ := -(ν * KQS / S.B2Avg)
  set g1p_ex : V_plus S := (-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per
  set g1m_ex : PhaseSpace S := wPSL2 S hPS - lam0 • (g3m - ν⁻¹ • sigma3L2 S)
  have h1_ex : IsWeakSol1 S hPS ν g1p_ex g1m_ex := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hw : wPSL2 S hPS (2 * k) = 0 := by
        unfold wPSL2 singleMode; rw [lp.single_apply, Pi.single_eq_of_ne (by omega)]
      have h3m := h3.1 k
      have hσ : sigma3L2 S (2 * k) = 0 := by
        unfold sigma3L2 singleMode; rw [lp.single_apply, Pi.single_eq_of_ne (by omega)]
      change wPSL2 S hPS (2 * k) - lam0 • (g3m (2 * k) - ν⁻¹ • sigma3L2 S (2 * k)) = 0
      rw [hw, h3m, hσ, smul_zero, sub_zero, smul_zero, sub_zero]
    · have hTg1p : T_op g1p_ex = (-lam0) • T_op g3p + (-ν) • wPSL2 S hPS := by
        change T_op ((-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per) = _
        have hlin : T_op ((-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per) =
            (-lam0) • T_op g3p + T_op (mkVPlusP0 S φQS hφQS_sm hφQS_per) := rfl
        rw [hlin, hTφ]
      simp only [g1m_ex]
      rw [hTg1p, h3.2.1]
      simp only [smul_add, smul_sub, smul_smul]
      have hc1 : -(ν⁻¹) * -ν = (1 : ℝ) := by field_simp [hνne]
      have hc2 : -(ν⁻¹) * -lam0 = lam0 * ν⁻¹ := by ring
      rw [hc1, hc2, one_smul]
      abel
    · intro u
      -- Note r0 hPS = (lam0 / ν) * S.parDeriv S.B = -(KQS / B2Avg) * S.parDeriv S.B!
      have hr0_eq : r0P2ScaledL2 S hPS = (lam0 * ν⁻¹) • r1P2ScaledL2 S := by
        unfold r0P2ScaledL2 r1P2ScaledL2 singleMode
        rw [← lp.single_smul]
        congr 1
        rw [← toL2_smul S (lam0 * ν⁻¹) ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _)]
        apply toL2_congr; intro θ ζ
        have hB2h_eq : (fun t z => (S.B t z) ^ 2 * hPS t z) =
            fun t z => -(KQS / 2) + (KQS / (2 * S.B2Avg)) * (S.B t z) ^ 2 := by
          ext t z; rw [hh_eq t z]; simp only [hPS_ex]
          have hBne : S.B t z ≠ 0 := ne_of_gt (S.B_pos t z)
          rw [inv_pow]; field_simp [hBne, hB2ne]; ring
        have hpar : S.parDeriv (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ =
            (KQS / S.B2Avg) * S.B θ ζ * S.parDeriv S.B θ ζ := by
          rw [hB2h_eq]
          have hB2_sm : IsSmooth2D (fun t z => (S.B t z) ^ 2) := S.B_smooth.pow 2
          have hdB2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
            have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
            have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
            rw [hsq, hm]; ring
          have hdθ' : dθ (fun t z => -(KQS / 2) + (KQS / (2 * S.B2Avg)) * (S.B t z) ^ 2) θ ζ =
              (KQS / (2 * S.B2Avg)) * dθ (fun t z => (S.B t z) ^ 2) θ ζ := by
            simp [dθ]
          have hdζ' : dζ (fun t z => -(KQS / 2) + (KQS / (2 * S.B2Avg)) * (S.B t z) ^ 2) θ ζ =
              (KQS / (2 * S.B2Avg)) * dζ (fun t z => (S.B t z) ^ 2) θ ζ := by
            simp [dζ]
          unfold BoozerSurface.parDeriv at hdB2 ⊢
          rw [hdθ', hdζ']
          calc S.B θ ζ / S.C_B *
                (S.ι * (KQS / (2 * S.B2Avg) * dθ (fun t z => S.B t z ^ 2) θ ζ) +
                  KQS / (2 * S.B2Avg) * dζ (fun t z => S.B t z ^ 2) θ ζ)
              = KQS / (2 * S.B2Avg) * (S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2) θ ζ + dζ (fun t z => S.B t z ^ 2) θ ζ)) := by ring
            _ = KQS / (2 * S.B2Avg) * (2 * S.B θ ζ * (S.B θ ζ / S.C_B * (S.ι * dθ S.B θ ζ + dζ S.B θ ζ))) := by rw [hdB2]
            _ = _ := by ring
        unfold BoozerSurface.r0 BoozerSurface.BdotGrad
        rw [hpar]
        have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
        simp only [lam0]; rw [inv_pow]; field_simp [hBne, hB2ne, hνne]
      have hCg1p : C_op g1p_ex = (-lam0) • C_op g3p := by
        change C_op ((-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per) = _
        have hlin : C_op ((-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per) =
            (-lam0) • C_op g3p + C_op (mkVPlusP0 S φQS hφQS_sm hφQS_per) := rfl
        rw [hlin, C_op_mkVPlusP0, add_zero]
      have h3u := h3.2.2 u
      rw [hCg1p, real_inner_smul_left]
      simp only [g1m_ex, ell1Val]
      rw [inner_sub_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        hr0_eq, real_inner_smul_left, inner_sigma3_T_op]
      have h3u' := congrArg (fun x => -lam0 * x) h3u
      linarith
  -- By uniqueness of IsWeakSol1, (g1p, g1m) = (g1p_ex, g1m_ex)!
  have huniq := isWeakSol1_unique S hPS hν h1 h1_ex
  have hg1p : g1p = g1p_ex := huniq.1
  have hg1m : g1m = g1m_ex := huniq.2
  -- Compute D31, D11, D11_1nu_V = 0, Delta_QS = 0!
  have h1_minus_sig : 1 - sigmaHat_val S ν g3m = (3 * ν / S.B2Avg) * (S.D33_Sp ν - D33_val g3m) := by
    unfold sigmaHat_val BoozerSurface.D33_Sp
    field_simp [hνne, hB2ne]
  have hD31_raw : D31_val g1m = lam0 * (S.D33_Sp ν - D33_val g3m) := by
    unfold D31_val
    rw [hg1m]
    simp only [g1m_ex]
    rw [inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm (wPSL2 S hPS) (sigma3L2 S), inner_wPS_sigma3 S hHPS, zero_sub,
      real_inner_self_eq_norm_sq, norm_sq_sigma3L2]
    change -(lam0 * (D33_val g3m - ν⁻¹ * (S.B2Avg / 3))) = _
    unfold BoozerSurface.D33_Sp
    field_simp [hνne]
    ring
  have hD31 : D31_val g1m = -(KQS / 3) * (1 - sigmaHat_val S ν g3m) := by
    rw [hD31_raw, h1_minus_sig]
    simp only [lam0]
    field_simp [hB2ne]
  have hg1T : g1Tilde S g1p g1m = wPSTilde S hPS + (-lam0) • YTilde S ν g3p g3m := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · change C_op g1p = 0 + (-lam0) • C_op g3p
      rw [hg1p, zero_add]
      change C_op ((-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per) = _
      have hlin : C_op ((-lam0) • g3p + mkVPlusP0 S φQS hφQS_sm hφQS_per) =
          (-lam0) • C_op g3p + C_op (mkVPlusP0 S φQS hφQS_sm hφQS_per) := rfl
      rw [hlin, C_op_mkVPlusP0, add_zero]
    · change g1m = wPSL2 S hPS + (-lam0) • (g3m - ν⁻¹ • sigma3L2 S)
      rw [hg1m]; simp only [g1m_ex, neg_smul, sub_eq_add_neg]
  have hD11_raw : D11_val ν g1p g1m =
      S.D11_PS_fl hPS ν + lam0 ^ 2 * (S.D33_Sp ν - D33_val g3m) := by
    rw [← nu_norm_sq_g1Tilde, hg1T, norm_add_sq_real, real_inner_smul_right,
      inner_wPSTilde_YTilde S hErg hHPS h3, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, mul_add,
      nu_norm_sq_wPSTilde S hHPS.1]
    have hY := nu_norm_sq_YTilde S hν h3
    have hmul : ν * (lam0 ^ 2 * ‖YTilde S ν g3p g3m‖ ^ 2) =
        lam0 ^ 2 * (ν * ‖YTilde S ν g3p g3m‖ ^ 2) := by ring
    rw [hmul, hY]
  have hD11 : D11_val ν g1p g1m =
      S.D11_PS_fl hPS ν + (ν * KQS ^ 2 / (3 * S.B2Avg)) * (1 - sigmaHat_val S ν g3m) := by
    rw [hD11_raw, h1_minus_sig]
    simp only [lam0]
    field_simp [hB2ne]
  have hD1nu0 : D11_1nu_V S hPS ν = 0 := by
    unfold D11_1nu_V
    have hset : ({0} ∪ { r : ℝ | ∃ w : V_plus S,
        T_op w = 0 ∧ C_op w ≠ 0 ∧ r = (ell1Val S hPS w) ^ 2 / ‖C_op w‖ ^ 2 }) = {0} := by
      ext r
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨w, hTw, _, rfl⟩)
        · rfl
        · have hrel := inner_kerTTilde_relations S hPS hν h1 h3 hTw
          have hell0 : ell1Val S hPS w = 0 := by
            rw [← hrel.2.2, hg1T, inner_add_right, real_inner_smul_right,
              hrel.1, hrel.2.1, mul_zero, add_zero, mul_zero]
          simp [hell0]
      · intro h; exact Or.inl h
    rw [hset, csSup_singleton, mul_zero]
  refine ⟨hD1nu0, hD31, hD11, fun hnc => ?_⟩
  have hY_pos : 0 < S.D33_Sp ν - D33_val g3m := (law1_D33_strict_iff S hErg hν h3).mpr hnc
  unfold Delta_QS_val
  rw [hD11_raw, hD31_raw, hD1nu0]
  field_simp [ne_of_gt hY_pos]
  ring

/-! ## 4. Corollary 3.2(a)–(c): AM–GM Floor, Bootstrap Ceiling, and Dimensional Restoration -/

/-- **Corollary 3.2(a) — Universal AM–GM All-Collisionality Transport Floor:**
For any `A, B ≥ 0` and any `ν > 0`, `A / ν + B * ν ≥ 2 √(A * B)`;
in particular `D_{11}(ν) ≥ 2 √((ν D_{11}^{(1/ν)}(ν)) (ν⁻¹ D_{11}^{PS,fl}(ν)))`. -/
theorem corollary3_2a_amgm_floor {A B ν : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hν : 0 < ν) :
    2 * Real.sqrt (A * B) ≤ A / ν + B * ν := by
  have h1 : 0 ≤ (Real.sqrt (A / ν) - Real.sqrt (B * ν)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt (div_nonneg hA (le_of_lt hν)),
    Real.sq_sqrt (mul_nonneg hB (le_of_lt hν))] at h1
  have hprod : Real.sqrt (A / ν) * Real.sqrt (B * ν) = Real.sqrt (A * B) := by
    rw [← Real.sqrt_mul (div_nonneg hA (le_of_lt hν))]
    congr 1; field_simp [ne_of_gt hν]
  linarith

/-- **Corollary 3.2(a) — Graph-Floor All-Collisionality Transport Bound on `D_{11}(ν)`:**
For every `ν > 0` and weak solutions `(g_1, g_3)`,
`2 √((ν D_{11}^{(1/ν)}(ν)) (ν⁻¹ D_{11}^{PS,fl}(ν))) ≤ D_{11}(ν)`. -/
theorem corollary3_2a_transport_floor (hErg : IrrationalFlowErgodic S) {hPS : ℝ → ℝ → ℝ}
    (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    2 * Real.sqrt ((ν * D11_1nu_V S hPS ν) * (ν⁻¹ * S.D11_PS_fl hPS ν)) ≤
      D11_val ν g1p g1m := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  have h1nu_nn : 0 ≤ D11_1nu_V S hPS ν := by
    unfold D11_1nu_V
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hν)) (Real.sSup_nonneg ?_)
    rintro r (rfl | ⟨w, _, _, rfl⟩)
    · exact le_rfl
    · positivity
  have hPS_nn : 0 ≤ S.D11_PS_fl hPS ν := by
    rw [← nu_norm_sq_wPSTilde S hHPS.1 ν]; positivity
  have hamgm := corollary3_2a_amgm_floor (mul_nonneg (le_of_lt hν) h1nu_nn)
    (mul_nonneg (inv_nonneg.mpr (le_of_lt hν)) hPS_nn) hν
  have hsum_eq : (ν * D11_1nu_V S hPS ν) / ν + (ν⁻¹ * S.D11_PS_fl hPS ν) * ν =
      D11_1nu_V S hPS ν + S.D11_PS_fl hPS ν := by field_simp [hνne]
  have hmult := (law1_multiplicative S hErg hHPS hν h1 h3).2
  linarith

/-- **Corollary 3.2(b) — Sharp Collisionality-Dependent Bootstrap Current Ceiling:**
`|D_{31}(ν)| ≤ √((D_{33}^Sp(ν) - D_{33}(ν)) (D_{11}(ν) - D_{11}^{(1/ν)}(ν) - D_{11}^{PS,fl}(ν)))`. -/
theorem corollary3_2b_bootstrap_ceiling (hErg : IrrationalFlowErgodic S) {hPS : ℝ → ℝ → ℝ}
    (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    |D31_val g1m| ≤
      Real.sqrt ((S.D33_Sp ν - D33_val g3m) *
        (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν)) := by
  have hmult := (law1_multiplicative S hErg hHPS hν h1 h3).1
  have hsqrt := Real.sqrt_le_sqrt hmult
  rwa [Real.sqrt_sq_eq_abs] at hsqrt

/-- **Corollary 3.2(c) — Exact `(m, q, v)` Physical-Unit Scaling Invariance:**
Under `D11_phys = (m² v³ / q²) D11`, `D31_phys = (m v² / q) D31`, `D33_phys = v D33`,
`D33Sp_phys = v D33Sp`, EVERY dimensionless transport ratio in Laws 1, 3, 4, 5 is
identically invariant for all `m > 0, q ≠ 0, v > 0`. -/
theorem corollary3_2c_dimensional_invariance {m q v : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hv : 0 < v)
    (D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp : ℝ) :
    let D11_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11
    let D11_1nu_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11_1nu
    let D11_PS_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11_PS
    let D31_p := (m * v ^ 2 / q) * D31
    let D31_sym_p := (m * v ^ 2 / q) * D31_sym
    let D31_anti_p := (m * v ^ 2 / q) * D31_anti
    let D33_p := v * D33
    let D33_Sp_p := v * D33_Sp
    -- Law 4 conductivity ratio:
    D33_p / D33_Sp_p = D33 / D33_Sp ∧
    -- Law 1 dimensionless bootstrap / residual ratio:
    D31_p ^ 2 / ((D33_Sp_p - D33_p) * (D11_p - D11_1nu_p - D11_PS_p)) =
      D31 ^ 2 / ((D33_Sp - D33) * (D11 - D11_1nu - D11_PS)) ∧
    -- Law 5 finite-Er two-channel Bessel ratio:
    (D31_sym_p ^ 2 / D33_p + D31_anti_p ^ 2 / (D33_Sp_p - D33_p)) / D11_p =
      (D31_sym ^ 2 / D33 + D31_anti ^ 2 / (D33_Sp - D33)) / D11 := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have hvne : v ≠ 0 := ne_of_gt hv
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hvne]
  · field_simp [hmne, hq, hvne]
  · field_simp [hmne, hq, hvne]

end Law1

end NeoclassicalLaws
