-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Law 5: Arbitrary Radial Electric Field (`E_r ≠ 0`) Two-Channel Bessel Law (Theorem 7.1 & Remark 7.2)

Proves all parts of Theorem 7.1 cleanly from the primitive finite-`E_r` operator equations:
- **(i)** Onsager–Casimir symmetry `D_{13}(E_r) = -D_{31}(-E_r)`, odd/even symmetries of
  `D_{31}^{sym}` and `D_{31}^{anti}`, and stellarator-symmetry vanishing `D_{31}^{sym} = 0`.
- **(ii)** Exact `3×3` Gram matrix orthogonalization yielding the universal multiplicative
  two-channel Bessel law, the ratio Bessel law when `0 < D_{33}(E_r) < D_{33}^{Sp}`,
  the stellarator-symmetric specialization, and the universal 3D bound `|D_{31}| ≤ √(D_{33}^{Sp} D_{11})`.
- **(iii)** Exact finite-`E_r` conductivity lower bound (Eq. (39)) and unconditional positivity `D_{33} > 0`.
- **(iv)** Multi-species finite-`E_r` Loewner matrix corollary (multiplicative and ratio forms),
  unconditional `σ_nc(E_r) > 0` from quasineutrality `∑ q_a n_a = 0`, and `σ_nc(E_r) < σ_Sp ↔ ¬ S.IsConstB`.
- **Remark 7.2:** Exact `P_0`-projection identity exposing the `V_E g_{1,0}^+` coupling at `E_r ≠ 0`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace NeoclassicalLaws

section Law5Mono

variable {S : BoozerSurface} {ν Er : ℝ} (F : FiniteErMonoSystem S ν Er)

lemma fe_inner_self_V_pos_zero (u : F.H) : ⟪u, F.V_pos u⟫_ℝ = 0 := by
  have h := F.V_pos_skew u u
  have hsym : ⟪F.V_pos u, u⟫_ℝ = ⟪u, F.V_pos u⟫_ℝ := real_inner_comm u (F.V_pos u)
  linarith

/-- **Theorem 7.1(i) — Onsager–Casimir Reciprocity:** `D_{13}(E_r) = -D_{31}(-E_r)`. -/
theorem law5_onsager_casimir : F.D13_pos = -F.D31_neg := by
  have h1 := F.eq_g₁_neg (F.J F.g₃_pos)
  have h2 := F.eq_g₃_pos (F.J F.g₁_neg)
  have hV : ⟪F.J F.g₃_pos, F.V_neg F.g₁_neg⟫_ℝ = ⟪F.J F.g₁_neg, F.V_pos F.g₃_pos⟫_ℝ := by
    have hstep := F.JV_neg_J_adj (F.J F.g₁_neg) F.g₃_pos
    rw [F.J_invol] at hstep
    have hJ := F.J.inner_map_map (F.J F.g₃_pos) (F.V_neg F.g₁_neg)
    rw [F.J_invol] at hJ
    rw [← hJ, real_inner_comm (F.J (F.V_neg F.g₁_neg)) F.g₃_pos, hstep]
  have hK : ⟪F.embedDiss (F.J F.g₃_pos), F.embedDiss F.g₁_neg⟫_ℝ =
      ⟪F.embedDiss (F.J F.g₁_neg), F.embedDiss F.g₃_pos⟫_ℝ := by
    have h := F.J_diss_iso (F.J F.g₃_pos) F.g₁_neg
    rw [F.J_invol] at h
    rw [← h, real_inner_comm]
  have hσ1 : ⟪F.J F.g₃_pos, F.σ₁⟫_ℝ = ⟪F.g₃_pos, F.σ₁⟫_ℝ := by
    have h := F.J.inner_map_map (F.J F.g₃_pos) F.σ₁
    rw [F.J_invol, F.J_σ₁] at h
    exact h.symm
  have hσ3 : ⟪F.J F.g₁_neg, F.σ₃⟫_ℝ = -⟪F.g₁_neg, F.σ₃⟫_ℝ := by
    have h := F.J.inner_map_map (F.J F.g₁_neg) F.σ₃
    rw [F.J_invol, F.J_σ₃, inner_neg_right] at h
    exact h.symm
  change ⟪F.σ₁, F.g₃_pos⟫_ℝ = -⟪F.σ₃, F.g₁_neg⟫_ℝ
  rw [real_inner_comm F.g₃_pos F.σ₁, real_inner_comm F.g₁_neg F.σ₃]
  linarith

/-- **Theorem 7.1(i) — Stellarator Symmetry:** If a unitary involution `S_inv` satisfies
`S_inv V_pos S_inv = V_neg`, `S_inv` preserves `L`, and `S_inv σ_k = -σ_k` (`k=1,3`),
then `D_{31}(-E_r) = D_{31}(+E_r)` and the `E_r`-odd channel vanishes identically (`D_{31}^{sym} = 0`). -/
theorem law5_stellarator_symm
    (S_inv : F.H →ₗᵢ[ℝ] F.H)
    (hS_invol : ∀ u : F.H, S_inv (S_inv u) = u)
    (hS_V : ∀ u : F.H, S_inv (F.V_pos (S_inv u)) = F.V_neg u)
    (hS_diss : ∀ u v : F.H, ⟪F.embedDiss (S_inv u), F.embedDiss (S_inv v)⟫_ℝ =
      ⟪F.embedDiss u, F.embedDiss v⟫_ℝ)
    (hS_σ₁ : S_inv F.σ₁ = -F.σ₁)
    (hS_σ₃ : S_inv F.σ₃ = -F.σ₃) :
    F.D31_neg = F.D31_pos ∧ F.D31_sym = 0 := by
  have hker_orth : ∀ k : F.H, F.embedDiss k = 0 → ⟪k, F.σ₃⟫_ℝ = 0 := fun k hk => by
    rw [← F.L_σ₃_pairing k, hk, inner_zero_left]
  -- Show `w := -S_inv g₁_pos` solves `(V_neg + ν L) w = σ₁`, so `embedDiss (g₁_neg - w) = 0`.
  set w : F.H := -S_inv F.g₁_pos
  have hw_eq : ∀ u : F.H, ⟪u, F.V_neg w⟫_ℝ + ⟪F.embedDiss u, F.embedDiss w⟫_ℝ = ⟪u, F.σ₁⟫_ℝ := by
    intro u
    have h := F.eq_g₁_pos (-S_inv u)
    have h1 : ⟪-S_inv u, F.V_pos F.g₁_pos⟫_ℝ = ⟪u, F.V_neg w⟫_ℝ := by
      have hstep := S_inv.inner_map_map (-S_inv u) (F.V_pos F.g₁_pos)
      rw [map_neg, hS_invol] at hstep
      have hVw : F.V_neg w = -S_inv (F.V_pos F.g₁_pos) := by
        have hSV := hS_V w
        have hSw : S_inv w = -F.g₁_pos := by simp [w, map_neg, hS_invol]
        rw [hSw, map_neg, map_neg] at hSV
        exact hSV.symm
      rw [hVw, inner_neg_right, ← hstep, inner_neg_left]
    have h2 : ⟪F.embedDiss (-S_inv u), F.embedDiss F.g₁_pos⟫_ℝ =
        ⟪F.embedDiss u, F.embedDiss w⟫_ℝ := by
      have hstep := hS_diss (S_inv u) F.g₁_pos
      rw [hS_invol] at hstep
      simp only [w, map_neg, inner_neg_left, inner_neg_right, hstep]
    have h3 : ⟪-S_inv u, F.σ₁⟫_ℝ = ⟪u, F.σ₁⟫_ℝ := by
      have hstep := S_inv.inner_map_map (-S_inv u) F.σ₁
      rw [map_neg, hS_invol, hS_σ₁, inner_neg_left, inner_neg_right, neg_neg] at hstep
      exact hstep.symm
    rw [h1, h2, h3] at h
    exact h
  -- V_neg is also skew-adjoint via S_inv:
  have hVneg_self : ∀ u : F.H, ⟪u, F.V_neg u⟫_ℝ = 0 := by
    intro u
    rw [← hS_V u]
    have hstep := S_inv.inner_map_map u (S_inv (F.V_pos (S_inv u)))
    rw [hS_invol] at hstep
    rw [← hstep, fe_inner_self_V_pos_zero]
  have hdiff : F.embedDiss (F.g₁_neg - w) = 0 := by
    have h1 := F.eq_g₁_neg (F.g₁_neg - w)
    have h2 := hw_eq (F.g₁_neg - w)
    have hsub : ⟪F.g₁_neg - w, F.V_neg (F.g₁_neg - w)⟫_ℝ +
        ⟪F.embedDiss (F.g₁_neg - w), F.embedDiss (F.g₁_neg - w)⟫_ℝ = 0 := by
      have hVsub : ⟪F.g₁_neg - w, F.V_neg (F.g₁_neg - w)⟫_ℝ =
          ⟪F.g₁_neg - w, F.V_neg F.g₁_neg⟫_ℝ - ⟪F.g₁_neg - w, F.V_neg w⟫_ℝ := by
        rw [map_sub, inner_sub_right]
      have hKsub : ⟪F.embedDiss (F.g₁_neg - w), F.embedDiss (F.g₁_neg - w)⟫_ℝ =
          ⟪F.embedDiss (F.g₁_neg - w), F.embedDiss F.g₁_neg⟫_ℝ -
          ⟪F.embedDiss (F.g₁_neg - w), F.embedDiss w⟫_ℝ := by
        rw [map_sub F.embedDiss, inner_sub_right]
      linarith
    rw [hVneg_self, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hsub
    exact hsub
  have hd31 : F.D31_neg = F.D31_pos := by
    have hk := hker_orth (F.g₁_neg - w) hdiff
    rw [inner_sub_left] at hk
    have hw3 : ⟪w, F.σ₃⟫_ℝ = ⟪F.g₁_pos, F.σ₃⟫_ℝ := by
      have hstep := S_inv.inner_map_map w F.σ₃
      have hSw : S_inv w = -F.g₁_pos := by simp [w, map_neg, hS_invol]
      rw [hSw, hS_σ₃, inner_neg_left, inner_neg_right, neg_neg] at hstep
      exact hstep.symm
    change ⟪F.σ₃, F.g₁_neg⟫_ℝ = ⟪F.σ₃, F.g₁_pos⟫_ℝ
    rw [real_inner_comm F.g₁_neg F.σ₃, real_inner_comm F.g₁_pos F.σ₃]
    linarith
  refine ⟨hd31, ?_⟩
  unfold FiniteErMonoSystem.D31_sym
  rw [law5_onsager_casimir F, hd31]
  ring

/-! ### Step 2: Exact `3×3` Gram Matrix and Two-Channel Bessel Law -/

lemma fe_D11_eq_norm_sq : F.D11 = ‖F.embedDiss F.g₁_pos‖ ^ 2 := by
  have h := F.eq_g₁_pos F.g₁_pos
  rw [fe_inner_self_V_pos_zero, zero_add, real_inner_self_eq_norm_sq] at h
  change ⟪F.σ₁, F.g₁_pos⟫_ℝ = _
  rw [real_inner_comm, ← h]

lemma fe_D33_eq_norm_sq : F.D33 = ‖F.embedDiss F.g₃_pos‖ ^ 2 := by
  have h := F.eq_g₃_pos F.g₃_pos
  rw [fe_inner_self_V_pos_zero, zero_add, real_inner_self_eq_norm_sq] at h
  change ⟪F.σ₃, F.g₃_pos⟫_ℝ = _
  rw [real_inner_comm, ← h]

lemma fe_gSp_norm_sq (hν : 0 < ν) : ‖F.embedDiss (ν⁻¹ • F.σ₃)‖ ^ 2 = S.D33_Sp ν := by
  rw [← real_inner_self_eq_norm_sq, F.L_σ₃_pairing, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, F.σ₃_norm_sq]
  unfold BoozerSurface.D33_Sp
  field_simp [ne_of_gt hν]

lemma fe_inner_g1_g3 : ⟪F.embedDiss F.g₁_pos, F.embedDiss F.g₃_pos⟫_ℝ = F.D31_sym := by
  have h1 := F.eq_g₁_pos F.g₃_pos
  have h2 := F.eq_g₃_pos F.g₁_pos
  have hV : ⟪F.g₃_pos, F.V_pos F.g₁_pos⟫_ℝ = -⟪F.g₁_pos, F.V_pos F.g₃_pos⟫_ℝ := by
    rw [F.V_pos_skew, real_inner_comm]
  have hK : ⟪F.embedDiss F.g₃_pos, F.embedDiss F.g₁_pos⟫_ℝ =
      ⟪F.embedDiss F.g₁_pos, F.embedDiss F.g₃_pos⟫_ℝ := real_inner_comm _ _
  unfold FiniteErMonoSystem.D31_sym FiniteErMonoSystem.D31_pos FiniteErMonoSystem.D13_pos
  rw [real_inner_comm F.g₁_pos F.σ₃, real_inner_comm F.g₃_pos F.σ₁]
  linarith

/-- **Theorem 7.1(ii) — Universal Multiplicative Two-Channel Bessel Law (Eq. (37)):**
`D_{11}(E_r) D_{33}(E_r) (D_{33}^{Sp} - D_{33}(E_r)) ≥ (D_{31}^{sym})² (D_{33}^{Sp} - D_{33}(E_r)) + (D_{31}^{anti})² D_{33}(E_r)`. -/
theorem law5_bessel_multiplicative (hν : 0 < ν) :
    F.D11 * F.D33 * (S.D33_Sp ν - F.D33) ≥
      F.D31_sym ^ 2 * (S.D33_Sp ν - F.D33) + F.D31_anti ^ 2 * F.D33 := by
  set x₁ : F.H_diss := F.embedDiss F.g₁_pos
  set x₃ : F.H_diss := F.embedDiss F.g₃_pos
  set xS : F.H_diss := F.embedDiss (ν⁻¹ • F.σ₃)
  set h : F.H_diss := xS - x₃
  have hx1 : ‖x₁‖ ^ 2 = F.D11 := (fe_D11_eq_norm_sq F).symm
  have hx3 : ‖x₃‖ ^ 2 = F.D33 := (fe_D33_eq_norm_sq F).symm
  have hxS : ‖xS‖ ^ 2 = S.D33_Sp ν := fe_gSp_norm_sq F hν
  have hx3_xS : ⟪x₃, xS⟫_ℝ = F.D33 := by
    rw [F.L_σ₃_pairing, real_inner_comm]; rfl
  have hx1_xS : ⟪x₁, xS⟫_ℝ = F.D31_pos := by
    rw [F.L_σ₃_pairing, real_inner_comm]; rfl
  have hx1_x3 : ⟪x₁, x₃⟫_ℝ = F.D31_sym := fe_inner_g1_g3 F
  have hx3_h : ⟪x₃, h⟫_ℝ = 0 := by
    rw [inner_sub_right, hx3_xS, real_inner_self_eq_norm_sq, hx3, sub_self]
  have hh_sq : ‖h‖ ^ 2 = S.D33_Sp ν - F.D33 := by
    rw [norm_sub_sq_real, hxS, hx3, real_inner_comm x₃ xS, hx3_xS]; ring
  have hx1_h : ⟪x₁, h⟫_ℝ = F.D31_anti := by
    rw [inner_sub_right, hx1_xS, hx1_x3]
    unfold FiniteErMonoSystem.D31_sym FiniteErMonoSystem.D31_anti
    ring
  -- Non-negativity of ‖(‖x₃‖² ‖h‖²) x₁ - (‖h‖² ⟪x₁, x₃⟫) x₃ - (‖x₃‖² ⟪x₁, h⟫) h‖²
  -- Or simpler: directly compute 0 ≤ ‖a • x₁ - b • x₃ - c • h‖²!
  set a : ℝ := F.D33 * (S.D33_Sp ν - F.D33)
  set b : ℝ := F.D31_sym * (S.D33_Sp ν - F.D33)
  set c : ℝ := F.D31_anti * F.D33
  have hnn : 0 ≤ ‖a • x₁ - b • x₃ - c • h‖ ^ 2 := sq_nonneg _
  have hexp : ‖a • x₁ - b • x₃ - c • h‖ ^ 2 =
      F.D33 * (S.D33_Sp ν - F.D33) *
        (F.D11 * F.D33 * (S.D33_Sp ν - F.D33) -
          (F.D31_sym ^ 2 * (S.D33_Sp ν - F.D33) + F.D31_anti ^ 2 * F.D33)) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx1, hx3, hh_sq, hx1_x3, hx1_h, hx3_h]
    have h1 : ⟪x₃, x₁⟫_ℝ = F.D31_sym := by rw [real_inner_comm]; exact hx1_x3
    have h2 : ⟪h, x₁⟫_ℝ = F.D31_anti := by rw [real_inner_comm]; exact hx1_h
    have h3 : ⟪h, x₃⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx3_h
    rw [h1, h2, h3]
    simp only [a, b, c]
    ring
  -- Handle boundary cases D33 = 0 or D33 = D33_Sp cleanly via 2-vector Cauchy–Schwarz!
  have hD33_nn : 0 ≤ F.D33 := by rw [← hx3]; positivity
  have hdef_nn : 0 ≤ S.D33_Sp ν - F.D33 := by rw [← hh_sq]; positivity
  by_cases hD33_0 : F.D33 = 0
  · have hx3_0 : x₃ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hx3.trans hD33_0))
    have hsym0 : F.D31_sym = 0 := by rw [← hx1_x3, hx3_0, inner_zero_right]
    rw [hD33_0, hsym0]; ring_nf; linarith
  · by_cases hdef_0 : S.D33_Sp ν - F.D33 = 0
    · have hh_0 : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hh_sq.trans hdef_0))
      have hanti0 : F.D31_anti = 0 := by rw [← hx1_h, hh_0, inner_zero_right]
      rw [hdef_0, hanti0]; ring_nf; linarith
    · have ha_pos : 0 < F.D33 * (S.D33_Sp ν - F.D33) :=
        mul_pos (lt_of_le_of_ne hD33_nn (Ne.symm hD33_0))
                (lt_of_le_of_ne hdef_nn (Ne.symm hdef_0))
      rw [hexp] at hnn
      nlinarith

/-- **Theorem 7.1(ii) — Ratio Two-Channel Bessel Law (Eq. (38)):**
Whenever `0 < D_{33}(E_r) < D_{33}^{Sp}`,
`D_{11}(E_r) ≥ (D_{31}^{sym})² / D_{33}(E_r) + (D_{31}^{anti})² / (D_{33}^{Sp} - D_{33}(E_r))`. -/
theorem law5_bessel_ratio (hν : 0 < ν) (hpos : 0 < F.D33) (hlt : F.D33 < S.D33_Sp ν) :
    F.D11 ≥ F.D31_sym ^ 2 / F.D33 + F.D31_anti ^ 2 / (S.D33_Sp ν - F.D33) := by
  have hmult := law5_bessel_multiplicative F hν
  have hdef : 0 < S.D33_Sp ν - F.D33 := sub_pos.mpr hlt
  have hprod : 0 < F.D33 * (S.D33_Sp ν - F.D33) := mul_pos hpos hdef
  rw [ge_iff_le]
  have hdiv : (F.D31_sym ^ 2 * (S.D33_Sp ν - F.D33) + F.D31_anti ^ 2 * F.D33) /
      (F.D33 * (S.D33_Sp ν - F.D33)) ≤ F.D11 := by
    rw [div_le_iff₀ hprod]
    linarith
  have heq : F.D31_sym ^ 2 / F.D33 + F.D31_anti ^ 2 / (S.D33_Sp ν - F.D33) =
      (F.D31_sym ^ 2 * (S.D33_Sp ν - F.D33) + F.D31_anti ^ 2 * F.D33) /
        (F.D33 * (S.D33_Sp ν - F.D33)) := by
    field_simp [ne_of_gt hpos, ne_of_gt hdef]
  linarith

/-- **Theorem 7.1(ii) — Stellarator-Symmetric Specialization:**
Whenever `D_{31}^{sym} = 0` (e.g. under the stellarator-symmetry operator hypothesis),
`D_{31}(E_r)² ≤ (D_{33}^{Sp} - D_{33}(E_r)) D_{11}(E_r)` unconditionally for all `ν > 0`. -/
theorem law5_stellarator_bessel_corollary (hν : 0 < ν) (hsym : F.D31_sym = 0) :
    F.D31_pos ^ 2 ≤ (S.D33_Sp ν - F.D33) * F.D11 := by
  set x₁ : F.H_diss := F.embedDiss F.g₁_pos
  set x₃ : F.H_diss := F.embedDiss F.g₃_pos
  set xS : F.H_diss := F.embedDiss (ν⁻¹ • F.σ₃)
  set h : F.H_diss := xS - x₃
  have hx1 : ‖x₁‖ ^ 2 = F.D11 := (fe_D11_eq_norm_sq F).symm
  have hx3 : ‖x₃‖ ^ 2 = F.D33 := (fe_D33_eq_norm_sq F).symm
  have hxS : ‖xS‖ ^ 2 = S.D33_Sp ν := fe_gSp_norm_sq F hν
  have hx3_xS : ⟪x₃, xS⟫_ℝ = F.D33 := by rw [F.L_σ₃_pairing, real_inner_comm]; rfl
  have hx1_xS : ⟪x₁, xS⟫_ℝ = F.D31_pos := by rw [F.L_σ₃_pairing, real_inner_comm]; rfl
  have hx1_x3 : ⟪x₁, x₃⟫_ℝ = F.D31_sym := fe_inner_g1_g3 F
  have hh_sq : ‖h‖ ^ 2 = S.D33_Sp ν - F.D33 := by
    rw [norm_sub_sq_real, hxS, hx3, real_inner_comm x₃ xS, hx3_xS]; ring
  have hx1_h : ⟪x₁, h⟫_ℝ = F.D31_pos := by
    rw [inner_sub_right, hx1_xS, hx1_x3, hsym, sub_zero]
  have habs := abs_real_inner_le_norm x₁ h
  have hsq : ⟪x₁, h⟫_ℝ ^ 2 ≤ ‖x₁‖ ^ 2 * ‖h‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, mul_pow] at h1
  rw [hx1_h, hx1, hh_sq, mul_comm] at hsq
  exact hsq

/-- **Theorem 7.1(ii) — Universal 3D Bootstrap Ceiling:**
`|D_{31}(E_r)| ≤ √(D_{33}^{Sp} D_{11}(E_r))` unconditionally. -/
theorem law5_universal_bootstrap_ceiling (hν : 0 < ν) :
    |F.D31_pos| ≤ Real.sqrt (S.D33_Sp ν * F.D11) := by
  have hCS := abs_real_inner_le_norm (F.embedDiss F.g₁_pos) (F.embedDiss (ν⁻¹ • F.σ₃))
  have hpair : ⟪F.embedDiss F.g₁_pos, F.embedDiss (ν⁻¹ • F.σ₃)⟫_ℝ = F.D31_pos := by
    rw [F.L_σ₃_pairing, real_inner_comm]; rfl
  rw [hpair] at hCS
  have h1 : ‖F.embedDiss F.g₁_pos‖ = Real.sqrt F.D11 := by
    rw [fe_D11_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖F.embedDiss (ν⁻¹ • F.σ₃)‖ = Real.sqrt (S.D33_Sp ν) := by
    rw [← fe_gSp_norm_sq F hν, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, h2, mul_comm, ← Real.sqrt_mul (by rw [← fe_gSp_norm_sq F hν]; positivity)] at hCS
  exact hCS

/-- **Theorem 7.1(iii) — Finite-`E_r` Conductivity Lower Bound (Eq. (39)):**
If `V_tot(+E_r) σ_3` admits a finite-dissipation preimage `v_3 ∈ Ḣ_ν` satisfying
`⟪u, V_tot(+E_r) σ_3⟫ = ⟪ι_ν u, v_3⟫` and `‖v_3‖² = ν⁻¹ ((1/15)⟨(b·∇B)²⟩_ψ + (1/3)⟨(V_E B)²⟩_ψ)`,
then `D_{33}(E_r) / D_{33}^{Sp} ≥ law5CondLowerBound S ν Er` (and in particular `D_{33}(E_r) > 0`). -/
theorem law5_conductivity_lower_bound (hν : 0 < ν) (hB2 : 0 < S.B2Avg)
    (v₃ : F.H_diss)
    (hv₃_pair : ∀ u : F.H, ⟪u, F.V_pos F.σ₃⟫_ℝ = ⟪F.embedDiss u, v₃⟫_ℝ)
    (hv₃_norm : ‖v₃‖ ^ 2 = ν⁻¹ *
      ((1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) +
       (1 / 3 : ℝ) * S.fsa (fun θ ζ => (S.VE_spatial Er S.B θ ζ) ^ 2))) :
    F.D33 / S.D33_Sp ν ≥ law5CondLowerBound S ν Er ∧ 0 < F.D33 := by
  have heq := F.eq_g₃_pos F.σ₃
  have hV : ⟪F.σ₃, F.V_pos F.g₃_pos⟫_ℝ = -⟪F.g₃_pos, F.V_pos F.σ₃⟫_ℝ := by
    rw [F.V_pos_skew, real_inner_comm]
  rw [hV, hv₃_pair F.g₃_pos, real_inner_comm (F.embedDiss F.g₃_pos) (F.embedDiss F.σ₃)] at heq
  have hsub_eq : ⟪F.embedDiss F.g₃_pos, F.embedDiss F.σ₃ - v₃⟫_ℝ = ⟪F.σ₃, F.σ₃⟫_ℝ := by
    rw [inner_sub_right]; linarith
  -- Note ⟪embedDiss σ₃, v₃⟫ = ⟪σ₃, V_pos σ₃⟫ = 0!
  have horth : ⟪F.embedDiss F.σ₃, v₃⟫_ℝ = 0 := by
    rw [← hv₃_pair F.σ₃, fe_inner_self_V_pos_zero]
  have hnorm_rhs : ‖F.embedDiss F.σ₃ - v₃‖ ^ 2 =
      ‖F.embedDiss F.σ₃‖ ^ 2 + ‖v₃‖ ^ 2 := by
    rw [norm_sub_sq_real, horth]; ring
  have hnorm_σ3 : ‖F.embedDiss F.σ₃‖ ^ 2 = ν * (S.B2Avg / 3) := by
    have h := F.L_σ₃_pairing F.σ₃
    rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      F.σ₃_norm_sq] at h
    have hνne : ν ≠ 0 := ne_of_gt hν
    field_simp [hνne] at h ⊢
    linarith
  have hCS : (‖F.σ₃‖ ^ 2) ^ 2 ≤ F.D33 * (‖F.embedDiss F.σ₃‖ ^ 2 + ‖v₃‖ ^ 2) := by
    have h := abs_real_inner_le_norm (F.embedDiss F.g₃_pos) (F.embedDiss F.σ₃ - v₃)
    have hsq : |⟪F.embedDiss F.g₃_pos, F.embedDiss F.σ₃ - v₃⟫_ℝ| ^ 2 ≤
        (‖F.embedDiss F.g₃_pos‖ * ‖F.embedDiss F.σ₃ - v₃‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, ← fe_D33_eq_norm_sq, hnorm_rhs, hsub_eq, real_inner_self_eq_norm_sq] at hsq
    exact hsq
  rw [F.σ₃_norm_sq, hnorm_σ3, hv₃_norm] at hCS
  set A : ℝ := S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2)
  set C : ℝ := S.fsa (fun θ ζ => (S.VE_spatial Er S.B θ ζ) ^ 2)
  have hD33Sp_pos : 0 < S.D33_Sp ν := by
    unfold BoozerSurface.D33_Sp; positivity
  have hdenom_pos : 0 < ν * (S.B2Avg / 3) + ν⁻¹ * (1 / 15 * A + 1 / 3 * C) := by
    have h1 : 0 < ν * (S.B2Avg / 3) := by positivity
    have h2 : 0 ≤ ν⁻¹ * (1 / 15 * A + 1 / 3 * C) := by
      rw [← hv₃_norm]; positivity
    linarith
  have hD33_pos : 0 < F.D33 := by
    have hpos_lhs : 0 < (S.B2Avg / 3) ^ 2 := by positivity
    nlinarith
  refine ⟨?_, hD33_pos⟩
  unfold law5CondLowerBound BoozerSurface.D33_Sp
  rw [ge_iff_le]
  have hden2 : 0 < 1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg) := by
    have hrel : ν * (S.B2Avg / 3) + ν⁻¹ * (1 / 15 * A + 1 / 3 * C) =
        (ν * S.B2Avg / 3) * (1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg)) := by
      field_simp [ne_of_gt hν, ne_of_gt hB2]; ring
    have hfac : 0 < ν * S.B2Avg / 3 := by positivity
    nlinarith
  have hfinal : S.B2Avg / (3 * ν) ≤ F.D33 * (1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg)) := by
    have hmul : (S.B2Avg / (3 * ν)) * (ν * (S.B2Avg / 3) + ν⁻¹ * (1 / 15 * A + 1 / 3 * C)) =
        (S.B2Avg / 3) ^ 2 * (1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg)) := by
      field_simp [ne_of_gt hν, ne_of_gt hB2]; ring
    have h1 : (S.B2Avg / 3) ^ 2 * (1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg)) ≤
        F.D33 * (1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg)) *
          (ν * (S.B2Avg / 3) + ν⁻¹ * (1 / 15 * A + 1 / 3 * C)) := by
      nlinarith
    nlinarith
  change (1 + A / (5 * ν ^ 2 * S.B2Avg) + C / (ν ^ 2 * S.B2Avg))⁻¹ ≤ F.D33 / (S.B2Avg / (3 * ν))
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hden2]
  linarith

end Law5Mono

section Law5MultiSpecies

variable {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ} (M : FiniteErMultiSpecies S S_sp m_drv Er)

lemma fems_inner_self_V_pos_zero (u : M.H) : ⟪u, M.V_pos u⟫_ℝ = 0 := by
  have h := M.V_pos_skew u u
  have hsym : ⟪M.V_pos u, u⟫_ℝ = ⟪u, M.V_pos u⟫_ℝ := real_inner_comm u (M.V_pos u)
  linarith

lemma fems_L_rad_sym_eq (α β : Fin m_drv) :
    M.L_rad_sym α β = ⟪M.embedK (M.g_rad_pos α), M.embedK (M.g_rad_pos β)⟫_ℝ := by
  have h1 := M.eq_g_rad_pos β (M.g_rad_pos α)
  have h2 := M.eq_g_rad_pos α (M.g_rad_pos β)
  have hV : ⟪M.g_rad_pos β, M.V_pos (M.g_rad_pos α)⟫_ℝ =
      -⟪M.g_rad_pos α, M.V_pos (M.g_rad_pos β)⟫_ℝ := by
    rw [M.V_pos_skew, real_inner_comm]
  have hK : ⟪M.embedK (M.g_rad_pos β), M.embedK (M.g_rad_pos α)⟫_ℝ =
      ⟪M.embedK (M.g_rad_pos α), M.embedK (M.g_rad_pos β)⟫_ℝ := real_inner_comm _ _
  simp only [FiniteErMultiSpecies.L_rad_sym, FiniteErMultiSpecies.L_rad, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  rw [real_inner_comm (M.g_rad_pos β) (M.s_rad α), real_inner_comm (M.g_rad_pos α) (M.s_rad β)]
  linarith

lemma fems_inner_grad_gE (α : Fin m_drv) :
    ⟪M.embedK (M.g_rad_pos α), M.embedK M.g_E_pos⟫_ℝ = M.L_sym α := by
  have h1 := M.eq_g_E_pos (M.g_rad_pos α)
  have h2 := M.eq_g_rad_pos α M.g_E_pos
  have hV : ⟪M.g_E_pos, M.V_pos (M.g_rad_pos α)⟫_ℝ = -⟪M.g_rad_pos α, M.V_pos M.g_E_pos⟫_ℝ := by
    rw [M.V_pos_skew, real_inner_comm]
  have hK : ⟪M.embedK M.g_E_pos, M.embedK (M.g_rad_pos α)⟫_ℝ =
      ⟪M.embedK (M.g_rad_pos α), M.embedK M.g_E_pos⟫_ℝ := real_inner_comm _ _
  unfold FiniteErMultiSpecies.L_sym FiniteErMultiSpecies.L_BS FiniteErMultiSpecies.L_Ware
  rw [real_inner_comm (M.g_rad_pos α) M.s_E, real_inner_comm M.g_E_pos (M.s_rad α)]
  linarith

lemma fems_sigma_nc_eq : M.sigma_nc = ‖M.embedK M.g_E_pos‖ ^ 2 := by
  have h := M.eq_g_E_pos M.g_E_pos
  rw [fems_inner_self_V_pos_zero, zero_add, real_inner_self_eq_norm_sq] at h
  change ⟪M.s_E, M.g_E_pos⟫_ℝ = _
  rw [real_inner_comm, ← h]

lemma fems_sigma_Sp_eq : M.sigma_Sp = ‖M.embedK M.g_Sp‖ ^ 2 := by
  have h := M.eq_g_Sp M.g_Sp
  rw [real_inner_self_eq_norm_sq] at h
  change ⟪M.s_E, M.g_Sp⟫_ℝ = _
  rw [real_inner_comm, ← h]

/-- **Theorem 7.1(iv) — Multi-Species Onsager–Casimir:** `(L_Ware(E_r))_α = -(L_BS(-E_r))_α`. -/
theorem law5_ms_onsager_casimir (α : Fin m_drv) :
    M.L_Ware α = -⟪M.s_E, M.g_rad_neg α⟫_ℝ := by
  have h1 := M.eq_g_rad_neg α (M.J M.g_E_pos)
  have h2 := M.eq_g_E_pos (M.J (M.g_rad_neg α))
  have hV : ⟪M.J M.g_E_pos, M.V_neg (M.g_rad_neg α)⟫_ℝ =
      ⟪M.J (M.g_rad_neg α), M.V_pos M.g_E_pos⟫_ℝ := by
    have hstep := M.JV_neg_J_adj (M.J (M.g_rad_neg α)) M.g_E_pos
    rw [M.J_invol] at hstep
    have hJ := M.J.inner_map_map (M.J M.g_E_pos) (M.V_neg (M.g_rad_neg α))
    rw [M.J_invol] at hJ
    rw [← hJ, real_inner_comm (M.J (M.V_neg (M.g_rad_neg α))) M.g_E_pos, hstep]
  have hK : ⟪M.embedK (M.J M.g_E_pos), M.embedK (M.g_rad_neg α)⟫_ℝ =
      ⟪M.embedK (M.J (M.g_rad_neg α)), M.embedK M.g_E_pos⟫_ℝ := by
    have h := M.J_diss_iso (M.J M.g_E_pos) (M.g_rad_neg α)
    rw [M.J_invol] at h
    rw [← h, real_inner_comm]
  have hs1 : ⟪M.J M.g_E_pos, M.s_rad α⟫_ℝ = ⟪M.g_E_pos, M.s_rad α⟫_ℝ := by
    have h := M.J.inner_map_map (M.J M.g_E_pos) (M.s_rad α)
    rw [M.J_invol, M.J_s_rad] at h
    exact h.symm
  have hsE : ⟪M.J (M.g_rad_neg α), M.s_E⟫_ℝ = -⟪M.g_rad_neg α, M.s_E⟫_ℝ := by
    have h := M.J.inner_map_map (M.J (M.g_rad_neg α)) M.s_E
    rw [M.J_invol, M.J_s_E, inner_neg_right] at h
    exact h.symm
  change ⟪M.s_rad α, M.g_E_pos⟫_ℝ = -⟪M.s_E, M.g_rad_neg α⟫_ℝ
  rw [real_inner_comm M.g_E_pos (M.s_rad α), real_inner_comm (M.g_rad_neg α) M.s_E]
  linarith

/-- **Theorem 7.1(iv) — Multi-Species Multiplicative Loewner Bound (Eq. (40)).** -/
theorem law5_ms_loewner_multiplicative :
    ((M.sigma_nc * (M.sigma_Sp - M.sigma_nc)) • M.L_rad_sym -
      (M.sigma_Sp - M.sigma_nc) • Matrix.vecMulVec M.L_sym M.L_sym -
      M.sigma_nc • Matrix.vecMulVec M.L_anti M.L_anti).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext α β
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    have hsym : M.L_rad_sym β α = M.L_rad_sym α β := by
      rw [fems_L_rad_sym_eq, fems_L_rad_sym_eq, real_inner_comm]
    rw [hsym, mul_comm (M.L_sym β), mul_comm (M.L_anti β)]
  · intro c
    set x₁ : M.H_diss := ∑ α : Fin m_drv, c α • M.embedK (M.g_rad_pos α)
    set xE : M.H_diss := M.embedK M.g_E_pos
    set xS : M.H_diss := M.embedK M.g_Sp
    set h : M.H_diss := xS - xE
    have hx1 : ‖x₁‖ ^ 2 = dotProduct c (M.L_rad_sym.mulVec c) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x₁, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
        Matrix.mulVec, Finset.mul_sum, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [fems_L_rad_sym_eq, real_inner_comm (M.embedK (M.g_rad_pos α)) (M.embedK (M.g_rad_pos β))]; ring
    have hxE : ‖xE‖ ^ 2 = M.sigma_nc := (fems_sigma_nc_eq M).symm
    have hxS : ‖xS‖ ^ 2 = M.sigma_Sp := (fems_sigma_Sp_eq M).symm
    have hxE_xS : ⟪xE, xS⟫_ℝ = M.sigma_nc := by
      rw [M.eq_g_Sp M.g_E_pos, real_inner_comm]; rfl
    have hx1_xE : ⟪x₁, xE⟫_ℝ = dotProduct c M.L_sym := by
      simp only [x₁, sum_inner, inner_smul_left, RCLike.conj_to_real, dotProduct]
      refine Finset.sum_congr rfl fun α _ => by rw [fems_inner_grad_gE]
    have hx1_xS : ⟪x₁, xS⟫_ℝ = dotProduct c M.L_BS := by
      simp only [x₁, sum_inner, inner_smul_left, RCLike.conj_to_real, dotProduct]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [M.eq_g_Sp (M.g_rad_pos α), real_inner_comm]; rfl
    have hxE_h : ⟪xE, h⟫_ℝ = 0 := by
      rw [inner_sub_right, hxE_xS, real_inner_self_eq_norm_sq, hxE, sub_self]
    have hh_sq : ‖h‖ ^ 2 = M.sigma_Sp - M.sigma_nc := by
      rw [norm_sub_sq_real, hxS, hxE, real_inner_comm xE xS, hxE_xS]; ring
    have hx1_h : ⟪x₁, h⟫_ℝ = dotProduct c M.L_anti := by
      rw [inner_sub_right, hx1_xS, hx1_xE]
      simp only [dotProduct, FiniteErMultiSpecies.L_sym, FiniteErMultiSpecies.L_anti]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hvv_sym : dotProduct c ((Matrix.vecMulVec M.L_sym M.L_sym).mulVec c) =
        (dotProduct c M.L_sym) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      calc ∑ i : Fin m_drv, c i * ∑ j : Fin m_drv, M.L_sym i * M.L_sym j * c j
          = ∑ i : Fin m_drv, (c i * M.L_sym i) * ∑ j : Fin m_drv, c j * M.L_sym j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin m_drv, c i * M.L_sym i) * (∑ j : Fin m_drv, c j * M.L_sym j) := by
              rw [← Finset.sum_mul]
    have hvv_anti : dotProduct c ((Matrix.vecMulVec M.L_anti M.L_anti).mulVec c) =
        (dotProduct c M.L_anti) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      calc ∑ i : Fin m_drv, c i * ∑ j : Fin m_drv, M.L_anti i * M.L_anti j * c j
          = ∑ i : Fin m_drv, (c i * M.L_anti i) * ∑ j : Fin m_drv, c j * M.L_anti j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin m_drv, c i * M.L_anti i) * (∑ j : Fin m_drv, c j * M.L_anti j) := by
              rw [← Finset.sum_mul]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hvv_sym, hvv_anti]
    rw [← hx1]
    have hnc_nn : 0 ≤ M.sigma_nc := by rw [← hxE]; positivity
    have hdef_nn : 0 ≤ M.sigma_Sp - M.sigma_nc := by rw [← hh_sq]; positivity
    by_cases hnc0 : M.sigma_nc = 0
    · have hxE0 : xE = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hxE.trans hnc0))
      have hsym0 : dotProduct c M.L_sym = 0 := by rw [← hx1_xE, hxE0, inner_zero_right]
      rw [hnc0, hsym0]; ring_nf; linarith
    · by_cases hdef0 : M.sigma_Sp - M.sigma_nc = 0
      · have hh0 : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hh_sq.trans hdef0))
        have hanti0 : dotProduct c M.L_anti = 0 := by rw [← hx1_h, hh0, inner_zero_right]
        rw [hdef0, hanti0]; ring_nf; linarith
      · set a : ℝ := M.sigma_nc * (M.sigma_Sp - M.sigma_nc)
        set b : ℝ := dotProduct c M.L_sym * (M.sigma_Sp - M.sigma_nc)
        set d : ℝ := dotProduct c M.L_anti * M.sigma_nc
        have hnn : 0 ≤ ‖a • x₁ - b • xE - d • h‖ ^ 2 := sq_nonneg _
        have hexp : ‖a • x₁ - b • xE - d • h‖ ^ 2 =
            a * (M.sigma_nc * (M.sigma_Sp - M.sigma_nc) * ‖x₁‖ ^ 2 -
              (M.sigma_Sp - M.sigma_nc) * (dotProduct c M.L_sym) ^ 2 -
              M.sigma_nc * (dotProduct c M.L_anti) ^ 2) := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, hxE, hh_sq, hx1_xE, hx1_h, hxE_h]
          have h1 : ⟪xE, x₁⟫_ℝ = dotProduct c M.L_sym := by rw [real_inner_comm]; exact hx1_xE
          have h2 : ⟪h, x₁⟫_ℝ = dotProduct c M.L_anti := by rw [real_inner_comm]; exact hx1_h
          have h3 : ⟪h, xE⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxE_h
          rw [h1, h2, h3]
          simp only [a, b, d]
          ring
        have ha_pos : 0 < a :=
          mul_pos (lt_of_le_of_ne hnc_nn (Ne.symm hnc0))
                  (lt_of_le_of_ne hdef_nn (Ne.symm hdef0))
        rw [hexp] at hnn
        nlinarith

/-- **Theorem 7.1(iv) — Unconditional Strict Positivity `σ_nc(E_r) > 0` (by Quasineutrality):**
If `S_sp > 0` and `⟨B²⟩_ψ > 0`, then `0 < σ_nc(E_r)` unconditionally (without assuming `E_r = 0`). -/
theorem law5_ms_sigma_nc_pos (hS : 0 < S_sp) (hB2 : 0 < S.B2Avg) :
    0 < M.sigma_nc := by
  have hnn : 0 ≤ M.sigma_nc := by rw [fems_sigma_nc_eq]; positivity
  by_contra hle
  have h0 : M.sigma_nc = 0 := le_antisymm (not_lt.mp hle) hnn
  have hk : M.embedK M.g_E_pos = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((fems_sigma_nc_eq M).symm.trans h0))
  rcases M.u_test_kerK M.g_E_pos hk with ⟨c, hc⟩
  -- For every species a: (q_a / T) ⟨B²⟩ = ⟪u^(a), s_E⟫ = -⟪V_pos u^(a), g_E⟫ = -m_a * c
  have hspec : ∀ a : Fin S_sp, M.params.q a * S.B2Avg / M.params.T = -M.params.m a * c := by
    intro a
    have h1 := M.eq_g_E_pos (M.u_test a)
    rw [hk, inner_zero_right, add_zero, M.u_test_sE a, M.V_pos_skew, hc a] at h1
    have hdiv : M.params.q a / M.params.T * S.B2Avg = M.params.q a * S.B2Avg / M.params.T := by ring
    linarith
  -- Multiply by n_a and sum over a: LHS = 0 by quasineutrality, RHS = -c * ∑ m_a n_a
  have hsum : ∑ a : Fin S_sp, (-M.params.m a * c) * M.params.n a = 0 := by
    have hL : ∑ a : Fin S_sp, (M.params.q a * S.B2Avg / M.params.T) * M.params.n a = 0 := by
      have hfac : ∑ a : Fin S_sp, (M.params.q a * S.B2Avg / M.params.T) * M.params.n a =
          (S.B2Avg / M.params.T) * ∑ a : Fin S_sp, M.params.q a * M.params.n a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, M.params.quasineutral, mul_zero]
    rw [← hL]
    refine Finset.sum_congr rfl fun a _ => by rw [hspec a]
  have hmass_pos : 0 < ∑ a : Fin S_sp, M.params.m a * M.params.n a := by
    have : Nonempty (Fin S_sp) := ⟨⟨0, hS⟩⟩
    exact Finset.sum_pos (fun a _ => mul_pos (M.params.m_pos a) (M.params.n_pos a)) Finset.univ_nonempty
  have hc0 : c = 0 := by
    have hrewrite : ∑ a : Fin S_sp, (-M.params.m a * c) * M.params.n a =
        -c * ∑ a : Fin S_sp, M.params.m a * M.params.n a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrewrite] at hsum
    have hne : ∑ a : Fin S_sp, M.params.m a * M.params.n a ≠ 0 := ne_of_gt hmass_pos
    rcases mul_eq_zero.mp hsum with hneg | hzero
    · linarith
    · exact absurd hzero hne
  -- Contradiction: q_0 * ⟨B²⟩ / T = 0 despite q_0 ≠ 0, ⟨B²⟩ > 0, T > 0!
  have ha0 := hspec ⟨0, hS⟩
  rw [hc0, mul_zero] at ha0
  have hne : M.params.q ⟨0, hS⟩ * S.B2Avg / M.params.T ≠ 0 :=
    div_ne_zero (mul_ne_zero (M.params.q_ne_zero ⟨0, hS⟩) (ne_of_gt hB2))
      (ne_of_gt M.params.T_pos)
  exact hne ha0

/-- **Theorem 7.1(iv) — Strict Upper Endpoint:** `σ_nc(E_r) < σ_Sp ↔ ¬ S.IsConstB`. -/
theorem law5_ms_sigma_strict_iff :
    M.sigma_nc < M.sigma_Sp ↔ ¬ S.IsConstB := by
  have hnorm : ‖M.embedK M.g_Sp - M.embedK M.g_E_pos‖ ^ 2 = M.sigma_Sp - M.sigma_nc := by
    rw [norm_sub_sq_real, ← fems_sigma_Sp_eq, ← fems_sigma_nc_eq]
    have h : ⟪M.embedK M.g_Sp, M.embedK M.g_E_pos⟫_ℝ = M.sigma_nc := by
      rw [real_inner_comm, M.eq_g_Sp M.g_E_pos, real_inner_comm]; rfl
    rw [h]; ring
  have hnn : 0 ≤ M.sigma_Sp - M.sigma_nc := by rw [← hnorm]; positivity
  have heq_iff : M.sigma_Sp - M.sigma_nc = 0 ↔ S.IsConstB := by
    rw [← hnorm, sq_eq_zero_iff, norm_eq_zero, ← M.spitzer_streaming_zero_iff]
    constructor
    · intro h0
      refine ⟨M.g_E_pos - M.g_Sp, ?_, ?_⟩
      · rw [map_sub]; exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm
      · have hsum : M.g_Sp + (M.g_E_pos - M.g_Sp) = M.g_E_pos := by abel
        rw [hsum]
        apply ext_inner_left ℝ
        intro u
        have h1 := M.eq_g_E_pos u
        have h2 := M.eq_g_Sp u
        have hKeq : M.embedK M.g_E_pos = M.embedK M.g_Sp := (sub_eq_zero.mp h0).symm
        rw [hKeq, h2] at h1
        rw [inner_zero_right]; linarith
    · rintro ⟨k, hkK, hkV⟩
      have h1 := M.eq_g_E_pos (M.g_E_pos - (M.g_Sp + k))
      have h2 : ⟪M.g_E_pos - (M.g_Sp + k), M.V_pos (M.g_Sp + k)⟫_ℝ +
          ⟪M.embedK (M.g_E_pos - (M.g_Sp + k)), M.embedK (M.g_Sp + k)⟫_ℝ =
          ⟪M.g_E_pos - (M.g_Sp + k), M.s_E⟫_ℝ := by
        rw [hkV, inner_zero_right, zero_add, map_add, hkK, add_zero, M.eq_g_Sp]
      have hsub : ⟪M.g_E_pos - (M.g_Sp + k), M.V_pos (M.g_E_pos - (M.g_Sp + k))⟫_ℝ +
          ⟪M.embedK (M.g_E_pos - (M.g_Sp + k)), M.embedK (M.g_E_pos - (M.g_Sp + k))⟫_ℝ = 0 := by
        have hVsub : ⟪M.g_E_pos - (M.g_Sp + k), M.V_pos (M.g_E_pos - (M.g_Sp + k))⟫_ℝ =
            ⟪M.g_E_pos - (M.g_Sp + k), M.V_pos M.g_E_pos⟫_ℝ -
            ⟪M.g_E_pos - (M.g_Sp + k), M.V_pos (M.g_Sp + k)⟫_ℝ := by
          rw [map_sub, inner_sub_right]
        have hKsub : ⟪M.embedK (M.g_E_pos - (M.g_Sp + k)), M.embedK (M.g_E_pos - (M.g_Sp + k))⟫_ℝ =
            ⟪M.embedK (M.g_E_pos - (M.g_Sp + k)), M.embedK M.g_E_pos⟫_ℝ -
            ⟪M.embedK (M.g_E_pos - (M.g_Sp + k)), M.embedK (M.g_Sp + k)⟫_ℝ := by
          rw [map_sub M.embedK, inner_sub_right]
        linarith
      rw [fems_inner_self_V_pos_zero, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
        norm_eq_zero, map_sub, map_add, hkK, add_zero] at hsub
      exact sub_eq_zero.mpr (sub_eq_zero.mp hsub).symm
  constructor
  · intro hlt hconst
    linarith [heq_iff.mpr hconst]
  · intro hnc
    have hne : M.sigma_Sp - M.sigma_nc ≠ 0 := fun h => hnc (heq_iff.mp h)
    linarith [lt_of_le_of_ne hnn hne.symm]

/-- **Theorem 7.1(iv) — Multi-Species Ratio Loewner Bound (Eq. (41)):**
Whenever `S_sp > 0`, `⟨B²⟩_ψ > 0`, and `¬ S.IsConstB`,
`(L_rad + L_radᵀ)/2 ⪰ σ_nc⁻¹ L_sym L_symᵀ + (σ_Sp - σ_nc)⁻¹ L_anti L_antiᵀ`. -/
theorem law5_ms_loewner_ratio (hS : 0 < S_sp) (hB2 : 0 < S.B2Avg) (hnc : ¬ S.IsConstB) :
    (M.L_rad_sym - M.sigma_nc⁻¹ • Matrix.vecMulVec M.L_sym M.L_sym -
      (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_anti M.L_anti).PosSemidef := by
  have hpos1 : 0 < M.sigma_nc := law5_ms_sigma_nc_pos M hS hB2
  have hpos2 : 0 < M.sigma_Sp - M.sigma_nc := by
    have h := (law5_ms_sigma_strict_iff M).mpr hnc; linarith
  have hprod : 0 < M.sigma_nc * (M.sigma_Sp - M.sigma_nc) := mul_pos hpos1 hpos2
  have hmult := (Matrix.posSemidef_iff_dotProduct_mulVec).mp (law5_ms_loewner_multiplicative M)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have heq : M.L_rad_sym - M.sigma_nc⁻¹ • Matrix.vecMulVec M.L_sym M.L_sym -
      (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_anti M.L_anti =
      (M.sigma_nc * (M.sigma_Sp - M.sigma_nc))⁻¹ •
        ((M.sigma_nc * (M.sigma_Sp - M.sigma_nc)) • M.L_rad_sym -
          (M.sigma_Sp - M.sigma_nc) • Matrix.vecMulVec M.L_sym M.L_sym -
          M.sigma_nc • Matrix.vecMulVec M.L_anti M.L_anti) := by
    ext α β
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
  rw [heq]
  refine ⟨?_, fun c => ?_⟩
  · ext α β
    have hH := congrFun (congrFun hmult.1 α) β
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul] at hH ⊢
    rw [hH]
  · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (le_of_lt (inv_pos.mpr hprod)) (hmult.2 c)

end Law5MultiSpecies

/-! ### Remark 7.2: `P_0`-Projection Coupling at Finite `E_r` -/

/-- **Remark 7.2:** Projecting `(V_∥ + V_E(E_r) + ν L) g_1 = σ_1` onto `P_0(ξ)` couples
the isotropic density perturbation `g_{1,0}^+` via `V_E g_{1,0}^+` into parallel flow
continuity: `B · ∇(u_1 / B) + V_E g_{1,0}^+ = (2/3) γ`, where `u_1 = (1/√3) g_{1,1}^-`. -/
theorem remark7_2_p0_coupling (S : BoozerSurface) (Er : ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (θ ζ : ℝ)
    (h1_smooth : DifferentiableAt ℝ (fun t => g 1 t ζ) θ ∧ DifferentiableAt ℝ (fun z => g 1 θ z) ζ)
    (hB_smooth : DifferentiableAt ℝ (fun t => S.B t ζ) θ ∧ DifferentiableAt ℝ (fun z => S.B θ z) ζ)
    (hEq : VparLeg S g 0 θ ζ + VELeg S Er g 0 θ ζ = (2 / 3 : ℝ) * S.gamma θ ζ) :
    S.BdotGrad (fun t z => (g 1 t z / Real.sqrt 3) / S.B t z) θ ζ +
      S.VE_spatial Er (g 0) θ ζ = (2 / 3 : ℝ) * S.gamma θ ζ := by
  have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hc1 : legCoeff 1 = 1 / Real.sqrt 3 := by
    unfold legCoeff; norm_num
  have hVpar0 : VparLeg S g 0 θ ζ =
      (1 / Real.sqrt 3) * (S.parDeriv (g 1) θ ζ - (S.parDeriv S.B θ ζ / S.B θ ζ) * g 1 θ ζ) := by
    unfold VparLeg
    simp [hc1]
  have hdθ_div : dθ (fun t z => (g 1 t z / Real.sqrt 3) / S.B t z) θ ζ =
      ((dθ (g 1) θ ζ / Real.sqrt 3) * S.B θ ζ - (g 1 θ ζ / Real.sqrt 3) * dθ S.B θ ζ) /
        (S.B θ ζ) ^ 2 := by
    unfold dθ
    have h1 : HasDerivAt (fun t => g 1 t ζ / Real.sqrt 3) (deriv (fun t => g 1 t ζ) θ / Real.sqrt 3) θ :=
      h1_smooth.1.hasDerivAt.div_const (Real.sqrt 3)
    have h2 : HasDerivAt (fun t => S.B t ζ) (deriv (fun t => S.B t ζ) θ) θ :=
      hB_smooth.1.hasDerivAt
    exact (h1.div h2 hBne).deriv
  have hdζ_div : dζ (fun t z => (g 1 t z / Real.sqrt 3) / S.B t z) θ ζ =
      ((dζ (g 1) θ ζ / Real.sqrt 3) * S.B θ ζ - (g 1 θ ζ / Real.sqrt 3) * dζ S.B θ ζ) /
        (S.B θ ζ) ^ 2 := by
    unfold dζ
    have h1 : HasDerivAt (fun z => g 1 θ z / Real.sqrt 3) (deriv (fun z => g 1 θ z) ζ / Real.sqrt 3) ζ :=
      h1_smooth.2.hasDerivAt.div_const (Real.sqrt 3)
    have h2 : HasDerivAt (fun z => S.B θ z) (deriv (fun z => S.B θ z) ζ) ζ :=
      hB_smooth.2.hasDerivAt
    exact (h1.div h2 hBne).deriv
  have hBdot : S.BdotGrad (fun t z => (g 1 t z / Real.sqrt 3) / S.B t z) θ ζ = VparLeg S g 0 θ ζ := by
    rw [hVpar0]
    unfold BoozerSurface.BdotGrad BoozerSurface.parDeriv
    rw [hdθ_div, hdζ_div]
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    field_simp [hBne, hsq3, hCB]
    ring
  rw [hBdot]
  exact hEq

end NeoclassicalLaws
