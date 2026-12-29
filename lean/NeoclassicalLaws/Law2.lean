-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Law 2: Multi-Species Rosenbluth–Landau Onsager–Schur Matrix Law (Theorem 4.1)

Proves Theorem 4.1 completely from the primitive operator equations of `MultiSpeciesZeroEr`:
1. Exact dissipation norms, Onsager–Casimir parity cancellation `E(g_α, g_E) = 0`,
   Spitzer vector `Y = ι_K(g_E - g_Sp)` with `‖Y‖² = σ_Sp - σ_nc` and `⟪ι_K g_c, Y⟫ = -cᵀ L_BS`.
2. Exact-quasisymmetry vanishing `L_rad^{(1/ν)} = 0` whenever radial drives satisfy `s_α = V χ_α`.
3. Three-way mutual orthogonality `S_{1/ν}^{MS} ⊥ S_{PS}^{MS} ⊥ span{Y}` for arbitrary mass ratios.
4. Universal Loewner matrix inequality `(σ_Sp - σ_nc)(L_rad - L_rad^{(1/ν)} - L_rad^{PS,fl}) ⪰ L_BS L_BSᵀ`.
5. Non-degeneracy `σ_nc < σ_Sp ↔ ¬ S.IsConstB` and the ratio Loewner inequality.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace NeoclassicalLaws

section Law2Proof

variable {S : BoozerSurface} {S_sp m_drv : ℕ} (M : MultiSpeciesZeroEr S S_sp m_drv)

/-! ### Step 0: Basic Parity & Operator Identities -/

lemma ms_inner_self_V_zero (u : M.H) : ⟪u, M.V u⟫_ℝ = 0 := by
  have h := M.V_skew u u
  have hsym : ⟪M.V u, u⟫_ℝ = ⟪u, M.V u⟫_ℝ := real_inner_comm u (M.V u)
  linarith

lemma ms_inner_J_eq (u v : M.H) : ⟪M.J u, M.J v⟫_ℝ = ⟪u, v⟫_ℝ :=
  M.J.inner_map_map u v

lemma ms_inner_J_diss_eq (x y : M.H_diss) : ⟪M.J_diss x, M.J_diss y⟫_ℝ = ⟪x, y⟫_ℝ :=
  M.J_diss.inner_map_map x y

lemma ms_orth_even_odd_diss {x y : M.H_diss} (hx : M.J_diss x = x) (hy : M.J_diss y = -y) :
    ⟪x, y⟫_ℝ = 0 := by
  have h := ms_inner_J_diss_eq M x y
  rw [hx, hy, inner_neg_right] at h
  linarith

lemma ms_eq_J_g_rad (α : Fin m_drv) (u : M.H) :
    -⟪u, M.V (M.J (M.g_rad α))⟫_ℝ + ⟪M.embedK u, M.embedK (M.J (M.g_rad α))⟫_ℝ =
      ⟪u, M.s_rad α⟫_ℝ := by
  have h := M.eq_g_rad α (M.J u)
  have h1 : ⟪M.J u, M.V (M.g_rad α)⟫_ℝ = -⟪u, M.V (M.J (M.g_rad α))⟫_ℝ := by
    have hstep := ms_inner_J_eq M (M.J u) (M.V (M.g_rad α))
    rw [M.J_invol u, M.JV_J (M.g_rad α), inner_neg_right] at hstep
    exact hstep.symm
  have h2 : ⟪M.embedK (M.J u), M.embedK (M.g_rad α)⟫_ℝ =
      ⟪M.embedK u, M.embedK (M.J (M.g_rad α))⟫_ℝ := by
    rw [M.embedK_J u, M.embedK_J (M.g_rad α)]
    have hstep := ms_inner_J_diss_eq M (M.J_diss (M.embedK u)) (M.embedK (M.g_rad α))
    rw [M.J_diss_invol] at hstep
    exact hstep.symm
  have h3 : ⟪M.J u, M.s_rad α⟫_ℝ = ⟪u, M.s_rad α⟫_ℝ := by
    have hstep := ms_inner_J_eq M (M.J u) (M.s_rad α)
    rw [M.J_invol u, M.J_s_rad α] at hstep
    exact hstep.symm
  rw [h1, h2, h3] at h
  exact h

/-! ### Step 1: Onsager–Casimir Symmetry, Dissipation Norms, and Spitzer Vector `Y` -/

/-- Onsager–Casimir antisymmetry `⟨⟨s_α, g_E⟩⟩ = -⟨⟨s_E, g_α⟩⟩ = -(L_BS)_α`. -/
theorem ms_onsager_antisymm (α : Fin m_drv) :
    ⟪M.s_rad α, M.g_E⟫_ℝ = -M.L_BS α := by
  have h1 := ms_eq_J_g_rad M α M.g_E
  have h2 := M.eq_g_E (M.J (M.g_rad α))
  have hV : -⟪M.g_E, M.V (M.J (M.g_rad α))⟫_ℝ = ⟪M.J (M.g_rad α), M.V M.g_E⟫_ℝ := by
    rw [M.V_skew M.g_E (M.J (M.g_rad α)), neg_neg, real_inner_comm]
  have hK : ⟪M.embedK M.g_E, M.embedK (M.J (M.g_rad α))⟫_ℝ =
      ⟪M.embedK (M.J (M.g_rad α)), M.embedK M.g_E⟫_ℝ := real_inner_comm _ _
  have hLHS : ⟪M.g_E, M.s_rad α⟫_ℝ = ⟪M.J (M.g_rad α), M.s_E⟫_ℝ := by
    rw [← h1, hV, hK, h2]
  have hJ : ⟪M.J (M.g_rad α), M.s_E⟫_ℝ = -⟪M.g_rad α, M.s_E⟫_ℝ := by
    have hs := ms_inner_J_eq M (M.J (M.g_rad α)) M.s_E
    rw [M.J_invol, M.J_s_E, inner_neg_right] at hs
    exact hs.symm
  rw [real_inner_comm M.g_E (M.s_rad α), hLHS, hJ, real_inner_comm M.s_E (M.g_rad α)]
  rfl

/-- Symmetry and dissipation inner product of `L_rad`: `(L_rad)_{αβ} = ⟪ι_K g_α, ι_K g_β⟫`. -/
theorem ms_L_rad_eq_diss (α β : Fin m_drv) :
    M.L_rad α β = ⟪M.embedK (M.g_rad α), M.embedK (M.g_rad β)⟫_ℝ := by
  have h1 := M.eq_g_rad β (M.g_rad α)
  have h2 := ms_eq_J_g_rad M α (M.J (M.g_rad β))
  have hJ1 : ⟪M.J (M.g_rad β), M.s_rad α⟫_ℝ = ⟪M.g_rad β, M.s_rad α⟫_ℝ := by
    have hs := ms_inner_J_eq M (M.J (M.g_rad β)) (M.s_rad α)
    rw [M.J_invol, M.J_s_rad] at hs
    exact hs.symm
  have hV : -⟪M.J (M.g_rad β), M.V (M.J (M.g_rad α))⟫_ℝ = ⟪M.g_rad β, M.V (M.g_rad α)⟫_ℝ := by
    have hs := ms_inner_J_eq M (M.J (M.g_rad β)) (M.V (M.J (M.g_rad α)))
    rw [M.J_invol, M.JV_J, M.J_invol, inner_neg_right] at hs
    linarith
  have hK : ⟪M.embedK (M.J (M.g_rad β)), M.embedK (M.J (M.g_rad α))⟫_ℝ =
      ⟪M.embedK (M.g_rad β), M.embedK (M.g_rad α)⟫_ℝ := by
    rw [M.embedK_J, M.embedK_J, ms_inner_J_diss_eq]
  rw [hJ1, hV, hK] at h2
  have hVskew : ⟪M.g_rad β, M.V (M.g_rad α)⟫_ℝ = -⟪M.g_rad α, M.V (M.g_rad β)⟫_ℝ := by
    rw [M.V_skew, real_inner_comm]
  have hKcomm : ⟪M.embedK (M.g_rad β), M.embedK (M.g_rad α)⟫_ℝ =
      ⟪M.embedK (M.g_rad α), M.embedK (M.g_rad β)⟫_ℝ := real_inner_comm _ _
  have hsum : ⟪M.g_rad α, M.s_rad β⟫_ℝ + ⟪M.g_rad β, M.s_rad α⟫_ℝ =
      2 * ⟪M.embedK (M.g_rad α), M.embedK (M.g_rad β)⟫_ℝ := by
    linarith
  -- Also prove symmetry `L_rad α β = L_rad β α`:
  have hsymm : ⟪M.g_rad β, M.s_rad α⟫_ℝ = ⟪M.g_rad α, M.s_rad β⟫_ℝ := by
    have hA := ms_eq_J_g_rad M α (M.g_rad β)
    have hB := M.eq_g_rad β (M.J (M.g_rad α))
    have hVab : -⟪M.g_rad β, M.V (M.J (M.g_rad α))⟫_ℝ = ⟪M.J (M.g_rad α), M.V (M.g_rad β)⟫_ℝ := by
      rw [M.V_skew, neg_neg, real_inner_comm]
    have hKab : ⟪M.embedK (M.g_rad β), M.embedK (M.J (M.g_rad α))⟫_ℝ =
        ⟪M.embedK (M.J (M.g_rad α)), M.embedK (M.g_rad β)⟫_ℝ := real_inner_comm _ _
    have hJrhs : ⟪M.J (M.g_rad α), M.s_rad β⟫_ℝ = ⟪M.g_rad α, M.s_rad β⟫_ℝ := by
      have hs := ms_inner_J_eq M (M.J (M.g_rad α)) (M.s_rad β)
      rw [M.J_invol, M.J_s_rad] at hs
      exact hs.symm
    rw [← hA, hVab, hKab, hB, hJrhs]
  change ⟪M.s_rad α, M.g_rad β⟫_ℝ = _
  rw [real_inner_comm]
  linarith

/-- Parity cancellation `⟪ι_K g_α, ι_K g_E⟫ = 0`. -/
theorem ms_diss_grad_gE_zero (α : Fin m_drv) :
    ⟪M.embedK (M.g_rad α), M.embedK M.g_E⟫_ℝ = 0 := by
  have h1 := M.eq_g_E (M.g_rad α)
  have h2 := M.eq_g_rad α M.g_E
  have hV : ⟪M.g_E, M.V (M.g_rad α)⟫_ℝ = -⟪M.g_rad α, M.V M.g_E⟫_ℝ := by
    rw [M.V_skew, real_inner_comm]
  have hK : ⟪M.embedK M.g_E, M.embedK (M.g_rad α)⟫_ℝ =
      ⟪M.embedK (M.g_rad α), M.embedK M.g_E⟫_ℝ := real_inner_comm _ _
  have hOC := ms_onsager_antisymm M α
  have hLBS : ⟪M.g_rad α, M.s_E⟫_ℝ = M.L_BS α := real_inner_comm _ _
  have hsrad : ⟪M.g_E, M.s_rad α⟫_ℝ = -M.L_BS α := by
    rw [real_inner_comm]; exact hOC
  linarith

lemma ms_sigma_nc_eq_norm_sq : M.sigma_nc = ‖M.embedK M.g_E‖ ^ 2 := by
  have h := M.eq_g_E M.g_E
  rw [ms_inner_self_V_zero, zero_add, real_inner_self_eq_norm_sq] at h
  change ⟪M.s_E, M.g_E⟫_ℝ = _
  rw [real_inner_comm, ← h]

lemma ms_sigma_Sp_eq_norm_sq : M.sigma_Sp = ‖M.embedK M.g_Sp‖ ^ 2 := by
  have h := M.eq_g_Sp M.g_Sp
  rw [real_inner_self_eq_norm_sq] at h
  change ⟪M.s_E, M.g_Sp⟫_ℝ = _
  rw [real_inner_comm, ← h]

/-- Spitzer deficit vector `Y := ι_K(g_E - g_Sp) ∈ Ḣ_MS`. -/
def ms_Y : M.H_diss := M.embedK M.g_E - M.embedK M.g_Sp

theorem ms_Y_norm_sq : ‖ms_Y M‖ ^ 2 = M.sigma_Sp - M.sigma_nc := by
  unfold ms_Y
  rw [norm_sub_sq_real, ← ms_sigma_nc_eq_norm_sq, ← ms_sigma_Sp_eq_norm_sq]
  have h : ⟪M.embedK M.g_E, M.embedK M.g_Sp⟫_ℝ = M.sigma_nc := by
    rw [M.eq_g_Sp M.g_E, real_inner_comm]
    rfl
  rw [h]; ring

theorem ms_inner_grad_Y (α : Fin m_drv) :
    ⟪M.embedK (M.g_rad α), ms_Y M⟫_ℝ = -M.L_BS α := by
  unfold ms_Y
  rw [inner_sub_right, ms_diss_grad_gE_zero, zero_sub, M.eq_g_Sp (M.g_rad α), real_inner_comm]
  rfl

/-! ### Step 2: Three-Way Mutual Orthogonality `S_{1/ν}^{MS} ⊥ S_{PS}^{MS} ⊥ span{Y}` -/

lemma ms_S_1nu_even {x : M.H_diss} (hx : x ∈ M.S_1nu) : M.J_diss x = x := by
  have hclosed : IsClosed { z : M.H_diss | M.J_diss z = z } :=
    isClosed_eq M.J_diss.continuous continuous_id
  have hsub : (Submodule.span ℝ { z : M.H_diss |
      ∃ w : M.H, M.J w = w ∧ M.V w = 0 ∧ z = M.embedK w } : Set M.H_diss) ⊆
      { z : M.H_diss | M.J_diss z = z } := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨w, hwJ, _, rfl⟩
      change M.J_diss (M.embedK w) = M.embedK w
      rw [← M.embedK_J, hwJ]
    · exact map_zero M.J_diss
    · intro a b _ _ ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [map_add, ha, hb]
    · intro r a _ ha
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [map_smul, ha]
  exact closure_minimal hsub hclosed hx

/-- `S_{1/ν}^{MS} ⊥ S_{PS}^{MS}` (even vs. odd in `v_∥`). -/
theorem ms_S_1nu_orth_S_PS {x y : M.H_diss} (hx : x ∈ M.S_1nu) (hy : y ∈ M.S_PS) :
    ⟪x, y⟫_ℝ = 0 :=
  ms_orth_even_odd_diss M (ms_S_1nu_even M hx) (M.S_PS_odd y hy)

/-- `S_{1/ν}^{MS} ⊥ Y` (from `V w_+ = 0` and `(V + K) g_E = s_E`, `K g_Sp = s_E`). -/
theorem ms_S_1nu_orth_Y {x : M.H_diss} (hx : x ∈ M.S_1nu) :
    ⟪x, ms_Y M⟫_ℝ = 0 := by
  have hclosed : IsClosed { z : M.H_diss | ⟪z, ms_Y M⟫_ℝ = 0 } :=
    isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
  have hsub : (Submodule.span ℝ { z : M.H_diss |
      ∃ w : M.H, M.J w = w ∧ M.V w = 0 ∧ z = M.embedK w } : Set M.H_diss) ⊆
      { z : M.H_diss | ⟪z, ms_Y M⟫_ℝ = 0 } := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨w, hwJ, hwV, rfl⟩
      simp only [Set.mem_ofPred_eq, ms_Y, inner_sub_right]
      have h1 := M.eq_g_E w
      have hV0 : ⟪w, M.V M.g_E⟫_ℝ = 0 := by
        rw [M.V_skew, hwV, inner_zero_left, neg_zero]
      rw [hV0, zero_add] at h1
      rw [h1, M.eq_g_Sp w, sub_self]
    · simp
    · intro a b _ _ ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [inner_add_left, ha, hb, add_zero]
    · intro r a _ ha
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [inner_smul_left, ha, mul_zero]
  exact closure_minimal hsub hclosed hx

/-- `S_{PS}^{MS} ⊥ Y` (from `P_0`-continuity on `ker(K^+)` and `⟨B² h_PS⟩_ψ = 0`). -/
theorem ms_S_PS_orth_Y {y : M.H_diss} (hy : y ∈ M.S_PS) :
    ⟪y, ms_Y M⟫_ℝ = 0 := by
  unfold ms_Y
  rw [inner_sub_right, M.S_PS_ann_spitzer y hy, sub_zero]
  apply M.S_PS_ann_of_continuity y M.g_E hy
  intro k hk
  have h := M.eq_g_E k
  rw [M.kerK_plus_ann k hk, inner_zero_left, add_zero] at h
  have hksE : ⟪k, M.s_E⟫_ℝ = 0 := by
    have hs := ms_inner_J_eq M k M.s_E
    rw [M.kerK_plus_even k hk, M.J_s_E, inner_neg_right] at hs
    linarith
  rw [h, hksE]

/-! ### Step 3: Exact-QS Vanishing of `L_rad^{(1/ν)}` -/

/-- On exact quasisymmetry (where every radial drive satisfies `s_α = V χ_α`),
`L_rad^{(1/ν)} = 0` identically. -/
theorem ms_L_rad_1nu_eq_zero_of_exact_qs
    (hQS : ∀ α : Fin m_drv, ∃ χ : M.H, M.s_rad α = M.V χ) :
    M.L_rad_1nu = 0 := by
  have horth : ∀ (α : Fin m_drv) (x : M.H_diss), x ∈ M.S_1nu →
      ⟪x, M.embedK (M.g_rad α)⟫_ℝ = 0 := by
    intro α x hx
    rcases hQS α with ⟨χ, hχ⟩
    have hclosed : IsClosed { z : M.H_diss | ⟪z, M.embedK (M.g_rad α)⟫_ℝ = 0 } :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    have hsub : (Submodule.span ℝ { z : M.H_diss |
        ∃ w : M.H, M.J w = w ∧ M.V w = 0 ∧ z = M.embedK w } : Set M.H_diss) ⊆
        { z : M.H_diss | ⟪z, M.embedK (M.g_rad α)⟫_ℝ = 0 } := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨w, _, hwV, rfl⟩
        simp only [Set.mem_ofPred_eq]
        have h1 := M.eq_g_rad α w
        have hV0 : ⟪w, M.V (M.g_rad α)⟫_ℝ = 0 := by
          rw [M.V_skew, hwV, inner_zero_left, neg_zero]
        have hs0 : ⟪w, M.s_rad α⟫_ℝ = 0 := by
          rw [hχ, M.V_skew, hwV, inner_zero_left, neg_zero]
        linarith
      · simp
      · intro a b _ _ ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [inner_smul_left, ha, mul_zero]
    exact closure_minimal hsub hclosed hx
  ext α β
  simp only [MultiSpeciesZeroEr.L_rad_1nu, Matrix.of_apply, Matrix.zero_apply]
  let _ : CompleteSpace M.S_1nu :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let _ : M.S_1nu.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_1nu
  have hproj0 : (M.S_1nu.starProjection (M.embedK (M.g_rad α)) : M.H_diss) = 0 := by
    set p : M.H_diss := M.S_1nu.starProjection (M.embedK (M.g_rad α))
    have hp_mem : p ∈ M.S_1nu := M.S_1nu.starProjection_apply_mem _
    have hsub_orth : ⟪p, M.embedK (M.g_rad α) - p⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal M.S_1nu _).mp
        (M.S_1nu.sub_starProjection_mem_orthogonal (M.embedK (M.g_rad α))) p hp_mem
    rw [inner_sub_right, horth α p hp_mem, zero_sub, real_inner_self_eq_norm_sq] at hsub_orth
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [hproj0, inner_zero_left]

/-! ### Step 4: Main Law 2 Loewner Matrix Inequality and Non-Degeneracy -/

/-- Quadratic form evaluation for `cᵀ (L_rad - L_rad^{(1/ν)} - L_rad^{PS,fl}) c` via
three-way Pythagoras in `Ḣ_MS`. -/
theorem ms_quad_ineq (c : Fin m_drv → ℝ) :
    (M.sigma_Sp - M.sigma_nc) *
      (dotProduct c ((M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl).mulVec c)) ≥
      (dotProduct c M.L_BS) ^ 2 := by
  let _ : CompleteSpace M.S_1nu :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let _ : M.S_1nu.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_1nu
  let _ : CompleteSpace M.S_PS := M.S_PS_closed.completeSpace_coe
  let _ : M.S_PS.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_PS
  set g_c : M.H_diss := ∑ α : Fin m_drv, c α • M.embedK (M.g_rad α)
  set p1 : M.H_diss := M.S_1nu.starProjection g_c
  set p2 : M.H_diss := M.S_PS.starProjection g_c
  set r : M.H_diss := g_c - p1 - p2
  -- Expand quadratic forms in terms of g_c, p1, p2:
  have hLrad : dotProduct c (M.L_rad.mulVec c) = ‖g_c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [g_c, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
      Matrix.mulVec, Finset.mul_sum, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [ms_L_rad_eq_diss, real_inner_comm (M.embedK (M.g_rad α)) (M.embedK (M.g_rad β))]; ring
  have hL1nu : dotProduct c (M.L_rad_1nu.mulVec c) = ‖p1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hp1 : p1 = ∑ α : Fin m_drv, c α • (M.S_1nu.starProjection (M.embedK (M.g_rad α)) : M.H_diss) := by
      simp only [p1, g_c, map_sum, map_smul]
    rw [hp1]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
      Matrix.mulVec, Finset.mul_sum, MultiSpeciesZeroEr.L_rad_1nu, Matrix.of_apply,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [real_inner_comm (M.S_1nu.starProjection (M.embedK (M.g_rad α)))]; ring
  have hLPS : dotProduct c (M.L_rad_PS_fl.mulVec c) = ‖p2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hp2 : p2 = ∑ α : Fin m_drv, c α • (M.S_PS.starProjection (M.embedK (M.g_rad α)) : M.H_diss) := by
      simp only [p2, g_c, map_sum, map_smul]
    rw [hp2]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
      Matrix.mulVec, Finset.mul_sum, MultiSpeciesZeroEr.L_rad_PS_fl, Matrix.of_apply,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [real_inner_comm (M.S_PS.starProjection (M.embedK (M.g_rad α)))]; ring
  -- Three-way Pythagoras: ‖r‖² = ‖g_c‖² - ‖p1‖² - ‖p2‖²
  have hp1_mem : p1 ∈ M.S_1nu := M.S_1nu.starProjection_apply_mem g_c
  have hp2_mem : p2 ∈ M.S_PS := M.S_PS.starProjection_apply_mem g_c
  have hp1_orth_p2 : ⟪p1, p2⟫_ℝ = 0 := ms_S_1nu_orth_S_PS M hp1_mem hp2_mem
  have hr_orth_p1 : ⟪g_c - p1, p1⟫_ℝ = 0 := by
    have hmem : g_c - p1 ∈ M.S_1nuᗮ := M.S_1nu.sub_starProjection_mem_orthogonal g_c
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal M.S_1nu (g_c - p1)).mp hmem p1 hp1_mem
  have hr_orth_p2 : ⟪g_c - p2, p2⟫_ℝ = 0 := by
    have hmem : g_c - p2 ∈ M.S_PSᗮ := M.S_PS.sub_starProjection_mem_orthogonal g_c
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal M.S_PS (g_c - p2)).mp hmem p2 hp2_mem
  have hg_p1 : ⟪g_c, p1⟫_ℝ = ‖p1‖ ^ 2 := by
    rw [inner_sub_left] at hr_orth_p1
    rw [real_inner_self_eq_norm_sq] at hr_orth_p1
    linarith
  have hg_p2 : ⟪g_c, p2⟫_ℝ = ‖p2‖ ^ 2 := by
    rw [inner_sub_left] at hr_orth_p2
    rw [real_inner_self_eq_norm_sq] at hr_orth_p2
    linarith
  have hr_norm_sq : ‖r‖ ^ 2 = ‖g_c‖ ^ 2 - ‖p1‖ ^ 2 - ‖p2‖ ^ 2 := by
    have h1 : ‖r‖ ^ 2 = ⟪g_c - p1 - p2, g_c - p1 - p2⟫_ℝ := (real_inner_self_eq_norm_sq r).symm
    rw [h1]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪p1, g_c⟫_ℝ = ‖p1‖ ^ 2 := by rw [real_inner_comm]; exact hg_p1
    have h3 : ⟪p2, g_c⟫_ℝ = ‖p2‖ ^ 2 := by rw [real_inner_comm]; exact hg_p2
    have h4 : ⟪p2, p1⟫_ℝ = 0 := by rw [real_inner_comm]; exact hp1_orth_p2
    linarith
  -- Inner product ⟪r, Y⟫ = - cᵀ L_BS
  have hr_Y : ⟪r, ms_Y M⟫_ℝ = -dotProduct c M.L_BS := by
    simp only [r, inner_sub_left, ms_S_1nu_orth_Y M hp1_mem, ms_S_PS_orth_Y M hp2_mem, sub_zero]
    simp only [g_c, sum_inner, inner_smul_left, ms_inner_grad_Y, RCLike.conj_to_real, dotProduct]
    simp [Finset.sum_neg_distrib]
  -- Cauchy–Schwarz: ⟪r, Y⟫² ≤ ‖r‖² * ‖Y‖²
  have hCS : ⟪r, ms_Y M⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 * ‖ms_Y M‖ ^ 2 := by
    have h := abs_real_inner_le_norm r (ms_Y M)
    have hmul : 0 ≤ ‖r‖ * ‖ms_Y M‖ := mul_nonneg (norm_nonneg r) (norm_nonneg (ms_Y M))
    have hsq : |⟪r, ms_Y M⟫_ℝ| ^ 2 ≤ (‖r‖ * ‖ms_Y M‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hmat : dotProduct c ((M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl).mulVec c) =
      ‖g_c‖ ^ 2 - ‖p1‖ ^ 2 - ‖p2‖ ^ 2 := by
    simp only [Matrix.sub_mulVec, dotProduct_sub, hLrad, hL1nu, hLPS]
  rw [hmat, ← hr_norm_sq, ← ms_Y_norm_sq]
  rw [hr_Y, neg_sq] at hCS
  linarith

/-- **Theorem 4.1 (Law 2), Multiplicative Loewner Form:**
`(σ_Sp - σ_nc)(L_rad - L_rad^{(1/ν)} - L_rad^{PS,fl}) ⪰ L_BS L_BSᵀ` in the Loewner order. -/
theorem law2_loewner_multiplicative :
    ((M.sigma_Sp - M.sigma_nc) • (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl) -
      Matrix.vecMulVec M.L_BS M.L_BS).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · -- Hermiticity (symmetry over ℝ)
    let _ : CompleteSpace M.S_1nu :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let _ : M.S_1nu.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_1nu
    let _ : CompleteSpace M.S_PS := M.S_PS_closed.completeSpace_coe
    let _ : M.S_PS.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_PS
    ext α β
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, MultiSpeciesZeroEr.L_rad_1nu,
      MultiSpeciesZeroEr.L_rad_PS_fl, Matrix.of_apply]
    have h1 : M.L_rad β α = M.L_rad α β := by
      rw [ms_L_rad_eq_diss, ms_L_rad_eq_diss, real_inner_comm]
    rw [h1, real_inner_comm (M.S_1nu.starProjection _),
      real_inner_comm (M.S_PS.starProjection _), mul_comm (M.L_BS β)]
  · intro c
    have hq := ms_quad_ineq M c
    simp only [Matrix.sub_mulVec, dotProduct_sub] at hq
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hvv : dotProduct c ((Matrix.vecMulVec M.L_BS M.L_BS).mulVec c) =
        (dotProduct c M.L_BS) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      calc ∑ i : Fin m_drv, c i * ∑ j : Fin m_drv, M.L_BS i * M.L_BS j * c j
          = ∑ i : Fin m_drv, (c i * M.L_BS i) * ∑ j : Fin m_drv, c j * M.L_BS j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin m_drv, c i * M.L_BS i) * (∑ j : Fin m_drv, c j * M.L_BS j) := by
              rw [← Finset.sum_mul]
    rw [hvv]
    linarith

/-- **Theorem 4.1 (Law 2), Non-Degeneracy:** `σ_nc < σ_Sp ↔ ¬ S.IsConstB`. -/
theorem law2_sigma_strict_iff :
    M.sigma_nc < M.sigma_Sp ↔ ¬ S.IsConstB := by
  have hnonneg : 0 ≤ M.sigma_Sp - M.sigma_nc := by
    rw [← ms_Y_norm_sq]; positivity
  have heq_iff : M.sigma_Sp - M.sigma_nc = 0 ↔ S.IsConstB := by
    rw [← ms_Y_norm_sq, sq_eq_zero_iff, norm_eq_zero]
    rw [← M.spitzer_streaming_zero_iff]
    constructor
    · intro hY
      refine ⟨M.g_E - M.g_Sp, ?_, ?_⟩
      · simpa [ms_Y, map_sub] using hY
      · have hsum : M.g_Sp + (M.g_E - M.g_Sp) = M.g_E := by abel
        rw [hsum]
        apply ext_inner_left ℝ
        intro u
        have h1 := M.eq_g_E u
        have h2 := M.eq_g_Sp u
        have hKeq : M.embedK M.g_E = M.embedK M.g_Sp := sub_eq_zero.mp hY
        rw [hKeq, h2] at h1
        rw [inner_zero_right]
        linarith
    · rintro ⟨k, hkK, hkV⟩
      -- g_Sp + k solves (V + K)(g_Sp + k) = s_E, so ‖ι_K(g_E - (g_Sp + k))‖² = 0
      have h1 := M.eq_g_E (M.g_E - (M.g_Sp + k))
      have h2 : ⟪M.g_E - (M.g_Sp + k), M.V (M.g_Sp + k)⟫_ℝ +
          ⟪M.embedK (M.g_E - (M.g_Sp + k)), M.embedK (M.g_Sp + k)⟫_ℝ =
          ⟪M.g_E - (M.g_Sp + k), M.s_E⟫_ℝ := by
        rw [hkV, inner_zero_right, zero_add, map_add, hkK, add_zero, M.eq_g_Sp]
      have hsub : ⟪M.g_E - (M.g_Sp + k), M.V (M.g_E - (M.g_Sp + k))⟫_ℝ +
          ⟪M.embedK (M.g_E - (M.g_Sp + k)), M.embedK (M.g_E - (M.g_Sp + k))⟫_ℝ = 0 := by
        have hVsub : ⟪M.g_E - (M.g_Sp + k), M.V (M.g_E - (M.g_Sp + k))⟫_ℝ =
            ⟪M.g_E - (M.g_Sp + k), M.V M.g_E⟫_ℝ - ⟪M.g_E - (M.g_Sp + k), M.V (M.g_Sp + k)⟫_ℝ := by
          rw [map_sub, inner_sub_right]
        have hKsub : ⟪M.embedK (M.g_E - (M.g_Sp + k)), M.embedK (M.g_E - (M.g_Sp + k))⟫_ℝ =
            ⟪M.embedK (M.g_E - (M.g_Sp + k)), M.embedK M.g_E⟫_ℝ -
            ⟪M.embedK (M.g_E - (M.g_Sp + k)), M.embedK (M.g_Sp + k)⟫_ℝ := by
          rw [map_sub M.embedK, inner_sub_right]
        linarith
      rw [ms_inner_self_V_zero, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
        norm_eq_zero, map_sub, map_add, hkK, add_zero] at hsub
      exact hsub
  constructor
  · intro hlt hconst
    linarith [heq_iff.mpr hconst]
  · intro hnc
    have hne : M.sigma_Sp - M.sigma_nc ≠ 0 := fun h => hnc (heq_iff.mp h)
    linarith [lt_of_le_of_ne hnonneg hne.symm]

/-- **Theorem 4.1 (Law 2), Schur-Ratio Loewner Form:**
Whenever `B` is non-constant (`¬ S.IsConstB`),
`L_rad ⪰ L_rad^{(1/ν)} + L_rad^{PS,fl} + (σ_Sp - σ_nc)⁻¹ L_BS L_BSᵀ`. -/
theorem law2_loewner_ratio (hnc : ¬ S.IsConstB) :
    (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl -
      (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_BS M.L_BS).PosSemidef := by
  have hpos : 0 < M.sigma_Sp - M.sigma_nc := by
    have h := (law2_sigma_strict_iff M).mpr hnc
    linarith
  have hmult := (Matrix.posSemidef_iff_dotProduct_mulVec).mp (law2_loewner_multiplicative M)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hne : M.sigma_Sp - M.sigma_nc ≠ 0 := ne_of_gt hpos
  have heq : M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl -
      (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_BS M.L_BS =
      (M.sigma_Sp - M.sigma_nc)⁻¹ •
        ((M.sigma_Sp - M.sigma_nc) • (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl) -
          Matrix.vecMulVec M.L_BS M.L_BS) := by
    ext α β
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hne]
  rw [heq]
  refine ⟨?_, fun c => ?_⟩
  · ext α β
    have hH := congrFun (congrFun hmult.1 α) β
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul] at hH ⊢
    rw [hH]
  · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (le_of_lt (inv_pos.mpr hpos)) (hmult.2 c)

end Law2Proof

end NeoclassicalLaws
