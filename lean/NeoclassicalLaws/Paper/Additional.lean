-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
import NeoclassicalLaws.BoozerCalculus
import NeoclassicalLaws.WellPosed
import NeoclassicalLaws.ErgodicFlow
import NeoclassicalLaws.DiophantineMDE
import NeoclassicalLaws.Law1
import NeoclassicalLaws.Law2
import NeoclassicalLaws.Law5

/-!
# Additional Supporting Paper Statements (Not in `comparator.json`)

Compiles the four additional supporting declarations (`lemma_2_1_well_posed`,
`corollary_3_2_floor_ceiling_units`, `theorem_4_1_law2`, `theorem_7_1_law5`) cleanly with
complete proofs and zero custom axioms. In `lemma_2_1_well_posed` and
`corollary_3_2_floor_ceiling_units`, the prior `DiophantineMDESolvable` and
`IrrationalFlowErgodic` hypotheses have been replaced by `S.IsDiophantine` and `Irrational S.ι`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

/-- **Lemma 2.1(b)–(c) (Pfirsch–Schlüter Potential and Weak Well-Posedness at `E_r = 0`).** -/
theorem lemma_2_1_well_posed (S : BoozerSurface) :
    (S.IsDiophantine → Irrational S.ι →
      ∃ hPS : ℝ → ℝ → ℝ, S.IsHPS hPS ∧
        ∀ hPS' : ℝ → ℝ → ℝ, S.IsHPS hPS' → ∀ θ ζ : ℝ, hPS' θ ζ = hPS θ ζ) ∧
    (∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), 0 < ν →
      (∃! p : V_plus S × PhaseSpace S, IsWeakSol1 S hPS ν p.1 p.2) ∧
      (∃! p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) ∧
      (∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        D13_val S hPS g3p = -D31_val g1m ∧
        D11_val ν g1p g1m = ell1Val S hPS g1p ∧
        0 ≤ D11_val ν g1p g1m ∧
        D33_val g3m = ν * ‖C_op g3p‖ ^ 2 + ν * ‖g3m‖ ^ 2 ∧
        0 ≤ D33_val g3m)) := by
  refine ⟨fun hD hIrr =>
      lemma2_1b_existsUnique_hPS S (diophantineMDESolvable_of_isDiophantine S hD)
        (irrationalFlowErgodic_of_irrational S hIrr),
    fun hPS ν hν =>
      ⟨existsUnique_weakSol1 S hPS hν, existsUnique_weakSol3 S hν,
       fun _ _ _ _ h1 h3 => lemma2_1c_onsager_and_dissipation S hPS hν h1 h3⟩⟩

/-- **Corollary 3.2 (AM–GM & Graph-Floor Transport Bound, Bootstrap Ceiling, and Scaling Ratios).** -/
theorem corollary_3_2_floor_ceiling_units (S : BoozerSurface) :
    ((∀ (A B ν : ℝ), 0 ≤ A → 0 ≤ B → 0 < ν → 2 * Real.sqrt (A * B) ≤ A / ν + B * ν) ∧
     (Irrational S.ι →
       ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
       ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
         IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
         2 * Real.sqrt ((ν * D11_1nu_V S hPS ν) * (ν⁻¹ * S.D11_PS_fl hPS ν)) ≤
           D11_val ν g1p g1m)) ∧
    (Irrational S.ι →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        |D31_val g1m| ≤
          Real.sqrt ((S.D33_Sp ν - D33_val g3m) *
            (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν))) ∧
    (∀ (m q v D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp : ℝ),
      0 < m → q ≠ 0 → 0 < v →
      let D11_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11
      let D11_1nu_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11_1nu
      let D11_PS_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11_PS
      let D31_p := (m * v ^ 2 / q) * D31
      let D31_sym_p := (m * v ^ 2 / q) * D31_sym
      let D31_anti_p := (m * v ^ 2 / q) * D31_anti
      let D33_p := v * D33
      let D33_Sp_p := v * D33_Sp
      D33_p / D33_Sp_p = D33 / D33_Sp ∧
      D31_p ^ 2 / ((D33_Sp_p - D33_p) * (D11_p - D11_1nu_p - D11_PS_p)) =
        D31 ^ 2 / ((D33_Sp - D33) * (D11 - D11_1nu - D11_PS)) ∧
      (D31_sym_p ^ 2 / D33_p + D31_anti_p ^ 2 / (D33_Sp_p - D33_p)) / D11_p =
        (D31_sym ^ 2 / D33 + D31_anti ^ 2 / (D33_Sp - D33)) / D11) := by
  refine ⟨⟨fun _ _ _ hA hB hν => corollary3_2a_amgm_floor hA hB hν,
      fun hIrr hPS ν hHPS hν g1p g3p g1m g3m h1 h3 =>
        corollary3_2a_transport_floor S (irrationalFlowErgodic_of_irrational S hIrr) hHPS hν h1 h3⟩,
    fun hIrr hPS ν hHPS hν g1p g3p g1m g3m h1 h3 =>
      corollary3_2b_bootstrap_ceiling S (irrationalFlowErgodic_of_irrational S hIrr) hHPS hν h1 h3,
    fun m q v D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp hm hq hv =>
      corollary3_2c_dimensional_invariance hm hq hv D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp⟩

/-- **Theorem 4.1 (Law 2: Abstract Multi-Species Rosenbluth–Landau Onsager–Schur Matrix Law).** -/
theorem theorem_4_1_law2 {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) :
    ((M.sigma_Sp - M.sigma_nc) • (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl) -
      Matrix.vecMulVec M.L_BS M.L_BS).PosSemidef ∧
    (M.sigma_nc < M.sigma_Sp ↔ ¬ S.IsConstB) ∧
    (¬ S.IsConstB →
      (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl -
        (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_BS M.L_BS).PosSemidef) ∧
    ((∀ α : Fin m_drv, ∃ χ : M.H, M.s_rad α = M.V χ) → M.L_rad_1nu = 0) :=
  ⟨law2_loewner_multiplicative M, law2_sigma_strict_iff M,
   fun hnc => law2_loewner_ratio M hnc,
   fun hQS => ms_L_rad_1nu_eq_zero_of_exact_qs M hQS⟩

/-- **Theorem 7.1 & Remark 7.2 (Law 5: Abstract Finite-`E_r` Two-Channel Bessel Law,
Conductivity Floor, Multi-Species Matrix Corollary, and `P_0`-Projection Coupling).** -/
theorem theorem_7_1_law5 (S : BoozerSurface) :
    (∀ (ν Er : ℝ) (F : FiniteErMonoSystem S ν Er),
      F.D13_pos = -F.D31_neg ∧
      (∀ (S_inv : F.H →ₗᵢ[ℝ] F.H),
        (∀ u : F.H, S_inv (S_inv u) = u) →
        (∀ u : F.H, S_inv (F.V_pos (S_inv u)) = F.V_neg u) →
        (∀ u v : F.H, ⟪F.embedDiss (S_inv u), F.embedDiss (S_inv v)⟫_ℝ =
          ⟪F.embedDiss u, F.embedDiss v⟫_ℝ) →
        S_inv F.σ₁ = -F.σ₁ → S_inv F.σ₃ = -F.σ₃ →
        F.D31_neg = F.D31_pos ∧ F.D31_sym = 0) ∧
      (0 < ν →
        F.D11 * F.D33 * (S.D33_Sp ν - F.D33) ≥
          F.D31_sym ^ 2 * (S.D33_Sp ν - F.D33) + F.D31_anti ^ 2 * F.D33 ∧
        (0 < F.D33 → F.D33 < S.D33_Sp ν →
          F.D11 ≥ F.D31_sym ^ 2 / F.D33 + F.D31_anti ^ 2 / (S.D33_Sp ν - F.D33)) ∧
        (F.D31_sym = 0 → F.D31_pos ^ 2 ≤ (S.D33_Sp ν - F.D33) * F.D11) ∧
        |F.D31_pos| ≤ Real.sqrt (S.D33_Sp ν * F.D11) ∧
        (∀ (v₃ : F.H_diss),
          (∀ u : F.H, ⟪u, F.V_pos F.σ₃⟫_ℝ = ⟪F.embedDiss u, v₃⟫_ℝ) →
          ‖v₃‖ ^ 2 = ν⁻¹ *
            ((1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) +
             (1 / 3 : ℝ) * S.fsa (fun θ ζ => (S.VE_spatial Er S.B θ ζ) ^ 2)) →
          F.D33 / S.D33_Sp ν ≥ law5CondLowerBound S ν Er ∧ 0 < F.D33))) ∧
    (∀ (S_sp m_drv : ℕ) (Er : ℝ) (M : FiniteErMultiSpecies S S_sp m_drv Er),
      (∀ α : Fin m_drv, M.L_Ware α = -⟪M.s_E, M.g_rad_neg α⟫_ℝ) ∧
      ((M.sigma_nc * (M.sigma_Sp - M.sigma_nc)) • M.L_rad_sym -
        (M.sigma_Sp - M.sigma_nc) • Matrix.vecMulVec M.L_sym M.L_sym -
        M.sigma_nc • Matrix.vecMulVec M.L_anti M.L_anti).PosSemidef ∧
      (0 < S_sp → 0 < M.sigma_nc) ∧
      (M.sigma_nc < M.sigma_Sp ↔ ¬ S.IsConstB) ∧
      (0 < S_sp → ¬ S.IsConstB →
        (M.L_rad_sym - M.sigma_nc⁻¹ • Matrix.vecMulVec M.L_sym M.L_sym -
          (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_anti M.L_anti).PosSemidef)) ∧
    (∀ (Er : ℝ) (g : ℕ → ℝ → ℝ → ℝ) (θ ζ : ℝ),
      (DifferentiableAt ℝ (fun t => g 1 t ζ) θ ∧ DifferentiableAt ℝ (fun z => g 1 θ z) ζ) →
      (DifferentiableAt ℝ (fun t => S.B t ζ) θ ∧ DifferentiableAt ℝ (fun z => S.B θ z) ζ) →
      VparLeg S g 0 θ ζ + VELeg S Er g 0 θ ζ = (2 / 3 : ℝ) * S.gamma θ ζ →
      S.BdotGrad (fun t z => (g 1 t z / Real.sqrt 3) / S.B t z) θ ζ +
        S.VE_spatial Er (g 0) θ ζ = (2 / 3 : ℝ) * S.gamma θ ζ) :=
  ⟨fun _ _ F =>
    ⟨law5_onsager_casimir F,
     fun S_inv h1 h2 h3 h4 h5 => law5_stellarator_symm F S_inv h1 h2 h3 h4 h5,
     fun hν =>
      ⟨law5_bessel_multiplicative F hν,
       fun hpos hlt => law5_bessel_ratio F hν hpos hlt,
       fun hsym => law5_stellarator_bessel_corollary F hν hsym,
       law5_universal_bootstrap_ceiling F hν,
       fun v₃ hp hn => law5_conductivity_lower_bound F hν (B2Avg_pos S) v₃ hp hn⟩⟩,
   fun _ _ _ M =>
    ⟨fun α => law5_ms_onsager_casimir M α,
     law5_ms_loewner_multiplicative M,
     fun hS => law5_ms_sigma_nc_pos M hS (B2Avg_pos S),
     law5_ms_sigma_strict_iff M,
     fun hS hnc => law5_ms_loewner_ratio M hS (B2Avg_pos S) hnc⟩,
   fun Er g θ ζ h1 hB hEq => remark7_2_p0_coupling S Er g θ ζ h1 hB hEq⟩

end NeoclassicalLaws
