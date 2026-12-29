-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
import NeoclassicalLaws.Witnesses
import NeoclassicalLaws.BoozerCalculus
import NeoclassicalLaws.WellPosed
import NeoclassicalLaws.L2Bridge
import NeoclassicalLaws.NemovAndFc
import NeoclassicalLaws.Law1
import NeoclassicalLaws.Law2
import NeoclassicalLaws.Law3
import NeoclassicalLaws.Law3Sharpness
import NeoclassicalLaws.Law4
import NeoclassicalLaws.Law5

/-!
# Paper Statements — Collisional Losses Cap Stellarator Bootstrap Current at Zero Radial Electric Field; Only Quasisymmetry Reaches the Cap

Collects seven Lean declarations formalizing selected results from the numbered lemma,
theorems, corollary, and remark of the manuscript, with public signatures depending only
on `NeoclassicalLaws.Defs` and Mathlib (see each theorem's exact signature and the record
fields in `NeoclassicalLaws/Defs.lean` for all hypotheses):

1. `lemma_2_1_well_posed` — Conditional Lemma 2.1(b) and weak well-posedness in the Lean
   graph coordinates `(V_+, PhaseSpace)`.
2. `theorem_3_1_law1` — Scalar Nemov well optimization and numerical prefactor identity,
   plus conditional graph-floor multiplicative/ratio confinement law and helicity rigidity.
3. `corollary_3_2_floor_ceiling_units` — Scalar AM–GM and conditional graph-floor
   all-collisionality bound on `D_{11}`, conditional graph-floor bootstrap ceiling, and
   three `(m, q, v)` ratio scaling identities.
4. `theorem_4_1_law2` — Abstract multi-species Loewner matrix law, non-degeneracy, and
   `L_rad^{(1/ν)} = 0` under radial-drive range membership for `MultiSpeciesZeroEr`.
5. `theorem_5_1_law3` — Continuous-gauge well identity, `C¹` 1D weighted Hardy inequality,
   contour/two-term infima and conditional vanishing-infimum rigidity, conditional positive
   equality witness on `B = 1 - (1/4)(cos θ + cos ζ)`, constant-1 asymptotics of the explicit
   cell Rayleigh quotient and infima on the two-harmonic family, and conditional `r_⊥` bounds.
6. `theorem_6_1_law4` — Real-analyticity, exact derivative, conditional strict monotonicity
   and high-`ν` leading coefficient, `ν → ∞` and `ν → 0⁺` limits, conditional `f_c` lower
   bound and sum rule, compact-subinterval passing-orbit Cauchy–Schwarz inequality and exact
   attainment, and two-sided rational enclosures.
7. `theorem_7_1_law5` — Abstract finite-`E_r` Onsager–Casimir reciprocity, operator-conditional
   stellarator symmetry and specialization, two-channel Bessel law, conditional conductivity
   floor, multi-species finite-`E_r` Loewner corollary, and Remark 7.2 algebraic rewrite.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

/-- **Lemma 2.1(b)–(c) (Pfirsch–Schlüter Potential and Weak Well-Posedness at `E_r = 0`).** -/
theorem lemma_2_1_well_posed (S : BoozerSurface) :
    (DiophantineMDESolvable S → IrrationalFlowErgodic S →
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
  refine ⟨fun hD hE => lemma2_1b_existsUnique_hPS S hD hE, fun hPS ν hν =>
    ⟨existsUnique_weakSol1 S hPS hν, existsUnique_weakSol3 S hν,
     fun _ _ _ _ h1 h3 => lemma2_1c_onsager_and_dissipation S hPS hν h1 h3⟩⟩

/-- **Theorem 3.1 (Law 1: Nemov Core, Three-Way Confinement Law, and Exact `iff` Quasisymmetry Rigidity).** -/
theorem theorem_3_1_law1 (S : BoozerSurface) :
    -- (i) Nemov well-level variational core & normalization factor
    ((∀ lam : ℝ,
        S.fsa (fun θ ζ => (4 - lam * S.B θ ζ) * Real.sqrt (1 - lam * S.B θ ζ) * S.gamma θ ζ) = 0) ∧
     (∀ (lam H_W I_W : ℝ), 0 < lam → 0 < I_W →
        (∀ q : ℝ, 2 * ((q / 6) * H_W) - lam * q ^ 2 * I_W ≤ H_W ^ 2 / (36 * lam * I_W)) ∧
        let qStar := H_W / (6 * lam * I_W)
        2 * ((qStar / 6) * H_W) - lam * qStar ^ 2 * I_W = H_W ^ 2 / (36 * lam * I_W)) ∧
     (∀ ν : ℝ, ν ≠ 0 →
        (2 * Real.sqrt 2 / (9 * Real.pi * ν)) * (Real.pi / (8 * Real.sqrt 2)) = 1 / (36 * ν))) ∧
    -- (ii) Universal multiplicative & ratio confinement law and non-degeneracy
    (IrrationalFlowErgodic S →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        (D31_val g1m) ^ 2 ≤
          (S.D33_Sp ν - D33_val g3m) *
            (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν) ∧
        0 ≤ D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν ∧
        (0 < S.D33_Sp ν - D33_val g3m ↔ ¬ S.IsConstB) ∧
        (¬ S.IsConstB → 0 ≤ Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m)) ∧
    -- (iii) Complete `iff` kinetic quasisymmetry rigidity & exact QS formulas
    (IrrationalFlowErgodic S → Irrational S.ι →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        (¬ S.IsConstB →
          (Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m = 0 →
            S.IsQuasisymmetric ∧ (∃ M N : ℤ, S.IsSingleHelicity M N) ∧ D11_1nu_V S hPS ν = 0)) ∧
        (∀ M N : ℤ, S.IsSingleHelicity M N →
          let KQS : ℝ := (S.G * (M : ℝ) + S.I * (N : ℝ)) / (S.ι * (M : ℝ) - (N : ℝ))
          D11_1nu_V S hPS ν = 0 ∧
          D31_val g1m = -(KQS / 3) * (1 - sigmaHat_val S ν g3m) ∧
          D11_val ν g1p g1m = S.D11_PS_fl hPS ν + (ν * KQS ^ 2 / (3 * S.B2Avg)) * (1 - sigmaHat_val S ν g3m) ∧
          (¬ S.IsConstB → Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m = 0))) := by
  refine ⟨⟨fun lam => nemov_passing_drive_vanishes S lam,
      fun lam H_W I_W hlam hI => ⟨(nemov_well_cauchy_schwarz hlam hI).1, (nemov_well_cauchy_schwarz hlam hI).2.1⟩,
      fun ν hν => nemov_normalization_factor hν⟩,
    fun hErg hPS ν hHPS hν g1p g3p g1m g3m h1 h3 =>
      ⟨(law1_multiplicative S hErg hHPS hν h1 h3).1,
       (law1_multiplicative S hErg hHPS hν h1 h3).2,
       law1_D33_strict_iff S hErg hν h3,
       fun hnc => law1_ratio_and_deltaQS_nonneg S hErg hnc hHPS hν h1 h3⟩,
    fun hErg hIrr hPS ν hHPS hν g1p g3p g1m g3m h1 h3 =>
      ⟨fun hnc hDelta0 => law1_rigidity_forward S hErg hnc hHPS hν h1 h3 hDelta0,
       fun M N hSH => law1_rigidity_converse S hErg hIrr hSH hHPS hν h1 h3⟩⟩

/-- **Corollary 3.2 (AM–GM & Graph-Floor Transport Bound, Bootstrap Ceiling, and Scaling Ratios).** -/
theorem corollary_3_2_floor_ceiling_units (S : BoozerSurface) :
    -- (a) Scalar AM–GM inequality and conditional graph-floor all-collisionality bound on D11
    ((∀ (A B ν : ℝ), 0 ≤ A → 0 ≤ B → 0 < ν → 2 * Real.sqrt (A * B) ≤ A / ν + B * ν) ∧
     (IrrationalFlowErgodic S →
       ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
       ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
         IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
         2 * Real.sqrt ((ν * D11_1nu_V S hPS ν) * (ν⁻¹ * S.D11_PS_fl hPS ν)) ≤
           D11_val ν g1p g1m)) ∧
    -- (b) Sharp collisionality-dependent bootstrap ceiling
    (IrrationalFlowErgodic S →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        |D31_val g1m| ≤
          Real.sqrt ((S.D33_Sp ν - D33_val g3m) *
            (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν))) ∧
    -- (c) Dimensional-restoration invariance of three dimensionless transport ratios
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
      fun hErg hPS ν hHPS hν g1p g3p g1m g3m h1 h3 =>
        corollary3_2a_transport_floor S hErg hHPS hν h1 h3⟩,
    fun hErg hPS ν hHPS hν g1p g3p g1m g3m h1 h3 =>
      corollary3_2b_bootstrap_ceiling S hErg hHPS hν h1 h3,
    fun m q v D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp hm hq hv =>
      corollary3_2c_dimensional_invariance hm hq hv D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp⟩

/-- **Theorem 4.1 (Law 2: Full Multi-Species Rosenbluth–Landau Onsager–Schur Matrix Law).** -/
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

/-- **Theorem 5.1 (Law 3: Sharp Non-Perturbative Upper Bound on `1/ν` Ripple, Constant-1 Sharpness, and Non-QS Bounds).** -/
theorem theorem_5_1_law3 (S : BoozerSurface) :
    -- (i) Gauge invariance, 1D weighted Hardy bound with κ_2, contour vs. two-term infima,
    --     vanishing-infimum QS rigidity, and symmetric non-QS equality witness
    ((∀ (θ ζ lam a b : ℝ), 0 < lam → a ≤ b → ∀ (h : ℝ → ℝ), Continuous h →
        (∀ s ∈ Set.Icc a b, S.B (θ + S.ι * s) (ζ + s) ≤ lam⁻¹) →
        S.B (θ + S.ι * a) (ζ + a) = lam⁻¹ →
        S.B (θ + S.ι * b) (ζ + b) = lam⁻¹ →
        ∫ s in a..b,
          (4 - lam * S.B (θ + S.ι * s) (ζ + s)) *
            Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) *
            (h (S.B (θ + S.ι * s) (ζ + s)) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) /
            (S.B (θ + S.ι * s) (ζ + s)) ^ 2 = 0) ∧
     (∀ (x : ℝ), 0 ≤ x → x < 1 → ∀ (w w' : ℝ → ℝ),
        (∀ ξ ∈ Set.Icc (0 : ℝ) x, HasDerivAt w (w' ξ) ξ) →
        ContinuousOn w' (Set.Icc (0 : ℝ) x) → w x = 0 →
        (∫ ξ in (0 : ℝ)..x, w ξ * ((1 + ξ ^ 2) / 2)) ^ 2 ≤
          kappa2 x * ((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, (1 - ξ ^ 2) * (w' ξ) ^ 2)) ∧
     (0 ≤ law3ContourInf S ∧ law3ContourInf S ≤ law3TwoTermInf S) ∧
     (let β : ℝ → ℝ → ℝ := fun θ ζ => S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2
      let A : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (β θ ζ) ^ 2)
      let B : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * S.gamma θ ζ * β θ ζ)
      let C : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
      0 < A → law3TwoTermInf S = C - B ^ 2 / A) ∧
     (IrrationalFlowErgodic S → (law3TwoTermInf S = 0 ↔ S.IsQuasisymmetric)) ∧
     (TorusSardCoarea S → IrrationalFlowErgodic S → Irrational S.ι →
        (law3ContourInf S = 0 ↔ S.IsQuasisymmetric)) ∧
     (∃ S0 : BoozerSurface,
        S0.G = 1 ∧ S0.I = 0 ∧ S0.ι = Real.sqrt 2 ∧ S0.B = B_symmNonQS (1 / 4) ∧
        ¬ S0.IsQuasisymmetric ∧
        (IrrationalFlowErgodic S0 → 0 < law3ContourInf S0 ∧ law3ContourInf S0 = law3TwoTermInf S0))) ∧
    -- (ii) Constant-1 asymptotics of explicit cell Rayleigh quotient & gauge infima on two-harmonic family
    (∀ (ι : ℝ) (ε δ : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ k, 0 < δ k) → (∀ k, δ k < ε k) → (∀ k, ε k < 1 / 4) → (∀ k, 1 ≤ N k) →
      Filter.Tendsto ε Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => δ k / ε k) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => (N k : ℝ)) Filter.atTop Filter.atTop →
      let scale := fun k => (2 * Real.sqrt 2 / (9 * Real.pi)) * (δ k) ^ 2 * (ε k) ^ (3 / 2 : ℝ)
      ∃ (Sseq : ℕ → BoozerSurface),
        (∀ k, (Sseq k).G = 1 ∧ (Sseq k).I = 0 ∧ (Sseq k).ι = ι ∧
          (Sseq k).B = B_twoHarmonic (ε k) (δ k) (N k)) ∧
        let cellQ := fun k =>
          (twoHarmonicCellNumS (Sseq k) (ε k) (δ k) ι (N k)) ^ 2 /
            twoHarmonicCellDenS (Sseq k) (ε k) (δ k) ι (N k)
        (∀ᶠ k in Filter.atTop,
          cellQ k ≤ law3ContourInf (Sseq k) ∧ law3ContourInf (Sseq k) ≤ law3TwoTermInf (Sseq k)) ∧
        Filter.Tendsto (fun k => cellQ k / scale k) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun k => law3ContourInf (Sseq k) / scale k) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun k => law3TwoTermInf (Sseq k) / scale k) Filter.atTop (nhds 1)) ∧
    -- (iii) Closed-form two-sided non-QS bounds
    (IrrationalFlowErgodic S →
      ∀ (hPS : ℝ → ℝ → ℝ), S.IsHPS hPS →
      (¬ S.IsConstB → ((∀ θ ζ : ℝ, S.rPerp hPS θ ζ = 0) ↔ S.IsQuasisymmetric)) ∧
      (¬ S.IsQuasisymmetric → ∀ (ν : ℝ), 0 < ν →
        ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
          IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
          let rNormSq : ℝ := S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2)
          ((1 / (15 * ν)) * rNormSq) / (1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq)) ≤
            D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ∧
          (DiophantineMDESolvable S →
            D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
              (1 / (15 * ν)) * rNormSq))) := by
  refine ⟨⟨fun θ ζ lam a b hlam hab h hh hBle ha hb =>
        law3_wellH_gauge_invariant S θ ζ lam a b hlam hab h hh hBle ha hb,
      fun x hx0 hx1 w w' hd hc hwx => law3_hardy_1d hx0 hx1 hd hc hwx,
      law3_contourInf_le_twoTermInf S,
      law3_twoTermInf_eval S,
      fun hErg => law3_twoTermInf_eq_zero_iff_qs S hErg,
      fun hSard hErg hIrr => law3_contourInf_eq_zero_iff_qs S hSard hErg hIrr,
      ⟨nonQSSurface, rfl, rfl, rfl, rfl, nonQSSurface_not_QS, fun hErg => law3_symmNonQS_equality hErg⟩⟩,
    fun ι ε δ N hδ hδε hε4 hN hε_lim hδε_lim hN_lim => by
      have hlim := law3_twoHarmonic_sharpness_limit ι ε δ N hδ hδε hε4 hN hε_lim hδε_lim hN_lim
      refine ⟨fun k => twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k),
        fun k => ⟨rfl, rfl, rfl, rfl⟩, ?_, hlim.1, hlim.2.1, hlim.2.2⟩
      have hιN_lim : Filter.Tendsto (fun k => |ι| / (N k : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := |ι|)).mul (tendsto_inv_atTop_zero.comp hN_lim)
      have hη_lim : Filter.Tendsto (fun k => ε k + δ k / ε k + |ι| / (N k : ℝ)) Filter.atTop (nhds 0) :=
        by simpa using (hε_lim.add hδε_lim).add hιN_lim
      have h1 : ∀ᶠ k in Filter.atTop, ε k < 1 / 16 :=
        hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
      have h2 : ∀ᶠ k in Filter.atTop, ε k + δ k / ε k + |ι| / (N k : ℝ) < 1 / 200 :=
        hη_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))
      filter_upwards [h1, h2] with k hk1 hk2
      exact ⟨(law3_twoHarmonic_lower_bound (ι := ι) (hN k) (hδ k) (hδε k) (le_of_lt hk1) (le_of_lt hk2)).2.2,
        (law3_contourInf_le_twoTermInf _).2⟩,
    fun hErg hPS hHPS =>
      ⟨fun hnc => rPerp_eq_zero_iff_qs S hErg hnc hHPS,
       fun hnonQS ν hν g1p g3p g1m g3m h1 h3 =>
        ⟨law3_rperp_lower_bound S hErg hnonQS hHPS hν h1 h3,
         fun hDioph =>
          have hnc : ¬ S.IsConstB := fun hc => hnonQS (by
            rcases hc with ⟨c, hc⟩
            refine ⟨0, fun θ ζ => ?_⟩
            have hdθ : dθ S.B θ ζ = 0 := by
              unfold dθ; have : (fun t => S.B t ζ) = fun _ => c := by ext t; exact hc t ζ
              rw [this, deriv_const]
            have hdζ : dζ S.B θ ζ = 0 := by
              unfold dζ; have : (fun z => S.B θ z) = fun _ => c := by ext z; exact hc θ z
              rw [this, deriv_const]
            simp [BoozerSurface.gamma, BoozerSurface.parDeriv, hdθ, hdζ])
          law3_rperp_upper_bound S hDioph hErg hnc hHPS hν h1 h3⟩⟩⟩

/-- **Theorem 6.1 (Law 4: Strict Conductivity Monotonicity, Trapped-Fraction Sum Rule, and Two-Sided Enclosures).** -/
theorem theorem_6_1_law4 (S : BoozerSurface) :
    -- (i) Analyticity, exact derivative, strict monotonicity, endpoints, and trapped-fraction sum rule
    (AnalyticOnNhd ℝ (sigmaHat_fn S) (Set.Ioi (0 : ℝ)) ∧
     (∀ ν : ℝ, 0 < ν →
        HasDerivAt (sigmaHat_fn S) ((6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) ν) ∧
     (IrrationalFlowErgodic S →
        (∀ ν : ℝ, 0 < ν → (0 < (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 ↔ ¬ S.IsConstB)) ∧
        (¬ S.IsConstB → StrictMonoOn (sigmaHat_fn S) (Set.Ioi (0 : ℝ))) ∧
        Filter.Tendsto (fun ν : ℝ => ν ^ 2 * (1 - sigmaHat_fn S ν)) Filter.atTop
          (nhds (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * S.B2Avg)))) ∧
     Filter.Tendsto (sigmaHat_fn S) Filter.atTop (nhds 1) ∧
     Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0))
       (nhds ((3 / S.B2Avg) * sInf { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 })) ∧
     (Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0)) (nhds S.f_c) →
       (∀ ν : ℝ, 0 < ν → S.f_c ≤ sigmaHat_fn S ν) ∧
       MeasureTheory.IntegrableOn
         (fun ν : ℝ => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
       ∫ ν in Set.Ioi (0 : ℝ), (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 = S.f_t) ∧
     (S.IsConstB → S.f_c = 1 ∧ S.f_t = 0) ∧
     (∀ (a b : ℝ), 0 ≤ a → a ≤ b → b < (S.Bmax)⁻¹ → ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
       let w : ℝ → ℝ := fun lam => S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))
       (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * g lam) ^ 2 ≤
         ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
           (∫ lam in a..b, lam * w lam * (g lam) ^ 2) ∧
       (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * (w lam)⁻¹) ^ 2 =
         ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
           (∫ lam in a..b, lam * w lam * ((w lam)⁻¹) ^ 2))) ∧
    -- (ii) Parameter-free closed-form two-sided rational enclosures
    ((∀ ν : ℝ, 0 < ν →
        (1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg))⁻¹ ≤
          sigmaHat_fn S ν) ∧
     (IrrationalFlowErgodic S → ¬ S.IsConstB → ∀ ν : ℝ, 0 < ν →
        sigmaHat_fn S ν ≤
          1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
              (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) ∧
        1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
            (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) < 1)) :=
  ⟨⟨law4_sigmaHat_analytic S,
    fun _ hν => law4_hasDerivAt_sigmaHat S hν,
    fun hErg => ⟨fun _ hν => law4_deriv_pos_iff S hErg hν,
      fun hnc => law4_strictMonoOn S hErg hnc,
      law4_asymptotic_O_inv_sq S hErg⟩,
    law4_tendsto_atTop S,
    law4_tendsto_zero_eq_inf S,
    fun hlim0 => law4_ft_sum_rule S hlim0,
    fun hc => f_c_constB S hc,
    fun _ _ ha hab hb g hg => fc_passing_variational_on_subinterval S ha hab hb g hg⟩,
   ⟨fun _ hν => law4_rational_lower_bound S hν,
    fun hErg hnc _ hν => law4_rational_upper_bound S hErg hnc hν⟩⟩

/-- **Theorem 7.1 & Remark 7.2 (Law 5: Finite-`E_r` Two-Channel Bessel Law, Conductivity Floor,
Multi-Species Matrix Corollary, and `P_0`-Projection Coupling).** -/
theorem theorem_7_1_law5 (S : BoozerSurface) :
    -- (i)–(iii) Monoenergetic finite-Er Onsager–Casimir, Bessel law, and conductivity floor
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
    -- (iv) Multi-species finite-Er matrix corollary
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
    -- Remark 7.2: P_0-projection coupling at finite Er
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
