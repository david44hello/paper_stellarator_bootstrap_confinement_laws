-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
import NeoclassicalLaws.Witnesses
import NeoclassicalLaws.BoozerCalculus
import NeoclassicalLaws.WellPosed
import NeoclassicalLaws.L2Bridge
import NeoclassicalLaws.NemovAndFc
import NeoclassicalLaws.ErgodicFlow
import NeoclassicalLaws.SardCoarea
import NeoclassicalLaws.DiophantineMDE
import NeoclassicalLaws.Law1
import NeoclassicalLaws.Law3
import NeoclassicalLaws.Law3Sharpness
import NeoclassicalLaws.Law3Tightening
import NeoclassicalLaws.Law4
import NeoclassicalLaws.Law4UncondFc
import Mathlib.NumberTheory.Real.Irrational

/-!
# Paper Statements — Collisional Losses Cap Stellarator Bootstrap Current at Zero Radial Electric Field; Only Quasisymmetry Reaches the Cap

Collects the three primary compared Lean declarations (`theorem_3_1_law1`, `theorem_5_1_law3`,
`theorem_6_1_law4`), with public signatures depending only on `NeoclassicalLaws.Defs` and
Mathlib, and with zero assumed paper-proof steps (`IrrationalFlowErgodic`, `TorusSardCoarea`,
`DiophantineMDESolvable`, existence/uniqueness of `h_PS`, and existence/uniqueness of weak
solutions `(g_1, g_3)` are all proved internally in the library, and the passing-orbit lower
bound `f_c ≤ σ̂(ν)` and `O(ν⁻⁴)` remainder are proved unconditionally in `Law4UncondFc.lean`).

Additional supporting declarations (`lemma_2_1_well_posed`, `corollary_3_2_floor_ceiling_units`,
`theorem_4_1_law2`, `theorem_7_1_law5`) are compiled in `NeoclassicalLaws/Paper/Additional.lean`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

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
    -- (ii)–(iii) Under (H_Dioph) (S.IsDiophantine ∧ Irrational S.ι), unique h_PS and unique weak
    -- solutions (g_1, g_3) exist and satisfy the universal multiplicative & ratio confinement law,
    -- non-degeneracy, complete `iff` kinetic quasisymmetry rigidity, and exact QS formulas.
    (S.IsDiophantine → Irrational S.ι →
      ∃ hPS : ℝ → ℝ → ℝ, S.IsHPS hPS ∧
        (∀ hPS' : ℝ → ℝ → ℝ, S.IsHPS hPS' → ∀ θ ζ : ℝ, hPS' θ ζ = hPS θ ζ) ∧
        ∀ ν : ℝ, 0 < ν →
          (∃! p : V_plus S × PhaseSpace S, IsWeakSol1 S hPS ν p.1 p.2) ∧
          (∃! p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) ∧
          ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
            IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
            (D31_val g1m) ^ 2 ≤
              (S.D33_Sp ν - D33_val g3m) *
                (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν) ∧
            0 ≤ D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν ∧
            (0 < S.D33_Sp ν - D33_val g3m ↔ ¬ S.IsConstB) ∧
            (¬ S.IsConstB → 0 ≤ Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m) ∧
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
    fun hD hIrr => by
      let hErg := irrationalFlowErgodic_of_irrational S hIrr
      rcases lemma2_1b_existsUnique_hPS S (diophantineMDESolvable_of_isDiophantine S hD) hErg
        with ⟨hPS, hHPS, huniq⟩
      exact ⟨hPS, hHPS, huniq, fun ν hν =>
        ⟨existsUnique_weakSol1 S hPS hν, existsUnique_weakSol3 S hν,
         fun g1p g3p g1m g3m h1 h3 =>
          ⟨(law1_multiplicative S hErg hHPS hν h1 h3).1,
           (law1_multiplicative S hErg hHPS hν h1 h3).2,
           law1_D33_strict_iff S hErg hν h3,
           fun hnc => law1_ratio_and_deltaQS_nonneg S hErg hnc hHPS hν h1 h3,
           fun hnc hDelta0 => law1_rigidity_forward S hErg hnc hHPS hν h1 h3 hDelta0,
           fun M N hSH => law1_rigidity_converse S hErg hIrr hSH hHPS hν h1 h3⟩⟩⟩⟩

/-- **Theorem 5.1 (Law 3: Contour-Optimized Variational Bounds, Strict-Tightening `iff`,
QS Rigidity, Constant-1 Two-Harmonic Asymptotics, and Non-QS Bounds).** -/
theorem theorem_5_1_law3 (S : BoozerSurface) :
    -- (i) Gauge invariance, 1D weighted Hardy bound with κ_2, contour vs. two-term infima,
    --     exact strict-tightening `iff`, vanishing-infimum QS rigidity, and symmetric non-QS equality witness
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
     (letI : CompleteSpace (law3ContourSubspace S) :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      letI : (law3ContourSubspace S).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace (law3ContourSubspace S)
      let hStar : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S) :=
        (law3ContourSubspace S).starProjection (law3TargetL2 S)
      law3ContourInf S < law3TwoTermInf S ↔
        ¬ (∃ c : ℝ, (hStar : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S]
            fun p : ℝ × ℝ => c * (S.B p.1 p.2)⁻¹ ^ 2)) ∧
     (Irrational S.ι → (law3TwoTermInf S = 0 ↔ S.IsQuasisymmetric)) ∧
     (Irrational S.ι → (law3ContourInf S = 0 ↔ S.IsQuasisymmetric)) ∧
     (∃ S0 : BoozerSurface,
        S0.G = 1 ∧ S0.I = 0 ∧ S0.ι = Real.sqrt 2 ∧ S0.B = B_symmNonQS (1 / 4) ∧
        ¬ S0.IsQuasisymmetric ∧
        0 < law3ContourInf S0 ∧ law3ContourInf S0 = law3TwoTermInf S0)) ∧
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
    -- (iii) Under (H_Dioph), unique h_PS and unique weak solutions exist and satisfy the
    --       closed-form two-sided non-QS bounds
    (S.IsDiophantine → Irrational S.ι →
      ∃ hPS : ℝ → ℝ → ℝ, S.IsHPS hPS ∧
        (∀ hPS' : ℝ → ℝ → ℝ, S.IsHPS hPS' → ∀ θ ζ : ℝ, hPS' θ ζ = hPS θ ζ) ∧
        (¬ S.IsConstB → ((∀ θ ζ : ℝ, S.rPerp hPS θ ζ = 0) ↔ S.IsQuasisymmetric)) ∧
        (¬ S.IsQuasisymmetric → ∀ (ν : ℝ), 0 < ν →
          (∃! p : V_plus S × PhaseSpace S, IsWeakSol1 S hPS ν p.1 p.2) ∧
          (∃! p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) ∧
          ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
            IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
            let rNormSq : ℝ := S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2)
            ((1 / (15 * ν)) * rNormSq) / (1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq)) ≤
              D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ∧
            D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
              (1 / (15 * ν)) * rNormSq)) := by
  refine ⟨⟨fun θ ζ lam a b hlam hab h hh hBle ha hb =>
        law3_wellH_gauge_invariant S θ ζ lam a b hlam hab h hh hBle ha hb,
      fun x hx0 hx1 w w' hd hc hwx => law3_hardy_1d hx0 hx1 hd hc hwx,
      law3_contourInf_le_twoTermInf S,
      law3_twoTermInf_eval S,
      law3_strict_tightening_iff S,
      fun hIrr => law3_twoTermInf_eq_zero_iff_qs S (irrationalFlowErgodic_of_irrational S hIrr),
      fun hIrr => law3_contourInf_eq_zero_iff_qs S (torusSardCoarea_of_boozer S)
        (irrationalFlowErgodic_of_irrational S hIrr) hIrr,
      ⟨nonQSSurface, rfl, rfl, rfl, rfl, nonQSSurface_not_QS,
        law3_symmNonQS_equality (irrationalFlowErgodic_of_irrational nonQSSurface irrational_sqrt_two)⟩⟩,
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
    fun hD hIrr => by
      let hErg := irrationalFlowErgodic_of_irrational S hIrr
      let hMDE := diophantineMDESolvable_of_isDiophantine S hD
      rcases lemma2_1b_existsUnique_hPS S hMDE hErg with ⟨hPS, hHPS, huniq⟩
      refine ⟨hPS, hHPS, huniq, fun hnc => rPerp_eq_zero_iff_qs S hErg hnc hHPS,
        fun hnonQS ν hν =>
          ⟨existsUnique_weakSol1 S hPS hν, existsUnique_weakSol3 S hν,
           fun g1p g3p g1m g3m h1 h3 =>
            ⟨law3_rperp_lower_bound S hErg hnonQS hHPS hν h1 h3,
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
             law3_rperp_upper_bound S hMDE hErg hnc hHPS hν h1 h3⟩⟩⟩⟩

/-- **Theorem 6.1 (Law 4: Strict Conductivity Monotonicity, Unconditional `f_c` Bound & Improper
Sum Rule, Two-Sided Rational Enclosures, and `O(ν⁻⁴)` Remainder).** -/
theorem theorem_6_1_law4 (S : BoozerSurface) :
    -- (i) Analyticity, exact derivative, strict monotonicity, endpoints, unconditional f_c lower bound,
    --     improper dissipation integral, and subinterval passing-orbit variational identity
    (AnalyticOnNhd ℝ (sigmaHat_fn S) (Set.Ioi (0 : ℝ)) ∧
     (∀ ν : ℝ, 0 < ν →
        HasDerivAt (sigmaHat_fn S) ((6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) ν) ∧
     (Irrational S.ι →
        (∀ ν : ℝ, 0 < ν → (0 < (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 ↔ ¬ S.IsConstB)) ∧
        (¬ S.IsConstB → StrictMonoOn (sigmaHat_fn S) (Set.Ioi (0 : ℝ))) ∧
        Filter.Tendsto (fun ν : ℝ => ν ^ 2 * (1 - sigmaHat_fn S ν)) Filter.atTop
          (nhds (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * S.B2Avg)))) ∧
     Filter.Tendsto (sigmaHat_fn S) Filter.atTop (nhds 1) ∧
     Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0))
       (nhds ((3 / S.B2Avg) * sInf { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 })) ∧
     (∀ ν : ℝ, 0 < ν → S.f_c ≤ sigmaHat_fn S ν) ∧
     (let L0 : ℝ := (3 / S.B2Avg) * sInf { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 }
      S.f_c ≤ L0 ∧
      MeasureTheory.IntegrableOn
        (fun ν : ℝ => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
      (∫ ν in Set.Ioi (0 : ℝ), (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) = 1 - L0 ∧
      1 - L0 ≤ S.f_t) ∧
     (S.IsConstB → S.f_c = 1 ∧ S.f_t = 0) ∧
     (∀ (a b : ℝ), 0 ≤ a → a ≤ b → b < (S.Bmax)⁻¹ → ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
       let w : ℝ → ℝ := fun lam => S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))
       (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * g lam) ^ 2 ≤
         ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
           (∫ lam in a..b, lam * w lam * (g lam) ^ 2) ∧
       (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * (w lam)⁻¹) ^ 2 =
         ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
           (∫ lam in a..b, lam * w lam * ((w lam)⁻¹) ^ 2))) ∧
    -- (ii) Parameter-free closed-form two-sided rational enclosures and O(ν⁻⁴) remainder
    ((∀ ν : ℝ, 0 < ν →
        (1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg))⁻¹ ≤
          sigmaHat_fn S ν) ∧
     (Irrational S.ι →
        (¬ S.IsConstB → ∀ ν : ℝ, 0 < ν →
          sigmaHat_fn S ν ≤
            1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
                (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) ∧
          1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
              (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) < 1) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℝ, 0 < ν →
          |sigmaHat_fn S ν - (1 - S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg))| ≤
            C / ν ^ 4))) :=
  ⟨⟨law4_sigmaHat_analytic S,
    fun _ hν => law4_hasDerivAt_sigmaHat S hν,
    fun hIrr =>
      let hErg := irrationalFlowErgodic_of_irrational S hIrr
      ⟨fun _ hν => law4_deriv_pos_iff S hErg hν,
       fun hnc => law4_strictMonoOn S hErg hnc,
       law4_asymptotic_O_inv_sq S hErg⟩,
    law4_tendsto_atTop S,
    law4_tendsto_zero_eq_inf S,
    fun _ hν => law4_fc_le_sigmaHat S hν,
    law4_sum_rule_uncond S,
    fun hc => f_c_constB S hc,
    fun _ _ ha hab hb g hg => fc_passing_variational_on_subinterval S ha hab hb g hg⟩,
   ⟨fun _ hν => law4_rational_lower_bound S hν,
    fun hIrr =>
      ⟨fun hnc _ hν => law4_rational_upper_bound S (irrationalFlowErgodic_of_irrational S hIrr) hnc hν,
       law4_O_inv_fourth S hIrr⟩⟩⟩

end NeoclassicalLaws
