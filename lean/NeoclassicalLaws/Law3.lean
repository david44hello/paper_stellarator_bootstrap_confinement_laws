-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.WellPosed
public import NeoclassicalLaws.L2Bridge
public import NeoclassicalLaws.Law1
public import NeoclassicalLaws.Witnesses
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Law 3(i) and (iii): Contour-Optimized Ripple Bound, Vanishing-Infimum QS Rigidity, and Closed-Form Non-QS Bounds (Theorem 5.1(i), (iii))

Proves:
1. **Theorem 5.1(iii) — Closed-form two-sided non-QS bounds (Eq. (29)):**
   - `rPerp_orth_r1`: `⟨r_⊥, r_1⟩_ψ = 0` on non-constant surfaces.
   - `rPerp_eq_zero_iff_qs`: `r_⊥ ≡ 0 ↔ S.IsQuasisymmetric` (equivalently `‖r_⊥‖² = 0 ↔ S.IsQuasisymmetric`).
   - `law3_rperp_lower_bound`: exact lower bound in Eq. (29) by testing `P_2 r_⊥`.
   - `law3_rperp_upper_bound`: exact upper bound `(1/(15ν)) ‖r_⊥‖²` via `DiophantineMDESolvable S`.
2. **Theorem 5.1(i) — Contour-optimized & two-term QS bounds (Eqs. (5.2)–(5.3)):**
   - `law3_wellH_gauge_invariant`: exact invariance of the bounded Nemov well integral under `γ ↦ γ - h(B) b·∇B`.
   - `law3_hardy_1d`: exact pointwise 1D weighted Hardy inequality `N² ≤ κ_2(x) D`.
   - `law3_contourInf_le_twoTermInf`, `law3_twoTermInf_eval`.
   - `law3_symmNonQS_equality`: exact equality of `law3ContourInf` and `law3TwoTermInf` at a
     strictly positive value on the smooth non-QS surface `B = 1 - ε(cos θ + cos ζ)` (`G = 1, I = 0`).
   - `law3_twoTermInf_eq_zero_iff_qs` and `law3_contourInf_eq_zero_iff_qs` (using `TorusSardCoarea S` +
     `IrrationalFlowErgodic S` + 1D IFT straight-line level sets).
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

section Law3PartIII

variable (S : BoozerSurface)

/-- On any non-constant surface with irrational `ι`, `⟨(b·∇B)²⟩_ψ > 0`. -/
lemma fsa_r1_sq_pos (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB) :
    0 < S.fsa (fun θ ζ => (S.r1 θ ζ) ^ 2) := by
  have hr1_sm : IsSmooth2D S.r1 := isSmooth2D_parDeriv S S.B_smooth
  have hr1_per : IsPeriodic2Pi S.r1 := isPeriodic2Pi_parDeriv S S.B_periodic
  have hnn : 0 ≤ S.fsa (fun θ ζ => (S.r1 θ ζ) ^ 2) :=
    fsa_nonneg S (fun θ ζ => sq_nonneg _)
  refine lt_of_le_of_ne hnn fun h0 => hnc ?_
  have hzero := (fsa_sq_eq_zero_iff S hr1_sm.continuous hr1_per).mp h0.symm
  have hflow : ∀ θ ζ : ℝ, S.ι * dθ S.B θ ζ + dζ S.B θ ζ = 0 := by
    intro θ ζ
    have h := hzero θ ζ
    unfold BoozerSurface.r1 BoozerSurface.parDeriv at h
    exact (mul_eq_zero.mp h).resolve_left
      (div_ne_zero (ne_of_gt (S.B_pos θ ζ)) (ne_of_gt S.C_B_pos))
  exact hErg.smooth_const S.B S.B_smooth S.B_periodic hflow

lemma isSmooth2D_r0 {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS) : IsSmooth2D (S.r0 hPS) := by
  unfold IsSmooth2D BoozerSurface.r0 BoozerSurface.BdotGrad
  have hB2h : IsSmooth2D (fun t z => (S.B t z) ^ 2 * hPS t z) := (S.B_smooth.pow 2).mul hh
  exact (((S.B_smooth.inv (fun p => ne_of_gt (S.B_pos p.1 p.2))).pow 2).neg).mul
    (S.B_smooth.mul (isSmooth2D_parDeriv S hB2h))

lemma isPeriodic2Pi_r0 {hPS : ℝ → ℝ → ℝ} (hper : IsPeriodic2Pi hPS) : IsPeriodic2Pi (S.r0 hPS) := by
  intro θ ζ
  have hB2h_per : IsPeriodic2Pi (fun t z => (S.B t z) ^ 2 * hPS t z) := fun t z =>
    ⟨by simp [(S.B_periodic t z).1, (hper t z).1],
     by simp [(S.B_periodic t z).2, (hper t z).2]⟩
  have hp := isPeriodic2Pi_parDeriv S hB2h_per θ ζ
  have hB := S.B_periodic θ ζ
  exact ⟨by simp [BoozerSurface.r0, BoozerSurface.BdotGrad, hp.1, hB.1],
         by simp [BoozerSurface.r0, BoozerSurface.BdotGrad, hp.2, hB.2]⟩

lemma isSmooth2D_rPerp {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS) : IsSmooth2D (S.rPerp hPS) :=
  (isSmooth2D_r0 S hh).sub (contDiff_const.mul (isSmooth2D_parDeriv S S.B_smooth))

lemma isPeriodic2Pi_rPerp {hPS : ℝ → ℝ → ℝ} (hper : IsPeriodic2Pi hPS) : IsPeriodic2Pi (S.rPerp hPS) := by
  intro θ ζ
  have hr0 := isPeriodic2Pi_r0 S hper θ ζ
  have hr1 := isPeriodic2Pi_parDeriv S S.B_periodic θ ζ
  exact ⟨by simp [BoozerSurface.rPerp, BoozerSurface.r1, hr0.1, hr1.1],
         by simp [BoozerSurface.rPerp, BoozerSurface.r1, hr0.2, hr1.2]⟩

/-- Exact `L²(Σ_ψ)` orthogonality `⟨r_⊥, r_1⟩_ψ = 0` on every non-constant surface. -/
theorem rPerp_orth_r1 (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS) :
    S.fsa (fun θ ζ => S.rPerp hPS θ ζ * S.r1 θ ζ) = 0 := by
  have hr1_pos := fsa_r1_sq_pos S hErg hnc
  have hr0_c := (isSmooth2D_r0 S hh).continuous
  have hr1_c := (isSmooth2D_parDeriv S S.B_smooth).continuous
  have hfun : (fun θ ζ => S.rPerp hPS θ ζ * S.r1 θ ζ) =
      fun θ ζ => S.r0 hPS θ ζ * S.r1 θ ζ -
        (S.fsa (fun t z => S.r0 hPS t z * S.r1 t z) / S.fsa (fun t z => (S.r1 t z) ^ 2)) *
          (S.r1 θ ζ) ^ 2 := by
    ext θ ζ; unfold BoozerSurface.rPerp; ring
  rw [hfun, fsa_sub S (hr0_c.mul hr1_c) (continuous_const.mul (hr1_c.pow 2)), fsa_const_mul]
  field_simp [ne_of_gt hr1_pos]
  ring

/-- `⟨r_0, r_⊥⟩_ψ = ⟨r_⊥, r_⊥⟩_ψ`. -/
lemma fsa_r0_mul_rPerp (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS) :
    S.fsa (fun θ ζ => S.r0 hPS θ ζ * S.rPerp hPS θ ζ) =
      S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2) := by
  set c : ℝ := S.fsa (fun t z => S.r0 hPS t z * S.r1 t z) / S.fsa (fun t z => (S.r1 t z) ^ 2)
  have hrp_c := (isSmooth2D_rPerp S hh).continuous
  have hr1_c := (isSmooth2D_parDeriv S S.B_smooth).continuous
  have hfun : (fun θ ζ => S.r0 hPS θ ζ * S.rPerp hPS θ ζ) =
      fun θ ζ => (S.rPerp hPS θ ζ) ^ 2 + c * (S.rPerp hPS θ ζ * S.r1 θ ζ) := by
    ext θ ζ; unfold BoozerSurface.rPerp; simp only [c]; ring
  rw [hfun, fsa_add S (hrp_c.pow 2) (continuous_const.mul (hrp_c.mul hr1_c)),
    fsa_const_mul, rPerp_orth_r1 S hErg hnc hh, mul_zero, add_zero]

/-- **Theorem 5.1(iii) Characterization of `r_⊥ ≡ 0`:**
On a non-constant surface with irrational `ι`, `r_⊥ ≡ 0 ↔ S.IsQuasisymmetric`,
and equivalently `‖r_⊥‖²_{L²(Σ_ψ)} = 0 ↔ S.IsQuasisymmetric`. -/
theorem rPerp_eq_zero_iff_qs (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) :
    (∀ θ ζ : ℝ, S.rPerp hPS θ ζ = 0) ↔ S.IsQuasisymmetric := by
  have hB2_pos := B2Avg_pos S
  have hB2_ne : S.B2Avg ≠ 0 := ne_of_gt hB2_pos
  have hr1_pos := fsa_r1_sq_pos S hErg hnc
  set c : ℝ := S.fsa (fun t z => S.r0 hPS t z * S.r1 t z) / S.fsa (fun t z => (S.r1 t z) ^ 2)
  constructor
  · intro hrp0
    -- r_0 = c * r_1 ⟹ B·∇(B² h_PS + (c/2) B²) = 0
    set Φ : ℝ → ℝ → ℝ := fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ + (c / 2) * (S.B θ ζ) ^ 2
    have hB2h : IsSmooth2D (fun t z => (S.B t z) ^ 2 * hPS t z) := (S.B_smooth.pow 2).mul hHPS.1
    have hΦ_sm : IsSmooth2D Φ := hB2h.add (contDiff_const.mul (S.B_smooth.pow 2))
    have hΦ_per : IsPeriodic2Pi Φ := fun θ ζ =>
      ⟨by simp [Φ, (S.B_periodic θ ζ).1, (hHPS.2.1 θ ζ).1],
       by simp [Φ, (S.B_periodic θ ζ).2, (hHPS.2.1 θ ζ).2]⟩
    have hΦ_flow : ∀ θ ζ : ℝ, S.ι * dθ Φ θ ζ + dζ Φ θ ζ = 0 := by
      intro θ ζ
      have h0 := hrp0 θ ζ
      unfold BoozerSurface.rPerp BoozerSurface.r0 BoozerSurface.r1 BoozerSurface.BdotGrad at h0
      have hdB2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
        have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
        have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
        rw [hsq, hm]; ring
      have hB2_sm : IsSmooth2D (fun t z => (S.B t z) ^ 2) := S.B_smooth.pow 2
      have hdΦ : S.parDeriv Φ θ ζ =
          S.parDeriv (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ +
          c * S.B θ ζ * S.parDeriv S.B θ ζ := by
        unfold Φ
        have hdθ : dθ (fun t z => (S.B t z) ^ 2 * hPS t z + (c / 2) * (S.B t z) ^ 2) θ ζ =
            dθ (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ + (c / 2) * dθ (fun t z => (S.B t z) ^ 2) θ ζ :=
          ((hasDerivAt_dθ hB2h θ ζ).add ((hasDerivAt_dθ hB2_sm θ ζ).const_mul (c / 2))).deriv
        have hdζ : dζ (fun t z => (S.B t z) ^ 2 * hPS t z + (c / 2) * (S.B t z) ^ 2) θ ζ =
            dζ (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ + (c / 2) * dζ (fun t z => (S.B t z) ^ 2) θ ζ :=
          ((hasDerivAt_dζ hB2h θ ζ).add ((hasDerivAt_dζ hB2_sm θ ζ).const_mul (c / 2))).deriv
        unfold BoozerSurface.parDeriv at hdB2 ⊢
        rw [hdθ, hdζ]
        calc S.B θ ζ / S.C_B *
              (S.ι * (dθ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + c / 2 * dθ (fun t z => S.B t z ^ 2) θ ζ) +
                (dζ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + c / 2 * dζ (fun t z => S.B t z ^ 2) θ ζ))
            = S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + dζ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ) +
              c / 2 * (S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2) θ ζ + dζ (fun t z => S.B t z ^ 2) θ ζ)) := by ring
          _ = S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ + dζ (fun t z => S.B t z ^ 2 * hPS t z) θ ζ) +
              c / 2 * (2 * S.B θ ζ * (S.B θ ζ / S.C_B * (S.ι * dθ S.B θ ζ + dζ S.B θ ζ))) := by rw [hdB2]
          _ = _ := by ring
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      have hpar0 : S.parDeriv Φ θ ζ = 0 := by
        rw [hdΦ]
        have h0' : -(S.B θ ζ)⁻¹ ^ 2 * (S.B θ ζ * S.parDeriv (fun t z => S.B t z ^ 2 * hPS t z) θ ζ) -
            c * S.parDeriv S.B θ ζ = 0 := h0
        rw [inv_pow] at h0'
        field_simp [hBne] at h0'
        linarith
      unfold BoozerSurface.parDeriv at hpar0
      exact (mul_eq_zero.mp hpar0).resolve_left
        (div_ne_zero (ne_of_gt (S.B_pos θ ζ)) (ne_of_gt S.C_B_pos))
    rcases hErg.smooth_const Φ hΦ_sm hΦ_per hΦ_flow with ⟨cΦ, hcΦ⟩
    have hcΦ_eq : cΦ = (c / 2) * S.B2Avg := by
      have h1 : S.fsa Φ = cΦ := by
        have hfun : Φ = fun _ _ => cΦ := by ext θ ζ; exact hcΦ θ ζ
        rw [hfun, fsa_const]
      have h2 : S.fsa Φ = (c / 2) * S.B2Avg := by
        unfold Φ BoozerSurface.B2Avg
        rw [fsa_add S hB2h.continuous (continuous_const.mul (S.B_smooth.pow 2).continuous),
          hHPS.2.2.2, zero_add, fsa_const_mul]
      linarith
    refine ⟨-(c * S.B2Avg), fun θ ζ => ?_⟩
    have hh_eq : ∀ t z, hPS t z = (c / 2) * (S.B2Avg / (S.B t z) ^ 2 - 1) := by
      intro t z
      have h := hcΦ t z; simp only [Φ, hcΦ_eq] at h
      have hBne : S.B t z ≠ 0 := ne_of_gt (S.B_pos t z)
      field_simp [hBne] at h ⊢; linarith
    have hinv2 : S.parDeriv (fun t z => 1 / (S.B t z) ^ 2) θ ζ =
        -(2 * S.parDeriv S.B θ ζ) / (S.B θ ζ) ^ 3 := by
      have h1_sm : IsSmooth2D (fun _ _ => (1 : ℝ)) := contDiff_const
      have hB2_sm : IsSmooth2D (fun t z => (S.B t z) ^ 2) := S.B_smooth.pow 2
      have h := parDeriv_div S h1_sm hB2_sm (fun t z => pow_ne_zero 2 (ne_of_gt (S.B_pos t z))) θ ζ
      have h1 : S.parDeriv (fun _ _ => (1 : ℝ)) θ ζ = 0 := by unfold BoozerSurface.parDeriv dθ dζ; simp
      have h2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
        have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
        have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
        rw [hsq, hm]; ring
      rw [h1, h2] at h; rw [h]; field_simp [ne_of_gt (S.B_pos θ ζ)]; ring
    have hfun : hPS = fun t z => (c * S.B2Avg / 2) * (1 / (S.B t z) ^ 2) + (-(c / 2)) := by
      ext t z; rw [hh_eq t z]; ring
    have hdh : S.parDeriv hPS θ ζ = -(c * S.B2Avg) * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 3 := by
      have hstep : S.parDeriv hPS θ ζ = (c * S.B2Avg / 2) * S.parDeriv (fun t z => 1 / (S.B t z) ^ 2) θ ζ := by
        rw [hfun]
        have hdθ : dθ (fun t z => (c * S.B2Avg / 2) * (1 / (S.B t z) ^ 2) + (-(c / 2))) θ ζ =
            (c * S.B2Avg / 2) * dθ (fun t z => 1 / (S.B t z) ^ 2) θ ζ := by simp [dθ]
        have hdζ : dζ (fun t z => (c * S.B2Avg / 2) * (1 / (S.B t z) ^ 2) + (-(c / 2))) θ ζ =
            (c * S.B2Avg / 2) * dζ (fun t z => 1 / (S.B t z) ^ 2) θ ζ := by simp [dζ]
        unfold BoozerSurface.parDeriv; rw [hdθ, hdζ]; ring
      rw [hstep, hinv2]; field_simp [ne_of_gt (S.B_pos θ ζ)]
    have hpde := hHPS.2.2.1 θ ζ
    unfold BoozerSurface.BdotGrad at hpde
    rw [← hpde, hdh]
    field_simp [ne_of_gt (S.B_pos θ ζ)]
  · rintro ⟨KQS, hQS⟩
    -- Uniqueness of IsHPS gives hPS = -(KQS / 2) * (B⁻² - B2Avg⁻¹), so r0 = -(KQS / B2Avg) * r1!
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
        have h := parDeriv_div S h1_sm hB2_sm (fun t z => pow_ne_zero 2 (ne_of_gt (S.B_pos t z))) θ ζ
        have h1 : S.parDeriv (fun _ _ => (1 : ℝ)) θ ζ = 0 := by unfold BoozerSurface.parDeriv dθ dζ; simp
        have h2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
          have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
          have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
          rw [hsq, hm]; ring
        rw [h1, h2] at h; rw [h]; field_simp [ne_of_gt (S.B_pos θ ζ)]; ring
      have hdh : S.parDeriv hPS_ex θ ζ = -(KQS / 2) * S.parDeriv (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ := by
        have hdθ : dθ hPS_ex θ ζ = -(KQS / 2) * dθ (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ := by simp [dθ, hPS_ex]
        have hdζ : dζ hPS_ex θ ζ = -(KQS / 2) * dζ (fun t z => (S.B t z)⁻¹ ^ 2) θ ζ := by simp [dζ, hPS_ex]
        unfold BoozerSurface.parDeriv; rw [hdθ, hdζ]; ring
      unfold BoozerSurface.BdotGrad
      rw [hdh, hinv2, hQS θ ζ]
      field_simp [ne_of_gt (S.B_pos θ ζ)]
    have hh_ex_norm : S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * hPS_ex θ ζ) = 0 := by
      have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * hPS_ex θ ζ) =
          fun θ ζ => -(KQS / 2) * (1 - S.B2Avg⁻¹ * (S.B θ ζ) ^ 2) := by
        ext θ ζ; simp only [hPS_ex]; rw [inv_pow]; field_simp [ne_of_gt (S.B_pos θ ζ)]
      rw [hfun, fsa_const_mul, fsa_sub S continuous_const (continuous_const.mul (S.B_smooth.pow 2).continuous),
        fsa_const, fsa_const_mul]
      change -(KQS / 2) * (1 - S.B2Avg⁻¹ * S.B2Avg) = 0
      rw [inv_mul_cancel₀ hB2_ne, sub_self, mul_zero]
    have hh_eq : ∀ θ ζ : ℝ, hPS θ ζ = hPS_ex θ ζ := by
      have hd_sm : IsSmooth2D (fun t z => hPS t z - hPS_ex t z) := hHPS.1.sub hh_ex_sm
      have hd_per : IsPeriodic2Pi (fun t z => hPS t z - hPS_ex t z) := fun t z =>
        ⟨by simp [(hHPS.2.1 t z).1, (hh_ex_per t z).1],
         by simp [(hHPS.2.1 t z).2, (hh_ex_per t z).2]⟩
      have hd_flow : ∀ t z : ℝ, S.ι * dθ (fun a b => hPS a b - hPS_ex a b) t z +
          dζ (fun a b => hPS a b - hPS_ex a b) t z = 0 := by
        intro t z
        have h1' := hHPS.2.2.1 t z; have h2' := hh_ex_pde t z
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
      rcases hErg.smooth_const _ hd_sm hd_per hd_flow with ⟨k, hk⟩
      have hk0 : k = 0 := by
        have hsub : S.fsa (fun t z => (S.B t z) ^ 2 * hPS t z - (S.B t z) ^ 2 * hPS_ex t z) = 0 := by
          rw [fsa_sub S ((S.B_smooth.pow 2).continuous.mul hHPS.1.continuous)
            ((S.B_smooth.pow 2).continuous.mul hh_ex_sm.continuous), hHPS.2.2.2, hh_ex_norm, sub_self]
        have hfun : (fun t z => (S.B t z) ^ 2 * hPS t z - (S.B t z) ^ 2 * hPS_ex t z) =
            fun t z => k * (S.B t z) ^ 2 := by ext t z; have := hk t z; nlinarith
        rw [hfun, fsa_const_mul] at hsub
        exact (mul_eq_zero.mp hsub).resolve_right hB2_ne
      intro θ ζ; have := hk θ ζ; linarith
    have hr0_eq : ∀ θ ζ : ℝ, S.r0 hPS θ ζ = -(KQS / S.B2Avg) * S.r1 θ ζ := by
      intro θ ζ
      have hB2h_eq : (fun t z => (S.B t z) ^ 2 * hPS t z) =
          fun t z => -(KQS / 2) + (KQS / (2 * S.B2Avg)) * (S.B t z) ^ 2 := by
        ext t z; rw [hh_eq t z]; simp only [hPS_ex]; rw [inv_pow]
        field_simp [ne_of_gt (S.B_pos t z), hB2_ne]; ring
      have hdB2 : S.parDeriv (fun t z => (S.B t z) ^ 2) θ ζ = 2 * S.B θ ζ * S.parDeriv S.B θ ζ := by
        have hm := parDeriv_mul S S.B_smooth S.B_smooth θ ζ
        have hsq : (fun t z => (S.B t z) ^ 2) = fun t z => S.B t z * S.B t z := by ext t z; ring
        rw [hsq, hm]; ring
      have hpar : S.parDeriv (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ =
          (KQS / S.B2Avg) * S.B θ ζ * S.parDeriv S.B θ ζ := by
        rw [hB2h_eq]
        have hdθ' : dθ (fun t z => -(KQS / 2) + (KQS / (2 * S.B2Avg)) * (S.B t z) ^ 2) θ ζ =
            (KQS / (2 * S.B2Avg)) * dθ (fun t z => (S.B t z) ^ 2) θ ζ := by simp [dθ]
        have hdζ' : dζ (fun t z => -(KQS / 2) + (KQS / (2 * S.B2Avg)) * (S.B t z) ^ 2) θ ζ =
            (KQS / (2 * S.B2Avg)) * dζ (fun t z => (S.B t z) ^ 2) θ ζ := by simp [dζ]
        unfold BoozerSurface.parDeriv at hdB2 ⊢
        rw [hdθ', hdζ']
        calc S.B θ ζ / S.C_B *
              (S.ι * (KQS / (2 * S.B2Avg) * dθ (fun t z => S.B t z ^ 2) θ ζ) +
                KQS / (2 * S.B2Avg) * dζ (fun t z => S.B t z ^ 2) θ ζ)
            = KQS / (2 * S.B2Avg) * (S.B θ ζ / S.C_B * (S.ι * dθ (fun t z => S.B t z ^ 2) θ ζ + dζ (fun t z => S.B t z ^ 2) θ ζ)) := by ring
          _ = KQS / (2 * S.B2Avg) * (2 * S.B θ ζ * (S.B θ ζ / S.C_B * (S.ι * dθ S.B θ ζ + dζ S.B θ ζ))) := by rw [hdB2]
          _ = _ := by ring
      unfold BoozerSurface.r0 BoozerSurface.BdotGrad BoozerSurface.r1
      rw [hpar, inv_pow]; field_simp [ne_of_gt (S.B_pos θ ζ), hB2_ne]
    have hc_eq : c = -(KQS / S.B2Avg) := by
      simp only [c]
      have hfun : (fun t z => S.r0 hPS t z * S.r1 t z) =
          fun t z => -(KQS / S.B2Avg) * (S.r1 t z) ^ 2 := by
        ext t z; rw [hr0_eq t z]; ring
      rw [hfun, fsa_const_mul]
      field_simp [ne_of_gt hr1_pos]
    intro θ ζ
    unfold BoozerSurface.rPerp
    change S.r0 hPS θ ζ - c * S.r1 θ ζ = 0
    rw [hr0_eq θ ζ, hc_eq]; ring

/-- Non-quasisymmetric surfaces are automatically non-constant and have strictly positive `‖r_⊥‖²`. -/
lemma fsa_rPerp_sq_pos (hErg : IrrationalFlowErgodic S) (hnonQS : ¬ S.IsQuasisymmetric)
    {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) :
    ¬ S.IsConstB ∧ 0 < S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2) := by
  have hnc : ¬ S.IsConstB := by
    rintro ⟨c, hc⟩
    refine hnonQS ⟨0, fun θ ζ => ?_⟩
    have hfun : S.B = fun _ _ => c := by ext t z; exact hc t z
    have hdθ : dθ S.B θ ζ = 0 := by unfold dθ; rw [hfun]; simp
    have hdζ : dζ S.B θ ζ = 0 := by unfold dζ; rw [hfun]; simp
    simp [BoozerSurface.gamma, BoozerSurface.parDeriv, hdθ, hdζ]
  refine ⟨hnc, lt_of_le_of_ne (fsa_nonneg S (fun θ ζ => sq_nonneg _)) fun h0 => hnonQS ?_⟩
  have hrp0 := (fsa_sq_eq_zero_iff S (isSmooth2D_rPerp S hHPS.1).continuous
    (isPeriodic2Pi_rPerp S hHPS.2.1)).mp h0.symm
  exact (rPerp_eq_zero_iff_qs S hErg hnc hHPS).mp hrp0

/-- Quadratic minimization identity for `Rvec(λ_0) = g̃_1 - w̃_PS + λ_0 Ỹ`:
its dissipation norm equals `(D_{11} - D_{11}^{PS,fl} - D_{31}² / (D_{33}^{Sp} - D_{33}))`
plus `(D_{33}^{Sp} - D_{33}) (λ_0 - D_{31} / (D_{33}^{Sp} - D_{33}))²`. -/
lemma nu_norm_sq_Rvec_eq (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB)
    {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) (lam0 : ℝ) :
    let Rvec : GraphAmbient S := g1Tilde S g1p g1m - wPSTilde S hPS + lam0 • YTilde S ν g3p g3m
    ν * ‖Rvec‖ ^ 2 =
      (D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m)) +
      (S.D33_Sp ν - D33_val g3m) * (lam0 - D31_val g1m / (S.D33_Sp ν - D33_val g3m)) ^ 2 := by
  intro Rvec
  have hY_pos := (law1_D33_strict_iff S hErg hν h3).mpr hnc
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
  change ν * ‖u0 + lam0 • YTilde S ν g3p g3m‖ ^ 2 = _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1' : ν * (‖u0‖ ^ 2 + 2 * (lam0 * ⟪u0, YTilde S ν g3p g3m⟫_ℝ) +
      lam0 ^ 2 * ‖YTilde S ν g3p g3m‖ ^ 2) =
      ν * ‖u0‖ ^ 2 + 2 * lam0 * (ν * ⟪u0, YTilde S ν g3p g3m⟫_ℝ) +
      lam0 ^ 2 * (ν * ‖YTilde S ν g3p g3m‖ ^ 2) := by ring
  rw [h1', hu0_norm, hu0_Y, hY_norm]
  field_simp [ne_of_gt hY_pos]
  ring

/-- **Theorem 5.1(iii) — Closed-Form Non-QS Lower Bound (Eq. (29), LHS):**
Whenever `S` is non-quasisymmetric, for every `ν > 0`:
`((1/(15ν)) ‖r_⊥‖²) / (1 + 5 M_2(r_⊥) / (3 ν² ‖r_⊥‖²)) ≤ D_{11}(ν) - D_{11}^{PS,fl}(ν) - D_{31}(ν)² / (D_{33}^{Sp}(ν) - D_{33}(ν))`. -/
theorem law3_rperp_lower_bound (hErg : IrrationalFlowErgodic S) (hnonQS : ¬ S.IsQuasisymmetric)
    {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    let rNormSq : ℝ := S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2)
    ((1 / (15 * ν)) * rNormSq) / (1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq)) ≤
      D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) := by
  intro rNormSq
  have ⟨hnc, hrNorm_pos⟩ := fsa_rPerp_sq_pos S hErg hnonQS hHPS
  have hνne : ν ≠ 0 := ne_of_gt hν
  set lam0 : ℝ := D31_val g1m / (S.D33_Sp ν - D33_val g3m)
  set Rvec : GraphAmbient S := g1Tilde S g1p g1m - wPSTilde S hPS + lam0 • YTilde S ν g3p g3m
  have hR_norm : ν * ‖Rvec‖ ^ 2 =
      D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) := by
    have h := nu_norm_sq_Rvec_eq S hErg hnc hHPS hν h1 h3 lam0
    simpa only [lam0, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] using h
  have hrp_sm := isSmooth2D_rPerp S hHPS.1
  have hrp_per := isPeriodic2Pi_rPerp S hHPS.2.1
  set u : V_plus S := mkVPlusP2 S (S.rPerp hPS) hrp_sm hrp_per
  -- Test IsWeakSol1 + lam0 * IsWeakSol3 at u:
  have hpair : ν * ⟪C_op g1p + lam0 • C_op g3p, C_op u⟫_ℝ -
      ⟪g1m - wPSL2 S hPS + lam0 • (g3m - ν⁻¹ • sigma3L2 S), T_op u⟫_ℝ =
      (1 / 5 : ℝ) * rNormSq := by
    have ha := h1.2.2 u
    have hb := h3.2.2 u
    have hcomb : ν * ⟪C_op g1p + lam0 • C_op g3p, C_op u⟫_ℝ -
        ⟪g1m + lam0 • g3m, T_op u⟫_ℝ = ell1Val S hPS u := by
      rw [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
      have hb' := congrArg (fun x => lam0 * x) hb
      linarith
    have hLHS : ⟪g1m - wPSL2 S hPS + lam0 • (g3m - ν⁻¹ • sigma3L2 S), T_op u⟫_ℝ =
        ⟪g1m + lam0 • g3m, T_op u⟫_ℝ - ⟪wPSL2 S hPS, T_op u⟫_ℝ -
        (lam0 * ν⁻¹) * ⟪sigma3L2 S, T_op u⟫_ℝ := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_left,
        real_inner_smul_left, inner_add_left, real_inner_smul_left]
      ring
    have hr0_pair : ⟪r0P2ScaledL2 S hPS, C_op u⟫_ℝ = (1 / 5 : ℝ) * rNormSq := by
      rw [inner_r0P2Scaled_C_mkVPlusP2 S hHPS.1 (S.rPerp hPS) hrp_sm hrp_per,
        fsa_r0_mul_rPerp S hErg hnc hHPS.1]
    have hsig_pair : ⟪sigma3L2 S, T_op u⟫_ℝ = 0 := by
      rw [inner_sigma3_T_mkVPlusP2 S (S.rPerp hPS) hrp_sm hrp_per]
      change -(1 / 5 : ℝ) * S.fsa (fun θ ζ => S.rPerp hPS θ ζ * S.r1 θ ζ) = 0
      rw [rPerp_orth_r1 S hErg hnc hHPS.1, mul_zero]
    unfold ell1Val at hcomb
    rw [hLHS, hsig_pair, mul_zero, sub_zero]
    linarith [hcomb, hr0_pair]
  -- Rewrite hpair as inner product ⟪√ν • Rvec, (√ν • C u, -(1/√ν) • T u)⟫ in GraphAmbient S!
  set sν : ℝ := Real.sqrt ν
  have hsν_pos : 0 < sν := Real.sqrt_pos.mpr hν
  have hsν_sq : sν ^ 2 = ν := Real.sq_sqrt (le_of_lt hν)
  set x : GraphAmbient S := sν • Rvec
  set v : GraphAmbient S := WithLp.toLp 2 (sν • C_op u, (-(sν⁻¹)) • T_op u)
  have hxv : ⟪x, v⟫_ℝ = (1 / 5 : ℝ) * rNormSq := by
    have hRfst : Rvec.fst = C_op g1p + lam0 • C_op g3p := by
      simp [Rvec, g1Tilde, wPSTilde, YTilde]
    have hRsnd : Rvec.snd = g1m - wPSL2 S hPS + lam0 • (g3m - ν⁻¹ • sigma3L2 S) := by
      simp [Rvec, g1Tilde, wPSTilde, YTilde]
    have h1' : ⟪x, v⟫_ℝ = sν * (⟪Rvec.fst, sν • C_op u⟫_ℝ + ⟪Rvec.snd, (-(sν⁻¹)) • T_op u⟫_ℝ) := by
      simp only [x, v, real_inner_smul_left]
      rw [WithLp.prod_inner_apply]
      rfl
    rw [h1', hRfst, hRsnd, real_inner_smul_right, real_inner_smul_right]
    have hmul1 : sν * (sν * ⟪C_op g1p + lam0 • C_op g3p, C_op u⟫_ℝ) =
        ν * ⟪C_op g1p + lam0 • C_op g3p, C_op u⟫_ℝ := by
      rw [← mul_assoc, ← sq, hsν_sq]
    have hmul2 : sν * (-(sν⁻¹) * ⟪g1m - wPSL2 S hPS + lam0 • (g3m - ν⁻¹ • sigma3L2 S), T_op u⟫_ℝ) =
        -⟪g1m - wPSL2 S hPS + lam0 • (g3m - ν⁻¹ • sigma3L2 S), T_op u⟫_ℝ := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (ne_of_gt hsν_pos), neg_one_mul]
    linarith [hpair, hmul1, hmul2]
  have hx_norm : ‖x‖ ^ 2 = ν * ‖Rvec‖ ^ 2 := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hsν_pos, mul_pow, hsν_sq]
  have hv_norm : ‖v‖ ^ 2 = (3 / 5 : ℝ) * ν * rNormSq + ν⁻¹ * S.M2 (S.rPerp hPS) := by
    simp only [v]
    rw [graphAmbient_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hsν_pos, abs_neg, abs_of_pos (inv_pos.mpr hsν_pos), mul_pow, mul_pow,
      hsν_sq, inv_pow, hsν_sq, norm_sq_C_mkVPlusP2, norm_sq_T_mkVPlusP2]
    ring
  have hM2_nn : 0 ≤ S.M2 (S.rPerp hPS) := by
    rw [← norm_sq_T_mkVPlusP2 S (S.rPerp hPS) hrp_sm hrp_per]; exact sq_nonneg _
  have hv_pos : 0 < ‖v‖ ^ 2 := by rw [hv_norm]; positivity
  have hcs : ((1 / 5 : ℝ) * rNormSq) ^ 2 ≤ (ν * ‖Rvec‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [← hxv, ← hx_norm]
    have habs := abs_real_inner_le_norm x v
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, mul_pow] at hsq
  have hdiv : ((1 / 5 : ℝ) * rNormSq) ^ 2 / ‖v‖ ^ 2 ≤ ν * ‖Rvec‖ ^ 2 :=
    (div_le_iff₀ hv_pos).mpr hcs
  rw [hR_norm] at hdiv
  refine le_trans ?_ hdiv
  rw [hv_norm]
  have hrN : rNormSq ≠ 0 := ne_of_gt hrNorm_pos
  have hden_pos : 0 < 1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq) := by positivity
  have hden2_pos : 0 < (3 / 5 : ℝ) * ν * rNormSq + ν⁻¹ * S.M2 (S.rPerp hPS) := by positivity
  have hden1_eq : 1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq) =
      (3 * ν ^ 2 * rNormSq + 5 * S.M2 (S.rPerp hPS)) / (3 * ν ^ 2 * rNormSq) := by
    field_simp [hνne, hrN]
  have hden2_eq : (3 / 5 : ℝ) * ν * rNormSq + ν⁻¹ * S.M2 (S.rPerp hPS) =
      (3 * ν ^ 2 * rNormSq + 5 * S.M2 (S.rPerp hPS)) / (5 * ν) := by
    field_simp [hνne]
  have hsum_pos : 0 < 3 * ν ^ 2 * rNormSq + 5 * S.M2 (S.rPerp hPS) := by positivity
  have hrew : ((1 / (15 * ν)) * rNormSq) / (1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq)) =
      ((1 / 5 : ℝ) * rNormSq) ^ 2 / ((3 / 5 : ℝ) * ν * rNormSq + ν⁻¹ * S.M2 (S.rPerp hPS)) := by
    rw [hden1_eq, hden2_eq]
    field_simp [hνne, hrN, ne_of_gt hsum_pos]
    ring
  exact le_of_eq hrew

/-- **Theorem 5.1(iii) — Matching High-`ν` Upper Bound (Eq. (29), RHS):**
Under `DiophantineMDESolvable S` on any non-constant surface, for every `ν > 0`:
`D_{11}(ν) - D_{11}^{PS,fl}(ν) - D_{31}(ν)² / (D_{33}^{Sp}(ν) - D_{33}(ν)) ≤ (1/(15ν)) ‖r_⊥‖²`. -/
theorem law3_rperp_upper_bound (hDioph : DiophantineMDESolvable S) (hErg : IrrationalFlowErgodic S)
    (hnc : ¬ S.IsConstB) {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
      (1 / (15 * ν)) * S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2) := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hY_pos := (law1_D33_strict_iff S hErg hν h3).mpr hnc
  set c : ℝ := S.fsa (fun t z => S.r0 hPS t z * S.r1 t z) / S.fsa (fun t z => (S.r1 t z) ^ 2)
  set lamStar : ℝ := ν * c
  set Rvec : GraphAmbient S := g1Tilde S g1p g1m - wPSTilde S hPS + lamStar • YTilde S ν g3p g3m
  have hle_R : D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
      ν * ‖Rvec‖ ^ 2 := by
    rw [nu_norm_sq_Rvec_eq S hErg hnc hHPS hν h1 h3 lamStar]
    have hnn : 0 ≤ (S.D33_Sp ν - D33_val g3m) * (lamStar - D31_val g1m / (S.D33_Sp ν - D33_val g3m)) ^ 2 :=
      mul_nonneg (le_of_lt hY_pos) (sq_nonneg _)
    linarith
  -- Solve (ι ∂_θ + ∂_ζ) φ_PS = -2 ν C_B h_PS via hDioph:
  set rhs : ℝ → ℝ → ℝ := fun θ ζ => -2 * ν * S.C_B * hPS θ ζ
  have hrhs_sm : IsSmooth2D rhs := contDiff_const.mul hHPS.1
  have hrhs_per : IsPeriodic2Pi rhs := fun θ ζ =>
    ⟨by simp [rhs, (hHPS.2.1 θ ζ).1], by simp [rhs, (hHPS.2.1 θ ζ).2]⟩
  have hrhs_zero : torusIntegral rhs = 0 := by
    have hnorm := hHPS.2.2.2
    unfold BoozerSurface.fsa at hnorm
    have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ / (S.B θ ζ) ^ 2) = hPS := by
      ext θ ζ; exact mul_div_cancel_left₀ (hPS θ ζ) (pow_ne_zero 2 (ne_of_gt (S.B_pos θ ζ)))
    rw [hfun] at hnorm
    have ht0 : torusIntegral hPS = 0 :=
      (mul_eq_zero.mp hnorm).resolve_left (inv_ne_zero (ne_of_gt (Z_pos S)))
    change torusIntegral (fun θ ζ => (-2 * ν * S.C_B) * hPS θ ζ) = 0
    rw [torusIntegral_const_mul, ht0, mul_zero]
  rcases hDioph rhs hrhs_sm hrhs_per hrhs_zero with ⟨φPS, hφ_sm, hφ_per, hφ_eq⟩
  set uφ : V_plus S := mkVPlusP0 S φPS hφ_sm hφ_per
  have hTuφ : T_op uφ = (-ν) • wPSL2 S hPS := by
    rw [T_op_mkVPlusP0]
    unfold wPSL2 singleMode
    rw [← lp.single_smul]
    congr 1
    rw [← toL2_smul S (-ν) (((continuous_const.mul S.B_smooth.continuous).mul hHPS.1.continuous).div_const _)]
    apply toL2_congr; intro θ ζ
    unfold BoozerSurface.parDeriv
    rw [hφ_eq θ ζ]
    simp only [rhs]
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    field_simp [hCB]
  -- Define Xhat := g1p + lamStar • g3p - uφ ∈ V_plus S:
  set Xhat : V_plus S := g1p + lamStar • g3p - uφ
  have hCX : C_op Xhat = Rvec.fst := by
    have h1' : C_op Xhat = C_op g1p + lamStar • C_op g3p - C_op uφ := rfl
    rw [h1', C_op_mkVPlusP0, sub_zero]
    simp [Rvec, g1Tilde, wPSTilde, YTilde]
  have hTX : -(ν⁻¹) • T_op Xhat = Rvec.snd := by
    have h1' : T_op Xhat = T_op g1p + lamStar • T_op g3p - T_op uφ := rfl
    rw [h1', hTuφ]
    change -(ν⁻¹) • (T_op g1p + lamStar • T_op g3p - (-ν) • wPSL2 S hPS) =
      g1m - wPSL2 S hPS + lamStar • (g3m - ν⁻¹ • sigma3L2 S)
    rw [h1.2.1, h3.2.1]
    simp only [smul_add, smul_sub, smul_smul]
    have hc1 : -(ν⁻¹) * -ν = (1 : ℝ) := by field_simp [hνne]
    have hc2 : -(ν⁻¹) * lamStar = -(lamStar * ν⁻¹) := by ring
    rw [hc1, one_smul, hc2, neg_smul]
    module
  -- Express ν ‖Rvec‖² as ν ‖C Xhat‖² + ν⁻¹ ‖T Xhat‖² and test IsWeakSol1 + lamStar * IsWeakSol3 at Xhat:
  have hR_eq_X : ν * ‖Rvec‖ ^ 2 = ν * ‖C_op Xhat‖ ^ 2 + ν⁻¹ * ‖T_op Xhat‖ ^ 2 := by
    have hprod : ‖Rvec‖ ^ 2 = ‖Rvec.fst‖ ^ 2 + ‖Rvec.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 Rvec
    rw [hprod, ← hCX, ← hTX, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hν), mul_pow, inv_pow]
    field_simp [hνne]
  have hrp_sm := isSmooth2D_rPerp S hHPS.1
  set rPerpL2 : PhaseSpace S := singleMode S 2 (toL2 S (fun θ ζ => S.rPerp hPS θ ζ / Real.sqrt 15))
  have hrPerp_eq : r0P2ScaledL2 S hPS - (lamStar * ν⁻¹) • r1P2ScaledL2 S = rPerpL2 := by
    unfold r0P2ScaledL2 r1P2ScaledL2 rPerpL2 singleMode
    rw [← lp.single_smul, ← lp.single_sub]
    congr 1
    rw [← toL2_smul S (lamStar * ν⁻¹) ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _),
      ← toL2_sub S ((isSmooth2D_r0 S hHPS.1).continuous.div_const _)
        (continuous_const.mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _))]
    apply toL2_congr; intro θ ζ
    simp only [BoozerSurface.rPerp, lamStar, c, BoozerSurface.r1]
    field_simp [hνne]
  have hX_id : ν * ‖C_op Xhat‖ ^ 2 + ν⁻¹ * ‖T_op Xhat‖ ^ 2 = ⟪rPerpL2, C_op Xhat⟫_ℝ := by
    have ha := h1.2.2 Xhat
    have hb := h3.2.2 Xhat
    have hcomb : ν * ⟪C_op g1p + lamStar • C_op g3p, C_op Xhat⟫_ℝ -
        ⟪g1m + lamStar • g3m, T_op Xhat⟫_ℝ = ell1Val S hPS Xhat := by
      rw [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left]
      have hb' := congrArg (fun x => lamStar * x) hb
      linarith
    have hCX' : C_op g1p + lamStar • C_op g3p = C_op Xhat := by
      rw [hCX]; simp [Rvec, g1Tilde, wPSTilde, YTilde]
    have hgm' : g1m + lamStar • g3m = -(ν⁻¹) • T_op Xhat + wPSL2 S hPS + (lamStar * ν⁻¹) • sigma3L2 S := by
      have h := hTX
      change -(ν⁻¹) • T_op Xhat = g1m - wPSL2 S hPS + lamStar • (g3m - ν⁻¹ • sigma3L2 S) at h
      rw [smul_sub, smul_smul] at h
      calc g1m + lamStar • g3m
          = (g1m - wPSL2 S hPS + (lamStar • g3m - (lamStar * ν⁻¹) • sigma3L2 S)) +
              wPSL2 S hPS + (lamStar * ν⁻¹) • sigma3L2 S := by abel
        _ = -(ν⁻¹) • T_op Xhat + wPSL2 S hPS + (lamStar * ν⁻¹) • sigma3L2 S := by rw [← h]
    rw [hCX', hgm', real_inner_self_eq_norm_sq, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_sigma3_T_op] at hcomb
    unfold ell1Val at hcomb
    rw [← hrPerp_eq, inner_sub_left, real_inner_smul_left]
    linarith
  have hrp_norm : ‖rPerpL2‖ ^ 2 = (1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2) := by
    unfold rPerpL2
    rw [singleMode_norm_sq, toL2_norm_sq_eq_fsa S (hrp_sm.continuous.div_const _)]
    have hfun : (fun θ ζ => (S.rPerp hPS θ ζ / Real.sqrt 15) ^ 2) =
        fun θ ζ => (1 / 15 : ℝ) * (S.rPerp hPS θ ζ) ^ 2 := by
      ext θ ζ; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]; ring
    rw [hfun, fsa_const_mul]
  -- Cauchy–Schwarz: (ν ‖C Xhat‖² + ν⁻¹ ‖T Xhat‖²)² ≤ ‖rPerpL2‖² * ‖C Xhat‖² ≤ (‖rPerpL2‖² / ν) * (ν ‖C Xhat‖² + ν⁻¹ ‖T Xhat‖²)!
  set E : ℝ := ν * ‖C_op Xhat‖ ^ 2 + ν⁻¹ * ‖T_op Xhat‖ ^ 2
  have hE_nn : 0 ≤ E := by positivity
  have hE_le : E ≤ (1 / (15 * ν)) * S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2) := by
    have hcs : E ^ 2 ≤ ‖rPerpL2‖ ^ 2 * ‖C_op Xhat‖ ^ 2 := by
      rw [hX_id]
      have habs := abs_real_inner_le_norm rPerpL2 (C_op Xhat)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, mul_pow] at hsq
    have hCX_le : ν * ‖C_op Xhat‖ ^ 2 ≤ E := by
      simp only [E]; linarith [mul_nonneg (inv_nonneg.mpr (le_of_lt hν)) (sq_nonneg ‖T_op Xhat‖)]
    have hE2 : ν * E ^ 2 ≤ ‖rPerpL2‖ ^ 2 * E := by
      calc ν * E ^ 2 ≤ ν * (‖rPerpL2‖ ^ 2 * ‖C_op Xhat‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (le_of_lt hν)
        _ = ‖rPerpL2‖ ^ 2 * (ν * ‖C_op Xhat‖ ^ 2) := by ring
        _ ≤ ‖rPerpL2‖ ^ 2 * E := mul_le_mul_of_nonneg_left hCX_le (sq_nonneg _)
    by_cases hE0 : E = 0
    · rw [hE0]; exact mul_nonneg (by positivity) (fsa_nonneg S (fun θ ζ => sq_nonneg _))
    · have hEpos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
      have hmul : ν * E ≤ ‖rPerpL2‖ ^ 2 := by nlinarith
      rw [hrp_norm] at hmul
      have hdiv := (le_div_iff₀' hν).mpr hmul
      calc E ≤ ((1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2)) / ν := hdiv
        _ = (1 / (15 * ν)) * S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2) := by ring
  linarith [hle_R, hR_eq_X, hE_le]

end Law3PartIII

section Law3PartI

variable (S : BoozerSurface)

/-! ## 1. Gauge Invariance Inside Bounded Nemov Well & 1D Weighted Hardy Inequality -/

/-- **Law 3(i) Step 1 — Gauge Invariance Inside a Bounded Nemov Well:**
For any continuous gauge `h : ℝ → ℝ` and any bounded trapped field-line segment `[a, b]`
with `B_line(a) = B_line(b) = lam⁻¹` and `0 < B_line(s) ≤ lam⁻¹` on `[a, b]`,
`∫_a^b (4 - lam B) √(1 - lam B) (h(B) b·∇B) / B² ds = 0`. -/
theorem law3_wellH_gauge_invariant (θ ζ lam a b : ℝ) (hlam : 0 < lam) (hab : a ≤ b)
    (h : ℝ → ℝ) (hh : Continuous h)
    (hB_le : ∀ s ∈ Set.Icc a b, S.B (θ + S.ι * s) (ζ + s) ≤ lam⁻¹)
    (ha_eq : S.B (θ + S.ι * a) (ζ + a) = lam⁻¹)
    (hb_eq : S.B (θ + S.ι * b) (ζ + b) = lam⁻¹) :
    ∫ s in a..b,
      (4 - lam * S.B (θ + S.ι * s) (ζ + s)) *
        Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) *
        (h (S.B (θ + S.ι * s) (ζ + s)) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) /
        (S.B (θ + S.ι * s) (ζ + s)) ^ 2 = 0 := by
  set Bline : ℝ → ℝ := fun s => S.B (θ + S.ι * s) (ζ + s)
  have hBline_deriv : ∀ s : ℝ,
      HasDerivAt Bline ((S.C_B / Bline s) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) s := by
    intro s
    have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (θ + S.ι * s, ζ + s) :=
      (S.B_smooth.differentiable (by simp)).differentiableAt
    have hγ : HasDerivAt (fun t : ℝ => (θ + S.ι * t, ζ + t)) (S.ι, 1) s :=
      ((hasDerivAt_const s θ).add ((hasDerivAt_id s).const_mul S.ι) |>.congr_deriv (by ring)).prodMk
        ((hasDerivAt_const s ζ).add (hasDerivAt_id s) |>.congr_deriv (by ring))
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hγ
    have hlineθ : HasDerivAt (fun t : ℝ => (t, ζ + s)) (1, 0) (θ + S.ι * s) :=
      (hasDerivAt_id' (θ + S.ι * s)).prodMk (hasDerivAt_const (θ + S.ι * s) (ζ + s))
    have hlineζ : HasDerivAt (fun z : ℝ => (θ + S.ι * s, z)) (0, 1) (ζ + s) :=
      (hasDerivAt_const (ζ + s) (θ + S.ι * s)).prodMk (hasDerivAt_id' (ζ + s))
    have hdθ : dθ S.B (θ + S.ι * s) (ζ + s) =
        fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (θ + S.ι * s, ζ + s) (1, 0) := by
      unfold dθ; exact (hf.hasFDerivAt.comp_hasDerivAt (θ + S.ι * s) hlineθ).deriv
    have hdζ : dζ S.B (θ + S.ι * s) (ζ + s) =
        fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (θ + S.ι * s, ζ + s) (0, 1) := by
      unfold dζ; exact (hf.hasFDerivAt.comp_hasDerivAt (ζ + s) hlineζ).deriv
    have hlin : (S.ι, (1 : ℝ)) = S.ι • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hfval : fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (θ + S.ι * s, ζ + s) (S.ι, 1) =
        S.ι * dθ S.B (θ + S.ι * s) (ζ + s) + dζ S.B (θ + S.ι * s) (ζ + s) := by
      rw [hlin, map_add, map_smul, smul_eq_mul, hdθ, hdζ]
    have hrew : (S.C_B / Bline s) * S.parDeriv S.B (θ + S.ι * s) (ζ + s) =
        S.ι * dθ S.B (θ + S.ι * s) (ζ + s) + dζ S.B (θ + S.ι * s) (ζ + s) := by
      unfold BoozerSurface.parDeriv
      have hBne : S.B (θ + S.ι * s) (ζ + s) ≠ 0 := ne_of_gt (S.B_pos _ _)
      have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
      simp only [Bline]
      field_simp [hBne, hCB]
    rw [hrew, ← hfval]
    exact hcomp
  -- Define continuous kernel K(t) := (4 - lam t) √(max 0 (1 - lam t)) * h(t) / max(t, Bmin) and antiderivative G(u) = ∫_0^u K(t) dt:
  have hBmin_pos := (Bmin_pos_and_le S).1
  set K : ℝ → ℝ := fun t =>
    (4 - lam * t) * Real.sqrt (max 0 (1 - lam * t)) * h t / (S.C_B * max t S.Bmin)
  have hK_cont : Continuous K := by
    refine Continuous.div ?_ ?_ (fun t => mul_ne_zero (ne_of_gt S.C_B_pos)
      (ne_of_gt (lt_of_lt_of_le hBmin_pos (le_max_right t S.Bmin))))
    · exact (((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
          (continuous_const.mul continuous_id))))).mul hh)
    · exact continuous_const.mul (continuous_id.max continuous_const)
  set G : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, K t
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (K u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hK_cont.intervalIntegrable 0 u)
      (hK_cont.stronglyMeasurableAtFilter _ _) hK_cont.continuousAt
  have hcomp_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t => G (Bline t))
        ((4 - lam * Bline s) * Real.sqrt (1 - lam * Bline s) *
          (h (Bline s) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) / (Bline s) ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hd := (hG_deriv (Bline s)).comp s (hBline_deriv s)
    refine hd.congr_deriv ?_
    have hle1 : 0 ≤ 1 - lam * Bline s := by
      have := mul_le_mul_of_nonneg_left (hB_le s hs) (le_of_lt hlam)
      rw [mul_inv_cancel₀ (ne_of_gt hlam)] at this
      linarith
    have hge_min : S.Bmin ≤ Bline s := (Bmin_pos_and_le S).2.1 _ _
    show ((4 - lam * Bline s) * Real.sqrt (max 0 (1 - lam * Bline s)) * h (Bline s) /
        (S.C_B * max (Bline s) S.Bmin)) *
        (S.C_B / Bline s * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) =
      (4 - lam * Bline s) * Real.sqrt (1 - lam * Bline s) *
        (h (Bline s) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) / Bline s ^ 2
    rw [max_eq_right hle1, max_eq_left hge_min]
    have hBne : Bline s ≠ 0 := ne_of_gt (S.B_pos _ _)
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    field_simp [hBne, hCB]
  have hint : IntervalIntegrable
      (fun s => (4 - lam * Bline s) * Real.sqrt (1 - lam * Bline s) *
        (h (Bline s) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) / (Bline s) ^ 2)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcB : Continuous Bline := S.B_smooth.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        (continuous_const.add continuous_id))
    have hcpar : Continuous (fun s => S.parDeriv S.B (θ + S.ι * s) (ζ + s)) :=
      (isSmooth2D_parDeriv S S.B_smooth).continuous.comp
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          (continuous_const.add continuous_id))
    exact Continuous.continuousOn (Continuous.div
      ((((continuous_const.sub (continuous_const.mul hcB)).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul hcB)))).mul
        ((hh.comp hcB).mul hcpar)))
      (hcB.pow 2) (fun s => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint]
  show G (S.B (θ + S.ι * b) (ζ + b)) - G (S.B (θ + S.ι * a) (ζ + a)) = 0
  rw [hb_eq, ha_eq, sub_self]

/-- **Law 3(i) Step 2 — Pointwise 1D Weighted Hardy Inequality:**
For any `x ∈ [0, 1)` and any `C¹` function `w` on `[0, x]` vanishing at `x`:
`(∫_0^x w(ξ) ((1 + ξ²)/2) dξ)² ≤ κ_2(x) * ((1/2) ∫_0^x (1 - ξ²) (w'(ξ))² dξ)`. -/
theorem law3_hardy_1d {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {w w' : ℝ → ℝ}
    (hderiv : ∀ ξ ∈ Set.Icc (0 : ℝ) x, HasDerivAt w (w' ξ) ξ)
    (hw'_cont : ContinuousOn w' (Set.Icc (0 : ℝ) x)) (hwx : w x = 0) :
    (∫ ξ in (0 : ℝ)..x, w ξ * ((1 + ξ ^ 2) / 2)) ^ 2 ≤
      kappa2 x * ((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, (1 - ξ ^ 2) * (w' ξ) ^ 2) := by
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) x) :=
    fun ξ hξ => (hderiv ξ hξ).continuousAt.continuousWithinAt
  -- Integration by parts on [0, x]: ∫_0^x w(ξ) ((1 + ξ²)/2) = -∫_0^x w'(ξ) (ξ/2 + ξ³/6)
  have hibp : ∫ ξ in (0 : ℝ)..x, w ξ * ((1 + ξ ^ 2) / 2) =
      -(∫ ξ in (0 : ℝ)..x, w' ξ * (ξ / 2 + ξ ^ 3 / 6)) := by
    have hprod_deriv : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t => w t * (t / 2 + t ^ 3 / 6))
          (w' ξ * (ξ / 2 + ξ ^ 3 / 6) + w ξ * ((1 + ξ ^ 2) / 2)) ξ := by
      intro ξ hξ
      rw [Set.uIcc_of_le hx0] at hξ
      have hpoly : HasDerivAt (fun t : ℝ => t / 2 + t ^ 3 / 6) ((1 + ξ ^ 2) / 2) ξ := by
        have h1 := ((hasDerivAt_id' ξ).div_const 2).add ((hasDerivAt_pow 3 ξ).div_const 6)
        convert h1 using 1; ring
      exact (hderiv ξ hξ).mul hpoly
    have hint1 : IntervalIntegrable (fun ξ => w' ξ * (ξ / 2 + ξ ^ 3 / 6)) MeasureTheory.volume 0 x :=
      ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hx0]; exact hw'_cont.mul (by fun_prop))
    have hint2 : IntervalIntegrable (fun ξ => w ξ * ((1 + ξ ^ 2) / 2)) MeasureTheory.volume 0 x :=
      ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hx0]; exact hw_cont.mul (by fun_prop))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, hwx] at hftc
    norm_num at hftc
    linarith
  -- Weighted Cauchy–Schwarz via nonnegative quadratic discriminant in t ∈ ℝ:
  set A : ℝ := ∫ ξ in (0 : ℝ)..x, (1 - ξ ^ 2) * (w' ξ) ^ 2
  set B : ℝ := ∫ ξ in (0 : ℝ)..x, w' ξ * (ξ / 2 + ξ ^ 3 / 6)
  set C : ℝ := ∫ ξ in (0 : ℝ)..x, (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2)
  have hA_int : IntervalIntegrable (fun ξ => (1 - ξ ^ 2) * (w' ξ) ^ 2) MeasureTheory.volume 0 x :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hx0]
      exact (by fun_prop : ContinuousOn (fun ξ : ℝ => 1 - ξ ^ 2) _).mul (hw'_cont.pow 2))
  have hB_int : IntervalIntegrable (fun ξ => w' ξ * (ξ / 2 + ξ ^ 3 / 6)) MeasureTheory.volume 0 x :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hx0]; exact hw'_cont.mul (by fun_prop))
  have hC_int : IntervalIntegrable (fun ξ => (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2)) MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx0]
    exact ContinuousOn.div (by fun_prop : ContinuousOn (fun ξ : ℝ => (ξ / 2 + ξ ^ 3 / 6) ^ 2) _)
      (by fun_prop : ContinuousOn (fun ξ : ℝ => 1 - ξ ^ 2) _) (fun ξ hξ => by nlinarith [hξ.1, hξ.2])
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hcomb : t ^ 2 * A + 2 * t * B + C =
        ∫ ξ in (0 : ℝ)..x,
          (t ^ 2 * ((1 - ξ ^ 2) * (w' ξ) ^ 2) + 2 * t * (w' ξ * (ξ / 2 + ξ ^ 3 / 6)) +
            (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2)) := by
      rw [intervalIntegral.integral_add ((hA_int.const_mul (t ^ 2)).add (hB_int.const_mul (2 * t))) hC_int,
        intervalIntegral.integral_add (hA_int.const_mul (t ^ 2)) (hB_int.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcomb]
    refine intervalIntegral.integral_nonneg hx0 fun ξ hξ => ?_
    have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hsq : t ^ 2 * ((1 - ξ ^ 2) * (w' ξ) ^ 2) + 2 * t * (w' ξ * (ξ / 2 + ξ ^ 3 / 6)) +
        (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2) =
        (t * (1 - ξ ^ 2) * w' ξ + (ξ / 2 + ξ ^ 3 / 6)) ^ 2 / (1 - ξ ^ 2) := by
      field_simp [ne_of_gt hden]; ring
    rw [hsq]; positivity
  have hB2_le : B ^ 2 ≤ A * C := by
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hx0 fun ξ hξ => by
      have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
      positivity
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hBne : B ≠ 0 := fun h0 => by rw [h0] at hgt; norm_num at hgt
      have h := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at h
      have hmul : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBne]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := hquad (-B / A)
      have hrew : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp [ne_of_gt hApos]; ring
      rw [hrew] at h
      exact (div_le_iff₀ hApos).mp (by linarith) |>.trans_eq (mul_comm C A)
  have hκ2_eq : kappa2 x = 2 * C := by
    rw [kappa2_eq_integral hx0 hx1]
    simp only [C]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext ξ; ring
  rw [hibp, neg_sq, hκ2_eq]
  change B ^ 2 ≤ 2 * C * ((1 / 2 : ℝ) * A)
  linarith [hB2_le]

/-! ## 2. Properties of `law3ContourInf` and `law3TwoTermInf` -/

lemma xi_t_bounds (θ ζ : ℝ) : 0 ≤ S.xi_t θ ζ ∧ S.xi_t θ ζ < 1 := by
  have hB := Bmin_pos_and_le S
  have hBmax_pos : 0 < S.Bmax := lt_of_lt_of_le hB.1 (le_trans (hB.2.1 θ ζ) (hB.2.2 θ ζ))
  have hlt : 1 - S.B θ ζ / S.Bmax < 1 := by
    have : 0 < S.B θ ζ / S.Bmax := div_pos (S.B_pos θ ζ) hBmax_pos
    linarith
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hlt)⟩

lemma continuous_xi_t : Continuous (fun p : ℝ × ℝ => S.xi_t p.1 p.2) := by
  unfold BoozerSurface.xi_t
  exact Real.continuous_sqrt.comp (continuous_const.sub (S.B_smooth.continuous.div_const _))

lemma continuous_kappa2_xi_t : Continuous (fun p : ℝ × ℝ => kappa2 (S.xi_t p.1 p.2)) := by
  have hcont_on : ContinuousOn kappa2 (Set.Ioo (-1 : ℝ) 1) :=
    fun x hx => (hasDerivAt_kappa2 hx.1 hx.2).continuousAt.continuousWithinAt
  exact hcont_on.comp_continuous (continuous_xi_t S) (fun p =>
    ⟨by linarith [(xi_t_bounds S p.1 p.2).1], (xi_t_bounds S p.1 p.2).2⟩)

lemma isPeriodic2Pi_xi_t : IsPeriodic2Pi S.xi_t := fun θ ζ =>
  ⟨by simp [BoozerSurface.xi_t, (S.B_periodic θ ζ).1],
   by simp [BoozerSurface.xi_t, (S.B_periodic θ ζ).2]⟩

lemma isPeriodic2Pi_kappa2_xi_t : IsPeriodic2Pi (fun θ ζ => kappa2 (S.xi_t θ ζ)) := fun θ ζ =>
  ⟨by simp [(isPeriodic2Pi_xi_t S θ ζ).1], by simp [(isPeriodic2Pi_xi_t S θ ζ).2]⟩

lemma kappa2_pos_of_lt_Bmax {θ ζ : ℝ} (hlt : S.B θ ζ < S.Bmax) :
    0 < kappa2 (S.xi_t θ ζ) := by
  have hB := Bmin_pos_and_le S
  have hBmax_pos : 0 < S.Bmax := lt_of_lt_of_le hB.1 (le_trans (hB.2.1 θ ζ) (hB.2.2 θ ζ))
  have hxi_pos : 0 < S.xi_t θ ζ := by
    unfold BoozerSurface.xi_t
    apply Real.sqrt_pos.mpr
    have : S.B θ ζ / S.Bmax < 1 := (div_lt_one hBmax_pos).mpr hlt
    linarith
  have hxi_lt1 := (xi_t_bounds S θ ζ).2
  rw [kappa2_eq_integral (le_of_lt hxi_pos) hxi_lt1]
  -- Lower bound integrand by ξ² / 2 on [0, xi_t]:
  have hlow : (S.xi_t θ ζ) ^ 3 / 6 ≤
      ∫ ξ in (0 : ℝ)..(S.xi_t θ ζ), 2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2) := by
    have hlow_int : ∫ ξ in (0 : ℝ)..(S.xi_t θ ζ), ξ ^ 2 / 2 = (S.xi_t θ ζ) ^ 3 / 6 := by
      have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) (S.xi_t θ ζ), HasDerivAt (fun t : ℝ => t ^ 3 / 6) (ξ ^ 2 / 2) ξ := by
        intro ξ _; have h := (hasDerivAt_pow 3 ξ).div_const 6; convert h using 1; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun ξ : ℝ => ξ ^ 2 / 2).intervalIntegrable _ _)
      simpa using hftc
    rw [← hlow_int]
    refine intervalIntegral.integral_mono_on (le_of_lt hxi_pos)
      ((by fun_prop : Continuous fun ξ : ℝ => ξ ^ 2 / 2).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (le_of_lt hxi_pos)]
        exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun ξ hξ => by nlinarith [hξ.1, hξ.2])))
      fun ξ hξ => ?_
    have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  exact lt_of_lt_of_le (by positivity) hlow

lemma law3ContourInf_nonneg : 0 ≤ law3ContourInf S := by
  unfold law3ContourInf
  refine Real.sInf_nonneg ?_
  rintro val ⟨h, M, _, _, rfl⟩
  exact fsa_nonneg S (fun θ ζ =>
    mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))

/-- **Theorem 5.1(i) Hierarchy:** `0 ≤ law3ContourInf S ≤ law3TwoTermInf S`. -/
theorem law3_contourInf_le_twoTermInf :
    0 ≤ law3ContourInf S ∧ law3ContourInf S ≤ law3TwoTermInf S := by
  refine ⟨law3ContourInf_nonneg S, ?_⟩
  unfold law3ContourInf law3TwoTermInf
  have hBmin := (Bmin_pos_and_le S)
  have hne2 : ({ val : ℝ | ∃ c : ℝ,
      val = S.fsa (fun θ ζ =>
        kappa2 (S.xi_t θ ζ) *
          (S.gamma θ ζ + c * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) }).Nonempty :=
    ⟨_, 0, rfl⟩
  have hbdd1 : BddBelow { val : ℝ | ∃ (h : ℝ → ℝ) (M : ℝ),
      Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
      val = S.fsa (fun θ ζ =>
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) } :=
    ⟨0, by rintro _ ⟨h, M, _, _, rfl⟩; exact fsa_nonneg S (fun θ ζ =>
      mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))⟩
  refine csInf_le_csInf hbdd1 hne2 ?_
  rintro val ⟨c, rfl⟩
  set h : ℝ → ℝ := fun b => if S.Bmin ≤ b then -(c / b ^ 2) else 0
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_Ici)
      (measurable_const.div (measurable_id.pow_const 2)).neg measurable_const
  have hh_bdd : ∀ b : ℝ, |h b| ≤ |c| / S.Bmin ^ 2 := by
    intro b
    simp only [h]
    split_ifs with hb
    · rw [abs_neg, abs_div, abs_pow, abs_of_pos (lt_of_lt_of_le hBmin.1 hb)]
      exact div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos hBmin.1 2)
        (pow_le_pow_left₀ (le_of_lt hBmin.1) hb 2)
    · rw [abs_zero]; positivity
  refine ⟨h, |c| / S.Bmin ^ 2, hh_meas, hh_bdd, ?_⟩
  congr 1; ext θ ζ
  simp only [h, hBmin.2.1 θ ζ, ↓reduceIte]
  ring

/-- **Theorem 5.1(i) Closed-Form Evaluation of Two-Term QS Infimum:**
With `β := (b·∇B) / B²`, whenever `⟨κ_2 β²⟩_ψ > 0` (which holds iff `¬ S.IsConstB` under
`IrrationalFlowErgodic S`),
`law3TwoTermInf S = ⟨κ_2 γ²⟩_ψ - ⟨κ_2 γ β⟩_ψ² / ⟨κ_2 β²⟩_ψ`. -/
theorem law3_twoTermInf_eval :
    let β : ℝ → ℝ → ℝ := fun θ ζ => S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2
    let A : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (β θ ζ) ^ 2)
    let B : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * S.gamma θ ζ * β θ ζ)
    let C : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
    0 < A → law3TwoTermInf S = C - B ^ 2 / A := by
  intro β A B C hA
  have hκ_c := continuous_kappa2_xi_t S
  have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
    unfold BoozerSurface.gamma
    exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
      (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
      (continuous_const.mul S.B_smooth.continuous)
      (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
  have hβ_c : Continuous (fun p : ℝ × ℝ => β p.1 p.2) :=
    (isSmooth2D_parDeriv S S.B_smooth).continuous.div (S.B_smooth.continuous.pow 2)
      (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have hexpand : ∀ c : ℝ,
      S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + c * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) =
        C + 2 * c * B + c ^ 2 * A := by
    intro c
    have hfun : (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + c * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) =
        fun θ ζ =>
          (kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 +
            (2 * c) * (kappa2 (S.xi_t θ ζ) * S.gamma θ ζ * β θ ζ)) +
          (c ^ 2) * (kappa2 (S.xi_t θ ζ) * (β θ ζ) ^ 2) := by
      ext θ ζ; simp only [β]; ring
    rw [hfun,
      fsa_add S ((hκ_c.mul (hγ_c.pow 2)).add (continuous_const.mul ((hκ_c.mul hγ_c).mul hβ_c)))
        (continuous_const.mul (hκ_c.mul (hβ_c.pow 2))),
      fsa_add S (hκ_c.mul (hγ_c.pow 2)) (continuous_const.mul ((hκ_c.mul hγ_c).mul hβ_c)),
      fsa_const_mul, fsa_const_mul]
  unfold law3TwoTermInf
  apply le_antisymm
  · refine csInf_le ⟨C - B ^ 2 / A, ?_⟩ ⟨-B / A, ?_⟩
    · rintro _ ⟨c, rfl⟩
      rw [hexpand c]
      have hsq : C + 2 * c * B + c ^ 2 * A - (C - B ^ 2 / A) = A * (c + B / A) ^ 2 := by
        field_simp [ne_of_gt hA]; ring
      have hnn : 0 ≤ A * (c + B / A) ^ 2 := mul_nonneg (le_of_lt hA) (sq_nonneg _)
      linarith
    · rw [hexpand (-B / A)]
      field_simp [ne_of_gt hA]; ring
  · refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    rw [hexpand c]
    have hsq : C + 2 * c * B + c ^ 2 * A - (C - B ^ 2 / A) = A * (c + B / A) ^ 2 := by
      field_simp [ne_of_gt hA]; ring
    have hnn : 0 ≤ A * (c + B / A) ^ 2 := mul_nonneg (le_of_lt hA) (sq_nonneg _)
    linarith

/-- At every global maximum of `B`, both partial derivatives vanish. -/
lemma grad_B_eq_zero_of_eq_Bmax {θ ζ : ℝ} (hmax : S.B θ ζ = S.Bmax) :
    dθ S.B θ ζ = 0 ∧ dζ S.B θ ζ = 0 := by
  have hBmax := (Bmin_pos_and_le S).2.2
  have h1 : IsLocalMax (fun t : ℝ => S.B t ζ) θ :=
    Filter.Eventually.of_forall fun t => by dsimp only; rw [hmax]; exact hBmax t ζ
  have h2 : IsLocalMax (fun z : ℝ => S.B θ z) ζ :=
    Filter.Eventually.of_forall fun z => by dsimp only; rw [hmax]; exact hBmax θ z
  exact ⟨h1.deriv_eq_zero, h2.deriv_eq_zero⟩

/-- On a non-constant surface with irrational `ι`, `⟨κ_2 β²⟩_ψ > 0`. -/
lemma fsa_kappa2_beta_sq_pos (hErg : IrrationalFlowErgodic S) (hnc : ¬ S.IsConstB) :
    0 < S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) := by
  have hκ_c := continuous_kappa2_xi_t S
  have hβ_c : Continuous (fun p : ℝ × ℝ => S.parDeriv S.B p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
    (isSmooth2D_parDeriv S S.B_smooth).continuous.div (S.B_smooth.continuous.pow 2)
      (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have hnn : 0 ≤ S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) :=
    fsa_nonneg S (fun θ ζ => mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))
  refine lt_of_le_of_ne hnn fun h0 => hnc ?_
  set g : ℝ → ℝ → ℝ := fun θ ζ =>
    Real.sqrt (kappa2 (S.xi_t θ ζ)) * (S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2)
  have hg_c : Continuous (fun p : ℝ × ℝ => g p.1 p.2) :=
    (Real.continuous_sqrt.comp hκ_c).mul hβ_c
  have hg_per : IsPeriodic2Pi g := fun θ ζ => by
    have hκp := isPeriodic2Pi_kappa2_xi_t S θ ζ
    have hpp := isPeriodic2Pi_parDeriv S S.B_periodic θ ζ
    have hBp := S.B_periodic θ ζ
    exact ⟨by simp [g, hκp.1, hpp.1, hBp.1], by simp [g, hκp.2, hpp.2, hBp.2]⟩
  have hg_sq : (fun θ ζ => (g θ ζ) ^ 2) =
      fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2 := by
    ext θ ζ; simp only [g]; rw [mul_pow, Real.sq_sqrt (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2)]
  rw [← hg_sq] at h0
  have hg0 := (fsa_sq_eq_zero_iff S hg_c hg_per).mp h0.symm
  have hflow : ∀ θ ζ : ℝ, S.ι * dθ S.B θ ζ + dζ S.B θ ζ = 0 := by
    intro θ ζ
    by_cases hmax : S.B θ ζ = S.Bmax
    · rcases grad_B_eq_zero_of_eq_Bmax S hmax with ⟨h1, h2⟩
      rw [h1, h2]; ring
    · have hlt : S.B θ ζ < S.Bmax := lt_of_le_of_ne ((Bmin_pos_and_le S).2.2 θ ζ) hmax
      have hκpos := kappa2_pos_of_lt_Bmax S hlt
      have hpt := hg0 θ ζ
      simp only [g] at hpt
      have hdiv0 : S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2 = 0 :=
        (mul_eq_zero.mp hpt).resolve_left (ne_of_gt (Real.sqrt_pos.mpr hκpos))
      have hpar0 : S.parDeriv S.B θ ζ = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right (pow_ne_zero 2 (ne_of_gt (S.B_pos θ ζ)))
      unfold BoozerSurface.parDeriv at hpar0
      exact (mul_eq_zero.mp hpar0).resolve_left
        (div_ne_zero (ne_of_gt (S.B_pos θ ζ)) (ne_of_gt S.C_B_pos))
  exact hErg.smooth_const S.B S.B_smooth S.B_periodic hflow

/-- **Theorem 5.1(i) — Two-Term Infimum Vanishes Iff Quasisymmetric:**
`law3TwoTermInf S = 0 ↔ S.IsQuasisymmetric`. -/
theorem law3_twoTermInf_eq_zero_iff_qs (hErg : IrrationalFlowErgodic S) :
    law3TwoTermInf S = 0 ↔ S.IsQuasisymmetric := by
  constructor
  · intro hinf0
    by_cases hc : S.IsConstB
    · rcases hc with ⟨c, hc⟩
      refine ⟨0, fun θ ζ => ?_⟩
      have hfun : S.B = fun _ _ => c := by ext t z; exact hc t z
      have hdθ : dθ S.B θ ζ = 0 := by unfold dθ; rw [hfun]; simp
      have hdζ : dζ S.B θ ζ = 0 := by unfold dζ; rw [hfun]; simp
      simp [BoozerSurface.gamma, BoozerSurface.parDeriv, hdθ, hdζ]
    · have hA := fsa_kappa2_beta_sq_pos S hErg hc
      set β : ℝ → ℝ → ℝ := fun θ ζ => S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2
      set A : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (β θ ζ) ^ 2)
      set B : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * S.gamma θ ζ * β θ ζ)
      set C : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
      have heval := law3_twoTermInf_eval S hA
      set cStar : ℝ := -B / A
      have hκ_c := continuous_kappa2_xi_t S
      have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
        unfold BoozerSurface.gamma
        exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
          (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
          (continuous_const.mul S.B_smooth.continuous)
          (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
      have hβ_c : Continuous (fun p : ℝ × ℝ => β p.1 p.2) :=
        (isSmooth2D_parDeriv S S.B_smooth).continuous.div (S.B_smooth.continuous.pow 2)
          (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      have hval0 : S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + cStar * β θ ζ) ^ 2) = 0 := by
        have hfun : (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + cStar * β θ ζ) ^ 2) =
            fun θ ζ =>
              (kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 +
                (2 * cStar) * (kappa2 (S.xi_t θ ζ) * S.gamma θ ζ * β θ ζ)) +
              (cStar ^ 2) * (kappa2 (S.xi_t θ ζ) * (β θ ζ) ^ 2) := by ext θ ζ; ring
        rw [hfun,
          fsa_add S ((hκ_c.mul (hγ_c.pow 2)).add (continuous_const.mul ((hκ_c.mul hγ_c).mul hβ_c)))
            (continuous_const.mul (hκ_c.mul (hβ_c.pow 2))),
          fsa_add S (hκ_c.mul (hγ_c.pow 2)) (continuous_const.mul ((hκ_c.mul hγ_c).mul hβ_c)),
          fsa_const_mul, fsa_const_mul]
        have halg : C + 2 * cStar * B + cStar ^ 2 * A = C - B ^ 2 / A := by
          simp only [cStar]; field_simp [ne_of_gt hA]; ring
        linarith [hinf0, heval, halg]
      set g : ℝ → ℝ → ℝ := fun θ ζ =>
        Real.sqrt (kappa2 (S.xi_t θ ζ)) * (S.gamma θ ζ + cStar * β θ ζ)
      have hg_c : Continuous (fun p : ℝ × ℝ => g p.1 p.2) :=
        (Real.continuous_sqrt.comp hκ_c).mul (hγ_c.add (continuous_const.mul hβ_c))
      have hg_per : IsPeriodic2Pi g := fun θ ζ => by
        have hκp := isPeriodic2Pi_kappa2_xi_t S θ ζ
        have hpp := isPeriodic2Pi_parDeriv S S.B_periodic θ ζ
        have hdθp := isPeriodic2Pi_dθ S.B_periodic θ ζ
        have hdζp := isPeriodic2Pi_dζ S.B_periodic θ ζ
        have hBp := S.B_periodic θ ζ
        exact ⟨by simp [g, BoozerSurface.gamma, β, hκp.1, hpp.1, hdθp.1, hdζp.1, hBp.1],
               by simp [g, BoozerSurface.gamma, β, hκp.2, hpp.2, hdθp.2, hdζp.2, hBp.2]⟩
      have hg_sq : (fun θ ζ => (g θ ζ) ^ 2) =
          fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + cStar * β θ ζ) ^ 2 := by
        ext θ ζ; simp only [g]
        rw [mul_pow, Real.sq_sqrt (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2)]
      rw [← hg_sq] at hval0
      have hg0 := (fsa_sq_eq_zero_iff S hg_c hg_per).mp hval0
      refine ⟨-cStar, fun θ ζ => ?_⟩
      by_cases hmax : S.B θ ζ = S.Bmax
      · rcases grad_B_eq_zero_of_eq_Bmax S hmax with ⟨h1, h2⟩
        simp [BoozerSurface.gamma, BoozerSurface.parDeriv, h1, h2]
      · have hlt : S.B θ ζ < S.Bmax := lt_of_le_of_ne ((Bmin_pos_and_le S).2.2 θ ζ) hmax
        have hκpos := kappa2_pos_of_lt_Bmax S hlt
        have hpt := hg0 θ ζ; simp only [g] at hpt
        have hlin : S.gamma θ ζ + cStar * β θ ζ = 0 :=
          (mul_eq_zero.mp hpt).resolve_left (ne_of_gt (Real.sqrt_pos.mpr hκpos))
        simp only [β] at hlin
        have hrew : -cStar * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2 = -(cStar * (S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2)) := by ring
        linarith
  · rintro ⟨K, hK⟩
    have hnn := (law3_contourInf_le_twoTermInf S).1
    have hle1 := (law3_contourInf_le_twoTermInf S).2
    have hle0 : law3TwoTermInf S ≤ 0 := by
      unfold law3TwoTermInf
      refine csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact fsa_nonneg S (fun θ ζ =>
        mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))⟩ ?_
      refine ⟨-K, ?_⟩
      have hfun : (fun θ ζ => kappa2 (S.xi_t θ ζ) *
          (S.gamma θ ζ + -K * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) = fun _ _ => 0 := by
        ext θ ζ; rw [hK θ ζ]; ring
      rw [hfun, fsa_const]
    linarith

/-! ## 3. Exact Equality of Contour and Two-Term Infima on Symmetric Non-QS Surface -/

/-- **Theorem 5.1(i) Concrete Non-QS Equality Example:**
On the smooth non-quasisymmetric surface `nonQSSurface` (`B = 1 - (1/4)(cos θ + cos ζ)`,
`G = 1, I = 0, ι = √2`), the contour-optimized infimum and two-term QS infimum are
STRICTLY POSITIVE and EXACTLY EQUAL (`h^*(B) = (ι / (1 + ι²)) B⁻²`). -/
theorem law3_symmNonQS_equality (hErg : IrrationalFlowErgodic nonQSSurface) :
    0 < law3ContourInf nonQSSurface ∧
      law3ContourInf nonQSSurface = law3TwoTermInf nonQSSurface := by
  set S : BoozerSurface := nonQSSurface
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hι : S.ι = Real.sqrt 2 := rfl
  have hG : S.G = 1 := rfl
  have hI : S.I = 0 := rfl
  have hCB : S.C_B = 1 := by simp [S, nonQSSurface, BoozerSurface.C_B]
  have hdθB : ∀ θ ζ : ℝ, dθ S.B θ ζ = (1 / 4 : ℝ) * Real.sin θ := by
    intro θ ζ; unfold dθ
    have h : HasDerivAt (fun t : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos t + Real.cos ζ))
        (0 - (1 / 4 : ℝ) * (-Real.sin θ + 0)) θ :=
      (hasDerivAt_const θ (1 : ℝ)).sub
        (((Real.hasDerivAt_cos θ).add (hasDerivAt_const θ _)).const_mul (1 / 4 : ℝ))
    have heq : (fun t : ℝ => S.B t ζ) = fun t : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos t + Real.cos ζ) := rfl
    rw [heq, h.deriv]; ring
  have hdζB : ∀ θ ζ : ℝ, dζ S.B θ ζ = (1 / 4 : ℝ) * Real.sin ζ := by
    intro θ ζ; unfold dζ
    have h : HasDerivAt (fun z : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos θ + Real.cos z))
        (0 - (1 / 4 : ℝ) * (0 + -Real.sin ζ)) ζ :=
      (hasDerivAt_const ζ (1 : ℝ)).sub
        (((hasDerivAt_const ζ _).add (Real.hasDerivAt_cos ζ)).const_mul (1 / 4 : ℝ))
    have heq : (fun z : ℝ => S.B θ z) = fun z : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos θ + Real.cos z) := rfl
    rw [heq, h.deriv]; ring
  have hB_symm_swap : ∀ θ ζ : ℝ, S.B ζ θ = S.B θ ζ := fun θ ζ => by
    simp [S, nonQSSurface, B_symmNonQS, add_comm]
  have hB_symm_refl : ∀ θ ζ : ℝ, S.B (2 * Real.pi - θ) ζ = S.B θ ζ := fun θ ζ => by
    simp [S, nonQSSurface, B_symmNonQS, Real.cos_two_pi_sub]
  -- Define the symmetric weight W(θ, ζ) := κ_2(ξ_t(θ, ζ)) / (16 * B(θ, ζ)⁴)
  set W : ℝ → ℝ → ℝ := fun θ ζ => kappa2 (S.xi_t θ ζ) / (16 * (S.B θ ζ) ^ 4)
  have hW_cont : Continuous (fun p : ℝ × ℝ => W p.1 p.2) :=
    (continuous_kappa2_xi_t S).div (continuous_const.mul (S.B_smooth.continuous.pow 4))
      (fun p => mul_ne_zero (by norm_num) (pow_ne_zero 4 (ne_of_gt (S.B_pos p.1 p.2))))
  have hW_nn : ∀ θ ζ : ℝ, 0 ≤ W θ ζ := fun θ ζ =>
    div_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (by positivity)
  have hW_swap : ∀ θ ζ : ℝ, W ζ θ = W θ ζ := fun θ ζ => by
    simp [W, BoozerSurface.xi_t, hB_symm_swap θ ζ]
  have hW_refl : ∀ θ ζ : ℝ, W (2 * Real.pi - θ) ζ = W θ ζ := fun θ ζ => by
    simp [W, BoozerSurface.xi_t, hB_symm_refl θ ζ]
  -- Core symmetry lower bound for ANY bounded measurable h : ℝ → ℝ:
  set cOpt : ℝ := -(S.ι / (1 + S.ι ^ 2))
  have hlower : ∀ (h : ℝ → ℝ) (M : ℝ), Measurable h → (∀ b, |h b| ≤ M) →
      S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
        (S.gamma θ ζ + cOpt * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) ≤
      S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
        (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) := by
    intro h M hh_meas hh_bdd
    set d : ℝ → ℝ := fun b => b ^ 2 * h b
    have hd_meas : Measurable d := (measurable_id.pow_const 2).mul hh_meas
    -- Bound |d (S.B θ ζ)| ≤ S.Bmax² * M on ℝ²:
    have hd_bdd : ∀ θ ζ, |d (S.B θ ζ)| ≤ S.Bmax ^ 2 * |M| := by
      intro θ ζ
      have hBpos := S.B_pos θ ζ
      have hBle := (Bmin_pos_and_le S).2.2 θ ζ
      have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hh_bdd 0)
      simp only [d, abs_mul, abs_pow, abs_of_pos hBpos, abs_of_nonneg hMnn]
      exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hBpos) hBle 2) (hh_bdd _) (abs_nonneg _) (sq_nonneg _)
    -- Helper: bounded measurable product on compact box [0, 2π]² is integrable!
    have hIntBox : ∀ (g : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
        (∃ K : ℝ, ∀ θ ζ, |g θ ζ| ≤ K) →
        MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      intro g hg ⟨K, hK⟩
      refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable K ?_
      exact Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hK p.1 p.2
    -- Wait: we only need boundedness of W(θ, ζ) on [0, 2π]² (continuous on compact box)!
    have hW_bdd : ∃ K : ℝ, ∀ θ ζ, |W θ ζ| ≤ K := by
      set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
      have hcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
      rcases hcomp.exists_bound_of_continuousOn hW_cont.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun θ ζ => ?_⟩
      rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
      have hWeq : W θ ζ = W q.1 q.2 := by simp [W, BoozerSurface.xi_t, hqeq]
      rw [hWeq]
      simpa [Real.norm_eq_abs] using hK q hq
    rcases hW_bdd with ⟨KW, hKW⟩
    -- Define the 3 terms of the expansion:
    set T1 : ℝ → ℝ → ℝ := fun θ ζ => W θ ζ * (1 - S.ι * d (S.B θ ζ)) ^ 2 * (Real.sin θ) ^ 2
    set T2 : ℝ → ℝ → ℝ := fun θ ζ => W θ ζ * (d (S.B θ ζ)) ^ 2 * (Real.sin ζ) ^ 2
    set T12 : ℝ → ℝ → ℝ := fun θ ζ =>
      -2 * W θ ζ * (1 - S.ι * d (S.B θ ζ)) * d (S.B θ ζ) * Real.sin θ * Real.sin ζ
    have hsplit : ∀ θ ζ : ℝ,
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2 / (S.B θ ζ) ^ 2 =
          T1 θ ζ + T2 θ ζ + T12 θ ζ := by
      intro θ ζ
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      simp only [T1, T2, T12, W, d, BoozerSurface.gamma, BoozerSurface.parDeriv, hG, hI, hCB, hdθB, hdζB]
      field_simp [hBne]
      ring
    -- Measurability & boundedness of T1, T2, T12:
    have hdB_meas : Measurable (fun p : ℝ × ℝ => d (S.B p.1 p.2)) :=
      hd_meas.comp S.B_smooth.continuous.measurable
    have hW_meas : Measurable (fun p : ℝ × ℝ => W p.1 p.2) := hW_cont.measurable
    have hT1_meas : Measurable (fun p : ℝ × ℝ => T1 p.1 p.2) :=
      (hW_meas.mul ((measurable_const.sub (measurable_const.mul hdB_meas)).pow_const 2)).mul
        ((Real.continuous_sin.comp continuous_fst).measurable.pow_const 2)
    have hT2_meas : Measurable (fun p : ℝ × ℝ => T2 p.1 p.2) :=
      (hW_meas.mul (hdB_meas.pow_const 2)).mul
        ((Real.continuous_sin.comp continuous_snd).measurable.pow_const 2)
    have hT12_meas : Measurable (fun p : ℝ × ℝ => T12 p.1 p.2) :=
      (((((measurable_const.mul hW_meas).mul
        (measurable_const.sub (measurable_const.mul hdB_meas))).mul hdB_meas).mul
        (Real.continuous_sin.comp continuous_fst).measurable).mul
        (Real.continuous_sin.comp continuous_snd).measurable)
    set KD : ℝ := S.Bmax ^ 2 * |M|
    have hT1_bdd : ∃ K, ∀ θ ζ, |T1 θ ζ| ≤ K := by
      refine ⟨KW * (1 + |S.ι| * KD) ^ 2, fun θ ζ => ?_⟩
      simp only [T1, abs_mul, abs_pow]
      have h1 : |1 - S.ι * d (S.B θ ζ)| ≤ 1 + |S.ι| * KD := by
        calc |1 - S.ι * d (S.B θ ζ)| ≤ |1| + |S.ι * d (S.B θ ζ)| := abs_sub _ _
          _ = 1 + |S.ι| * |d (S.B θ ζ)| := by rw [abs_one, abs_mul]
          _ ≤ 1 + |S.ι| * KD := by gcongr; exact hd_bdd θ ζ
      have hsin : |Real.sin θ| ^ 2 ≤ 1 := by
        have := Real.abs_sin_le_one θ; nlinarith [abs_nonneg (Real.sin θ)]
      have hKWnn : 0 ≤ KW := le_trans (abs_nonneg _) (hKW 0 0)
      calc |W θ ζ| * |1 - S.ι * d (S.B θ ζ)| ^ 2 * |Real.sin θ| ^ 2
          ≤ |W θ ζ| * |1 - S.ι * d (S.B θ ζ)| ^ 2 * 1 := by gcongr
        _ = |W θ ζ| * |1 - S.ι * d (S.B θ ζ)| ^ 2 := mul_one _
        _ ≤ KW * (1 + |S.ι| * KD) ^ 2 := by
            gcongr; exact hKW θ ζ
    have hT2_bdd : ∃ K, ∀ θ ζ, |T2 θ ζ| ≤ K := by
      refine ⟨KW * KD ^ 2, fun θ ζ => ?_⟩
      simp only [T2, abs_mul, abs_pow]
      have hsin : |Real.sin ζ| ^ 2 ≤ 1 := by
        have := Real.abs_sin_le_one ζ; nlinarith [abs_nonneg (Real.sin ζ)]
      have hKWnn : 0 ≤ KW := le_trans (abs_nonneg _) (hKW 0 0)
      calc |W θ ζ| * |d (S.B θ ζ)| ^ 2 * |Real.sin ζ| ^ 2
          ≤ |W θ ζ| * |d (S.B θ ζ)| ^ 2 * 1 := by gcongr
        _ = |W θ ζ| * |d (S.B θ ζ)| ^ 2 := mul_one _
        _ ≤ KW * KD ^ 2 := by gcongr; exact hKW θ ζ; exact hd_bdd θ ζ
    have hT12_bdd : ∃ K, ∀ θ ζ, |T12 θ ζ| ≤ K := by
      refine ⟨2 * KW * (1 + |S.ι| * KD) * KD, fun θ ζ => ?_⟩
      simp only [T12, abs_mul]
      have h1 : |1 - S.ι * d (S.B θ ζ)| ≤ 1 + |S.ι| * KD := by
        calc |1 - S.ι * d (S.B θ ζ)| ≤ |1| + |S.ι * d (S.B θ ζ)| := abs_sub _ _
          _ = 1 + |S.ι| * |d (S.B θ ζ)| := by rw [abs_one, abs_mul]
          _ ≤ 1 + |S.ι| * KD := by gcongr; exact hd_bdd θ ζ
      have hKWnn : 0 ≤ KW := le_trans (abs_nonneg _) (hKW 0 0)
      have hKDnn : 0 ≤ KD := by positivity
      have h2eq : |-2| = (2 : ℝ) := by norm_num
      rw [h2eq]
      calc 2 * |W θ ζ| * |1 - S.ι * d (S.B θ ζ)| * |d (S.B θ ζ)| * |Real.sin θ| * |Real.sin ζ|
          ≤ 2 * |W θ ζ| * |1 - S.ι * d (S.B θ ζ)| * |d (S.B θ ζ)| * 1 * 1 := by
            gcongr; exact Real.abs_sin_le_one θ; exact Real.abs_sin_le_one ζ
        _ = 2 * |W θ ζ| * |1 - S.ι * d (S.B θ ζ)| * |d (S.B θ ζ)| := by ring
        _ ≤ 2 * KW * (1 + |S.ι| * KD) * KD := by
            gcongr; exact hKW θ ζ; exact hd_bdd θ ζ
    have hI1 := hIntBox T1 hT1_meas hT1_bdd
    have hI2 := hIntBox T2 hT2_meas hT2_bdd
    have hI12 := hIntBox T12 hT12_meas hT12_bdd
    -- 1. Cross term torusIntegral T12 = 0 by reflection θ ↦ 2π - θ after Fubini swap!
    have hT12_zero : torusIntegral T12 = 0 := by
      unfold torusIntegral
      simp_rw [intervalIntegral.integral_of_le h2pi]
      rw [MeasureTheory.integral_integral_swap hI12]
      have hinner : ∀ ζ : ℝ, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), T12 θ ζ = 0 := by
        intro ζ
        rw [← intervalIntegral.integral_of_le h2pi]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun θ => T12 θ ζ) (2 * Real.pi)
          (a := (0 : ℝ)) (b := 2 * Real.pi)
        simp only [sub_self, sub_zero] at hcomp
        have hodd : ∀ θ : ℝ, T12 (2 * Real.pi - θ) ζ = -T12 θ ζ := by
          intro θ
          simp only [T12, hW_refl θ ζ, hB_symm_refl θ ζ, Real.sin_two_pi_sub]
          ring
        simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
        linarith
      simp [hinner]
    -- 2. Swap symmetry: torusIntegral T2 = torusIntegral (fun θ ζ => W θ ζ * d(B)² * sin² θ)!
    set T2s : ℝ → ℝ → ℝ := fun θ ζ => W θ ζ * (d (S.B θ ζ)) ^ 2 * (Real.sin θ) ^ 2
    have hT2_swap : torusIntegral T2 = torusIntegral T2s := by
      unfold torusIntegral
      simp_rw [intervalIntegral.integral_of_le h2pi]
      rw [MeasureTheory.integral_integral_swap hI2]
      congr 1; ext θ; congr 1; ext ζ
      simp only [T2, T2s, hW_swap θ ζ, hB_symm_swap θ ζ]
    -- 3. Combine torusIntegral (T1 + T2 + T12) = torusIntegral (T1 + T2s):
    have hT2s_meas : Measurable (fun p : ℝ × ℝ => T2s p.1 p.2) :=
      (hW_meas.mul (hdB_meas.pow_const 2)).mul
        ((Real.continuous_sin.comp continuous_fst).measurable.pow_const 2)
    have hT2s_bdd : ∃ K, ∀ θ ζ, |T2s θ ζ| ≤ K := by
      rcases hT2_bdd with ⟨K, hK⟩
      exact ⟨K, fun θ ζ => by simpa [T2, T2s, hW_swap θ ζ, hB_symm_swap θ ζ] using hK ζ θ⟩
    have hI2s := hIntBox T2s hT2s_meas hT2s_bdd
    have htorus_add : ∀ {f g : ℝ → ℝ → ℝ},
        MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) →
        MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) →
        torusIntegral (fun θ ζ => f θ ζ + g θ ζ) = torusIntegral f + torusIntegral g := by
      intro f g hf hg
      unfold torusIntegral
      simp_rw [intervalIntegral.integral_of_le h2pi]
      have hfg : MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 p.2 + g p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := hf.add hg
      rw [← MeasureTheory.integral_prod _ hfg,
        ← MeasureTheory.integral_prod _ hf, ← MeasureTheory.integral_prod _ hg,
        MeasureTheory.integral_add hf hg]
    -- Compare pointwise with constant dOpt = -cOpt = ι / (1 + ι²):
    have hcomb_eq : torusIntegral (fun θ ζ =>
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2 / (S.B θ ζ) ^ 2) =
        torusIntegral (fun θ ζ => T1 θ ζ + T2s θ ζ) := by
      have hfun : (fun θ ζ => kappa2 (S.xi_t θ ζ) *
          (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2 / (S.B θ ζ) ^ 2) =
          fun θ ζ => (T1 θ ζ + T2 θ ζ) + T12 θ ζ := by ext θ ζ; exact hsplit θ ζ
      rw [hfun, htorus_add (hI1.add hI2) hI12, htorus_add hI1 hI2, hT12_zero, add_zero,
        hT2_swap, ← htorus_add hI1 hI2s]
    -- Similarly evaluate LHS (which is the same formula with constant dOpt = ι / (1 + ι²)!):
    set dOpt : ℝ := S.ι / (1 + S.ι ^ 2)
    set L1 : ℝ → ℝ → ℝ := fun θ ζ => W θ ζ * (1 - S.ι * dOpt) ^ 2 * (Real.sin θ) ^ 2
    set L2 : ℝ → ℝ → ℝ := fun θ ζ => W θ ζ * dOpt ^ 2 * (Real.sin ζ) ^ 2
    set L2s : ℝ → ℝ → ℝ := fun θ ζ => W θ ζ * dOpt ^ 2 * (Real.sin θ) ^ 2
    set L12 : ℝ → ℝ → ℝ := fun θ ζ =>
      -2 * W θ ζ * (1 - S.ι * dOpt) * dOpt * Real.sin θ * Real.sin ζ
    have hLsplit : ∀ θ ζ : ℝ,
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + cOpt * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2 / (S.B θ ζ) ^ 2 =
          (L1 θ ζ + L2 θ ζ) + L12 θ ζ := by
      intro θ ζ
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      simp only [L1, L2, L12, W, cOpt, dOpt, BoozerSurface.gamma, BoozerSurface.parDeriv,
        hG, hI, hCB, hdθB, hdζB]
      field_simp [hBne]
      ring
    have hL1_c : Continuous (fun p : ℝ × ℝ => L1 p.1 p.2) :=
      (hW_cont.mul continuous_const).mul ((Real.continuous_sin.comp continuous_fst).pow 2)
    have hL2_c : Continuous (fun p : ℝ × ℝ => L2 p.1 p.2) :=
      (hW_cont.mul continuous_const).mul ((Real.continuous_sin.comp continuous_snd).pow 2)
    have hL2s_c : Continuous (fun p : ℝ × ℝ => L2s p.1 p.2) :=
      (hW_cont.mul continuous_const).mul ((Real.continuous_sin.comp continuous_fst).pow 2)
    have hL12_c : Continuous (fun p : ℝ × ℝ => L12 p.1 p.2) :=
      (((((continuous_const.mul hW_cont).mul continuous_const).mul continuous_const).mul
        (Real.continuous_sin.comp continuous_fst)).mul (Real.continuous_sin.comp continuous_snd))
    have hL12_zero : torusIntegral L12 = 0 := by
      rw [torusIntegral_swap hL12_c]
      have hinner : ∀ ζ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), L12 θ ζ = 0 := by
        intro ζ
        have hcomp := intervalIntegral.integral_comp_sub_left (fun θ => L12 θ ζ) (2 * Real.pi)
          (a := (0 : ℝ)) (b := 2 * Real.pi)
        simp only [sub_self, sub_zero] at hcomp
        have hodd : ∀ θ : ℝ, L12 (2 * Real.pi - θ) ζ = -L12 θ ζ := by
          intro θ; simp only [L12, hW_refl θ ζ, Real.sin_two_pi_sub]; ring
        simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
        linarith
      simp [hinner]
    have hL2_swap : torusIntegral L2 = torusIntegral L2s := by
      rw [torusIntegral_swap hL2_c]
      unfold torusIntegral
      congr 1; ext θ; congr 1; ext ζ
      simp only [L2, L2s, hW_swap θ ζ]
    have hLcomb_eq : torusIntegral (fun θ ζ =>
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + cOpt * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2 / (S.B θ ζ) ^ 2) =
        torusIntegral (fun θ ζ => L1 θ ζ + L2s θ ζ) := by
      have hfun : (fun θ ζ => kappa2 (S.xi_t θ ζ) *
          (S.gamma θ ζ + cOpt * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2 / (S.B θ ζ) ^ 2) =
          fun θ ζ => (L1 θ ζ + L2 θ ζ) + L12 θ ζ := by ext θ ζ; exact hLsplit θ ζ
      rw [hfun, torusIntegral_add (hL1_c.add hL2_c) hL12_c, torusIntegral_add hL1_c hL2_c,
        hL12_zero, add_zero, hL2_swap, ← torusIntegral_add hL1_c hL2s_c]
    -- Pointwise inequality L1 + L2s ≤ T1 + T2s:
    have hpt_le : ∀ θ ζ : ℝ, L1 θ ζ + L2s θ ζ ≤ T1 θ ζ + T2s θ ζ := by
      intro θ ζ
      have hquad : (1 - S.ι * dOpt) ^ 2 + dOpt ^ 2 ≤ (1 - S.ι * d (S.B θ ζ)) ^ 2 + (d (S.B θ ζ)) ^ 2 := by
        have hden : 0 < 1 + S.ι ^ 2 := by positivity
        have hdiff : ((1 - S.ι * d (S.B θ ζ)) ^ 2 + (d (S.B θ ζ)) ^ 2) -
            ((1 - S.ι * dOpt) ^ 2 + dOpt ^ 2) =
            (1 + S.ι ^ 2) * (d (S.B θ ζ) - dOpt) ^ 2 := by
          simp only [dOpt]; field_simp [ne_of_gt hden]; ring
        have hnn : 0 ≤ (1 + S.ι ^ 2) * (d (S.B θ ζ) - dOpt) ^ 2 := by positivity
        linarith
      have hWsin : 0 ≤ W θ ζ * (Real.sin θ) ^ 2 := mul_nonneg (hW_nn θ ζ) (sq_nonneg _)
      simp only [L1, L2s, T1, T2s]
      nlinarith
    have hIL : MeasureTheory.Integrable (fun p : ℝ × ℝ => L1 p.1 p.2 + L2s p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact ((hL1_c.add hL2s_c).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    unfold BoozerSurface.fsa
    rw [hLcomb_eq, hcomb_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (Z_pos S)))
    unfold torusIntegral
    simp_rw [intervalIntegral.integral_of_le h2pi]
    have hIR : MeasureTheory.Integrable (fun p : ℝ × ℝ => T1 p.1 p.2 + T2s p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := hI1.add hI2s
    rw [← MeasureTheory.integral_prod _ hIL, ← MeasureTheory.integral_prod _ hIR]
    exact MeasureTheory.integral_mono hIL hIR (fun p => hpt_le p.1 p.2)
  -- Conclude law3ContourInf S = law3TwoTermInf S > 0!
  have hle_eq : law3TwoTermInf S ≤ law3ContourInf S := by
    have hne1 : ({ val : ℝ | ∃ (h : ℝ → ℝ) (M : ℝ),
        Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
        val = S.fsa (fun θ ζ =>
          kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) }).Nonempty :=
      ⟨_, fun _ => 0, 0, measurable_const, fun _ => by simp, rfl⟩
    refine le_csInf hne1 ?_
    rintro val ⟨h, M, hm, hb, rfl⟩
    refine le_trans ?_ (hlower h M hm hb)
    unfold law3TwoTermInf
    exact csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact fsa_nonneg S (fun θ ζ =>
      mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))⟩
      ⟨cOpt, rfl⟩
  have heq : law3ContourInf S = law3TwoTermInf S :=
    le_antisymm (law3_contourInf_le_twoTermInf S).2 hle_eq
  have hpos : 0 < law3ContourInf S := by
    refine lt_of_le_of_ne (law3ContourInf_nonneg S) fun h0 => nonQSSurface_not_QS ?_
    rw [heq] at h0
    exact (law3_twoTermInf_eq_zero_iff_qs S hErg).mp h0.symm
  exact ⟨hpos, heq⟩

/-! ## 4. Vanishing-Infimum Quasisymmetry Rigidity via Sard/Coarea + 1D IFT -/

/-- Local straight-line constancy along a regular level set `B⁻¹(c)`:
if `c` is a regular value of `B`, `(a, b) ≠ (0, 0)` satisfies `a dθ B + b dζ B = 0` everywhere
on `B⁻¹(c)`, and `B(p₀) = c`, then `B(p₀.1 + t * a, p₀.2 + t * b) = c` for ALL `t ∈ ℝ`! -/
lemma level_set_contains_line_of_regular {c a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hreg : ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0)
    (htan : ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → a * dθ S.B p.1 p.2 + b * dζ S.B p.1 p.2 = 0)
    {p₀ : ℝ × ℝ} (hp₀ : S.B p₀.1 p₀.2 = c) :
    ∀ t : ℝ, S.B (p₀.1 + t * a) (p₀.2 + t * b) = c := by
  set T : Set ℝ := { t : ℝ | S.B (p₀.1 + t * a) (p₀.2 + t * b) = c }
  have hT_closed : IsClosed T :=
    isClosed_eq (S.B_smooth.continuous.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))) continuous_const
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    set q : ℝ × ℝ := (p₀.1 + t₀ * a, p₀.2 + t₀ * b)
    have hBq : S.B q.1 q.2 = c := ht₀
    -- At q, (dθ B(q), dζ B(q)) ≠ (0, 0) and a dθ B(q) + b dζ B(q) = 0:
    rcases hab with ha | hb
    · -- Case a ≠ 0: then dζ B(q) ≠ 0 (else a dθ B(q) = 0 ⟹ dθ B(q) = 0, contradicting hreg!)
      have hdζq : dζ S.B q.1 q.2 ≠ 0 := by
        intro h0
        have h1 := htan q hBq
        rw [h0, mul_zero, add_zero] at h1
        have hdθ0 : dθ S.B q.1 q.2 = 0 := (mul_eq_zero.mp h1).resolve_left ha
        exact (hreg q hBq).elim (fun h => h hdθ0) (fun h => h h0)
      -- Apply Inverse Function Theorem to Φ(x, y) := (x, B(x, y)) at q:
      set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, S.B p.1 p.2)
      set α₀ : ℝ := dθ S.B q.1 q.2
      set β₀ : ℝ := dζ S.B q.1 q.2
      let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        { toFun := fun v => (v.1, α₀ * v.1 + β₀ * v.2)
          invFun := fun w => (w.1, (w.2 - α₀ * w.1) / β₀)
          map_add' := fun u v => by ext <;> simp; ring
          map_smul' := fun r v => by ext <;> simp; ring
          left_inv := fun v => by ext; rfl; simp; field_simp [hdζq]
          right_inv := fun w => by ext; rfl; simp; field_simp [hdζq]; ring
          continuous_toFun := continuous_fst.prodMk
            ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
          continuous_invFun := continuous_fst.prodMk
            (((continuous_snd.sub (continuous_const.mul continuous_fst))).div_const β₀) }
      have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk S.B_smooth
      have hΦ_fderiv : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
        have hB_fd : HasFDerivAt (fun p : ℝ × ℝ => S.B p.1 p.2)
            (α₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
          have hs := (S.B_smooth.differentiable (by simp)).differentiableAt (x := q) |>.hasFDerivAt
          have hline1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
            (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
          have hline2 : HasDerivAt (fun z : ℝ => (q.1, z)) (0, 1) q.2 :=
            (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
          have hα : α₀ = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) q (1, 0) := by
            unfold α₀ dθ; exact (hs.comp_hasDerivAt q.1 hline1).deriv
          have hβ : β₀ = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) q (0, 1) := by
            unfold β₀ dζ; exact (hs.comp_hasDerivAt q.2 hline2).deriv
          have heq : fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) q =
              α₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₀ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
            apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
            have hv : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hα, ← hβ]
            simp; ring
          rwa [← heq]
        have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).prodMk hB_fd
        have hLeq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (α₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
            (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
          apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩; ext <;> simp [L]
        rwa [← hLeq]
      have hΦ_strict : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
        (hΦ_smooth.contDiffAt (x := q)).hasStrictFDerivAt hΦ_fderiv (by simp)
      set e := hΦ_strict.toOpenPartialHomeomorph Φ
      have hq_mem : q ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
      have hΦq_mem : (q.1, c) ∈ e.target := by
        have h := hΦ_strict.image_mem_toOpenPartialHomeomorph_target
        simpa only [Φ, hBq] using h
      have he_symm_cont : ContinuousOn e.symm e.target := e.continuousOn_symm
      have he_symm_q : e.symm (q.1, c) = q := by
        have := e.left_inv hq_mem
        simpa only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, Φ, hBq] using this
      -- Open neighborhood of q.1 where (x, c) ∈ e.target and dζ B(e.symm (x, c)) ≠ 0:
      set U : Set ℝ := { x : ℝ | (x, c) ∈ e.target ∧ dζ S.B (e.symm (x, c)).1 (e.symm (x, c)).2 ≠ 0 }
      have hU_open : IsOpen U := by
        have h1 : IsOpen { x : ℝ | (x, c) ∈ e.target } :=
          e.open_target.preimage (continuous_id.prodMk continuous_const)
        have h2 : IsOpen { p : ℝ × ℝ | dζ S.B p.1 p.2 ≠ 0 } :=
          isOpen_ne.preimage (isSmooth2D_dζ S.B_smooth).continuous
        have h3 : IsOpen { x : ℝ | (x, c) ∈ e.target ∧ e.symm (x, c) ∈ { p : ℝ × ℝ | dζ S.B p.1 p.2 ≠ 0 } } := by
          rw [isOpen_iff_mem_nhds]
          intro x ⟨hxt, hxd⟩
          have hc_at : ContinuousAt (fun t : ℝ => e.symm (t, c)) x :=
            (he_symm_cont.continuousAt (e.open_target.mem_nhds hxt)).comp
              (f := fun t : ℝ => (t, c)) (continuous_id.prodMk continuous_const).continuousAt
          exact Filter.inter_mem (h1.mem_nhds hxt) (hc_at.preimage_mem_nhds (h2.mem_nhds hxd))
        exact h3
      have hq1_mem : q.1 ∈ U := ⟨hΦq_mem, by rw [he_symm_q]; exact hdζq⟩
      rcases Metric.isOpen_iff.mp hU_open q.1 hq1_mem with ⟨δ, hδ_pos, hball⟩
      -- Define φ(x) := (e.symm (x, c)).2 on ball(q.1, δ):
      set φ : ℝ → ℝ := fun x => (e.symm (x, c)).2
      have hφ_eq : ∀ x ∈ Metric.ball q.1 δ, (e.symm (x, c)).1 = x ∧ S.B x (φ x) = c := by
        intro x hx
        have hxt : (x, c) ∈ e.target := (hball hx).1
        have hri := e.right_inv hxt
        have hcoe : e (e.symm (x, c)) = Φ (e.symm (x, c)) := rfl
        rw [hcoe] at hri
        have h1 : (e.symm (x, c)).1 = x := congrArg Prod.fst hri
        have h2 : S.B (e.symm (x, c)).1 (e.symm (x, c)).2 = c := congrArg Prod.snd hri
        rw [h1] at h2
        exact ⟨h1, h2⟩
      -- Show φ is differentiable on ball(q.1, δ) with deriv φ x = b / a!
      have hφ_deriv : ∀ x ∈ Metric.ball q.1 δ, HasDerivAt φ (b / a) x := by
        intro x hx
        have hxt : (x, c) ∈ e.target := (hball hx).1
        have hxd : dζ S.B x (φ x) ≠ 0 := by
          have := (hball hx).2; rwa [(hφ_eq x hx).1] at this
        set qx : ℝ × ℝ := (x, φ x)
        have hqx_eq : e.symm (x, c) = qx := Prod.ext (hφ_eq x hx).1 rfl
        have hΦqx : Φ qx = (x, c) := Prod.ext rfl (hφ_eq x hx).2
        set αx : ℝ := dθ S.B qx.1 qx.2
        set βx : ℝ := dζ S.B qx.1 qx.2
        let Lx : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
          { toFun := fun v => (v.1, αx * v.1 + βx * v.2)
            invFun := fun w => (w.1, (w.2 - αx * w.1) / βx)
            map_add' := fun u v => by ext <;> simp; ring
            map_smul' := fun r v => by ext <;> simp; ring
            left_inv := fun v => by ext; rfl; simp; field_simp [hxd]
            right_inv := fun w => by ext; rfl; simp; field_simp [hxd]; ring
            continuous_toFun := continuous_fst.prodMk
              ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
            continuous_invFun := continuous_fst.prodMk
              (((continuous_snd.sub (continuous_const.mul continuous_fst))).div_const βx) }
        have hΦ_at_qx : HasFDerivAt Φ (Lx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) qx := by
          have hB_fd : HasFDerivAt (fun p : ℝ × ℝ => S.B p.1 p.2)
              (αx • ContinuousLinearMap.fst ℝ ℝ ℝ + βx • ContinuousLinearMap.snd ℝ ℝ ℝ) qx := by
            have hs := (S.B_smooth.differentiable (by simp)).differentiableAt (x := qx) |>.hasFDerivAt
            have hline1 : HasDerivAt (fun t : ℝ => (t, qx.2)) (1, 0) qx.1 :=
              (hasDerivAt_id' qx.1).prodMk (hasDerivAt_const qx.1 qx.2)
            have hline2 : HasDerivAt (fun z : ℝ => (qx.1, z)) (0, 1) qx.2 :=
              (hasDerivAt_const qx.2 qx.1).prodMk (hasDerivAt_id' qx.2)
            have hα : αx = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) qx (1, 0) := by
              unfold αx dθ; exact (hs.comp_hasDerivAt qx.1 hline1).deriv
            have hβ : βx = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) qx (0, 1) := by
              unfold βx dζ; exact (hs.comp_hasDerivAt qx.2 hline2).deriv
            have heq : fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) qx =
                αx • ContinuousLinearMap.fst ℝ ℝ ℝ + βx • ContinuousLinearMap.snd ℝ ℝ ℝ := by
              apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
              have hv : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
              conv_lhs => rw [hv]
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hα, ← hβ]
              simp; ring
            rwa [← heq]
          have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := qx)).prodMk hB_fd
          have hLeq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (αx • ContinuousLinearMap.fst ℝ ℝ ℝ + βx • ContinuousLinearMap.snd ℝ ℝ ℝ) =
              (Lx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
            apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩; ext <;> simp [Lx]
          rwa [← hLeq]
        have hΦ_strict_qx : HasStrictFDerivAt Φ (Lx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) qx :=
          (hΦ_smooth.contDiffAt (x := qx)).hasStrictFDerivAt hΦ_at_qx (by simp)
        have he_symm_fderiv : HasFDerivAt e.symm (Lx.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x, c) := by
          have hqx_src : qx ∈ e.source := by rw [← hqx_eq]; exact e.map_target hxt
          have hleft : ∀ᶠ z in nhds qx, e.symm (Φ z) = z := by
            filter_upwards [e.open_source.mem_nhds hqx_src] with z hz
            exact e.left_inv hz
          have huniq := hΦ_strict_qx.localInverse_unique hleft
          rw [hΦqx] at huniq
          have hloc := hΦ_strict_qx.to_localInverse
          rw [hΦqx] at hloc
          have huniq' : hΦ_strict_qx.localInverse Φ Lx qx =ᶠ[nhds (x, c)] e.symm :=
            huniq.mono fun _ h => h.symm
          exact (hloc.congr_of_eventuallyEq huniq').hasFDerivAt
        have hpath : HasDerivAt (fun t : ℝ => (t, c)) (1, 0) x :=
          (hasDerivAt_id' x).prodMk (hasDerivAt_const x c)
        have hφ_hd := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := e.symm (x, c))).comp (x, c) he_symm_fderiv).comp_hasDerivAt x hpath
        refine hφ_hd.congr_deriv ?_
        have hslope : -(αx / βx) = b / a := by
          have h1 := htan qx (hφ_eq x hx).2
          change a * αx + b * βx = 0 at h1
          field_simp [ha, hxd]; linarith
        change (0 - αx * 1) / βx = b / a
        rw [← hslope]; ring
      -- Therefore φ(x) = q.2 + (b/a) * (x - q.1) on ball(q.1, δ) by FTC!
      have hφ_lin : ∀ x ∈ Metric.ball q.1 δ, φ x = q.2 + (b / a) * (x - q.1) := by
        intro x hx
        have hseg : Set.uIcc q.1 x ⊆ Metric.ball q.1 δ := by
          intro t ht
          rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
          rcases le_total q.1 x with hle | hle
          · rw [Set.uIcc_of_le hle] at ht
            rw [abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.2, abs_of_nonneg (by linarith : 0 ≤ x - q.1)]
          · rw [Set.uIcc_of_ge hle] at ht
            rw [abs_of_nonpos (by linarith [ht.2])]
            have hx' : q.1 - x < δ := by linarith [abs_of_nonpos (by linarith : x - q.1 ≤ 0)]
            linarith [ht.1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.1) (b := x)
          (fun t ht => hφ_deriv t (hseg ht)) intervalIntegrable_const
        rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
        have hφq : φ q.1 = q.2 := by simp only [φ, he_symm_q]
        rw [hφq] at hftc
        linarith
      -- Conclude Metric.ball t₀ (δ / |a|) ⊆ T!
      have hδa_pos : 0 < δ / |a| := div_pos hδ_pos (abs_pos.mpr ha)
      refine Metric.mem_nhds_iff.mpr ⟨δ / |a|, hδa_pos, fun t ht => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hx_in : p₀.1 + t * a ∈ Metric.ball q.1 δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : p₀.1 + t * a - q.1 = (t - t₀) * a := by simp only [q]; ring
        rw [hsub, abs_mul]
        have hmul := (lt_div_iff₀ (abs_pos.mpr ha)).mp ht
        exact hmul
      have hpt := (hφ_eq (p₀.1 + t * a) hx_in).2
      rw [hφ_lin (p₀.1 + t * a) hx_in] at hpt
      have hy_eq : q.2 + (b / a) * (p₀.1 + t * a - q.1) = p₀.2 + t * b := by
        simp only [q]; field_simp [ha]; ring
      rwa [hy_eq] at hpt
    · -- Case b ≠ 0: symmetric argument with Φ(x, y) := (B(x, y), y) and dθ B(q) ≠ 0!
      have hdθq : dθ S.B q.1 q.2 ≠ 0 := by
        intro h0
        have h1 := htan q hBq
        rw [h0, mul_zero, zero_add] at h1
        have hdζ0 : dζ S.B q.1 q.2 = 0 := (mul_eq_zero.mp h1).resolve_left hb
        exact (hreg q hBq).elim (fun h => h h0) (fun h => h hdζ0)
      set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (S.B p.1 p.2, p.2)
      set α₀ : ℝ := dθ S.B q.1 q.2
      set β₀ : ℝ := dζ S.B q.1 q.2
      let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        { toFun := fun v => (α₀ * v.1 + β₀ * v.2, v.2)
          invFun := fun w => ((w.1 - β₀ * w.2) / α₀, w.2)
          map_add' := fun u v => by ext <;> simp; ring
          map_smul' := fun r v => by ext <;> simp; ring
          left_inv := fun v => by
            ext
            · simp; field_simp [hdθq]
            · rfl
          right_inv := fun w => by
            ext
            · simp; field_simp [hdθq]; ring
            · rfl
          continuous_toFun := ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)).prodMk continuous_snd
          continuous_invFun := (((continuous_fst.sub (continuous_const.mul continuous_snd))).div_const α₀).prodMk
            continuous_snd }
      have hΦ_smooth : ContDiff ℝ ∞ Φ := S.B_smooth.prodMk contDiff_snd
      have hΦ_fderiv : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
        have hB_fd : HasFDerivAt (fun p : ℝ × ℝ => S.B p.1 p.2)
            (α₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
          have hs := (S.B_smooth.differentiable (by simp)).differentiableAt (x := q) |>.hasFDerivAt
          have hline1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
            (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
          have hline2 : HasDerivAt (fun z : ℝ => (q.1, z)) (0, 1) q.2 :=
            (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
          have hα : α₀ = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) q (1, 0) := by
            unfold α₀ dθ; exact (hs.comp_hasDerivAt q.1 hline1).deriv
          have hβ : β₀ = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) q (0, 1) := by
            unfold β₀ dζ; exact (hs.comp_hasDerivAt q.2 hline2).deriv
          have heq : fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) q =
              α₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₀ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
            apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
            have hv : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hα, ← hβ]
            simp; ring
          rwa [← heq]
        have hprod := hB_fd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
        have hLeq : (α₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₀ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ) =
            (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
          apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩; ext <;> simp [L]
        rwa [← hLeq]
      have hΦ_strict : HasStrictFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
        (hΦ_smooth.contDiffAt (x := q)).hasStrictFDerivAt hΦ_fderiv (by simp)
      set e := hΦ_strict.toOpenPartialHomeomorph Φ
      have hq_mem : q ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
      have hΦq_mem : (c, q.2) ∈ e.target := by
        have h := hΦ_strict.image_mem_toOpenPartialHomeomorph_target
        simpa only [Φ, hBq] using h
      have he_symm_cont : ContinuousOn e.symm e.target := e.continuousOn_symm
      have he_symm_q : e.symm (c, q.2) = q := by
        have := e.left_inv hq_mem
        simpa only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, Φ, hBq] using this
      set U : Set ℝ := { y : ℝ | (c, y) ∈ e.target ∧ dθ S.B (e.symm (c, y)).1 (e.symm (c, y)).2 ≠ 0 }
      have hU_open : IsOpen U := by
        have h1 : IsOpen { y : ℝ | (c, y) ∈ e.target } :=
          e.open_target.preimage (continuous_const.prodMk continuous_id)
        have h2 : IsOpen { p : ℝ × ℝ | dθ S.B p.1 p.2 ≠ 0 } :=
          isOpen_ne.preimage (isSmooth2D_dθ S.B_smooth).continuous
        rw [isOpen_iff_mem_nhds]
        intro y ⟨hyt, hyd⟩
        have hc_at : ContinuousAt (fun t : ℝ => e.symm (c, t)) y :=
          (he_symm_cont.continuousAt (e.open_target.mem_nhds hyt)).comp
            (f := fun t : ℝ => (c, t)) (continuous_const.prodMk continuous_id).continuousAt
        exact Filter.inter_mem (h1.mem_nhds hyt) (hc_at.preimage_mem_nhds (h2.mem_nhds hyd))
      have hq2_mem : q.2 ∈ U := ⟨hΦq_mem, by rw [he_symm_q]; exact hdθq⟩
      rcases Metric.isOpen_iff.mp hU_open q.2 hq2_mem with ⟨δ, hδ_pos, hball⟩
      set φ : ℝ → ℝ := fun y => (e.symm (c, y)).1
      have hφ_eq : ∀ y ∈ Metric.ball q.2 δ, (e.symm (c, y)).2 = y ∧ S.B (φ y) y = c := by
        intro y hy
        have hyt : (c, y) ∈ e.target := (hball hy).1
        have hri := e.right_inv hyt
        have hcoe : e (e.symm (c, y)) = Φ (e.symm (c, y)) := rfl
        rw [hcoe] at hri
        have h1 : S.B (e.symm (c, y)).1 (e.symm (c, y)).2 = c := congrArg Prod.fst hri
        have h2 : (e.symm (c, y)).2 = y := congrArg Prod.snd hri
        rw [h2] at h1
        exact ⟨h2, h1⟩
      have hφ_deriv : ∀ y ∈ Metric.ball q.2 δ, HasDerivAt φ (a / b) y := by
        intro y hy
        have hyt : (c, y) ∈ e.target := (hball hy).1
        have hyd : dθ S.B (φ y) y ≠ 0 := by
          have := (hball hy).2; rwa [(hφ_eq y hy).1] at this
        set qy : ℝ × ℝ := (φ y, y)
        have hqy_eq : e.symm (c, y) = qy := Prod.ext rfl (hφ_eq y hy).1
        have hΦqy : Φ qy = (c, y) := Prod.ext (hφ_eq y hy).2 rfl
        set αy : ℝ := dθ S.B qy.1 qy.2
        set βy : ℝ := dζ S.B qy.1 qy.2
        let Ly : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
          { toFun := fun v => (αy * v.1 + βy * v.2, v.2)
            invFun := fun w => ((w.1 - βy * w.2) / αy, w.2)
            map_add' := fun u v => by ext <;> simp; ring
            map_smul' := fun r v => by ext <;> simp; ring
            left_inv := fun v => by
              ext
              · simp; field_simp [hyd]
              · rfl
            right_inv := fun w => by
              ext
              · simp; field_simp [hyd]; ring
              · rfl
            continuous_toFun := ((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd)).prodMk continuous_snd
            continuous_invFun := (((continuous_fst.sub (continuous_const.mul continuous_snd))).div_const αy).prodMk
              continuous_snd }
        have hΦ_at_qy : HasFDerivAt Φ (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) qy := by
          have hB_fd : HasFDerivAt (fun p : ℝ × ℝ => S.B p.1 p.2)
              (αy • ContinuousLinearMap.fst ℝ ℝ ℝ + βy • ContinuousLinearMap.snd ℝ ℝ ℝ) qy := by
            have hs := (S.B_smooth.differentiable (by simp)).differentiableAt (x := qy) |>.hasFDerivAt
            have hline1 : HasDerivAt (fun t : ℝ => (t, qy.2)) (1, 0) qy.1 :=
              (hasDerivAt_id' qy.1).prodMk (hasDerivAt_const qy.1 qy.2)
            have hline2 : HasDerivAt (fun z : ℝ => (qy.1, z)) (0, 1) qy.2 :=
              (hasDerivAt_const qy.2 qy.1).prodMk (hasDerivAt_id' qy.2)
            have hα : αy = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) qy (1, 0) := by
              unfold αy dθ; exact (hs.comp_hasDerivAt qy.1 hline1).deriv
            have hβ : βy = fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) qy (0, 1) := by
              unfold βy dζ; exact (hs.comp_hasDerivAt qy.2 hline2).deriv
            have heq : fderiv ℝ (fun p : ℝ × ℝ => S.B p.1 p.2) qy =
                αy • ContinuousLinearMap.fst ℝ ℝ ℝ + βy • ContinuousLinearMap.snd ℝ ℝ ℝ := by
              apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
              have hv : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
              conv_lhs => rw [hv]
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hα, ← hβ]
              simp; ring
            rwa [← heq]
          have hprod := hB_fd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := qy))
          have hLeq : (αy • ContinuousLinearMap.fst ℝ ℝ ℝ + βy • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              (ContinuousLinearMap.snd ℝ ℝ ℝ) =
              (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
            apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩; ext <;> simp [Ly]
          rwa [← hLeq]
        have hΦ_strict_qy : HasStrictFDerivAt Φ (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) qy :=
          (hΦ_smooth.contDiffAt (x := qy)).hasStrictFDerivAt hΦ_at_qy (by simp)
        have he_symm_fderiv : HasFDerivAt e.symm (Ly.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (c, y) := by
          have hqy_src : qy ∈ e.source := by rw [← hqy_eq]; exact e.map_target hyt
          have hleft : ∀ᶠ z in nhds qy, e.symm (Φ z) = z := by
            filter_upwards [e.open_source.mem_nhds hqy_src] with z hz
            exact e.left_inv hz
          have huniq := hΦ_strict_qy.localInverse_unique hleft
          rw [hΦqy] at huniq
          have hloc := hΦ_strict_qy.to_localInverse
          rw [hΦqy] at hloc
          have huniq' : hΦ_strict_qy.localInverse Φ Ly qy =ᶠ[nhds (c, y)] e.symm :=
            huniq.mono fun _ h => h.symm
          exact (hloc.congr_of_eventuallyEq huniq').hasFDerivAt
        have hpath : HasDerivAt (fun t : ℝ => (c, t)) (0, 1) y :=
          (hasDerivAt_const y c).prodMk (hasDerivAt_id' y)
        have hφ_hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := e.symm (c, y))).comp (c, y) he_symm_fderiv).comp_hasDerivAt y hpath
        refine hφ_hd.congr_deriv ?_
        have hslope : -(βy / αy) = a / b := by
          have h1 := htan qy (hφ_eq y hy).2
          change a * αy + b * βy = 0 at h1
          field_simp [hb, hyd]; linarith
        change (0 - βy * 1) / αy = a / b
        rw [← hslope]; ring
      have hφ_lin : ∀ y ∈ Metric.ball q.2 δ, φ y = q.1 + (a / b) * (y - q.2) := by
        intro y hy
        have hseg : Set.uIcc q.2 y ⊆ Metric.ball q.2 δ := by
          intro t ht
          rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
          rcases le_total q.2 y with hle | hle
          · rw [Set.uIcc_of_le hle] at ht
            rw [abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.2, abs_of_nonneg (by linarith : 0 ≤ y - q.2)]
          · rw [Set.uIcc_of_ge hle] at ht
            rw [abs_of_nonpos (by linarith [ht.2])]
            have hy' : q.2 - y < δ := by linarith [abs_of_nonpos (by linarith : y - q.2 ≤ 0)]
            linarith [ht.1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.2) (b := y)
          (fun t ht => hφ_deriv t (hseg ht)) intervalIntegrable_const
        rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
        have hφq : φ q.2 = q.1 := by simp only [φ, he_symm_q]
        rw [hφq] at hftc
        linarith
      have hδb_pos : 0 < δ / |b| := div_pos hδ_pos (abs_pos.mpr hb)
      refine Metric.mem_nhds_iff.mpr ⟨δ / |b|, hδb_pos, fun t ht => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hy_in : p₀.2 + t * b ∈ Metric.ball q.2 δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : p₀.2 + t * b - q.2 = (t - t₀) * b := by simp only [q]; ring
        rw [hsub, abs_mul]
        exact (lt_div_iff₀ (abs_pos.mpr hb)).mp ht
      have hpt := (hφ_eq (p₀.2 + t * b) hy_in).2
      rw [hφ_lin (p₀.2 + t * b) hy_in] at hpt
      have hx_eq : q.1 + (a / b) * (p₀.2 + t * b - q.2) = p₀.1 + t * a := by
        simp only [q]; field_simp [hb]; ring
      rwa [hx_eq] at hpt
  have hT_ne : T.Nonempty := ⟨0, by simpa [T] using hp₀⟩
  have hT_univ : T = Set.univ := isClopen_iff.mp ⟨hT_closed, hT_open⟩ |>.resolve_left hT_ne.ne_empty
  intro t
  have : t ∈ T := hT_univ ▸ Set.mem_univ t
  exact this

/-- **Theorem 5.1(i) — Contour-Optimized Infimum Vanishes Iff Quasisymmetric:**
Under `TorusSardCoarea S`, `IrrationalFlowErgodic S`, and `Irrational S.ι`,
`law3ContourInf S = 0 ↔ S.IsQuasisymmetric`! -/
theorem law3_contourInf_eq_zero_iff_qs (hSard : TorusSardCoarea S)
    (hErg : IrrationalFlowErgodic S) (hIrr : Irrational S.ι) :
    law3ContourInf S = 0 ↔ S.IsQuasisymmetric := by
  constructor
  · intro hinf0
    by_cases hconst : S.IsConstB
    · rcases hconst with ⟨c, hc⟩
      refine ⟨0, fun θ ζ => ?_⟩
      have hfun : S.B = fun _ _ => c := by ext t z; exact hc t z
      have hdθ : dθ S.B θ ζ = 0 := by unfold dθ; rw [hfun]; simp
      have hdζ : dζ S.B θ ζ = 0 := by unfold dζ; rw [hfun]; simp
      simp [BoozerSurface.gamma, BoozerSurface.parDeriv, hdθ, hdζ]
    · -- Step 1: Pick a minimizing sequence h_k ∈ L^∞ with fsa(f_k) < (1/4)^k
      have hseq : ∀ k : ℕ, ∃ (h : ℝ → ℝ) (M : ℝ),
          Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
          S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
            (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) < (1 / 4 : ℝ) ^ k := by
        intro k
        have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
        have hne : ({ val : ℝ | ∃ (h : ℝ → ℝ) (M : ℝ),
            Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
            val = S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
              (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) }).Nonempty :=
          ⟨_, fun _ => 0, 0, measurable_const, fun _ => by simp, rfl⟩
        unfold law3ContourInf at hinf0
        rcases exists_lt_of_csInf_lt hne (by rw [hinf0]; exact hpos) with ⟨val, ⟨h, M, hm, hb, rfl⟩, hlt⟩
        exact ⟨h, M, hm, hb, hlt⟩
      choose hseq_fn hseq_M hseq_meas hseq_bdd hseq_lt using hseq
      set fseq : ℕ → ℝ → ℝ → ℝ := fun k θ ζ =>
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - hseq_fn k (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2
      -- Step 2: By Borel–Cantelli on torusBox, fseq k p → 0 for volume-a.e. p ∈ torusBox!
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hBmax_pos : 0 < S.Bmax := lt_of_lt_of_le (Bmin_pos_and_le S).1
        (le_trans ((Bmin_pos_and_le S).2.1 0 0) ((Bmin_pos_and_le S).2.2 0 0))
      have hfseq_meas : ∀ k, Measurable (fun p : ℝ × ℝ => fseq k p.1 p.2) := by
        intro k
        have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
          unfold BoozerSurface.gamma
          exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
            (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
            (continuous_const.mul S.B_smooth.continuous)
            (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
        exact (continuous_kappa2_xi_t S).measurable.mul
          ((hγ_c.measurable.sub (((hseq_meas k).comp S.B_smooth.continuous.measurable).mul
            (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable)).pow_const 2)
      have hfseq_nn : ∀ k θ ζ, 0 ≤ fseq k θ ζ := fun k θ ζ =>
        mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _)
      -- Show ∑' k, volume (torusBox ∩ {p | (1/2)^k ≤ fseq k p}) < ⊤:
      set Ak : ℕ → Set (ℝ × ℝ) := fun k =>
        torusBox ∩ { p : ℝ × ℝ | (1 / 2 : ℝ) ^ k ≤ fseq k p.1 p.2 }
      have hAk_le : ∀ k : ℕ, MeasureTheory.volume (Ak k) ≤
          ENNReal.ofReal (S.Z * S.Bmax ^ 2 * (1 / 2 : ℝ) ^ k) := by
        intro k
        -- ∫_{torusBox} fseq k / (Z B²) dvol = fsa (fseq k) < (1/4)^k!
        -- First relate torusIntegral (fseq k / B²) to ∫_{torusBox} fseq k / B² dvol:
        have hbdd_k : ∃ K, ∀ θ ζ, |fseq k θ ζ / (S.B θ ζ) ^ 2| ≤ K := by
          -- fseq k is periodic and bounded (since κ_2, γ, b·∇B are continuous on compact box and |hseq_fn k| ≤ M):
          set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
          have hcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
          have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
            unfold BoozerSurface.gamma
            exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
              (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
              (continuous_const.mul S.B_smooth.continuous)
              (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
          rcases hcomp.exists_bound_of_continuousOn (continuous_kappa2_xi_t S).continuousOn with ⟨K1, hK1⟩
          rcases hcomp.exists_bound_of_continuousOn hγ_c.continuousOn with ⟨K2, hK2⟩
          rcases hcomp.exists_bound_of_continuousOn
            (isSmooth2D_parDeriv S S.B_smooth).continuous.continuousOn with ⟨K3, hK3⟩
          have hMnn : 0 ≤ hseq_M k := le_trans (abs_nonneg _) (hseq_bdd k 0)
          have hK1nn : 0 ≤ K1 := le_trans (abs_nonneg _) (by simpa using hK1 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
          have hK2nn : 0 ≤ K2 := le_trans (abs_nonneg _) (by simpa using hK2 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
          have hK3nn : 0 ≤ K3 := le_trans (abs_nonneg _) (by simpa using hK3 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
          have hBmin_pos := (Bmin_pos_and_le S).1
          refine ⟨K1 * (K2 + hseq_M k * K3) ^ 2 / S.Bmin ^ 2, fun θ ζ => ?_⟩
          -- Shift (θ, ζ) into Kbox using 2π-periodicity:
          have h2pi_pos : 0 < 2 * Real.pi := by positivity
          set m : ℤ := ⌊θ / (2 * Real.pi)⌋
          set n : ℤ := ⌊ζ / (2 * Real.pi)⌋
          set q : ℝ × ℝ := (θ - (m : ℝ) * (2 * Real.pi), ζ - (n : ℝ) * (2 * Real.pi))
          have hq_mem : q ∈ Kbox := ⟨⟨by have := Int.floor_le (θ / (2 * Real.pi)); nlinarith [(le_div_iff₀ h2pi_pos).mp this],
            by have := Int.lt_floor_add_one (θ / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h2pi_pos).mp this]⟩,
            ⟨by have := Int.floor_le (ζ / (2 * Real.pi)); nlinarith [(le_div_iff₀ h2pi_pos).mp this],
            by have := Int.lt_floor_add_one (ζ / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h2pi_pos).mp this]⟩⟩
          have hB_eq : S.B θ ζ = S.B q.1 q.2 := by
            have := B_periodic_int S (-m) (-n) θ ζ
            simpa [q, sub_eq_add_neg, neg_mul] using this.symm
          have hγ_per : IsPeriodic2Pi S.gamma := fun a b => by
            have h1 := isPeriodic2Pi_dθ S.B_periodic a b
            have h2 := isPeriodic2Pi_dζ S.B_periodic a b
            have h3 := S.B_periodic a b
            exact ⟨by simp [BoozerSurface.gamma, h1.1, h2.1, h3.1],
                   by simp [BoozerSurface.gamma, h1.2, h2.2, h3.2]⟩
          have hγ_eq : S.gamma θ ζ = S.gamma q.1 q.2 := by
            have := periodic2Pi_shift_int hγ_per (-m) (-n) θ ζ
            simpa [q, sub_eq_add_neg, neg_mul] using this.symm
          have hpar_eq : S.parDeriv S.B θ ζ = S.parDeriv S.B q.1 q.2 := by
            have := periodic2Pi_shift_int (isPeriodic2Pi_parDeriv S S.B_periodic) (-m) (-n) θ ζ
            simpa [q, sub_eq_add_neg, neg_mul] using this.symm
          have hκ_eq : kappa2 (S.xi_t θ ζ) = kappa2 (S.xi_t q.1 q.2) := by
            simp [BoozerSurface.xi_t, hB_eq]
          rw [abs_of_nonneg (div_nonneg (hfseq_nn k θ ζ) (sq_nonneg _))]
          simp only [fseq, hB_eq, hγ_eq, hpar_eq, hκ_eq]
          have h1 : kappa2 (S.xi_t q.1 q.2) ≤ K1 := by
            have := hK1 q hq_mem; rw [Real.norm_eq_abs, abs_of_nonneg (kappa2_nonneg (xi_t_bounds S q.1 q.2).1 (xi_t_bounds S q.1 q.2).2)] at this; exact this
          have h2 : |S.gamma q.1 q.2| ≤ K2 := by simpa [Real.norm_eq_abs] using hK2 q hq_mem
          have h3 : |S.parDeriv S.B q.1 q.2| ≤ K3 := by simpa [Real.norm_eq_abs] using hK3 q hq_mem
          have h4 : |S.gamma q.1 q.2 - hseq_fn k (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2| ≤ K2 + hseq_M k * K3 := by
            calc |S.gamma q.1 q.2 - hseq_fn k (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2|
                ≤ |S.gamma q.1 q.2| + |hseq_fn k (S.B q.1 q.2)| * |S.parDeriv S.B q.1 q.2| := by
                  simpa [abs_mul] using abs_sub (S.gamma q.1 q.2) (hseq_fn k (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2)
              _ ≤ K2 + hseq_M k * K3 := by gcongr; exact hseq_bdd k _
          have hsq : (S.gamma q.1 q.2 - hseq_fn k (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2) ^ 2 ≤ (K2 + hseq_M k * K3) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
          have hnum : kappa2 (S.xi_t q.1 q.2) *
              (S.gamma q.1 q.2 - hseq_fn k (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2) ^ 2 ≤
              K1 * (K2 + hseq_M k * K3) ^ 2 :=
            mul_le_mul h1 hsq (sq_nonneg _) hK1nn
          have hden : S.Bmin ^ 2 ≤ (S.B q.1 q.2) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hBmin_pos) ((Bmin_pos_and_le S).2.1 q.1 q.2) 2
          exact div_le_div₀ (by positivity) hnum (pow_pos hBmin_pos 2) hden
        rcases hbdd_k with ⟨K, hK⟩
        have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ => fseq k p.1 p.2 / (S.B p.1 p.2) ^ 2)
            (MeasureTheory.volume.restrict torusBox) := by
          have hmeas : Measurable (fun p : ℝ × ℝ => fseq k p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
            (hfseq_meas k).div (S.B_smooth.continuous.measurable.pow_const 2)
          have hfin : MeasureTheory.volume torusBox < ⊤ := by
            unfold torusBox
            rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
            exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict torusBox) :=
            ⟨by simpa using hfin⟩
          exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable K
            (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hK p.1 p.2)
        have hint_eq : ∫ p in torusBox, fseq k p.1 p.2 / (S.B p.1 p.2) ^ 2 =
            S.Z * S.fsa (fseq k) := by
          unfold BoozerSurface.fsa torusIntegral
          rw [mul_inv_cancel_left₀ (ne_of_gt (Z_pos S))]
          simp_rw [intervalIntegral.integral_of_le h2pi]
          have hprod : MeasureTheory.volume.restrict torusBox =
              (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
              (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
            unfold torusBox
            rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
          rw [hprod] at hint ⊢
          exact MeasureTheory.integral_prod _ hint
        -- Markov inequality on torusBox!
        have hmarkov : ((1 / 2 : ℝ) ^ k / S.Bmax ^ 2) * (MeasureTheory.volume (Ak k)).toReal ≤
            ∫ p in torusBox, fseq k p.1 p.2 / (S.B p.1 p.2) ^ 2 := by
          have hsub : Ak k ⊆ torusBox := Set.inter_subset_left
          have hAk_meas : MeasurableSet (Ak k) :=
            (measurableSet_Ioc.prod measurableSet_Ioc).inter
              ((hfseq_meas k) (measurableSet_Ici))
          have hle1 := MeasureTheory.setIntegral_mono_set hint
            (Filter.Eventually.of_forall fun p => div_nonneg (hfseq_nn k p.1 p.2) (sq_nonneg _))
            (Filter.Eventually.of_forall hsub)
          have hfin_Ak : MeasureTheory.volume (Ak k) < ⊤ := by
            refine lt_of_le_of_lt (MeasureTheory.measure_mono hsub) ?_
            unfold torusBox
            rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
            exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          have hconst_int : ∫ _ in Ak k, ((1 / 2 : ℝ) ^ k / S.Bmax ^ 2) =
              ((1 / 2 : ℝ) ^ k / S.Bmax ^ 2) * (MeasureTheory.volume (Ak k)).toReal := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]; ring
          rw [← hconst_int]
          refine le_trans ?_ hle1
          refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hfin_Ak.ne)
            (hint.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl)) hAk_meas fun p hp => ?_
          have hBpos := S.B_pos p.1 p.2
          have hBle : (S.B p.1 p.2) ^ 2 ≤ S.Bmax ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hBpos) ((Bmin_pos_and_le S).2.2 p.1 p.2) 2
          exact div_le_div₀ (hfseq_nn k p.1 p.2) hp.2 (pow_pos hBpos 2) hBle
        rw [hint_eq] at hmarkov
        have hlt_k := hseq_lt k
        have hZpos := Z_pos S
        have hbound_real : (MeasureTheory.volume (Ak k)).toReal ≤ S.Z * S.Bmax ^ 2 * (1 / 2 : ℝ) ^ k := by
          have hmul : ((1 / 2 : ℝ) ^ k / S.Bmax ^ 2) * (MeasureTheory.volume (Ak k)).toReal ≤
              S.Z * (1 / 4 : ℝ) ^ k :=
            le_trans hmarkov (mul_le_mul_of_nonneg_left (le_of_lt hlt_k) (le_of_lt hZpos))
          have hpos_fac : 0 < (1 / 2 : ℝ) ^ k / S.Bmax ^ 2 := by positivity
          have hdiv := (le_div_iff₀' hpos_fac).mpr hmul
          have hrew : S.Z * (1 / 4 : ℝ) ^ k / ((1 / 2 : ℝ) ^ k / S.Bmax ^ 2) =
              S.Z * S.Bmax ^ 2 * (1 / 2 : ℝ) ^ k := by
            have h4 : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            rw [h4]; field_simp [pow_ne_zero k (by norm_num : (1 / 2 : ℝ) ≠ 0), ne_of_gt hBmax_pos]
          linarith
        have hfin_Ak : MeasureTheory.volume (Ak k) ≠ ⊤ := by
          refine ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) ?_)
          unfold torusBox
          rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
          exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        rw [← ENNReal.ofReal_toReal hfin_Ak]
        exact ENNReal.ofReal_le_ofReal hbound_real
      have htsum_lt : ∑' k : ℕ, MeasureTheory.volume (Ak k) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hAk_le) ?_)
        have hsum_real : Summable (fun k : ℕ => S.Z * S.Bmax ^ 2 * (1 / 2 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hnn_term : ∀ k, 0 ≤ S.Z * S.Bmax ^ 2 * (1 / 2 : ℝ) ^ k := fun k => by
          have := Z_pos S; positivity
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_real]
        exact ENNReal.ofReal_lt_top
      set Ebox : Set (ℝ × ℝ) := Filter.limsup Ak Filter.atTop
      have hEbox_null : MeasureTheory.volume Ebox = 0 :=
        MeasureTheory.measure_limsup_atTop_eq_zero htsum_lt
      -- Tile Ebox by 2πℤ² to get a 2π-periodic null set E on all of ℝ²!
      set E : Set (ℝ × ℝ) :=
        ⋃ (m : ℤ) (n : ℤ), (fun p : ℝ × ℝ => (p.1 + (m : ℝ) * (2 * Real.pi), p.2 + (n : ℝ) * (2 * Real.pi))) '' Ebox
      have hE_null : MeasureTheory.volume E = 0 := by
        have hEbox_meas : MeasurableSet Ebox := by
          simp only [Ebox, Filter.limsup_eq_iInf_iSup_of_nat]
          refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
          exact (measurableSet_Ioc.prod measurableSet_Ioc).inter ((hfseq_meas k) measurableSet_Ici)
        refine MeasureTheory.measure_iUnion_null fun m => MeasureTheory.measure_iUnion_null fun n => ?_
        set vx : ℝ := (m : ℝ) * (2 * Real.pi)
        set vy : ℝ := (n : ℝ) * (2 * Real.pi)
        set S_shift : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1 + (-vx), p.2 + (-vy))) ⁻¹' Ebox
        have himg : (fun p : ℝ × ℝ => (p.1 + vx, p.2 + vy)) '' Ebox = S_shift := by
          ext p; simp only [Set.mem_image, Set.mem_preimage, S_shift]
          constructor
          · rintro ⟨q, hq, rfl⟩; convert hq using 1; ext <;> simp
          · intro hp; exact ⟨(p.1 + (-vx), p.2 + (-vy)), hp, by ext <;> simp⟩
        rw [himg, MeasureTheory.Measure.volume_eq_prod]
        have hS_meas : MeasurableSet S_shift :=
          hEbox_meas.preimage ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
        rw [MeasureTheory.Measure.prod_apply hS_meas]
        have hinner : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' S_shift) =
            MeasureTheory.volume (Prod.mk (x + (-vx)) ⁻¹' Ebox) := by
          intro x
          have hpre : Prod.mk x ⁻¹' S_shift = (fun y : ℝ => y + (-vy)) ⁻¹' (Prod.mk (x + (-vx)) ⁻¹' Ebox) := rfl
          rw [hpre, MeasureTheory.measure_preimage_add_right]
        simp_rw [hinner]
        rw [MeasureTheory.lintegral_add_right_eq_self (fun x => MeasureTheory.volume (Prod.mk x ⁻¹' Ebox)) (-vx),
          ← MeasureTheory.Measure.prod_apply hEbox_meas, ← MeasureTheory.Measure.volume_eq_prod, hEbox_null]
      -- For EVERY p ∉ E, fseq k p.1 p.2 → 0!
      have hconv_off_E : ∀ p : ℝ × ℝ, p ∉ E →
          Filter.Tendsto (fun k => fseq k p.1 p.2) Filter.atTop (nhds 0) := by
        intro p hpE
        -- Shift p into torusBox = Ioc 0 (2π) × Ioc 0 (2π):
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        set m : ℤ := ⌈p.1 / (2 * Real.pi)⌉ - 1
        set n : ℤ := ⌈p.2 / (2 * Real.pi)⌉ - 1
        set q : ℝ × ℝ := (p.1 - (m : ℝ) * (2 * Real.pi), p.2 - (n : ℝ) * (2 * Real.pi))
        have hq_box : q ∈ torusBox := by
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · have h1 := Int.ceil_lt_add_one (p.1 / (2 * Real.pi))
            have h2 : (m : ℝ) < p.1 / (2 * Real.pi) := by simp only [m]; push_cast; linarith
            nlinarith [(lt_div_iff₀ h2pi_pos).mp h2]
          · have h1 := Int.le_ceil (p.1 / (2 * Real.pi))
            have h2 : p.1 / (2 * Real.pi) ≤ (m : ℝ) + 1 := by simp only [m]; push_cast; linarith
            nlinarith [(div_le_iff₀ h2pi_pos).mp h2]
          · have h1 := Int.ceil_lt_add_one (p.2 / (2 * Real.pi))
            have h2 : (n : ℝ) < p.2 / (2 * Real.pi) := by simp only [n]; push_cast; linarith
            nlinarith [(lt_div_iff₀ h2pi_pos).mp h2]
          · have h1 := Int.le_ceil (p.2 / (2 * Real.pi))
            have h2 : p.2 / (2 * Real.pi) ≤ (n : ℝ) + 1 := by simp only [n]; push_cast; linarith
            nlinarith [(div_le_iff₀ h2pi_pos).mp h2]
        have hq_not_Ebox : q ∉ Ebox := by
          intro hqE
          apply hpE
          refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨n, q, hqE, ?_⟩⟩
          ext <;> simp [q]
        have hev : ∀ᶠ k in Filter.atTop, q ∉ Ak k := by
          simpa [Ebox, Filter.limsup_eq_iInf_iSup_of_nat] using hq_not_Ebox
        have hper_f : ∀ k, fseq k p.1 p.2 = fseq k q.1 q.2 := by
          intro k
          have hB_eq : S.B p.1 p.2 = S.B q.1 q.2 := by
            have := B_periodic_int S (-m) (-n) p.1 p.2
            simpa [q, sub_eq_add_neg, neg_mul] using this.symm
          have hγ_per : IsPeriodic2Pi S.gamma := fun a b => by
            have h1 := isPeriodic2Pi_dθ S.B_periodic a b
            have h2 := isPeriodic2Pi_dζ S.B_periodic a b
            have h3 := S.B_periodic a b
            exact ⟨by simp [BoozerSurface.gamma, h1.1, h2.1, h3.1],
                   by simp [BoozerSurface.gamma, h1.2, h2.2, h3.2]⟩
          have hγ_eq : S.gamma p.1 p.2 = S.gamma q.1 q.2 := by
            have := periodic2Pi_shift_int hγ_per (-m) (-n) p.1 p.2
            simpa [q, sub_eq_add_neg, neg_mul] using this.symm
          have hpar_eq : S.parDeriv S.B p.1 p.2 = S.parDeriv S.B q.1 q.2 := by
            have := periodic2Pi_shift_int (isPeriodic2Pi_parDeriv S S.B_periodic) (-m) (-n) p.1 p.2
            simpa [q, sub_eq_add_neg, neg_mul] using this.symm
          simp [fseq, BoozerSurface.xi_t, hB_eq, hγ_eq, hpar_eq]
        refine squeeze_zero' (Filter.Eventually.of_forall fun k => hfseq_nn k p.1 p.2) ?_
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
        filter_upwards [hev] with k hk
        rw [hper_f k]
        have hnot : ¬ ((1 / 2 : ℝ) ^ k ≤ fseq k q.1 q.2) := fun hge => hk ⟨hq_box, hge⟩
        exact le_of_not_ge hnot
      -- Step 3: Apply TorusSardCoarea S to E!
      rcases hSard.regular_level_slicing E hE_null with ⟨R, hR_reg, hR_dense, hR_lvl_dense, hR_rat⟩
      -- Step 4: On each c ∈ R, find integer slope (M_c, N_c) ≠ (0, 0) with (-N_c) dθ B + M_c dζ B = 0 on B⁻¹(c)!
      have hslope_c : ∀ c ∈ R, ∃ M N : ℤ, (M ≠ 0 ∨ N ≠ 0) ∧
          ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → (-(N : ℝ)) * dθ S.B p.1 p.2 + (M : ℝ) * dζ S.B p.1 p.2 = 0 := by
        intro c hcR
        rcases hR_reg c hcR with ⟨hc_gt, hc_lt, hc_reg⟩
        -- By IVT, ∃ p₁ with B(p₁) = c!
        have hex_p1 : ∃ p : ℝ × ℝ, S.B p.1 p.2 = c := by
          set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
          have hKcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
          have hKne : Kbox.Nonempty := ⟨(0, 0), ⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩
          rcases hKcomp.exists_isMinOn hKne S.B_smooth.continuous.continuousOn with ⟨pmin, hpmin, hmin⟩
          rcases hKcomp.exists_isMaxOn hKne S.B_smooth.continuous.continuousOn with ⟨pmax, hpmax, hmax⟩
          have hBmin_eq : S.B pmin.1 pmin.2 = S.Bmin := by
            apply le_antisymm
            · exact le_of_not_gt fun hgt => by
                have := (Bmin_pos_and_le S).2.1
                unfold BoozerSurface.Bmin at hgt
                have hle : S.B pmin.1 pmin.2 ≤ sInf (Set.range fun q : ℝ × ℝ => S.B q.1 q.2) :=
                  le_csInf ⟨S.B 0 0, (0, 0), rfl⟩ fun y hy => by
                    rcases hy with ⟨⟨θ, ζ⟩, rfl⟩
                    rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
                    dsimp only; rw [← hqeq]; exact hmin hq
                linarith
            · exact (Bmin_pos_and_le S).2.1 _ _
          have hBmax_eq : S.B pmax.1 pmax.2 = S.Bmax := by
            apply le_antisymm ((Bmin_pos_and_le S).2.2 _ _)
            unfold BoozerSurface.Bmax
            exact csSup_le ⟨S.B 0 0, (0, 0), rfl⟩ fun y hy => by
              rcases hy with ⟨⟨θ, ζ⟩, rfl⟩
              rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
              dsimp only; rw [← hqeq]; exact hmax hq
          set γline : ℝ → ℝ := fun t => S.B ((1 - t) * pmin.1 + t * pmax.1) ((1 - t) * pmin.2 + t * pmax.2)
          have hγ_cont : ContinuousOn γline (Set.Icc 0 1) :=
            (S.B_smooth.continuous.comp
              ((((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)).prodMk
               (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)))).continuousOn
          have h0 : γline 0 = S.Bmin := by simp [γline, hBmin_eq]
          have h1 : γline 1 = S.Bmax := by simp [γline, hBmax_eq]
          have hc_mem : c ∈ Set.Icc (γline 0) (γline 1) := ⟨by linarith, by linarith⟩
          rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hγ_cont hc_mem with ⟨t, _, ht⟩
          exact ⟨((1 - t) * pmin.1 + t * pmax.1, (1 - t) * pmin.2 + t * pmax.2), ht⟩
        -- b·∇B cannot vanish identically on B⁻¹(c), else hR_rat gives ι M + N = 0 contradicting Irrational ι!
        have hex_par_ne : ∃ p : ℝ × ℝ, S.B p.1 p.2 = c ∧ S.parDeriv S.B p.1 p.2 ≠ 0 := by
          by_contra hall; push Not at hall
          have hι_tan : ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → S.ι * dθ S.B p.1 p.2 + 1 * dζ S.B p.1 p.2 = 0 := by
            intro p hp
            have h := hall p hp
            unfold BoozerSurface.parDeriv at h
            have h0 := (mul_eq_zero.mp h).resolve_left
              (div_ne_zero (ne_of_gt (S.B_pos p.1 p.2)) (ne_of_gt S.C_B_pos))
            linarith
          rcases hR_rat c hcR S.ι 1 (Or.inr one_ne_zero) hι_tan with ⟨M, N, hMN, hrel⟩
          rcases hMN with hM | hN
          · have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
            have hrat : S.ι = ((-(N : ℚ)) / (M : ℚ) : ℝ) := by push_cast; field_simp [hM']; linarith
            exact hIrr ⟨(-(N : ℚ)) / (M : ℚ), by simpa using hrat.symm⟩
          · by_cases hM : M = 0
            · subst hM; simp at hrel; exact hN (Int.cast_eq_zero.mp hrel)
            · have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
              have hrat : S.ι = ((-(N : ℚ)) / (M : ℚ) : ℝ) := by push_cast; field_simp [hM']; linarith
              exact hIrr ⟨(-(N : ℚ)) / (M : ℚ), by simpa using hrat.symm⟩
        rcases hex_par_ne with ⟨p_ne, hp_ne_c, hpar_ne⟩
        -- By density of B⁻¹(c) \ E in B⁻¹(c), pick x₀ ∈ B⁻¹(c) \ E with b·∇B(x₀) ≠ 0!
        have hopen_par : IsOpen { q : ℝ × ℝ | S.parDeriv S.B q.1 q.2 ≠ 0 } :=
          isOpen_ne.preimage (isSmooth2D_parDeriv S S.B_smooth).continuous
        have hcl := hR_lvl_dense c hcR p_ne hp_ne_c
        rcases (mem_closure_iff.mp hcl) { q | S.parDeriv S.B q.1 q.2 ≠ 0 } hopen_par hpar_ne with
          ⟨x₀, hx₀_par, hx₀_c, hx₀_notE⟩
        -- Since fseq k x₀ → 0 and κ_2(ξ_t(x₀)) > 0, hseq_fn k c → hc := γ(x₀) / b·∇B(x₀)!
        have hκx₀ : 0 < kappa2 (S.xi_t x₀.1 x₀.2) :=
          kappa2_pos_of_lt_Bmax S (by rw [hx₀_c]; exact hc_lt)
        have hsq_tend : Filter.Tendsto (fun k => (S.gamma x₀.1 x₀.2 - hseq_fn k c * S.parDeriv S.B x₀.1 x₀.2) ^ 2)
            Filter.atTop (nhds 0) := by
          have h1 := (hconv_off_E x₀ hx₀_notE).div_const (kappa2 (S.xi_t x₀.1 x₀.2))
          rw [zero_div] at h1
          refine h1.congr fun k => ?_
          simp only [fseq, hx₀_c]
          exact mul_div_cancel_left₀ _ (ne_of_gt hκx₀)
        have hdiff_tend : Filter.Tendsto (fun k => S.gamma x₀.1 x₀.2 - hseq_fn k c * S.parDeriv S.B x₀.1 x₀.2)
            Filter.atTop (nhds 0) := by
          have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
          simp only [Real.sqrt_zero] at hsqrt
          have habs : Filter.Tendsto (fun k => |S.gamma x₀.1 x₀.2 - hseq_fn k c * S.parDeriv S.B x₀.1 x₀.2|)
              Filter.atTop (nhds 0) := hsqrt.congr fun k => Real.sqrt_sq_eq_abs _
          exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
        set hc_val : ℝ := S.gamma x₀.1 x₀.2 / S.parDeriv S.B x₀.1 x₀.2
        have hh_tend : Filter.Tendsto (fun k => hseq_fn k c) Filter.atTop (nhds hc_val) := by
          have h1 := ((tendsto_const_nhds (x := S.gamma x₀.1 x₀.2)).sub hdiff_tend).div_const (S.parDeriv S.B x₀.1 x₀.2)
          rw [sub_zero] at h1
          refine h1.congr fun k => ?_
          have : S.gamma x₀.1 x₀.2 - (S.gamma x₀.1 x₀.2 - hseq_fn k c * S.parDeriv S.B x₀.1 x₀.2) =
              hseq_fn k c * S.parDeriv S.B x₀.1 x₀.2 := by ring
          rw [this, mul_div_cancel_right₀ _ hx₀_par]
        -- Hence γ(q) = hc_val * b·∇B(q) for EVERY q ∈ B⁻¹(c) \ E, and by density/continuity for EVERY q ∈ B⁻¹(c)!
        have hγ_on_lvl : ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → S.gamma p.1 p.2 = hc_val * S.parDeriv S.B p.1 p.2 := by
          have hclosed_eq : IsClosed { q : ℝ × ℝ | S.gamma q.1 q.2 = hc_val * S.parDeriv S.B q.1 q.2 } := by
            have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
              unfold BoozerSurface.gamma
              exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
                (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
                (continuous_const.mul S.B_smooth.continuous)
                (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
            exact isClosed_eq hγ_c (continuous_const.mul (isSmooth2D_parDeriv S S.B_smooth).continuous)
          intro p hp
          refine closure_minimal (s := { q : ℝ × ℝ | S.B q.1 q.2 = c ∧ q ∉ E })
            (fun q hq => ?_) hclosed_eq (hR_lvl_dense c hcR p hp)
          rcases hq with ⟨hqc, hqE⟩
          have hκq : 0 < kappa2 (S.xi_t q.1 q.2) := kappa2_pos_of_lt_Bmax S (by rw [hqc]; exact hc_lt)
          have h1 := (hconv_off_E q hqE).div_const (kappa2 (S.xi_t q.1 q.2))
          rw [zero_div] at h1
          have hsq : Filter.Tendsto (fun k => (S.gamma q.1 q.2 - hseq_fn k c * S.parDeriv S.B q.1 q.2) ^ 2)
              Filter.atTop (nhds 0) :=
            h1.congr fun k => by simp only [fseq, hqc]; exact mul_div_cancel_left₀ _ (ne_of_gt hκq)
          have hlim2 : Filter.Tendsto (fun k => (S.gamma q.1 q.2 - hseq_fn k c * S.parDeriv S.B q.1 q.2) ^ 2)
              Filter.atTop (nhds ((S.gamma q.1 q.2 - hc_val * S.parDeriv S.B q.1 q.2) ^ 2)) :=
            ((tendsto_const_nhds.sub (hh_tend.mul_const _)).pow 2)
          have heq0 := tendsto_nhds_unique hlim2 hsq
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp heq0)
        -- Rewrite as v(c) · ∇B = 0 on B⁻¹(c) with v(c) = (G - ι c² hc_val, -(I + c² hc_val)) ≠ (0, 0):
        set a : ℝ := S.G - S.ι * c ^ 2 * hc_val
        set b : ℝ := -(S.I + c ^ 2 * hc_val)
        have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
          by_contra hboth; push Not at hboth
          have hCB0 : S.C_B = 0 := by
            unfold BoozerSurface.C_B
            have h1 : S.G = S.ι * c ^ 2 * hc_val := by linarith [hboth.1]
            have h2 : S.I = -(c ^ 2 * hc_val) := by linarith [hboth.2]
            rw [h1, h2]; ring
          exact (ne_of_gt S.C_B_pos) hCB0
        have htan_ab : ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → a * dθ S.B p.1 p.2 + b * dζ S.B p.1 p.2 = 0 := by
          intro p hp
          have h := hγ_on_lvl p hp
          unfold BoozerSurface.gamma BoozerSurface.parDeriv at h
          rw [hp] at h
          have hcne : c ≠ 0 := ne_of_gt (lt_trans (Bmin_pos_and_le S).1 hc_gt)
          have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
          field_simp [hcne, hCB] at h
          simp only [a, b]; linarith
        rcases hR_rat c hcR a b hab_ne htan_ab with ⟨M, N, hMN, hrel⟩
        refine ⟨M, N, hMN, fun p hp => ?_⟩
        have h1 := htan_ab p hp
        -- From a M + b N = 0 and a dθ + b dζ = 0 with (a, b) ≠ (0, 0), deduce (-N) dθ + M dζ = 0!
        rcases hab_ne with ha | hb
        · have : a * ((-(N : ℝ)) * dθ S.B p.1 p.2 + (M : ℝ) * dζ S.B p.1 p.2) = 0 := by
            calc a * ((-(N : ℝ)) * dθ S.B p.1 p.2 + (M : ℝ) * dζ S.B p.1 p.2)
                = (-(N : ℝ)) * (a * dθ S.B p.1 p.2 + b * dζ S.B p.1 p.2) +
                  dζ S.B p.1 p.2 * (a * (M : ℝ) + b * (N : ℝ)) := by ring
              _ = 0 := by rw [h1, hrel]; ring
          exact (mul_eq_zero.mp this).resolve_left ha
        · have : b * ((-(N : ℝ)) * dθ S.B p.1 p.2 + (M : ℝ) * dζ S.B p.1 p.2) = 0 := by
            calc b * ((-(N : ℝ)) * dθ S.B p.1 p.2 + (M : ℝ) * dζ S.B p.1 p.2)
                = (M : ℝ) * (a * dθ S.B p.1 p.2 + b * dζ S.B p.1 p.2) -
                  dθ S.B p.1 p.2 * (a * (M : ℝ) + b * (N : ℝ)) := by ring
              _ = 0 := by rw [h1, hrel]; ring
          exact (mul_eq_zero.mp this).resolve_left hb
      -- Step 5: Pick ONE c₀ ∈ R (R is nonempty since ¬ IsConstB ⟹ V_reg is nonempty!)
      have hVreg_ne : ∃ p : ℝ × ℝ, S.B p.1 p.2 < S.Bmax ∧ (dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0) := by
        by_contra hall; push Not at hall
        have hgrad0 : ∀ p : ℝ × ℝ, dθ S.B p.1 p.2 = 0 ∧ dζ S.B p.1 p.2 = 0 := by
          intro p
          by_cases hmax : S.B p.1 p.2 = S.Bmax
          · exact grad_B_eq_zero_of_eq_Bmax S hmax
          · exact hall p (lt_of_le_of_ne ((Bmin_pos_and_le S).2.2 p.1 p.2) hmax)
        have hflow : ∀ θ ζ : ℝ, S.ι * dθ S.B θ ζ + dζ S.B θ ζ = 0 := fun θ ζ => by
          rw [(hgrad0 (θ, ζ)).1, (hgrad0 (θ, ζ)).2]; ring
        exact hconst (hErg.smooth_const S.B S.B_smooth S.B_periodic hflow)
      rcases hVreg_ne with ⟨p_reg, hp_lt, hp_grad⟩
      have hR_ne : R.Nonempty := by
        have hcl := hR_dense p_reg hp_lt hp_grad
        rcases (mem_closure_iff.mp hcl) Set.univ isOpen_univ trivial with ⟨q, _, hqR⟩
        exact ⟨S.B q.1 q.2, hqR⟩
      rcases hR_ne with ⟨c₀, hc₀R⟩
      rcases hslope_c c₀ hc₀R with ⟨M₀, N₀, hMN₀, htan₀⟩
      -- Step 6: Show EVERY c ∈ R has the SAME slope (-N₀) dθ B + M₀ dζ B = 0 on B⁻¹(c)!
      -- Because two non-parallel straight lines in ℝ² MUST intersect!
      have hsame_slope : ∀ c ∈ R, ∀ p : ℝ × ℝ, S.B p.1 p.2 = c →
          (-(N₀ : ℝ)) * dθ S.B p.1 p.2 + (M₀ : ℝ) * dζ S.B p.1 p.2 = 0 := by
        intro c hcR p hp
        by_cases hceq : c = c₀
        · exact htan₀ p (hceq ▸ hp)
        · rcases hslope_c c hcR with ⟨M₁, N₁, hMN₁, htan₁⟩
          -- Prove determinant M₀ N₁ - M₁ N₀ = 0 by intersecting straight lines!
          have hdet0 : (M₀ : ℝ) * (N₁ : ℝ) - (M₁ : ℝ) * (N₀ : ℝ) = 0 := by
            by_contra hdet
            -- Pick p₀ ∈ B⁻¹(c₀):
            have hex0 : ∃ p₀ : ℝ × ℝ, S.B p₀.1 p₀.2 = c₀ := by
              set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
              have hKcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
              have hKne : Kbox.Nonempty := ⟨(0, 0), ⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩
              rcases hKcomp.exists_isMinOn hKne S.B_smooth.continuous.continuousOn with ⟨pmin, hpmin, hmin⟩
              rcases hKcomp.exists_isMaxOn hKne S.B_smooth.continuous.continuousOn with ⟨pmax, hpmax, hmax⟩
              have hBmin_eq : S.B pmin.1 pmin.2 = S.Bmin := by
                apply le_antisymm
                · exact le_csInf ⟨S.B 0 0, (0, 0), rfl⟩ fun y hy => by
                    rcases hy with ⟨⟨θ, ζ⟩, rfl⟩
                    rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
                    dsimp only; rw [← hqeq]; exact hmin hq
                · exact (Bmin_pos_and_le S).2.1 _ _
              have hBmax_eq : S.B pmax.1 pmax.2 = S.Bmax := by
                apply le_antisymm ((Bmin_pos_and_le S).2.2 _ _)
                exact csSup_le ⟨S.B 0 0, (0, 0), rfl⟩ fun y hy => by
                  rcases hy with ⟨⟨θ, ζ⟩, rfl⟩
                  rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
                  dsimp only; rw [← hqeq]; exact hmax hq
              set γline : ℝ → ℝ := fun t => S.B ((1 - t) * pmin.1 + t * pmax.1) ((1 - t) * pmin.2 + t * pmax.2)
              have hγ_cont : ContinuousOn γline (Set.Icc 0 1) :=
                (S.B_smooth.continuous.comp
                  ((((continuous_const.sub continuous_id).mul continuous_const).add
                    (continuous_id.mul continuous_const)).prodMk
                   (((continuous_const.sub continuous_id).mul continuous_const).add
                    (continuous_id.mul continuous_const)))).continuousOn
              have hc_mem : c₀ ∈ Set.Icc (γline 0) (γline 1) := by
                simp only [γline, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, hBmin_eq, hBmax_eq]
                exact ⟨le_of_lt (hR_reg c₀ hc₀R).1, le_of_lt (hR_reg c₀ hc₀R).2.1⟩
              rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hγ_cont hc_mem with ⟨t, _, ht⟩
              exact ⟨((1 - t) * pmin.1 + t * pmax.1, (1 - t) * pmin.2 + t * pmax.2), ht⟩
            rcases hex0 with ⟨p₀, hp₀⟩
            have hab₀ : (-(N₀ : ℝ)) ≠ 0 ∨ (M₀ : ℝ) ≠ 0 :=
              hMN₀.elim (fun h => Or.inr (Int.cast_ne_zero.mpr h))
                (fun h => Or.inl (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h)))
            have hab₁ : (-(N₁ : ℝ)) ≠ 0 ∨ (M₁ : ℝ) ≠ 0 :=
              hMN₁.elim (fun h => Or.inr (Int.cast_ne_zero.mpr h))
                (fun h => Or.inl (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h)))
            have hL0 := level_set_contains_line_of_regular S hab₀ (hR_reg c₀ hc₀R).2.2 htan₀ hp₀
            have hL1 := level_set_contains_line_of_regular S hab₁ (hR_reg c hcR).2.2 htan₁ hp
            -- Solve p₀ + t (-N₀, M₀) = p + s (-N₁, M₁):
            set dx : ℝ := p.1 - p₀.1
            set dy : ℝ := p.2 - p₀.2
            set D : ℝ := (M₀ : ℝ) * (N₁ : ℝ) - (M₁ : ℝ) * (N₀ : ℝ)
            set t : ℝ := ((M₁ : ℝ) * dx + (N₁ : ℝ) * dy) / D
            set s : ℝ := ((M₀ : ℝ) * dx + (N₀ : ℝ) * dy) / D
            have hD : D ≠ 0 := hdet
            have hx_eq : p₀.1 + t * (-(N₀ : ℝ)) = p.1 + s * (-(N₁ : ℝ)) := by
              simp only [t, s, dx, dy]; field_simp [hD]; simp only [D]; ring
            have hy_eq : p₀.2 + t * (M₀ : ℝ) = p.2 + s * (M₁ : ℝ) := by
              simp only [t, s, dx, dy]; field_simp [hD]; simp only [D]; ring
            have h1 := hL0 t
            have h2 := hL1 s
            rw [hx_eq, hy_eq] at h1
            exact hceq (h2.symm.trans h1)
          -- From M₀ N₁ = M₁ N₀ and (-N₁) dθ + M₁ dζ = 0 with (M₁, N₁) ≠ (0, 0), deduce (-N₀) dθ + M₀ dζ = 0!
          have h1 := htan₁ p hp
          rcases hMN₁ with hM₁ | hN₁
          · have hM₁' : (M₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM₁
            have : (M₁ : ℝ) * ((-(N₀ : ℝ)) * dθ S.B p.1 p.2 + (M₀ : ℝ) * dζ S.B p.1 p.2) = 0 := by
              calc (M₁ : ℝ) * ((-(N₀ : ℝ)) * dθ S.B p.1 p.2 + (M₀ : ℝ) * dζ S.B p.1 p.2)
                  = (M₀ : ℝ) * ((-(N₁ : ℝ)) * dθ S.B p.1 p.2 + (M₁ : ℝ) * dζ S.B p.1 p.2) +
                    dθ S.B p.1 p.2 * ((M₀ : ℝ) * (N₁ : ℝ) - (M₁ : ℝ) * (N₀ : ℝ)) := by ring
                _ = 0 := by rw [h1, hdet0]; ring
            exact (mul_eq_zero.mp this).resolve_left hM₁'
          · have hN₁' : (N₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN₁
            have : (N₁ : ℝ) * ((-(N₀ : ℝ)) * dθ S.B p.1 p.2 + (M₀ : ℝ) * dζ S.B p.1 p.2) = 0 := by
              calc (N₁ : ℝ) * ((-(N₀ : ℝ)) * dθ S.B p.1 p.2 + (M₀ : ℝ) * dζ S.B p.1 p.2)
                  = (N₀ : ℝ) * ((-(N₁ : ℝ)) * dθ S.B p.1 p.2 + (M₁ : ℝ) * dζ S.B p.1 p.2) +
                    dζ S.B p.1 p.2 * ((M₀ : ℝ) * (N₁ : ℝ) - (M₁ : ℝ) * (N₀ : ℝ)) := by ring
                _ = 0 := by rw [h1, hdet0]; ring
            exact (mul_eq_zero.mp this).resolve_left hN₁'
      -- Step 7: Extend (-N₀) dθ B + M₀ dζ B = 0 to ALL of ℝ² by density on V_reg + zero gradient elsewhere!
      have hglobal : ∀ θ ζ : ℝ, (-(N₀ : ℝ)) * dθ S.B θ ζ + (M₀ : ℝ) * dζ S.B θ ζ = 0 := by
        intro θ ζ
        by_cases hmax : S.B θ ζ = S.Bmax
        · rcases grad_B_eq_zero_of_eq_Bmax S hmax with ⟨h1, h2⟩
          rw [h1, h2]; ring
        · by_cases hgrad : dθ S.B θ ζ = 0 ∧ dζ S.B θ ζ = 0
          · rw [hgrad.1, hgrad.2]; ring
          · have hlt : S.B θ ζ < S.Bmax := lt_of_le_of_ne ((Bmin_pos_and_le S).2.2 θ ζ) hmax
            have hne : dθ S.B θ ζ ≠ 0 ∨ dζ S.B θ ζ ≠ 0 := by tauto
            have hclosed : IsClosed { q : ℝ × ℝ | (-(N₀ : ℝ)) * dθ S.B q.1 q.2 + (M₀ : ℝ) * dζ S.B q.1 q.2 = 0 } :=
              isClosed_eq ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).add
                (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)) continuous_const
            exact closure_minimal (fun q hq => hsame_slope (S.B q.1 q.2) hq q rfl) hclosed
              (hR_dense (θ, ζ) hlt hne)
      -- Step 8: Deduce S.IsQuasisymmetric with K_QS = (G N₀ + I M₀) / ... wait: check sign!
      -- (-N₀) dθ B + M₀ dζ B = 0 ⟹ B = B̂(M₀ θ + N₀ ζ)! Let K_QS = (G M₀ - I N₀) / (ι M₀ + N₀):
      have hιMN : S.ι * (M₀ : ℝ) + (N₀ : ℝ) ≠ 0 := by
        intro h0
        rcases hMN₀ with hM | hN
        · have hM' : (M₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
          have hrat : S.ι = ((-(N₀ : ℚ)) / (M₀ : ℚ) : ℝ) := by push_cast; field_simp [hM']; linarith
          exact hIrr ⟨(-(N₀ : ℚ)) / (M₀ : ℚ), by simpa using hrat.symm⟩
        · by_cases hM : M₀ = 0
          · subst hM; simp at h0; exact hN (Int.cast_eq_zero.mp h0)
          · have hM' : (M₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
            have hrat : S.ι = ((-(N₀ : ℚ)) / (M₀ : ℚ) : ℝ) := by push_cast; field_simp [hM']; linarith
            exact hIrr ⟨(-(N₀ : ℚ)) / (M₀ : ℚ), by simpa using hrat.symm⟩
      set KQS : ℝ := (S.G * (M₀ : ℝ) - S.I * (N₀ : ℝ)) / (S.ι * (M₀ : ℝ) + (N₀ : ℝ))
      refine ⟨KQS, fun θ ζ => ?_⟩
      have hg := hglobal θ ζ
      unfold BoozerSurface.gamma BoozerSurface.parDeriv
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
      have hιMN' : (M₀ : ℝ) * S.ι + (N₀ : ℝ) ≠ 0 := by rwa [mul_comm]
      simp only [KQS]
      field_simp [hBne, hCB, hιMN, hιMN']
      -- Need: (G dθ - I dζ) * (ι M₀ + N₀) = (G M₀ - I N₀) * (ι dθ + dζ),
      -- whose difference is (G + ι I) * (N₀ dθ - M₀ dζ) = -C_B * ((-N₀) dθ + M₀ dζ) = 0!
      have hdiff : (S.G * dθ S.B θ ζ - S.I * dζ S.B θ ζ) * (S.ι * (M₀ : ℝ) + (N₀ : ℝ)) -
          (S.G * (M₀ : ℝ) - S.I * (N₀ : ℝ)) * (S.ι * dθ S.B θ ζ + dζ S.B θ ζ) =
          -(S.G + S.ι * S.I) * ((-(N₀ : ℝ)) * dθ S.B θ ζ + (M₀ : ℝ) * dζ S.B θ ζ) := by ring
      rw [hg, mul_zero] at hdiff
      linarith
  · intro hQS
    have h1 := (law3_contourInf_le_twoTermInf S).1
    have h2 := (law3_contourInf_le_twoTermInf S).2
    have h3 := (law3_twoTermInf_eq_zero_iff_qs S hErg).mpr hQS
    linarith

end Law3PartI

end NeoclassicalLaws
