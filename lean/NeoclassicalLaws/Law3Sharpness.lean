-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.L2Bridge
public import NeoclassicalLaws.Witnesses
public import NeoclassicalLaws.Law3
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Law 3(ii): Constant-1 Asymptotic Sharpness on the Admissible Two-Harmonic Family (Theorem 5.1(ii), Eqs. (27)–(28))

Proves the exact constant-1 asymptotic sharpness of BOTH the contour-optimized upper bound
`law3ContourInf` and the two-term QS upper bound `law3TwoTermInf` on the smooth admissible
scalar Boozer family `twoHarmonicSurface ε δ ι N`:
`B(θ, ζ) = 1 - ε cos(N ζ) - δ cos θ` (`G = 1, I = 0`, `0 < δ < ε < 1/4`, `N ≥ 1`).

1. Exact 1D integrals:
   - `integral_sin_sq_two_pi`: `∫_0^{2π} sin² θ dθ = π`.
   - `integral_abs_cos_N_half_cube`: `∫_0^{2π} |cos(N ζ / 2)|³ dζ = 8/3` for all `N ≥ 1`.
   - `integral_xi_drive` & `integral_xi_diss`: exact `ξ`-polynomial integrals for the cell trial
     function `w_+ = s_j (λ - λ_*)_+`.
2. Exact density of continuous gauges in `law3ContourInf`.
3. Exact cell-trial gauge invariance and Hardy lower bound (`twoHarmonic_cell_le_contourInf`):
   `twoHarmonicCellNum² / twoHarmonicCellDen ≤ law3ContourInf S ≤ law3TwoTermInf S ≤ ⟨κ_2(ξ_t) γ²⟩_ψ`.
4. Quantitative two-sided asymptotic bounds (`law3_twoHarmonic_upper_bound`, `law3_twoHarmonic_lower_bound`)
   and constant-1 ratio convergence in the joint limit `ε → 0⁺, δ/ε → 0⁺, N → ∞`
   (`law3_twoHarmonic_sharpness_limit`).
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

section ElementarySharpnessIntegrals

/-- Exact 1D integral `∫_0^{2π} sin² θ dθ = π`. -/
theorem integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ) ^ 2 = Real.pi := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4) ((Real.sin θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hin : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_sin (2 * θ)).comp θ hin).div_const (4 : ℝ)
      exact h.congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi))
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have h0 := Real.sin_add_nat_mul_two_pi 0 2
    simpa [zero_add] using h0
  rw [hftc, hsin4]
  simp

/-- Exact 1D integral `∫_{-π}^{π} |cos(u/2)|³ du = 8/3`. -/
theorem integral_abs_cos_half_cube :
    ∫ u in (-Real.pi)..Real.pi, |Real.cos (u / 2)| ^ 3 = 8 / 3 := by
  have heq : Set.EqOn (fun u : ℝ => |Real.cos (u / 2)| ^ 3) (fun u : ℝ => (Real.cos (u / 2)) ^ 3)
      (Set.uIcc (-Real.pi) Real.pi) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
    have hnn : 0 ≤ Real.cos (u / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
    dsimp only
    rw [abs_of_nonneg hnn]
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2) - (2 / 3 : ℝ) * (Real.sin (t / 2)) ^ 3)
        ((Real.cos (u / 2)) ^ 3) u := by
    intro u _
    have hin : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) u := by
      simpa using (hasDerivAt_id u).div_const (2 : ℝ)
    have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (u / 2) * (1 / 2)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (u / 2)).comp u hin
    have h1 := hs.const_mul (2 : ℝ)
    have h2 := (hs.pow 3).const_mul (2 / 3 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    calc 2 * (Real.cos (u / 2) * (1 / 2)) - 2 / 3 * (3 * Real.sin (u / 2) ^ 2 * (Real.cos (u / 2) * (1 / 2)))
        = Real.cos (u / 2) * (1 - Real.sin (u / 2) ^ 2) := by ring
      _ = Real.cos (u / 2) * Real.cos (u / 2) ^ 2 := by rw [← Real.cos_sq']
      _ = Real.cos (u / 2) ^ 3 := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 3).intervalIntegrable _ _)
  rw [hftc]
  have hneg : (-Real.pi) / 2 = -(Real.pi / 2) := by ring
  rw [hneg, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Exact 1D integral `∫_0^{2π} |cos(N ζ / 2)|³ dζ = 8/3` for every `N ≥ 1`. -/
theorem integral_abs_cos_N_half_cube {N : ℕ} (hN : 1 ≤ N) :
    ∫ ζ in (0 : ℝ)..(2 * Real.pi), |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 = 8 / 3 := by
  set g : ℝ → ℝ := fun u => |Real.cos (u / 2)| ^ 3
  have hg_cont : Continuous g :=
    (Real.continuous_cos.comp (continuous_id.div_const 2)).abs.pow 3
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u => by
    simp only [g]
    have harg : (u + 2 * Real.pi) / 2 = u / 2 + Real.pi := by ring
    rw [harg, Real.cos_add_pi, abs_neg]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hcomp := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (N : ℝ))
  have hfun : (fun ζ : ℝ => g ((N : ℝ) * ζ)) = fun ζ : ℝ => |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 := rfl
  rw [hfun, mul_zero, smul_eq_mul] at hcomp
  have hind : ∀ k : ℕ, ∫ u in (0 : ℝ)..((k : ℝ) * (2 * Real.pi)), g u =
      (k : ℝ) * ∫ u in (-Real.pi)..Real.pi, g u := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      push_cast
      have hsplit : ((m : ℝ) + 1) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
      rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
      have hstep : ∫ u in ((m : ℝ) * (2 * Real.pi))..((m : ℝ) * (2 * Real.pi) + 2 * Real.pi), g u =
          ∫ u in (-Real.pi)..Real.pi, g u := by
        have h1 := hg_per.intervalIntegral_add_eq ((m : ℝ) * (2 * Real.pi)) (-Real.pi)
        have harg : -Real.pi + 2 * Real.pi = Real.pi := by ring
        rwa [harg] at h1
      rw [ih, hstep]; ring
  rw [hcomp hNne, hind N, integral_abs_cos_half_cube]
  field_simp [hNne]

/-- Exact `ξ`-integral for the cell trial function's radial drive pairing (Step 3 of Law 3). -/
theorem integral_xi_drive (x : ℝ) :
    (1 / 2 : ℝ) * ∫ ξ in (-x)..x, (x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2) =
      x ^ 3 / 3 * (1 + x ^ 2 / 5) := by
  have hd : ∀ ξ ∈ Set.uIcc (-x) x,
      HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (x ^ 2 * t + ((x ^ 2 - 1) / 3) * t ^ 3 - t ^ 5 / 5))
        ((x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)) ξ := by
    intro ξ _
    have h1 := (hasDerivAt_id' ξ).const_mul (x ^ 2)
    have h2 := (hasDerivAt_pow 3 ξ).const_mul ((x ^ 2 - 1) / 3)
    have h3 := (hasDerivAt_pow 5 ξ).div_const (5 : ℝ)
    have h := ((h1.add h2).sub h3).const_mul (1 / 2 : ℝ)
    convert h using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun ξ : ℝ => (x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)).intervalIntegrable _ _)
  rw [hftc]; ring

/-- Exact `ξ`-integral for the cell trial function's collisional dissipation norm (Step 3 of Law 3). -/
theorem integral_xi_diss (x : ℝ) :
    (1 / 2 : ℝ) * ∫ ξ in (-x)..x, (1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2 =
      (2 * x ^ 3 / 3) * (1 - (3 / 5 : ℝ) * x ^ 2) := by
  have hd : ∀ ξ ∈ Set.uIcc (-x) x,
      HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3 - (2 / 5 : ℝ) * t ^ 5)
        ((1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2) ξ := by
    intro ξ _
    have h1 := (hasDerivAt_pow 3 ξ).const_mul (2 / 3 : ℝ)
    have h2 := (hasDerivAt_pow 5 ξ).const_mul (2 / 5 : ℝ)
    have h := h1.sub h2
    convert h using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun ξ : ℝ => (1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2).intervalIntegrable _ _)
  rw [hftc]; ring

/-- Purely algebraic 3/2-power Lipschitz bound: for `0 ≤ u ≤ v`, `v³ - u³ ≤ (3/2) v (v² - u²)`. -/
lemma cube_sub_le_three_halves {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v ^ 3 - u ^ 3 ≤ (3 / 2 : ℝ) * v * (v ^ 2 - u ^ 2) := by
  nlinarith [sq_nonneg (v - u)]

end ElementarySharpnessIntegrals

section ContinuousDensityForLaw3

/-- **Continuous Gauges Achieve `law3ContourInf`:**
For any Boozer surface `S`, the infimum over bounded measurable `h` equals the infimum over
continuous functions `h ∈ C(ℝ, ℝ)` (since `C_c(ℝ, ℝ)` is dense in `L²` of the finite Borel
pushforward measure on `ℝ`). -/
theorem law3ContourInf_le_of_continuous_lower (S : BoozerSurface) (L : ℝ)
    (hcont : ∀ h : ℝ → ℝ, Continuous h →
      L ≤ S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2)) :
    L ≤ law3ContourInf S := by
  unfold law3ContourInf
  have hne : ({ val : ℝ | ∃ (h : ℝ → ℝ) (M : ℝ),
      Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
      val = S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
        (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) }).Nonempty :=
    ⟨_, fun _ => 0, 0, measurable_const, fun _ => by simp, rfl⟩
  refine le_csInf hne ?_
  rintro val ⟨h, M, hh_meas, hh_bdd, rfl⟩
  -- For every η > 0, approximate h in L² of the pushforward measure μ_B by a continuous compactly supported h_c!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hZpos := Z_pos S
  set w : ℝ × ℝ → ℝ := fun p =>
    kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2 / (S.Z * (S.B p.1 p.2) ^ 2)
  have hw_cont : Continuous w :=
    ((continuous_kappa2_xi_t S).mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.pow 2)).div
      (continuous_const.mul (S.B_smooth.continuous.pow 2))
      (fun p => mul_ne_zero (ne_of_gt hZpos) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2))))
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    div_nonneg (mul_nonneg (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2) (sq_nonneg _))
      (mul_nonneg (le_of_lt hZpos) (sq_nonneg _))
  set μw : MeasureTheory.Measure (ℝ × ℝ) :=
    (MeasureTheory.volume.restrict torusBox).withDensity (fun p => ENNReal.ofReal (w p))
  have hμw_fin : MeasureTheory.IsFiniteMeasure μw := by
    constructor
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hw_cont.continuousOn with ⟨Kw, hKw⟩
    have hle : ∫⁻ p in torusBox, ENNReal.ofReal (w p) ≤
        ENNReal.ofReal Kw * MeasureTheory.volume torusBox := by
      calc ∫⁻ p in torusBox, ENNReal.ofReal (w p)
          ≤ ∫⁻ _ in torusBox, ENNReal.ofReal Kw := by
            refine MeasureTheory.setLIntegral_mono_ae measurable_const.aemeasurable
              (Filter.Eventually.of_forall fun p hp => ENNReal.ofReal_le_ofReal ?_)
            have hpK : p ∈ Kbox := ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
            have h1 := hKw p hpK
            rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn p)] at h1
            exact h1
        _ = ENNReal.ofReal Kw * MeasureTheory.volume torusBox := by
            rw [MeasureTheory.setLIntegral_const]
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    unfold torusBox
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  set μB : MeasureTheory.Measure ℝ := μw.map (fun p : ℝ × ℝ => S.B p.1 p.2)
  have : MeasureTheory.IsFiniteMeasure μB := by
    constructor
    rw [MeasureTheory.Measure.map_apply S.B_smooth.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ]
    exact MeasureTheory.measure_lt_top μw Set.univ
  have hh_memLp : MeasureTheory.MemLp h 2 μB :=
    MeasureTheory.MemLp.of_bound hh_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using hh_bdd b)
  -- Pick η > 0 small enough that 2 √J[h] * η + η² ≤ ε:
  set Jval : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
    (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2)
  have hJ_nn : 0 ≤ Jval := fsa_nonneg S (fun θ ζ =>
    mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))
  set η : ℝ := min 1 (ε / (2 * Real.sqrt Jval + 2))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη_quad : 2 * Real.sqrt Jval * η + η ^ 2 ≤ ε := by
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η ≤ ε / (2 * Real.sqrt Jval + 2) := min_le_right _ _
    have hden : 0 < 2 * Real.sqrt Jval + 2 := by positivity
    have hmul := (le_div_iff₀ hden).mp hη2
    nlinarith [sq_nonneg η]
  rcases hh_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
    (ENNReal.ofReal_pos.mpr hη_pos).ne' with ⟨hc, _, hhc_le, hhc_cont, _⟩
  -- Pull back the L²(μB) bound to torusBox:
  have hdiff_int : ∫ p in torusBox, (h (S.B p.1 p.2) - hc (S.B p.1 p.2)) ^ 2 * w p ≤ η ^ 2 := by
    have hsub_meas : Measurable (fun b : ℝ => (h b - hc b) ^ 2) :=
      (hh_meas.sub hhc_cont.measurable).pow_const 2
    have hsub_nn : ∀ b : ℝ, 0 ≤ (h b - hc b) ^ 2 := fun b => sq_nonneg _
    -- Relate eLpNorm (h - hc) 2 μB ≤ ofReal η to ∫ (h - hc)² dμB ≤ η²:
    have hlint : ∫⁻ b : ℝ, ENNReal.ofReal ((h b - hc b) ^ 2) ∂μB ≤ ENNReal.ofReal (η ^ 2) := by
      rw [MeasureTheory.eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)] at hhc_le
      · unfold MeasureTheory.eLpNorm' at hhc_le
        have h1 : (∫⁻ b : ℝ, (‖h b - hc b‖ₑ) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal η := by
          simpa only [ENNReal.toReal_ofNat, Pi.sub_apply] using hhc_le
        have hsq := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (le_of_lt hη_pos)] at hsq
        refine le_trans ?_ hsq
        refine MeasureTheory.lintegral_mono fun b => ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · exact (hh_meas.sub hhc_cont.measurable).aestronglyMeasurable
    rw [MeasureTheory.lintegral_map (f := fun b : ℝ => ENNReal.ofReal ((h b - hc b) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp hsub_meas)
      S.B_smooth.continuous.measurable] at hlint
    dsimp only [μw] at hlint
    have hwd := MeasureTheory.lintegral_withDensity_eq_lintegral_mul
      (MeasureTheory.volume.restrict torusBox)
      (f := fun p : ℝ × ℝ => ENNReal.ofReal (w p))
      (g := fun p : ℝ × ℝ => ENNReal.ofReal ((h (S.B p.1 p.2) - hc (S.B p.1 p.2)) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp hw_cont.measurable)
      (ENNReal.continuous_ofReal.measurable.comp (hsub_meas.comp S.B_smooth.continuous.measurable))
    rw [hwd] at hlint
    simp only [Pi.mul_apply] at hlint
    have hmul_eq : (fun p : ℝ × ℝ => ENNReal.ofReal (w p) * ENNReal.ofReal ((h (S.B p.1 p.2) - hc (S.B p.1 p.2)) ^ 2)) =
        fun p : ℝ × ℝ => ENNReal.ofReal ((h (S.B p.1 p.2) - hc (S.B p.1 p.2)) ^ 2 * w p) := by
      ext p; rw [← ENNReal.ofReal_mul (hw_nn p), mul_comm]
    rw [hmul_eq] at hlint
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rw [ENNReal.toReal_ofReal (sq_nonneg η)] at hreal
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hw_nn p))
      (((hsub_meas.comp S.B_smooth.continuous.measurable).mul hw_cont.measurable).aestronglyMeasurable)]
    exact hreal
  -- Now compare J[hc] with J[h] using triangle inequality on torusBox!
  set f1 : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2)) *
      (S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2)
  set f2 : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2)) *
      ((h (S.B p.1 p.2) - hc (S.B p.1 p.2)) * S.parDeriv S.B p.1 p.2)
  have hf1_sq : ∀ p : ℝ × ℝ, (f1 p) ^ 2 =
      kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) ^ 2 /
        (S.Z * (S.B p.1 p.2) ^ 2) := by
    intro p; simp only [f1]; rw [mul_pow, Real.sq_sqrt (div_nonneg
      (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2)
      (mul_nonneg (le_of_lt hZpos) (sq_nonneg _)))]; ring
  have hf2_sq : ∀ p : ℝ × ℝ, (f2 p) ^ 2 = (h (S.B p.1 p.2) - hc (S.B p.1 p.2)) ^ 2 * w p := by
    intro p; simp only [f2, w]; rw [mul_pow, Real.sq_sqrt (div_nonneg
      (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2)
      (mul_nonneg (le_of_lt hZpos) (sq_nonneg _)))]; ring
  have hsum_sq : ∀ p : ℝ × ℝ, (f1 p + f2 p) ^ 2 =
      kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2 - hc (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) ^ 2 /
        (S.Z * (S.B p.1 p.2) ^ 2) := by
    intro p
    have hlin : f1 p + f2 p =
        Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2)) *
          (S.gamma p.1 p.2 - hc (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) := by
      simp only [f1, f2]; ring
    rw [hlin, mul_pow, Real.sq_sqrt (div_nonneg
      (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2)
      (mul_nonneg (le_of_lt hZpos) (sq_nonneg _)))]; ring
  -- Helper: bounded measurable function on torusBox has integral = fsa:
  have hbox_fin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict torusBox) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    unfold torusBox
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hfsa_eq_box : ∀ (g : ℝ → ℝ → ℝ),
      MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2 / (S.Z * (S.B p.1 p.2) ^ 2))
        (MeasureTheory.volume.restrict torusBox) →
      S.fsa g = ∫ p in torusBox, g p.1 p.2 / (S.Z * (S.B p.1 p.2) ^ 2) := by
    intro g hg
    unfold BoozerSurface.fsa torusIntegral
    simp_rw [intervalIntegral.integral_of_le h2pi]
    have hprod : MeasureTheory.volume.restrict torusBox =
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
      unfold torusBox
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
    rw [hprod] at hg ⊢
    rw [MeasureTheory.integral_prod _ hg]
    have hrew : (fun x : ℝ => ∫ y in Set.Ioc (0 : ℝ) (2 * Real.pi), g x y / (S.Z * (S.B x y) ^ 2)) =
        fun x : ℝ => S.Z⁻¹ * ∫ y in Set.Ioc (0 : ℝ) (2 * Real.pi), g x y / (S.B x y) ^ 2 := by
      ext x
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext y; field_simp [ne_of_gt hZpos]
    rw [hrew, MeasureTheory.integral_const_mul]
  -- Check MemLp 2 of f1 and f2 on torusBox (both are bounded measurable on compact box!):
  have hf1_bdd : ∃ K, ∀ p ∈ torusBox, |f1 p| ≤ K := by
    set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
      unfold BoozerSurface.gamma
      exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
        (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
        (continuous_const.mul S.B_smooth.continuous)
        (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
    have hpre_c : Continuous (fun p : ℝ × ℝ => Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2))) :=
      Real.continuous_sqrt.comp ((continuous_kappa2_xi_t S).div
        (continuous_const.mul (S.B_smooth.continuous.pow 2))
        (fun p => mul_ne_zero (ne_of_gt hZpos) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))))
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpre_c.continuousOn with ⟨K1, hK1⟩
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hγ_c.continuousOn with ⟨K2, hK2⟩
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (isSmooth2D_parDeriv S S.B_smooth).continuous.continuousOn with ⟨K3, hK3⟩
    have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hh_bdd 0)
    have hK1nn : 0 ≤ K1 := le_trans (abs_nonneg _) (by simpa using hK1 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
    have hK2nn : 0 ≤ K2 := le_trans (abs_nonneg _) (by simpa using hK2 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
    have hK3nn : 0 ≤ K3 := le_trans (abs_nonneg _) (by simpa using hK3 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
    refine ⟨K1 * (K2 + M * K3), fun p hp => ?_⟩
    have hpK : p ∈ Kbox := ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    simp only [f1, abs_mul]
    have h1 : |Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2))| ≤ K1 := by
      simpa only [Real.norm_eq_abs] using hK1 p hpK
    have h2 : |S.gamma p.1 p.2| ≤ K2 := by simpa only [Real.norm_eq_abs] using hK2 p hpK
    have h3 : |S.parDeriv S.B p.1 p.2| ≤ K3 := by simpa only [Real.norm_eq_abs] using hK3 p hpK
    have h4 : |S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2| ≤ K2 + M * K3 := by
      calc |S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2|
          ≤ |S.gamma p.1 p.2| + |h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2| := abs_sub _ _
        _ = |S.gamma p.1 p.2| + |h (S.B p.1 p.2)| * |S.parDeriv S.B p.1 p.2| := by rw [abs_mul]
        _ ≤ K2 + M * K3 := by gcongr; exact hh_bdd _
    exact mul_le_mul h1 h4 (abs_nonneg _) hK1nn
  have hf2_bdd : ∃ K, ∀ p ∈ torusBox, |f2 p| ≤ K := by
    set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hpre_c : Continuous (fun p : ℝ × ℝ => Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2))) :=
      Real.continuous_sqrt.comp ((continuous_kappa2_xi_t S).div
        (continuous_const.mul (S.B_smooth.continuous.pow 2))
        (fun p => mul_ne_zero (ne_of_gt hZpos) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))))
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpre_c.continuousOn with ⟨K1, hK1⟩
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hhc_cont.comp S.B_smooth.continuous).continuousOn with ⟨Kc, hKc⟩
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (isSmooth2D_parDeriv S S.B_smooth).continuous.continuousOn with ⟨K3, hK3⟩
    have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hh_bdd 0)
    have hK1nn : 0 ≤ K1 := le_trans (abs_nonneg _) (by simpa using hK1 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
    have hKcnn : 0 ≤ Kc := le_trans (abs_nonneg _) (by simpa using hKc (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
    have hK3nn : 0 ≤ K3 := le_trans (abs_nonneg _) (by simpa using hK3 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
    refine ⟨K1 * ((M + Kc) * K3), fun p hp => ?_⟩
    have hpK : p ∈ Kbox := ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    simp only [f2, abs_mul]
    have h1 : |Real.sqrt (kappa2 (S.xi_t p.1 p.2) / (S.Z * (S.B p.1 p.2) ^ 2))| ≤ K1 := by
      simpa only [Real.norm_eq_abs] using hK1 p hpK
    have h2 : |hc (S.B p.1 p.2)| ≤ Kc := by simpa only [Real.norm_eq_abs, Function.comp_def] using hKc p hpK
    have h3 : |S.parDeriv S.B p.1 p.2| ≤ K3 := by simpa only [Real.norm_eq_abs] using hK3 p hpK
    have h4 : |h (S.B p.1 p.2) - hc (S.B p.1 p.2)| ≤ M + Kc :=
      le_trans (abs_sub _ _) (add_le_add (hh_bdd _) h2)
    have h5 : |h (S.B p.1 p.2) - hc (S.B p.1 p.2)| * |S.parDeriv S.B p.1 p.2| ≤ (M + Kc) * K3 :=
      mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
    exact mul_le_mul h1 h5 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK1nn
  have hf1_meas : Measurable f1 := by
    have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
      unfold BoozerSurface.gamma
      exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
        (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
        (continuous_const.mul S.B_smooth.continuous)
        (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
    exact (Real.continuous_sqrt.comp ((continuous_kappa2_xi_t S).div
      (continuous_const.mul (S.B_smooth.continuous.pow 2))
      (fun p => mul_ne_zero (ne_of_gt hZpos) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))))).measurable.mul
      (hγ_c.measurable.sub ((hh_meas.comp S.B_smooth.continuous.measurable).mul
        (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable))
  have hf2_meas : Measurable f2 :=
    (Real.continuous_sqrt.comp ((continuous_kappa2_xi_t S).div
      (continuous_const.mul (S.B_smooth.continuous.pow 2))
      (fun p => mul_ne_zero (ne_of_gt hZpos) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))))).measurable.mul
      (((hh_meas.comp S.B_smooth.continuous.measurable).sub
        (hhc_cont.comp S.B_smooth.continuous).measurable).mul
        (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable)
  rcases hf1_bdd with ⟨Kf1, hKf1⟩
  rcases hf2_bdd with ⟨Kf2, hKf2⟩
  have hf1_int2 : MeasureTheory.Integrable (fun p => (f1 p) ^ 2) (MeasureTheory.volume.restrict torusBox) := by
    refine MeasureTheory.Integrable.of_bound (hf1_meas.pow_const 2).aestronglyMeasurable (Kf1 ^ 2) ?_
    unfold torusBox
    rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKf1 p hp) 2
  have hf2_int2 : MeasureTheory.Integrable (fun p => (f2 p) ^ 2) (MeasureTheory.volume.restrict torusBox) := by
    refine MeasureTheory.Integrable.of_bound (hf2_meas.pow_const 2).aestronglyMeasurable (Kf2 ^ 2) ?_
    unfold torusBox
    rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKf2 p hp) 2
  have hf12_int : MeasureTheory.Integrable (fun p => f1 p * f2 p) (MeasureTheory.volume.restrict torusBox) := by
    refine MeasureTheory.Integrable.of_bound (hf1_meas.mul hf2_meas).aestronglyMeasurable (Kf1 * Kf2) ?_
    unfold torusBox
    rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKf1 p hp) (hKf2 p hp) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hKf1 (Real.pi, Real.pi) ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
          ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩))
  have hsum_int : MeasureTheory.Integrable (fun p => (f1 p + f2 p) ^ 2) (MeasureTheory.volume.restrict torusBox) := by
    have hrew : (fun p => (f1 p + f2 p) ^ 2) = fun p => (f1 p) ^ 2 + 2 * (f1 p * f2 p) + (f2 p) ^ 2 := by
      ext p; ring
    rw [hrew]; exact (hf1_int2.add (hf12_int.const_mul 2)).add hf2_int2
  -- Evaluate J[h], J[hc], and Cauchy–Schwarz ∫ f1 f2 ≤ √(∫ f1²) √(∫ f2²):
  have hJ_box : Jval = ∫ p in torusBox, (f1 p) ^ 2 := by
    have h1 := hfsa_eq_box (fun θ ζ => kappa2 (S.xi_t θ ζ) *
      (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2)
      (by simpa only [← hf1_sq] using hf1_int2)
    simpa only [← hf1_sq] using h1
  have hJc_box : S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
      (S.gamma θ ζ - hc (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) =
      ∫ p in torusBox, (f1 p + f2 p) ^ 2 := by
    have h1 := hfsa_eq_box (fun θ ζ => kappa2 (S.xi_t θ ζ) *
      (S.gamma θ ζ - hc (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2)
      (by simpa only [← hsum_sq] using hsum_int)
    simpa only [← hsum_sq] using h1
  have hcs_cross : ∫ p in torusBox, f1 p * f2 p ≤
      Real.sqrt (∫ p in torusBox, (f1 p) ^ 2) * Real.sqrt (∫ p in torusBox, (f2 p) ^ 2) := by
    set A := ∫ p in torusBox, (f1 p) ^ 2
    set B := ∫ p in torusBox, f1 p * f2 p
    set C := ∫ p in torusBox, (f2 p) ^ 2
    have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
      (fun p _ => sq_nonneg _)
    have hC_nn : 0 ≤ C := MeasureTheory.setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
      (fun p _ => sq_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
      intro t
      have hcomb : t ^ 2 * A + 2 * t * B + C =
          ∫ p in torusBox, (t * f1 p + f2 p) ^ 2 := by
        have hfun : (fun p => (t * f1 p + f2 p) ^ 2) =
            fun p => t ^ 2 * (f1 p) ^ 2 + 2 * t * (f1 p * f2 p) + (f2 p) ^ 2 := by ext p; ring
        have hadd1 := MeasureTheory.integral_add (hf1_int2.const_mul (t ^ 2)) (hf12_int.const_mul (2 * t))
        have hadd2 := MeasureTheory.integral_add ((hf1_int2.const_mul (t ^ 2)).add (hf12_int.const_mul (2 * t))) hf2_int2
        simp only [Pi.add_apply] at hadd1 hadd2
        rw [hfun, hadd2, hadd1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hcomb]
      exact MeasureTheory.setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) (fun p _ => sq_nonneg _)
    have hB2_le : B ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · by_contra hgt; push Not at hgt; rw [hA0, zero_mul] at hgt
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
    have hsqrt := Real.sqrt_le_sqrt hB2_le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA_nn] at hsqrt
    exact le_trans (le_abs_self B) hsqrt
  have hJc_le : S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) *
      (S.gamma θ ζ - hc (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) ≤ Jval + ε := by
    rw [hJc_box]
    have hfun : (fun p => (f1 p + f2 p) ^ 2) = fun p => (f1 p) ^ 2 + 2 * (f1 p * f2 p) + (f2 p) ^ 2 := by
      ext p; ring
    have hadd1 := MeasureTheory.integral_add hf1_int2 (hf12_int.const_mul 2)
    have hadd2 := MeasureTheory.integral_add (hf1_int2.add (hf12_int.const_mul 2)) hf2_int2
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hfun, hadd2, hadd1, MeasureTheory.integral_const_mul]
    have hf2_le : ∫ p in torusBox, (f2 p) ^ 2 ≤ η ^ 2 := by
      simpa only [hf2_sq] using hdiff_int
    have hsqrt_f2 : Real.sqrt (∫ p in torusBox, (f2 p) ^ 2) ≤ η := by
      calc Real.sqrt (∫ p in torusBox, (f2 p) ^ 2) ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hf2_le
        _ = η := Real.sqrt_sq (le_of_lt hη_pos)
    have hcross_le : ∫ p in torusBox, f1 p * f2 p ≤ Real.sqrt Jval * η := by
      calc ∫ p in torusBox, f1 p * f2 p
          ≤ Real.sqrt (∫ p in torusBox, (f1 p) ^ 2) * Real.sqrt (∫ p in torusBox, (f2 p) ^ 2) := hcs_cross
        _ = Real.sqrt Jval * Real.sqrt (∫ p in torusBox, (f2 p) ^ 2) := by rw [← hJ_box]
        _ ≤ Real.sqrt Jval * η := mul_le_mul_of_nonneg_left hsqrt_f2 (Real.sqrt_nonneg _)
    linarith [hJ_box, hcross_le, hf2_le, hη_quad]
  exact le_trans (hcont hc hhc_cont) hJc_le

end ContinuousDensityForLaw3

section TwoHarmonicSharpness

/-- Exact radial-drive pairing `⟨⟨w_+, σ_1⟩⟩` of the Law 3(ii) cell trial function `w_+ = s_j (λ - λ_*)_+`. -/
noncomputable def twoHarmonicCellNum (ε δ ι : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) : ℝ :=
  twoHarmonicCellNumS (twoHarmonicSurface ε δ ι N hδ hδε hε) ε δ ι N

/-- Exact collisional dissipation norm `‖(L^+)^{1/2} w_+‖²` of the Law 3(ii) cell trial function `w_+`. -/
noncomputable def twoHarmonicCellDen (ε δ ι : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) : ℝ :=
  twoHarmonicCellDenS (twoHarmonicSurface ε δ ι N hδ hδε hε) ε δ ι N

lemma twoHarmonic_B_bounds {ε δ ι : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) (θ ζ : ℝ) :
    1 - ε - δ ≤ (twoHarmonicSurface ε δ ι N hδ hδε hε).B θ ζ ∧
    (twoHarmonicSurface ε δ ι N hδ hδε hε).B θ ζ ≤ 1 + ε + δ := by
  have h1 := Real.cos_le_one ((N : ℝ) * ζ)
  have h2 := Real.neg_one_le_cos ((N : ℝ) * ζ)
  have h3 := Real.cos_le_one θ
  have h4 := Real.neg_one_le_cos θ
  simp only [twoHarmonicSurface, B_twoHarmonic]
  constructor <;> nlinarith

lemma twoHarmonic_Bmax {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) :
    (twoHarmonicSurface ε δ ι N hδ hδε hε).Bmax = 1 + ε + δ := by
  set S := twoHarmonicSurface ε δ ι N hδ hδε hε
  unfold BoozerSurface.Bmax
  apply le_antisymm
  · refine csSup_le ⟨S.B 0 0, (0, 0), rfl⟩ ?_
    rintro _ ⟨⟨θ, ζ⟩, rfl⟩
    exact (twoHarmonic_B_bounds hδ hδε hε θ ζ).2
  · have hbdd : BddAbove (Set.range fun p : ℝ × ℝ => S.B p.1 p.2) :=
      ⟨1 + ε + δ, by rintro _ ⟨⟨θ, ζ⟩, rfl⟩; exact (twoHarmonic_B_bounds hδ hδε hε θ ζ).2⟩
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : S.B Real.pi (Real.pi / (N : ℝ)) = 1 + ε + δ := by
      simp only [S, twoHarmonicSurface, B_twoHarmonic]
      rw [mul_div_cancel₀ _ hNne, Real.cos_pi]
      ring
    rw [← hval]
    exact le_csSup hbdd ⟨(Real.pi, Real.pi / (N : ℝ)), rfl⟩

lemma twoHarmonic_gamma {ε δ ι : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) (θ ζ : ℝ) :
    (twoHarmonicSurface ε δ ι N hδ hδε hε).gamma θ ζ =
      δ * Real.sin θ / (twoHarmonicSurface ε δ ι N hδ hδε hε).B θ ζ := by
  set S := twoHarmonicSurface ε δ ι N hδ hδε hε
  have hdθ : dθ S.B θ ζ = δ * Real.sin θ := by
    unfold dθ
    have h : HasDerivAt (fun t : ℝ => 1 - ε * Real.cos ((N : ℝ) * ζ) - δ * Real.cos t)
        (0 - δ * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ _).sub ((Real.hasDerivAt_cos θ).const_mul δ)
    have heq : (fun t : ℝ => S.B t ζ) = fun t : ℝ => 1 - ε * Real.cos ((N : ℝ) * ζ) - δ * Real.cos t := rfl
    rw [heq, h.deriv]; ring
  have hCB : S.C_B = 1 := by simp [S, twoHarmonicSurface, BoozerSurface.C_B]
  unfold BoozerSurface.gamma
  rw [hdθ, hCB]
  change (1 * (δ * Real.sin θ) - 0 * dζ S.B θ ζ) / (1 * S.B θ ζ) = _
  ring

lemma twoHarmonic_Z_bounds {ε δ ι : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) :
    4 * Real.pi ^ 2 / (1 + ε + δ) ^ 2 ≤ (twoHarmonicSurface ε δ ι N hδ hδε hε).Z ∧
    (twoHarmonicSurface ε δ ι N hδ hδε hε).Z ≤ 4 * Real.pi ^ 2 / (1 - ε - δ) ^ 2 := by
  set S := twoHarmonicSurface ε δ ι N hδ hδε hε
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hlo : 0 < 1 - ε - δ := by linarith
  have hhi : 0 < 1 + ε + δ := by linarith
  have hcont : Continuous (fun p : ℝ × ℝ => (S.B p.1 p.2)⁻¹ ^ 2) :=
    (S.B_smooth.continuous.inv₀ fun p => ne_of_gt (S.B_pos p.1 p.2)).pow 2
  have hpt : ∀ θ ζ : ℝ,
      (1 + ε + δ)⁻¹ ^ 2 ≤ (S.B θ ζ)⁻¹ ^ 2 ∧ (S.B θ ζ)⁻¹ ^ 2 ≤ (1 - ε - δ)⁻¹ ^ 2 := by
    intro θ ζ
    have hb := twoHarmonic_B_bounds (ι := ι) (N := N) hδ hδε hε θ ζ
    constructor
    · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (S.B_pos θ ζ) hb.2) 2
    · exact pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (S.B_pos θ ζ))) (inv_anti₀ hlo hb.1) 2
  constructor
  · unfold BoozerSurface.Z torusIntegral
    have hinner : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (2 * Real.pi) * (1 + ε + δ)⁻¹ ^ 2 ≤ ∫ ζ in (0 : ℝ)..(2 * Real.pi), (S.B θ ζ)⁻¹ ^ 2 := fun θ _ => by
      have hle := intervalIntegral.integral_mono_on h2pi (intervalIntegrable_const (μ := MeasureTheory.volume))
        ((hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (fun ζ _ => (hpt θ ζ).1)
      simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
    have houter := intervalIntegral.integral_mono_on h2pi (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 (2 * Real.pi)).intervalIntegrable _ _)
      hinner
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at houter
    rw [inv_pow] at houter
    have hrew : 2 * Real.pi * (2 * Real.pi * ((1 + ε + δ) ^ 2)⁻¹) = 4 * Real.pi ^ 2 / (1 + ε + δ) ^ 2 := by ring
    linarith
  · unfold BoozerSurface.Z torusIntegral
    have hinner : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫ ζ in (0 : ℝ)..(2 * Real.pi), (S.B θ ζ)⁻¹ ^ 2 ≤ (2 * Real.pi) * (1 - ε - δ)⁻¹ ^ 2 := fun θ _ => by
      have hle := intervalIntegral.integral_mono_on h2pi
        ((hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun ζ _ => (hpt θ ζ).2)
      simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
    have houter := intervalIntegral.integral_mono_on h2pi
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 (2 * Real.pi)).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hinner
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at houter
    rw [inv_pow] at houter
    have hrew : 2 * Real.pi * (2 * Real.pi * ((1 - ε - δ) ^ 2)⁻¹) = 4 * Real.pi ^ 2 / (1 - ε - δ) ^ 2 := by ring
    linarith

/-- **Law 3(ii) Quantitative Upper Bound:**
For `0 < δ < ε ≤ 1 / 16` and `N ≥ 1`,
`law3ContourInf S ≤ law3TwoTermInf S ≤ ⟨κ_2(ξ_t) γ²⟩_ψ ≤ (2√2 / (9π)) δ² ε^(3/2) (1 + 200 (ε + δ/ε))`. -/
theorem law3_twoHarmonic_upper_bound {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 16) :
    let hε4 : ε < 1 / 4 := by linarith
    let S := twoHarmonicSurface ε δ ι N hδ hδε hε4
    law3ContourInf S ≤ law3TwoTermInf S ∧
    law3TwoTermInf S ≤ S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2) ∧
    S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2) ≤
      (2 * Real.sqrt 2 / (9 * Real.pi)) * δ ^ 2 * ε ^ (3 / 2 : ℝ) * (1 + 200 * (ε + δ / ε)) := by
  intro hε4 S
  have hεpos : 0 < ε := lt_trans hδ hδε
  have hle1 := (law3_contourInf_le_twoTermInf S).2
  have hle2 : law3TwoTermInf S ≤ S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2) := by
    unfold law3TwoTermInf
    refine csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact fsa_nonneg S (fun θ ζ =>
      mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))⟩ ?_
    refine ⟨0, ?_⟩
    congr 1; ext θ ζ; ring
  refine ⟨hle1, hle2, ?_⟩
  have hBmax := twoHarmonic_Bmax (ι := ι) hN hδ hδε hε4
  have hZlo := (twoHarmonic_Z_bounds (ι := ι) (N := N) hδ hδε hε4).1
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Pointwise bound on κ_2(ξ_t):
  have hκ_pt : ∀ θ ζ : ℝ,
      kappa2 (S.xi_t θ ζ) ≤
        (1 / 6 : ℝ) * ((2 * ε) ^ (3 / 2 : ℝ)) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 +
        Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ) := by
    intro θ ζ
    have hxi_sq : (S.xi_t θ ζ) ^ 2 =
        (ε * (1 + Real.cos ((N : ℝ) * ζ)) + δ * (1 + Real.cos θ)) / (1 + ε + δ) := by
      unfold BoozerSurface.xi_t
      rw [hBmax]
      have hB_le : S.B θ ζ ≤ 1 + ε + δ := (twoHarmonic_B_bounds hδ hδε hε4 θ ζ).2
      have hden : 0 < 1 + ε + δ := by linarith
      have hnn : 0 ≤ 1 - S.B θ ζ / (1 + ε + δ) := by
        rw [sub_nonneg, div_le_one hden]; exact hB_le
      rw [Real.sq_sqrt hnn]
      simp only [S, twoHarmonicSurface, B_twoHarmonic]
      field_simp [ne_of_gt hden]; ring
    set a : ℝ := ε * (1 + Real.cos ((N : ℝ) * ζ)) / (1 + ε + δ)
    set b : ℝ := δ * (1 + Real.cos θ) / (1 + ε + δ)
    have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg (le_of_lt hεpos) (by linarith [Real.neg_one_le_cos ((N : ℝ) * ζ)])) (by linarith)
    have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg (le_of_lt hδ) (by linarith [Real.neg_one_le_cos θ])) (by linarith)
    have hab_eq : (S.xi_t θ ζ) ^ 2 = a + b := by rw [hxi_sq]; simp only [a, b]; ring
    have ha_le : a ≤ 2 * ε := by
      simp only [a]; rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.cos_le_one ((N : ℝ) * ζ)]
    have hb_le : b ≤ 2 * δ := by
      simp only [b]; rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.cos_le_one θ]
    have hxi_le4ε : (S.xi_t θ ζ) ^ 2 ≤ 4 * ε := by linarith
    have hxi_le_half : S.xi_t θ ζ ≤ 1 / 2 := by
      have h1 : (S.xi_t θ ζ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (xi_t_bounds S θ ζ).1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
    have hκ_ub := (kappa2_asymptotic_bounds (xi_t_bounds S θ ζ).1 hxi_le_half).2
    -- Bound ξ_t³ ≤ a^(3/2) + (3/2) ξ_t b:
    have hxi_le_2s : S.xi_t θ ζ ≤ 2 * Real.sqrt ε := by
      have h := Real.sqrt_le_sqrt hxi_le4ε
      rw [Real.sqrt_sq (xi_t_bounds S θ ζ).1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by norm_num] at h
      exact h
    have hcube := cube_sub_le_three_halves (u := Real.sqrt a) (v := S.xi_t θ ζ) (Real.sqrt_nonneg a)
      (by
        have h := Real.sqrt_le_sqrt (show a ≤ (S.xi_t θ ζ) ^ 2 by linarith)
        rwa [Real.sqrt_sq (xi_t_bounds S θ ζ).1] at h)
    rw [Real.sq_sqrt ha_nn, hab_eq] at hcube
    have ha_half : a = (2 * ε / (1 + ε + δ)) * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 := by
      simp only [a]
      have hcos2 : 1 + Real.cos ((N : ℝ) * ζ) = 2 * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 := by
        have h := Real.cos_two_mul ((N : ℝ) * ζ / 2)
        have harg : 2 * ((N : ℝ) * ζ / 2) = (N : ℝ) * ζ := by ring
        rw [harg] at h; linarith
      rw [hcos2]; ring
    have ha_sqrt_cube : (Real.sqrt a) ^ 3 ≤ (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 := by
      have ha_le2 : a ≤ 2 * ε * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 := by
        rw [ha_half]
        have hdiv : 2 * ε / (1 + ε + δ) ≤ 2 * ε := div_le_self (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      have hsq_le : Real.sqrt a ≤ Real.sqrt (2 * ε) * |Real.cos ((N : ℝ) * ζ / 2)| := by
        calc Real.sqrt a ≤ Real.sqrt (2 * ε * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2) := Real.sqrt_le_sqrt ha_le2
          _ = Real.sqrt (2 * ε) * Real.sqrt ((Real.cos ((N : ℝ) * ζ / 2)) ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 * ε) * |Real.cos ((N : ℝ) * ζ / 2)| := by rw [Real.sqrt_sq_eq_abs]
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg a) hsq_le 3
      rw [mul_pow] at hpow
      have hrpow : (Real.sqrt (2 * ε)) ^ 3 = (2 * ε) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [hrpow] at hpow
    have hxi5 : (S.xi_t θ ζ) ^ 5 ≤ 32 * ε ^ (5 / 2 : ℝ) := by
      have hpow := pow_le_pow_left₀ (xi_t_bounds S θ ζ).1 hxi_le_2s 5
      rw [mul_pow] at hpow
      have hrpow : (Real.sqrt ε) ^ 5 = ε ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hεpos)]
        norm_num
      rw [hrpow] at hpow
      norm_num at hpow ⊢; exact hpow
    have hxi_b : (3 / 2 : ℝ) * S.xi_t θ ζ * (a + b - a) ≤ 6 * Real.sqrt ε * δ := by
      have hsub : a + b - a = b := by ring
      rw [hsub]
      nlinarith [Real.sqrt_nonneg ε]
    linarith [hκ_ub, hcube, ha_sqrt_cube, hxi5, hxi_b]
  -- Pointwise bound on κ_2(ξ_t) γ² / B²:
  set M_pt : ℝ → ℝ → ℝ := fun θ ζ =>
    ((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 +
      Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (δ ^ 2 * (Real.sin θ) ^ 2) / (1 - 2 * ε) ^ 4
  have hM_pt_ge : ∀ θ ζ : ℝ,
      kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 / (S.B θ ζ) ^ 2 ≤ M_pt θ ζ := by
    intro θ ζ
    rw [twoHarmonic_gamma hδ hδε hε4 θ ζ]
    have hB_ge : 1 - 2 * ε ≤ S.B θ ζ := by linarith [(twoHarmonic_B_bounds (ι := ι) (N := N) hδ hδε hε4 θ ζ).1]
    have h1m2 : 0 < 1 - 2 * ε := by linarith
    have hB4 : (1 - 2 * ε) ^ 4 ≤ (S.B θ ζ) ^ 4 := pow_le_pow_left₀ (le_of_lt h1m2) hB_ge 4
    have hrew : kappa2 (S.xi_t θ ζ) * (δ * Real.sin θ / S.B θ ζ) ^ 2 / (S.B θ ζ) ^ 2 =
        kappa2 (S.xi_t θ ζ) * (δ ^ 2 * (Real.sin θ) ^ 2) / (S.B θ ζ) ^ 4 := by
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      field_simp [hBne]
    rw [hrew]
    refine div_le_div₀ ?_ ?_ (pow_pos h1m2 4) hB4
    · exact mul_nonneg (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_right (hκ_pt θ ζ) (by positivity)
  -- Integrate M_pt over torusIntegral:
  have hM_int : torusIntegral M_pt =
      (((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) +
        (Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (2 * Real.pi)) * (δ ^ 2 * Real.pi)) /
        (1 - 2 * ε) ^ 4 := by
    unfold torusIntegral M_pt
    have hinner : ∀ θ : ℝ,
        ∫ ζ in (0 : ℝ)..(2 * Real.pi),
          ((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 +
            Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (δ ^ 2 * (Real.sin θ) ^ 2) / (1 - 2 * ε) ^ 4 =
          (((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) +
            (Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (2 * Real.pi)) *
            (δ ^ 2 * (Real.sin θ) ^ 2)) / (1 - 2 * ε) ^ 4 := by
      intro θ
      have hfactor : ∀ ζ,
          ((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 +
            Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (δ ^ 2 * (Real.sin θ) ^ 2) / (1 - 2 * ε) ^ 4 =
          (δ ^ 2 * (Real.sin θ) ^ 2 / (1 - 2 * ε) ^ 4) *
            ((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 +
              (Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ))) := fun ζ => by ring
      simp_rw [hfactor]
      rw [intervalIntegral.integral_const_mul]
      have hcont1 : IntervalIntegrable
          (fun ζ : ℝ => (1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).abs.pow 3)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hcont1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_abs_cos_N_half_cube hN,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner]
    have hfactor2 : ∀ θ,
        (((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) +
          (Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (2 * Real.pi)) *
          (δ ^ 2 * (Real.sin θ) ^ 2)) / (1 - 2 * ε) ^ 4 =
        ((((1 / 6 : ℝ) * (2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) +
          (Real.sqrt ε * δ + (32 / 3 : ℝ) * ε ^ (5 / 2 : ℝ)) * (2 * Real.pi)) * δ ^ 2) /
          (1 - 2 * ε) ^ 4) * (Real.sin θ) ^ 2 := fun θ => by ring
    simp_rw [hfactor2]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]
    ring
  -- Monotonicity of torusIntegral and Z⁻¹ ≤ (1 + 2ε)² / (4π²):
  have htorus_le : torusIntegral (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 / (S.B θ ζ) ^ 2) ≤
      torusIntegral M_pt := by
    have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
      unfold BoozerSurface.gamma
      exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
        (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
        (continuous_const.mul S.B_smooth.continuous)
        (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
    have hf_c : Continuous (fun p : ℝ × ℝ => kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2 / (S.B p.1 p.2) ^ 2) :=
      ((continuous_kappa2_xi_t S).mul (hγ_c.pow 2)).div (S.B_smooth.continuous.pow 2)
        (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
    have hM_c : Continuous (fun p : ℝ × ℝ => M_pt p.1 p.2) :=
      ((((continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_snd).div_const 2)).abs.pow 3)).add
        continuous_const).add continuous_const).mul
        (continuous_const.mul ((Real.continuous_sin.comp continuous_fst).pow 2))).div_const _
    unfold torusIntegral
    refine intervalIntegral.integral_mono_on h2pi
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_c 0 (2 * Real.pi)).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hM_c 0 (2 * Real.pi)).intervalIntegrable _ _)
      fun θ _ => intervalIntegral.integral_mono_on h2pi
        ((hf_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hM_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        fun ζ _ => hM_pt_ge θ ζ
  have hZinv : S.Z⁻¹ ≤ (1 + 2 * ε) ^ 2 / (4 * Real.pi ^ 2) := by
    have h1 : 4 * Real.pi ^ 2 / (1 + 2 * ε) ^ 2 ≤ S.Z := by
      refine le_trans ?_ hZlo
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hinv := inv_anti₀ (by positivity : 0 < 4 * Real.pi ^ 2 / (1 + 2 * ε) ^ 2) h1
    rwa [inv_div] at hinv
  have hfsa_le : S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2) ≤
      ((1 + 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) * torusIntegral M_pt := by
    unfold BoozerSurface.fsa
    have hnn : 0 ≤ torusIntegral (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 / (S.B θ ζ) ^ 2) := by
      have h := fsa_nonneg S (f := fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
        (fun θ ζ => mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))
      unfold BoozerSurface.fsa at h
      exact nonneg_of_mul_nonneg_right h (inv_pos.mpr (Z_pos S))
    exact mul_le_mul hZinv htorus_le hnn (by positivity)
  refine le_trans hfsa_le ?_
  rw [hM_int]
  -- Pure algebra comparing the explicit rational expression with (2√2/(9π)) δ² ε^(3/2) (1 + 200(ε + δ/ε))!
  have h2ε : (2 * ε) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hεpos)]
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h23]
  have hε52 : ε ^ (5 / 2 : ℝ) = ε * ε ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hεpos, Real.rpow_one]
  have hsε : Real.sqrt ε * δ = (δ / ε) * ε ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have h32 : ε ^ (3 / 2 : ℝ) = ε * ε ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hεpos, Real.rpow_one]
    rw [h32]; field_simp [ne_of_gt hεpos]
  rw [h2ε, hε52, hsε]
  set E32 : ℝ := δ ^ 2 * ε ^ (3 / 2 : ℝ)
  have hE32_pos : 0 < E32 := mul_pos (pow_pos hδ 2) (Real.rpow_pos_of_pos hεpos _)
  have h1m2 : 0 < 1 - 2 * ε := by linarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt : Real.sqrt 2 < (1.5 : ℝ) := by
    rw [show (1.5 : ℝ) = Real.sqrt (1.5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac_le : (1 + 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4 ≤ 1 + 24 * ε := by
    rw [div_le_iff₀ (pow_pos h1m2 4)]
    -- (1 + 2ε)² ≤ (1 + 24ε)(1 - 2ε)⁴ for 0 ≤ ε ≤ 1/16!
    nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
  have hmain_eq : ((1 + 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
      ((((1 / 6 : ℝ) * (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ)) * (8 / 3 : ℝ) +
        ((δ / ε) * ε ^ (3 / 2 : ℝ) + (32 / 3 : ℝ) * (ε * ε ^ (3 / 2 : ℝ))) * (2 * Real.pi)) *
        (δ ^ 2 * Real.pi)) / (1 - 2 * ε) ^ 4) =
      ((1 + 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4) *
        (2 * Real.sqrt 2 / (9 * Real.pi) + (1 / 2 : ℝ) * (δ / ε) + (16 / 3 : ℝ) * ε) * E32 := by
    simp only [E32]
    field_simp [Real.pi_ne_zero, ne_of_gt h1m2]
    ring
  rw [hmain_eq]
  have hinner_le : 2 * Real.sqrt 2 / (9 * Real.pi) + (1 / 2 : ℝ) * (δ / ε) + (16 / 3 : ℝ) * ε ≤
      (2 * Real.sqrt 2 / (9 * Real.pi)) * (1 + 60 * ε + 6 * (δ / ε)) := by
    have h1 : (1 / 2 : ℝ) ≤ (2 * Real.sqrt 2 / (9 * Real.pi)) * 6 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 9 * Real.pi)]
      nlinarith
    have h2 : (16 / 3 : ℝ) ≤ (2 * Real.sqrt 2 / (9 * Real.pi)) * 60 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 9 * Real.pi)]
      nlinarith
    have hδε_pos : 0 < δ / ε := div_pos hδ hεpos
    nlinarith
  have hprod_le : ((1 + 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4) *
      (2 * Real.sqrt 2 / (9 * Real.pi) + (1 / 2 : ℝ) * (δ / ε) + (16 / 3 : ℝ) * ε) ≤
      (2 * Real.sqrt 2 / (9 * Real.pi)) * (1 + 200 * (ε + δ / ε)) := by
    have h1 := mul_le_mul hfac_le hinner_le (by positivity) (by positivity)
    refine le_trans h1 ?_
    have hδε_pos : 0 < δ / ε := div_pos hδ hεpos
    have hδε_lt1 : δ / ε < 1 := (div_lt_one hεpos).mpr hδε
    have hcoeff : (1 + 24 * ε) * (1 + 60 * ε + 6 * (δ / ε)) ≤ 1 + 200 * (ε + δ / ε) := by
      nlinarith
    have hpos : 0 < 2 * Real.sqrt 2 / (9 * Real.pi) := by positivity
    calc (1 + 24 * ε) * ((2 * Real.sqrt 2 / (9 * Real.pi)) * (1 + 60 * ε + 6 * (δ / ε)))
        = (2 * Real.sqrt 2 / (9 * Real.pi)) * ((1 + 24 * ε) * (1 + 60 * ε + 6 * (δ / ε))) := by ring
      _ ≤ (2 * Real.sqrt 2 / (9 * Real.pi)) * (1 + 200 * (ε + δ / ε)) :=
          mul_le_mul_of_nonneg_left hcoeff (le_of_lt hpos)
  calc ((1 + 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4) *
        (2 * Real.sqrt 2 / (9 * Real.pi) + (1 / 2 : ℝ) * (δ / ε) + (16 / 3 : ℝ) * ε) * E32
      ≤ ((2 * Real.sqrt 2 / (9 * Real.pi)) * (1 + 200 * (ε + δ / ε))) * E32 :=
        mul_le_mul_of_nonneg_right hprod_le (le_of_lt hE32_pos)
    _ = (2 * Real.sqrt 2 / (9 * Real.pi)) * δ ^ 2 * ε ^ (3 / 2 : ℝ) * (1 + 200 * (ε + δ / ε)) := by
        simp only [E32]; ring

/-- **Law 3(ii) Cell Trial Gauge Invariance & Hardy Lower Bound:**
For every `0 < δ < ε < 1/4` and `N ≥ 1`, the cell trial Rayleigh quotient satisfies
`twoHarmonicCellNum² / twoHarmonicCellDen ≤ law3ContourInf S`! -/
theorem twoHarmonic_cell_le_contourInf {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) :
    let S := twoHarmonicSurface ε δ ι N hδ hδε hε
    0 < twoHarmonicCellDen ε δ ι N hδ hδε hε →
    (twoHarmonicCellNum ε δ ι N hδ hδε hε) ^ 2 / twoHarmonicCellDen ε δ ι N hδ hδε hε ≤
      law3ContourInf S := by
  intro S hDen_pos
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hBstar_pos : 0 < 1 + ε - δ := by linarith
  have hBmax := twoHarmonic_Bmax (ι := ι) hN hδ hδε hε
  -- By continuous density, it suffices to bound every continuous h : ℝ → ℝ!
  refine law3ContourInf_le_of_continuous_lower S _ fun h hh_cont => ?_
  -- Step 1: Show the gauge term vanishes:
  -- S.fsa (fun θ ζ => sCell ι N θ ζ * (h (S.B θ ζ) * S.parDeriv S.B θ ζ) * F_xi (S.B θ ζ)) = 0!
  set F : ℝ → ℝ := fun b =>
    let x := Real.sqrt (max 0 (1 - (1 + ε - δ)⁻¹ * b))
    x ^ 3 / (3 * max b S.Bmin) * (1 + x ^ 2 / 5)
  have hBmin_pos := (Bmin_pos_and_le S).1
  have hF_cont : Continuous F := by
    have hx_c : Continuous (fun b : ℝ => Real.sqrt (max 0 (1 - (1 + ε - δ)⁻¹ * b))) :=
      Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)))
    refine Continuous.mul (Continuous.div (hx_c.pow 3) (continuous_const.mul (continuous_id.max continuous_const))
      (fun b => mul_ne_zero (by norm_num) (ne_of_gt (lt_of_lt_of_le hBmin_pos (le_max_right b S.Bmin)))))
      (continuous_const.add ((hx_c.pow 2).div_const 5))
  have hF_zero : ∀ b : ℝ, 1 + ε - δ ≤ b → F b = 0 := by
    intro b hb
    have hle : 1 - (1 + ε - δ)⁻¹ * b ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hBstar_pos))
      rw [inv_mul_cancel₀ (ne_of_gt hBstar_pos)] at h1; linarith
    simp [F, max_eq_left hle]
  have hF_eq : ∀ θ ζ : ℝ,
      F (S.B θ ζ) = (xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5) := by
    intro θ ζ
    simp only [F, xiStar, max_eq_left ((Bmin_pos_and_le S).2.1 θ ζ)]; rfl
  set K : ℝ → ℝ := fun b => F b * h b / max b S.Bmin
  have hK_cont : Continuous K :=
    (hF_cont.mul hh_cont).div (continuous_id.max continuous_const)
      (fun b => ne_of_gt (lt_of_lt_of_le hBmin_pos (le_max_right b S.Bmin)))
  set G : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, K t
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (K u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hK_cont.intervalIntegrable 0 u)
      (hK_cont.stronglyMeasurableAtFilter _ _) hK_cont.continuousAt
  have hG_const : ∀ u : ℝ, 1 + ε - δ ≤ u → G u = G (1 + ε - δ) := by
    intro u hu
    simp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hK_cont.intervalIntegrable 0 (1 + ε - δ)) (hK_cont.intervalIntegrable (1 + ε - δ) u)]
    have hzero : ∫ t in (1 + ε - δ)..u, K t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le hu] at ht
        simp [K, hF_zero t ht.1]
    rw [hzero, add_zero]
  -- Prove torusIntegral (fun θ ζ => sCell ι N θ ζ * h(B) * (b·∇B) * F(B) / B²) = 0 by summing over N cells!
  set gaugeF : ℝ → ℝ → ℝ := fun θ ζ =>
    sCell ι N θ ζ * (h (S.B θ ζ) * S.parDeriv S.B θ ζ) * F (S.B θ ζ) / (S.B θ ζ) ^ 2
  have hgauge_per_θ : ∀ θ ζ : ℝ, gaugeF (θ + 2 * Real.pi) ζ = gaugeF θ ζ := fun θ ζ => by
    have hs : sCell ι N (θ + 2 * Real.pi) ζ = sCell ι N θ ζ := by
      simp only [sCell]
      have harg : θ + 2 * Real.pi - ι * (ζ - zetaCenter N ζ) = (θ - ι * (ζ - zetaCenter N ζ)) + 2 * Real.pi := by ring
      rw [harg, Real.sin_add_two_pi]
    simp [gaugeF, hs, (S.B_periodic θ ζ).1, (isPeriodic2Pi_parDeriv S S.B_periodic θ ζ).1]
  have hgauge_per_ζ : ∀ θ ζ : ℝ, gaugeF θ (ζ + 2 * Real.pi) = gaugeF θ ζ := fun θ ζ => by
    have hzc : zetaCenter N (ζ + 2 * Real.pi) = zetaCenter N ζ + 2 * Real.pi := by
      simp only [zetaCenter]
      have harg : (N : ℝ) * (ζ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2 =
          ((N : ℝ) * ζ / (2 * Real.pi) + 1 / 2) + (N : ℤ) := by
        push_cast; field_simp [Real.pi_ne_zero]; ring
      rw [harg, Int.floor_add_intCast]
      push_cast; field_simp [hNne]
    have hs : sCell ι N θ (ζ + 2 * Real.pi) = sCell ι N θ ζ := by
      simp only [sCell, hzc]; congr 1; ring
    simp [gaugeF, hs, (S.B_periodic θ ζ).2, (isPeriodic2Pi_parDeriv S S.B_periodic θ ζ).2]
  -- On each open cell (ζ_j - π/N, ζ_j + π/N), zetaCenter N ζ = ζ_j = 2π j / N!
  have hzc_cell : ∀ (j : ℕ) (ζ : ℝ),
      (2 * Real.pi * (j : ℝ) - Real.pi) / (N : ℝ) < ζ →
      ζ < (2 * Real.pi * (j : ℝ) + Real.pi) / (N : ℝ) →
      zetaCenter N ζ = (j : ℝ) * (2 * Real.pi / (N : ℝ)) := by
    intro j ζ hlo hhi
    simp only [zetaCenter]
    have hfl : ⌊(N : ℝ) * ζ / (2 * Real.pi) + 1 / 2⌋ = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      have h1 := (div_lt_iff₀ hNpos).mp hlo
      have h2 := (lt_div_iff₀ hNpos).mp hhi
      constructor
      · have hdiv : (j : ℝ) - 1 / 2 < (N : ℝ) * ζ / (2 * Real.pi) := by
          rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
        linarith
      · have hdiv : (N : ℝ) * ζ / (2 * Real.pi) < (j : ℝ) + 1 / 2 := by
          rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
        linarith
    rw [hfl]; push_cast; rfl
  -- Integrate gaugeF over a single cell [ζ_j - π/N, ζ_j + π/N] and θ ∈ [0, 2π] = 0!
  have hcell_zero : ∀ j : ℕ,
      ∫ ζ in ((2 * Real.pi * (j : ℝ) - Real.pi) / (N : ℝ))..((2 * Real.pi * (j : ℝ) + Real.pi) / (N : ℝ)),
        (∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) = 0 := by
    intro j
    set a := (2 * Real.pi * (j : ℝ) - Real.pi) / (N : ℝ)
    set b := (2 * Real.pi * (j : ℝ) + Real.pi) / (N : ℝ)
    set zj := (j : ℝ) * (2 * Real.pi / (N : ℝ))
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (le_of_lt hNpos)
    -- Smooth proxy on [a, b] using constant center zj:
    set g_cell : ℝ → ℝ → ℝ := fun α ζ =>
      Real.sin α * (h (S.B (α + ι * (ζ - zj)) ζ) * S.parDeriv S.B (α + ι * (ζ - zj)) ζ) *
        F (S.B (α + ι * (ζ - zj)) ζ) / (S.B (α + ι * (ζ - zj)) ζ) ^ 2
    have hg_cont : Continuous (fun p : ℝ × ℝ => g_cell p.1 p.2) := by
      have harg : Continuous (fun p : ℝ × ℝ => (p.1 + ι * (p.2 - zj), p.2)) :=
        (continuous_fst.add (continuous_const.mul (continuous_snd.sub continuous_const))).prodMk continuous_snd
      have hBc := S.B_smooth.continuous.comp harg
      have hparc := (isSmooth2D_parDeriv S S.B_smooth).continuous.comp harg
      exact (((Real.continuous_sin.comp continuous_fst).mul ((hh_cont.comp hBc).mul hparc)).mul (hF_cont.comp hBc)).div
        (hBc.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _)))
    -- For every ζ ∈ (a, b), ∫_0^{2π} gaugeF θ ζ dθ = ∫_0^{2π} g_cell α ζ dα (by θ = α + ι(ζ - zj) + 2π-periodicity)!
    have hinner_eq : ∀ ζ ∈ Set.Ioo a b,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ = ∫ α in (0 : ℝ)..(2 * Real.pi), g_cell α ζ := by
      intro ζ hζ
      have hzc := hzc_cell j ζ hζ.1 hζ.2
      have hper_fn : Function.Periodic (fun θ => gaugeF θ ζ) (2 * Real.pi) := fun θ => hgauge_per_θ θ ζ
      have hshift := hper_fn.intervalIntegral_add_eq (ι * (ζ - zj)) 0
      rw [zero_add, add_comm (ι * (ζ - zj)) (2 * Real.pi)] at hshift
      have hcomp := intervalIntegral.integral_comp_add_right (fun θ => gaugeF θ ζ) (ι * (ζ - zj)) (a := 0) (b := 2 * Real.pi)
      rw [zero_add] at hcomp
      rw [← hshift, ← hcomp]
      congr 1; ext α
      simp only [gaugeF, g_cell, sCell, hzc]
      have harg : α + ι * (ζ - zj) - ι * (ζ - zj) = α := by ring
      rw [harg]
    have hcell_eq : ∫ ζ in a..b, (∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) =
        ∫ ζ in a..b, (∫ α in (0 : ℝ)..(2 * Real.pi), g_cell α ζ) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      have hne_b : ∀ᵐ ζ ∂MeasureTheory.volume, ζ ≠ b :=
        MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
      filter_upwards [hne_b] with ζ hζb hζmem
      exact hinner_eq ζ ⟨hζmem.1, lt_of_le_of_ne hζmem.2 hζb⟩
    rw [hcell_eq]
    -- Fubini swap on [a, b] × [0, 2π] and 1D FTC in ζ for each fixed α!
    have hswap : ∫ ζ in a..b, (∫ α in (0 : ℝ)..(2 * Real.pi), g_cell α ζ) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), (∫ ζ in a..b, g_cell α ζ) := by
      simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h2pi]
      have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ => g_cell p.2 p.1)
          ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact ((hg_cont.comp continuous_swap).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap hint
    rw [hswap]
    have hα_zero : ∀ α : ℝ, ∫ ζ in a..b, g_cell α ζ = 0 := by
      intro α
      set Bline : ℝ → ℝ := fun ζ => S.B (α + ι * (ζ - zj)) ζ
      have hBline_deriv : ∀ ζ : ℝ,
          HasDerivAt Bline ((1 / Bline ζ) * S.parDeriv S.B (α + ι * (ζ - zj)) ζ) ζ := by
        intro ζ
        have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (α + ι * (ζ - zj), ζ) :=
          (S.B_smooth.differentiable (by simp)).differentiableAt
        have hγ : HasDerivAt (fun t : ℝ => (α + ι * (t - zj), t)) (ι, 1) ζ :=
          ((hasDerivAt_const ζ α).add (((hasDerivAt_id ζ).sub_const zj).const_mul ι) |>.congr_deriv (by ring)).prodMk
            (hasDerivAt_id ζ)
        have hcomp : HasDerivAt Bline (fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (α + ι * (ζ - zj), ζ) (ι, 1)) ζ := by
          have h2 := HasFDerivAt.comp (x := ζ)
            (f := fun t : ℝ => (α + ι * (t - zj), t))
            (g := fun q : ℝ × ℝ => S.B q.1 q.2)
            hf.hasFDerivAt hγ.hasFDerivAt
          simpa [Bline, Function.comp_def] using h2.hasDerivAt
        have hlineθ : HasDerivAt (fun t : ℝ => (t, ζ)) (1, 0) (α + ι * (ζ - zj)) :=
          (hasDerivAt_id (α + ι * (ζ - zj))).prodMk (hasDerivAt_const (α + ι * (ζ - zj)) ζ)
        have hlineζ : HasDerivAt (fun z : ℝ => (α + ι * (ζ - zj), z)) (0, 1) ζ :=
          (hasDerivAt_const ζ (α + ι * (ζ - zj))).prodMk (hasDerivAt_id ζ)
        have hdθ : dθ S.B (α + ι * (ζ - zj)) ζ =
            fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (α + ι * (ζ - zj), ζ) (1, 0) := by
          simpa [dθ, Function.comp_def] using
            ((hf.hasFDerivAt.comp (α + ι * (ζ - zj)) hlineθ.hasFDerivAt).hasDerivAt).deriv
        have hdζ : dζ S.B (α + ι * (ζ - zj)) ζ =
            fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (α + ι * (ζ - zj), ζ) (0, 1) := by
          simpa [dζ, Function.comp_def] using
            ((hf.hasFDerivAt.comp ζ hlineζ.hasFDerivAt).hasDerivAt).deriv
        have hlin : (ι, (1 : ℝ)) = ι • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        have hCB : S.C_B = 1 := by simp [S, twoHarmonicSurface, BoozerSurface.C_B]
        have hrew : (1 / Bline ζ) * S.parDeriv S.B (α + ι * (ζ - zj)) ζ =
            fderiv ℝ (fun q : ℝ × ℝ => S.B q.1 q.2) (α + ι * (ζ - zj), ζ) (ι, 1) := by
          rw [hlin, map_add, map_smul, smul_eq_mul, ← hdθ, ← hdζ]
          unfold BoozerSurface.parDeriv
          rw [hCB]
          change (1 / Bline ζ) * (Bline ζ / 1 * (ι * dθ S.B (α + ι * (ζ - zj)) ζ + dζ S.B (α + ι * (ζ - zj)) ζ)) = _
          have hBne : Bline ζ ≠ 0 := ne_of_gt (S.B_pos _ _)
          field_simp [hBne]
        rw [hrew]; exact hcomp
      have hd : ∀ ζ ∈ Set.uIcc a b, HasDerivAt (fun t => Real.sin α * G (Bline t)) (g_cell α ζ) ζ := by
        intro ζ _
        have h1 : HasDerivAt (fun t => Real.sin α * G (Bline t))
            (Real.sin α * (K (Bline ζ) * ((1 / Bline ζ) * S.parDeriv S.B (α + ι * (ζ - zj)) ζ))) ζ := by
          simpa [Function.comp_def] using ((hG_deriv (Bline ζ)).comp ζ (hBline_deriv ζ)).const_mul (Real.sin α)
        refine h1.congr_deriv ?_
        simp only [Bline, g_cell, K, max_eq_left ((Bmin_pos_and_le S).2.1 _ _)]
        have hBne : S.B (α + ι * (ζ - zj)) ζ ≠ 0 := ne_of_gt (S.B_pos _ _)
        field_simp [hBne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      -- At both endpoints a and b, cos(N * a) = cos(N * b) = -1, so Bline ≥ 1 + ε - δ!
      have ha_ge : 1 + ε - δ ≤ Bline a := by
        simp only [Bline, S, twoHarmonicSurface, B_twoHarmonic, a]
        have harg : (N : ℝ) * ((2 * Real.pi * (j : ℝ) - Real.pi) / (N : ℝ)) =
            (-Real.pi) + (j : ℕ) * (2 * Real.pi) := by field_simp [hNne]; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi]
        nlinarith [Real.cos_le_one (α + ι * ((2 * Real.pi * (j : ℝ) - Real.pi) / (N : ℝ) - zj))]
      have hb_ge : 1 + ε - δ ≤ Bline b := by
        simp only [Bline, S, twoHarmonicSurface, B_twoHarmonic, b]
        have harg : (N : ℝ) * ((2 * Real.pi * (j : ℝ) + Real.pi) / (N : ℝ)) =
            Real.pi + (j : ℕ) * (2 * Real.pi) := by field_simp [hNne]; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
        nlinarith [Real.cos_le_one (α + ι * ((2 * Real.pi * (j : ℝ) + Real.pi) / (N : ℝ) - zj))]
      rw [hG_const _ ha_ge, hG_const _ hb_ge, sub_self]
    simp [hα_zero]
  -- Sum the N cells from -π/N to 2π - π/N and shift to [0, 2π] by 2π-periodicity!
  have hgauge_int_zero : S.fsa (fun θ ζ =>
      sCell ι N θ ζ * (h (S.B θ ζ) * S.parDeriv S.B θ ζ) * F (S.B θ ζ)) = 0 := by
    unfold BoozerSurface.fsa
    -- First show gaugeF is bounded measurable on ℝ² so we can Fubini-swap torusIntegral:
    have hgauge_meas : Measurable (fun p : ℝ × ℝ => gaugeF p.1 p.2) := by
      have hzc_m : Measurable (zetaCenter N) := by
        unfold zetaCenter
        exact (measurable_from_top.comp (Int.measurable_floor.comp (((measurable_const.mul measurable_id).div_const _).add_const _))).mul_const _
      have hs_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2) :=
        Real.continuous_sin.measurable.comp
          (measurable_fst.sub (measurable_const.mul (measurable_snd.sub (hzc_m.comp measurable_snd))))
      exact ((hs_m.mul ((hh_cont.comp S.B_smooth.continuous).measurable.mul
        (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable)).mul
        (hF_cont.comp S.B_smooth.continuous).measurable).div
        (S.B_smooth.continuous.measurable.pow_const 2)
    have hgauge_bdd : ∃ Kg, ∀ θ ζ, |gaugeF θ ζ| ≤ Kg := by
      set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
      have hcont_rest : Continuous (fun p : ℝ × ℝ =>
          (h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) :=
        (((hh_cont.comp S.B_smooth.continuous).mul (isSmooth2D_parDeriv S S.B_smooth).continuous).mul
          (hF_cont.comp S.B_smooth.continuous)).div (S.B_smooth.continuous.pow 2)
          (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_rest.continuousOn with ⟨Kg, hKg⟩
      refine ⟨Kg, fun θ ζ => ?_⟩
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      set m : ℤ := ⌊θ / (2 * Real.pi)⌋; set n : ℤ := ⌊ζ / (2 * Real.pi)⌋
      set q : ℝ × ℝ := (θ - (m : ℝ) * (2 * Real.pi), ζ - (n : ℝ) * (2 * Real.pi))
      have hq_mem : q ∈ Kbox := ⟨⟨by have := Int.floor_le (θ / (2 * Real.pi)); nlinarith [(le_div_iff₀ h2pi_pos).mp this],
        by have := Int.lt_floor_add_one (θ / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h2pi_pos).mp this]⟩,
        ⟨by have := Int.floor_le (ζ / (2 * Real.pi)); nlinarith [(le_div_iff₀ h2pi_pos).mp this],
        by have := Int.lt_floor_add_one (ζ / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h2pi_pos).mp this]⟩⟩
      have hB_eq : S.B θ ζ = S.B q.1 q.2 := by
        simpa [q, sub_eq_add_neg, neg_mul] using (B_periodic_int S (-m) (-n) θ ζ).symm
      have hpar_eq : S.parDeriv S.B θ ζ = S.parDeriv S.B q.1 q.2 := by
        simpa [q, sub_eq_add_neg, neg_mul] using
          (periodic2Pi_shift_int (isPeriodic2Pi_parDeriv S S.B_periodic) (-m) (-n) θ ζ).symm
      have h1 : |(h (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2) * F (S.B q.1 q.2) / (S.B q.1 q.2) ^ 2| ≤ Kg := by
        simpa only [Real.norm_eq_abs] using hKg q hq_mem
      have hKg_nn : 0 ≤ Kg := le_trans (abs_nonneg _) h1
      have hrew : gaugeF θ ζ = sCell ι N θ ζ *
          ((h (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2) * F (S.B q.1 q.2) / (S.B q.1 q.2) ^ 2) := by
        simp only [gaugeF, hB_eq, hpar_eq]; ring
      rw [hrew, abs_mul]
      calc |sCell ι N θ ζ| * |(h (S.B q.1 q.2) * S.parDeriv S.B q.1 q.2) * F (S.B q.1 q.2) / (S.B q.1 q.2) ^ 2|
          ≤ 1 * Kg := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
        _ = Kg := one_mul Kg
    rcases hgauge_bdd with ⟨Kg, hKg⟩
    have hswap : torusIntegral gaugeF =
        ∫ ζ in (0 : ℝ)..(2 * Real.pi), (∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) := by
      unfold torusIntegral
      simp_rw [intervalIntegral.integral_of_le h2pi]
      have hI : MeasureTheory.Integrable (fun p : ℝ × ℝ => gaugeF p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) :=
        MeasureTheory.Integrable.of_bound hgauge_meas.aestronglyMeasurable Kg
          (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hKg p.1 p.2)
      exact MeasureTheory.integral_integral_swap hI
    have houter_per : Function.Periodic (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) (2 * Real.pi) :=
      fun ζ => intervalIntegral.integral_congr fun θ _ => hgauge_per_ζ θ ζ
    have houter_int : ∀ c d : ℝ, IntervalIntegrable
        (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) MeasureTheory.volume c d := by
      intro c d
      have hmeas_out : Measurable (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) := by
        have : (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) =
            fun ζ => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), gaugeF θ ζ := by
          ext ζ; exact intervalIntegral.integral_of_le h2pi
        rw [this]
        exact (hgauge_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIcc c d)) :=
        ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      refine MeasureTheory.Integrable.of_bound hmeas_out.aestronglyMeasurable (2 * Real.pi * Kg)
        (Filter.Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs]
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
        (f := fun θ => gaugeF θ ζ) h2pi
      have hle2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), |gaugeF θ ζ| ≤
          ∫ _ in (0 : ℝ)..(2 * Real.pi), Kg := by
        refine intervalIntegral.integral_mono_on h2pi ?_ (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun θ _ => hKg θ ζ)
        have hI1 : MeasureTheory.IntegrableOn (fun θ => |gaugeF θ ζ|) (Set.uIcc 0 (2 * Real.pi)) := by
          have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIcc (0 : ℝ) (2 * Real.pi))) :=
            ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
          exact MeasureTheory.Integrable.of_bound
            (continuous_abs.measurable.comp
              (hgauge_meas.comp (measurable_id.prodMk (measurable_const (a := ζ))))).aestronglyMeasurable Kg
            (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs, abs_abs]; exact hKg θ ζ)
        exact hI1.intervalIntegrable
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle2
      exact le_trans hle hle2
    have hsum_cells : ∀ k : ℕ,
        ∫ ζ in (-Real.pi / (N : ℝ))..((2 * Real.pi * (k : ℝ) - Real.pi) / (N : ℝ)),
          (∫ θ in (0 : ℝ)..(2 * Real.pi), gaugeF θ ζ) = 0 := by
      intro k
      induction k with
      | zero =>
        have h0 : (2 * Real.pi * ((0 : ℕ) : ℝ) - Real.pi) / (N : ℝ) = -Real.pi / (N : ℝ) := by ring
        rw [h0, intervalIntegral.integral_same]
      | succ m ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := (2 * Real.pi * (m : ℝ) - Real.pi) / (N : ℝ)) (houter_int _ _) (houter_int _ _)]
        have hcast : (2 * Real.pi * ((m + 1 : ℕ) : ℝ) - Real.pi) / (N : ℝ) =
            (2 * Real.pi * (m : ℝ) + Real.pi) / (N : ℝ) := by push_cast; ring
        rw [ih, zero_add, hcast, hcell_zero m]
    have hshift := houter_per.intervalIntegral_add_eq (-Real.pi / (N : ℝ)) 0
    have harg : -Real.pi / (N : ℝ) + 2 * Real.pi = (2 * Real.pi * (N : ℝ) - Real.pi) / (N : ℝ) := by
      field_simp [hNne]; ring
    rw [zero_add, harg, hsum_cells N] at hshift
    change S.Z⁻¹ * torusIntegral gaugeF = 0
    rw [hswap, ← hshift, mul_zero]
  -- Step 2: Pointwise 1D Hardy inequality for w(ξ) = sCell * (xiStar² - ξ²) / B on [0, xiStar]!
  have hhardy_pt : ∀ θ ζ : ℝ,
      (sCell ι N θ ζ * ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5))) ^ 2 ≤
        kappa2 (S.xi_t θ ζ) *
          ((sCell ι N θ ζ) ^ 2 *
            (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2))) := by
    intro θ ζ
    set x := xiStar ε δ N θ ζ
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_le_xit : x ≤ S.xi_t θ ζ := by
      unfold BoozerSurface.xi_t
      simp only [x, xiStar]
      refine Real.sqrt_le_sqrt ?_
      rw [hBmax]
      refine max_le ?_ ?_
      · rw [sub_nonneg, div_le_one (by linarith)]
        exact (twoHarmonic_B_bounds hδ hδε hε θ ζ).2
      · have hle : (1 + ε + δ)⁻¹ ≤ (1 + ε - δ)⁻¹ := inv_anti₀ hBstar_pos (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (S.B_pos θ ζ))
        have hdiv : S.B θ ζ / (1 + ε + δ) = (1 + ε + δ)⁻¹ * S.B θ ζ := by ring
        change 1 - (1 + ε - δ)⁻¹ * S.B θ ζ ≤ 1 - S.B θ ζ / (1 + ε + δ)
        linarith
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx_le_xit (xi_t_bounds S θ ζ).2
    -- Apply law3_hardy_1d to w(ξ) = (x² - ξ²) / B on [0, x]:
    have hd : ∀ ξ ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => (x ^ 2 - t ^ 2) / S.B θ ζ) ((-2 * ξ) / S.B θ ζ) ξ := by
      intro ξ _
      have h1 := ((hasDerivAt_const ξ (x ^ 2)).sub (hasDerivAt_pow 2 ξ)).div_const (S.B θ ζ)
      convert h1 using 1; ring
    have hw'_c : ContinuousOn (fun ξ : ℝ => (-2 * ξ) / S.B θ ζ) (Set.Icc 0 x) := by fun_prop
    have hwx : (x ^ 2 - x ^ 2) / S.B θ ζ = 0 := by ring
    have h1d := law3_hardy_1d hx_nn hx_lt1 hd hw'_c hwx
    -- Evaluate the two integrals on [0, x] = (1/2) of [-x, x] (even integrands!):
    have hI_lhs : ∫ ξ in (0 : ℝ)..x, ((x ^ 2 - ξ ^ 2) / S.B θ ζ) * ((1 + ξ ^ 2) / 2) =
        x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5) := by
      have h1 : ∀ ξ, ((x ^ 2 - ξ ^ 2) / S.B θ ζ) * ((1 + ξ ^ 2) / 2) =
          (S.B θ ζ)⁻¹ * ((x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)) := fun ξ => by ring
      simp_rw [h1, intervalIntegral.integral_const_mul]
      have hd2 : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (x ^ 2 * t + ((x ^ 2 - 1) / 3) * t ^ 3 - t ^ 5 / 5))
            ((x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)) ξ := by
        intro ξ _
        have h := (((hasDerivAt_id' ξ).const_mul (x ^ 2)).add
          ((hasDerivAt_pow 3 ξ).const_mul ((x ^ 2 - 1) / 3)) |>.sub
          ((hasDerivAt_pow 5 ξ).div_const 5)).const_mul (1 / 2 : ℝ)
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        ((by fun_prop : Continuous fun ξ : ℝ => (x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)).intervalIntegrable _ _)]
      field_simp [ne_of_gt (S.B_pos θ ζ)]; ring
    have hI_rhs : (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, (1 - ξ ^ 2) * ((-2 * ξ) / S.B θ ζ) ^ 2 =
        2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2) := by
      have h1 : ∀ ξ, (1 - ξ ^ 2) * ((-2 * ξ) / S.B θ ζ) ^ 2 =
          (2 / (S.B θ ζ) ^ 2) * ((1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2) := fun ξ => by ring
      simp_rw [h1, intervalIntegral.integral_const_mul]
      have hd2 : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3 - (2 / 5 : ℝ) * t ^ 5)
            ((1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2) ξ := by
        intro ξ _
        have h := ((hasDerivAt_pow 3 ξ).const_mul (2 / 3 : ℝ)).sub ((hasDerivAt_pow 5 ξ).const_mul (2 / 5 : ℝ))
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        ((by fun_prop : Continuous fun ξ : ℝ => (1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2).intervalIntegrable _ _)]
      field_simp [ne_of_gt (S.B_pos θ ζ)]; ring
    rw [hI_lhs, hI_rhs] at h1d
    -- Monotonicity of κ_2 on [0, 1): κ_2(x) ≤ κ_2(ξ_t)!
    have hκ_mono : kappa2 x ≤ kappa2 (S.xi_t θ ζ) := by
      rw [kappa2_eq_integral hx_nn hx_lt1, kappa2_eq_integral (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2]
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := S.xi_t θ ζ)
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hx_nn]
          exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun ξ hξ => by nlinarith [hξ.1, hξ.2])))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hx_le_xit]
          exact ContinuousOn.div (by fun_prop) (by fun_prop)
            (fun ξ hξ => by nlinarith [hξ.1, hξ.2, (xi_t_bounds S θ ζ).2])))]
      have hnn : 0 ≤ ∫ ξ in x..(S.xi_t θ ζ), 2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2) :=
        intervalIntegral.integral_nonneg hx_le_xit fun ξ hξ => by
          have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2, (xi_t_bounds S θ ζ).2]
          positivity
      linarith
    have hD_nn : 0 ≤ 2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2) := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ 1 - (3 / 5 : ℝ) * x ^ 2 := by linarith
      positivity
    have h1d' : (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5)) ^ 2 ≤
        kappa2 (S.xi_t θ ζ) * (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2)) :=
      le_trans h1d (mul_le_mul_of_nonneg_right hκ_mono hD_nn)
    rw [mul_pow]
    calc (sCell ι N θ ζ) ^ 2 * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5)) ^ 2
        ≤ (sCell ι N θ ζ) ^ 2 * (kappa2 (S.xi_t θ ζ) *
            (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2))) :=
          mul_le_mul_of_nonneg_left h1d' (sq_nonneg _)
      _ = kappa2 (S.xi_t θ ζ) * ((sCell ι N θ ζ) ^ 2 *
            (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2))) := by ring
  -- Step 3: Cauchy–Schwarz over 𝕋² using quadratic discriminant in t ∈ ℝ!
  set δh : ℝ → ℝ → ℝ := fun θ ζ => S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ
  set A_val : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (δh θ ζ) ^ 2)
  set B_val : ℝ := twoHarmonicCellNum ε δ ι N hδ hδε hε
  set C_val : ℝ := twoHarmonicCellDen ε δ ι N hδ hδε hε
  -- Show B_val = S.fsa (fun θ ζ => sCell * δh * F(B)) using hgauge_int_zero!
  have hB_eq : B_val = S.fsa (fun θ ζ => sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ)) := by
    have hsub : ∀ θ ζ,
        sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2 =
          sCell ι N θ ζ * S.gamma θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2 - gaugeF θ ζ := fun θ ζ => by
      simp only [δh, gaugeF]; ring
    have hzc_m : Measurable (zetaCenter N) := by
      unfold zetaCenter
      exact (measurable_from_top.comp (Int.measurable_floor.comp (((measurable_const.mul measurable_id).div_const _).add_const _))).mul_const _
    have hs_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2) :=
      Real.continuous_sin.measurable.comp
        (measurable_fst.sub (measurable_const.mul (measurable_snd.sub (hzc_m.comp measurable_snd))))
    have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
      unfold BoozerSurface.gamma
      exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
        (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
        (continuous_const.mul S.B_smooth.continuous)
        (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
    -- Bounded measurable integrability on torusBox:
    have hI_box : ∀ (g : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
        (∃ K, ∀ p ∈ torusBox, |g p.1 p.2| ≤ K) →
        MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      intro g hg ⟨K, hK⟩
      refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable K ?_
      rw [MeasureTheory.Measure.prod_restrict,
        MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact Filter.Eventually.of_forall fun p hp => by simpa only [Real.norm_eq_abs] using hK p hp
    have hT1_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2 * S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) :=
      ((hs_m.mul hγ_c.measurable).mul (hF_cont.comp S.B_smooth.continuous).measurable).div
        (S.B_smooth.continuous.measurable.pow_const 2)
    have hT2_m : Measurable (fun p : ℝ × ℝ => gaugeF p.1 p.2) :=
      ((hs_m.mul ((hh_cont.comp S.B_smooth.continuous).measurable.mul
        (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable)).mul
        (hF_cont.comp S.B_smooth.continuous).measurable).div
        (S.B_smooth.continuous.measurable.pow_const 2)
    have hT1_b : ∃ K, ∀ p ∈ torusBox, |sCell ι N p.1 p.2 * S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2| ≤ K := by
      have hc : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) :=
        (hγ_c.mul (hF_cont.comp S.B_smooth.continuous)).div (S.B_smooth.continuous.pow 2)
          (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun p hp => ?_⟩
      have h1 : |S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hrew : sCell ι N p.1 p.2 * S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2 =
          sCell ι N p.1 p.2 * (S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) := by ring
      rw [hrew, abs_mul]
      calc |sCell ι N p.1 p.2| * |S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2|
          ≤ 1 * K := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
        _ = K := one_mul K
    have hT2_b : ∃ K, ∀ p ∈ torusBox, |gaugeF p.1 p.2| ≤ K := by
      have hc : Continuous (fun p : ℝ × ℝ => (h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) :=
        (((hh_cont.comp S.B_smooth.continuous).mul (isSmooth2D_parDeriv S S.B_smooth).continuous).mul
          (hF_cont.comp S.B_smooth.continuous)).div (S.B_smooth.continuous.pow 2)
          (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun p hp => ?_⟩
      have h1 : |(h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hrew : gaugeF p.1 p.2 =
          sCell ι N p.1 p.2 * ((h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2) := by
        simp only [gaugeF]; ring
      rw [hrew, abs_mul]
      calc |sCell ι N p.1 p.2| * |(h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2|
          ≤ 1 * K := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
        _ = K := one_mul K
    have hI1 := hI_box (fun θ ζ => sCell ι N θ ζ * S.gamma θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2) hT1_m hT1_b
    have hI2 := hI_box gaugeF hT2_m hT2_b
    have htorus_sub : torusIntegral (fun θ ζ => sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2) =
        torusIntegral (fun θ ζ => sCell ι N θ ζ * S.gamma θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2) -
        torusIntegral gaugeF := by
      have hfun : (fun θ ζ => sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2) =
          fun θ ζ => sCell ι N θ ζ * S.gamma θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2 - gaugeF θ ζ := by
        ext θ ζ; exact hsub θ ζ
      rw [hfun]
      unfold torusIntegral
      simp_rw [intervalIntegral.integral_of_le h2pi]
      have hIsub : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => sCell ι N p.1 p.2 * S.gamma p.1 p.2 * F (S.B p.1 p.2) / (S.B p.1 p.2) ^ 2 - gaugeF p.1 p.2)
          ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
           (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := hI1.sub hI2
      rw [← MeasureTheory.integral_prod _ hIsub, ← MeasureTheory.integral_prod _ hI1,
        ← MeasureTheory.integral_prod _ hI2, MeasureTheory.integral_sub hI1 hI2]
    have hBeq' : B_val = S.Z⁻¹ * torusIntegral (fun θ ζ =>
        sCell ι N θ ζ * S.gamma θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2) := by
      simp only [B_val, twoHarmonicCellNum, twoHarmonicCellNumS, BoozerSurface.fsa]
      congr 2; ext θ ζ; rw [hF_eq θ ζ]
    unfold BoozerSurface.fsa at hgauge_int_zero ⊢
    rw [htorus_sub, mul_sub, ← hBeq']
    have hg0 : S.Z⁻¹ * torusIntegral gaugeF = 0 := hgauge_int_zero
    linarith
  -- Pointwise AM–GM for any t > 0: 2 (sCell * δh * F(B)) ≤ t * κ_2(ξ_t) * δh² + t⁻¹ * D_cell(θ, ζ)!
  set t0 : ℝ := B_val / C_val
  have hpt_amgm : ∀ θ ζ : ℝ,
      2 * t0 * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ)) ≤
        kappa2 (S.xi_t θ ζ) * (δh θ ζ) ^ 2 +
          t0 ^ 2 * ((sCell ι N θ ζ) ^ 2 *
            (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2))) := by
    intro θ ζ
    have hκ_nn := kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2
    have h1 := hhardy_pt θ ζ
    rw [← hF_eq θ ζ] at h1
    set Dp : ℝ := (sCell ι N θ ζ) ^ 2 *
      (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2))
    have hsq : (sCell ι N θ ζ * F (S.B θ ζ)) ^ 2 ≤ kappa2 (S.xi_t θ ζ) * Dp := h1
    have hDp_nn : 0 ≤ Dp := by
      have hx2 : (xiStar ε δ N θ ζ) ^ 2 ≤ 1 := by
        have hlt := (xi_t_bounds S θ ζ).2
        unfold xiStar
        rw [Real.sq_sqrt (le_max_left _ _)]
        refine max_le (by norm_num) ?_
        have : 0 ≤ (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hBstar_pos)) (le_of_lt (S.B_pos θ ζ))
        linarith
      have : 0 ≤ 1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2 := by linarith
      have hxnn : 0 ≤ xiStar ε δ N θ ζ := Real.sqrt_nonneg _
      simp only [Dp]; positivity
    have habs : |sCell ι N θ ζ * F (S.B θ ζ)| ≤ Real.sqrt (kappa2 (S.xi_t θ ζ)) * Real.sqrt Dp := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hκ_nn] at h
    have hcs1 : 2 * t0 * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ)) ≤
        2 * |t0| * |δh θ ζ| * (Real.sqrt (kappa2 (S.xi_t θ ζ)) * Real.sqrt Dp) := by
      have hle := le_abs_self (2 * t0 * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ)))
      have habs_eq : |2 * t0 * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ))| =
          2 * |t0| * |δh θ ζ| * |sCell ι N θ ζ * F (S.B θ ζ)| := by
        have hrew : 2 * t0 * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ)) =
            (2 * t0) * δh θ ζ * (sCell ι N θ ζ * F (S.B θ ζ)) := by ring
        rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs_eq] at hle
      exact le_trans hle (mul_le_mul_of_nonneg_left habs (by positivity))
    have hsq_nn : 0 ≤ (Real.sqrt (kappa2 (S.xi_t θ ζ)) * |δh θ ζ| - |t0| * Real.sqrt Dp) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hκ_nn, Real.sq_sqrt hDp_nn, sq_abs, sq_abs] at hsq_nn
    linarith
  -- Integrate hpt_amgm over torusBox (all three integrands are bounded measurable!):
  have hzc_m : Measurable (zetaCenter N) := by
    unfold zetaCenter
    exact (measurable_from_top.comp (Int.measurable_floor.comp (((measurable_const.mul measurable_id).div_const _).add_const _))).mul_const _
  have hs_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2) :=
    Real.continuous_sin.measurable.comp
      (measurable_fst.sub (measurable_const.mul (measurable_snd.sub (hzc_m.comp measurable_snd))))
  have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
    unfold BoozerSurface.gamma
    exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
      (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
      (continuous_const.mul S.B_smooth.continuous)
      (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
  have hδh_c : Continuous (fun p : ℝ × ℝ => δh p.1 p.2) :=
    hγ_c.sub ((hh_cont.comp S.B_smooth.continuous).mul (isSmooth2D_parDeriv S S.B_smooth).continuous)
  have hxiS_c : Continuous (fun p : ℝ × ℝ => xiStar ε δ N p.1 p.2) :=
    Real.continuous_sqrt.comp (continuous_const.max
      (continuous_const.sub (continuous_const.mul S.B_smooth.continuous)))
  have hI_box : ∀ (g : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
      (∃ K, ∀ p ∈ torusBox, |g p.1 p.2| ≤ K) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    intro g hg ⟨K, hK⟩
    refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable K ?_
    rw [MeasureTheory.Measure.prod_restrict,
      MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by simpa only [Real.norm_eq_abs] using hK p hp
  set gL : ℝ → ℝ → ℝ := fun θ ζ => 2 * t0 * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ)) / (S.B θ ζ) ^ 2
  set gR1 : ℝ → ℝ → ℝ := fun θ ζ => kappa2 (S.xi_t θ ζ) * (δh θ ζ) ^ 2 / (S.B θ ζ) ^ 2
  set gR2 : ℝ → ℝ → ℝ := fun θ ζ => t0 ^ 2 * ((sCell ι N θ ζ) ^ 2 *
    (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2))) / (S.B θ ζ) ^ 2
  have hIL : MeasureTheory.Integrable (fun p : ℝ × ℝ => gL p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    refine hI_box gL ?_ ?_
    · exact ((measurable_const.mul ((hs_m.mul hδh_c.measurable).mul
        (hF_cont.comp S.B_smooth.continuous).measurable)).div
        (S.B_smooth.continuous.measurable.pow_const 2))
    · have hc : Continuous (fun p : ℝ × ℝ => 2 * t0 * (δh p.1 p.2 * F (S.B p.1 p.2)) / (S.B p.1 p.2) ^ 2) :=
        (continuous_const.mul (hδh_c.mul (hF_cont.comp S.B_smooth.continuous))).div
          (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun p hp => ?_⟩
      have h1 : |2 * t0 * (δh p.1 p.2 * F (S.B p.1 p.2)) / (S.B p.1 p.2) ^ 2| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hrew : gL p.1 p.2 = sCell ι N p.1 p.2 * (2 * t0 * (δh p.1 p.2 * F (S.B p.1 p.2)) / (S.B p.1 p.2) ^ 2) := by
        simp only [gL]; ring
      rw [hrew, abs_mul]
      calc |sCell ι N p.1 p.2| * |2 * t0 * (δh p.1 p.2 * F (S.B p.1 p.2)) / (S.B p.1 p.2) ^ 2|
          ≤ 1 * K := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
        _ = K := one_mul K
  have hIR1 : MeasureTheory.Integrable (fun p : ℝ × ℝ => gR1 p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hc : Continuous (fun p : ℝ × ℝ => gR1 p.1 p.2) :=
      ((continuous_kappa2_xi_t S).mul (hδh_c.pow 2)).div (S.B_smooth.continuous.pow 2)
        (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hIR2 : MeasureTheory.Integrable (fun p : ℝ × ℝ => gR2 p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    refine hI_box gR2 ?_ ?_
    · exact ((measurable_const.mul ((hs_m.pow_const 2).mul
        (((measurable_const.mul (hxiS_c.measurable.pow_const 3)).div
          (measurable_const.mul (S.B_smooth.continuous.measurable.pow_const 2))).mul
          (measurable_const.sub (measurable_const.mul (hxiS_c.measurable.pow_const 2)))))).div
        (S.B_smooth.continuous.measurable.pow_const 2))
    · have hc : Continuous (fun p : ℝ × ℝ => t0 ^ 2 *
          (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) /
            (S.B p.1 p.2) ^ 2) :=
        (continuous_const.mul
          (((continuous_const.mul (hxiS_c.pow 3)).div
            (continuous_const.mul (S.B_smooth.continuous.pow 2))
            (fun p => mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2))))).mul
            (continuous_const.sub (continuous_const.mul (hxiS_c.pow 2))))).div
          (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun p hp => ?_⟩
      have h1 : |t0 ^ 2 * (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
          (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) / (S.B p.1 p.2) ^ 2| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hrew : gR2 p.1 p.2 = (sCell ι N p.1 p.2) ^ 2 *
          (t0 ^ 2 * (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
            (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) / (S.B p.1 p.2) ^ 2) := by
        simp only [gR2]; ring
      rw [hrew, abs_mul, abs_pow]
      have hsin2 : |sCell ι N p.1 p.2| ^ 2 ≤ 1 := by
        simp only [sCell]
        nlinarith [Real.abs_sin_le_one (p.1 - ι * (p.2 - zetaCenter N p.2)), abs_nonneg (Real.sin (p.1 - ι * (p.2 - zetaCenter N p.2)))]
      calc |sCell ι N p.1 p.2| ^ 2 * |t0 ^ 2 * (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
            (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) / (S.B p.1 p.2) ^ 2|
          ≤ 1 * K := mul_le_mul hsin2 h1 (abs_nonneg _) zero_le_one
        _ = K := one_mul K
  have hint_le : torusIntegral gL ≤ torusIntegral gR1 + torusIntegral gR2 := by
    unfold torusIntegral
    simp_rw [intervalIntegral.integral_of_le h2pi]
    rw [← MeasureTheory.integral_prod _ hIL, ← MeasureTheory.integral_prod _ hIR1,
      ← MeasureTheory.integral_prod _ hIR2, ← MeasureTheory.integral_add hIR1 hIR2]
    refine MeasureTheory.integral_mono hIL (hIR1.add hIR2) fun p => ?_
    simp only [gL, gR1, gR2]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hpt_amgm p.1 p.2) (sq_nonneg _)
  have hL_eq : S.Z⁻¹ * torusIntegral gL = 2 * t0 * B_val := by
    rw [hB_eq]; unfold BoozerSurface.fsa
    have hfun : gL = fun θ ζ => (2 * t0) * (sCell ι N θ ζ * δh θ ζ * F (S.B θ ζ) / (S.B θ ζ) ^ 2) := by
      ext θ ζ; simp only [gL]; ring
    rw [hfun, torusIntegral_const_mul]; ring
  have hR1_eq : S.Z⁻¹ * torusIntegral gR1 = A_val := rfl
  have hR2_eq : S.Z⁻¹ * torusIntegral gR2 = t0 ^ 2 * C_val := by
    simp only [C_val, twoHarmonicCellDen, twoHarmonicCellDenS, BoozerSurface.fsa]
    have hfun : gR2 = fun θ ζ => (t0 ^ 2) * ((sCell ι N θ ζ) ^ 2 *
        (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)) /
        (S.B θ ζ) ^ 2) := by ext θ ζ; simp only [gR2]; ring
    rw [hfun, torusIntegral_const_mul]; ring
  have hcomb : 2 * t0 * B_val ≤ A_val + t0 ^ 2 * C_val := by
    have h := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt (Z_pos S)))
    rw [mul_add, hL_eq, hR1_eq, hR2_eq] at h
    exact h
  have hrew : 2 * t0 * B_val - t0 ^ 2 * C_val = B_val ^ 2 / C_val := by
    simp only [t0]; field_simp [ne_of_gt hDen_pos]; ring
  linarith

private lemma twoHarmonic_sCell_sub_sin_le {ι : ℝ} {N : ℕ} (hN : 1 ≤ N) (θ ζ : ℝ) :
    |sCell ι N θ ζ - Real.sin θ| ≤ |ι| * Real.pi / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : |Real.sin (θ - ι * (ζ - zetaCenter N ζ)) - Real.sin θ| ≤
      |(θ - ι * (ζ - zetaCenter N ζ)) - θ| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (θ - ι * (ζ - zetaCenter N ζ)) θ
  have hsub : θ - ι * (ζ - zetaCenter N ζ) - θ = -(ι * (ζ - zetaCenter N ζ)) := by ring
  rw [hsub, abs_neg, abs_mul] at h1
  have hzc_dist : |ζ - zetaCenter N ζ| ≤ Real.pi / (N : ℝ) := by
    simp only [zetaCenter]
    set u : ℝ := (N : ℝ) * ζ / (2 * Real.pi)
    set k : ℤ := ⌊u + 1 / 2⌋
    have hlo := Int.floor_le (u + 1 / 2)
    have hhi := Int.lt_floor_add_one (u + 1 / 2)
    have habs_u : |u - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrew : ζ - (k : ℝ) * (2 * Real.pi / (N : ℝ)) = (u - (k : ℝ)) * (2 * Real.pi / (N : ℝ)) := by
      simp only [u]; field_simp [Real.pi_ne_zero, ne_of_gt hNpos]
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (N : ℝ))]
    calc |u - (k : ℝ)| * (2 * Real.pi / (N : ℝ))
        ≤ (1 / 2 : ℝ) * (2 * Real.pi / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right habs_u (by positivity)
      _ = Real.pi / (N : ℝ) := by ring
  calc |sCell ι N θ ζ - Real.sin θ|
      ≤ |ι| * |ζ - zetaCenter N ζ| := h1
    _ ≤ |ι| * (Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_left hzc_dist (abs_nonneg _)
    _ = |ι| * Real.pi / (N : ℝ) := by ring

private lemma twoHarmonic_xiStar_cube_bounds {ε δ : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) (θ ζ : ℝ) :
    (2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ ≤
      (xiStar ε δ N θ ζ) ^ 3 ∧
    (xiStar ε δ N θ ζ) ^ 3 ≤ (2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 := by
  have hεpos : 0 < ε := lt_trans hδ hδε
  have hBstar_pos : 0 < 1 + ε - δ := by linarith
  set a' : ℝ := ε * (1 + Real.cos ((N : ℝ) * ζ)) / (1 + ε - δ)
  set b' : ℝ := δ * (1 - Real.cos θ) / (1 + ε - δ)
  have ha'_nn : 0 ≤ a' := div_nonneg (mul_nonneg (le_of_lt hεpos) (by linarith [Real.neg_one_le_cos ((N : ℝ) * ζ)])) (le_of_lt hBstar_pos)
  have hb'_nn : 0 ≤ b' := div_nonneg (mul_nonneg (le_of_lt hδ) (by linarith [Real.cos_le_one θ])) (le_of_lt hBstar_pos)
  have hdiff_eq : 1 - (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ = a' - b' := by
    simp only [a', b', B_twoHarmonic]; field_simp [ne_of_gt hBstar_pos]; ring
  have ha'_cos : a' = (2 * ε / (1 + ε - δ)) * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 := by
    simp only [a']
    have hcos2 : 1 + Real.cos ((N : ℝ) * ζ) = 2 * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 := by
      have h := Real.cos_two_mul ((N : ℝ) * ζ / 2)
      have harg : 2 * ((N : ℝ) * ζ / 2) = (N : ℝ) * ζ := by ring
      rw [harg] at h; linarith
    rw [hcos2]; ring
  have ha'_le : a' ≤ 2 * ε := by
    rw [ha'_cos]
    have h1 : 2 * ε / (1 + ε - δ) ≤ 2 * ε := div_le_self (by positivity) (by linarith)
    have h2 : (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one ((N : ℝ) * ζ / 2)
    nlinarith
  have hb'_le : b' ≤ 2 * δ := by
    simp only [b']; rw [div_le_iff₀ hBstar_pos]
    nlinarith [Real.neg_one_le_cos θ]
  have ha'_ge : (2 * ε / (1 + ε)) * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 ≤ a' := by
    rw [ha'_cos]
    have h1 : 2 * ε / (1 + ε) ≤ 2 * ε / (1 + ε - δ) :=
      div_le_div_of_nonneg_left (by positivity) hBstar_pos (by linarith)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  constructor
  · have h1 : (Real.sqrt a') ^ 3 - (3 / 2 : ℝ) * Real.sqrt a' * b' ≤ (xiStar ε δ N θ ζ) ^ 3 := by
      simp only [xiStar, hdiff_eq]
      by_cases hle : a' ≤ b'
      · have hmax : max 0 (a' - b') = 0 := max_eq_left (by linarith)
        rw [hmax, Real.sqrt_zero, zero_pow (by norm_num)]
        have hsq : (Real.sqrt a') ^ 3 = Real.sqrt a' * a' := by
          rw [pow_succ, Real.sq_sqrt ha'_nn]; ring
        rw [hsq]
        nlinarith [Real.sqrt_nonneg a']
      · push Not at hle
        have hmax : max 0 (a' - b') = a' - b' := max_eq_right (by linarith)
        rw [hmax]
        have hcube := cube_sub_le_three_halves (Real.sqrt_nonneg (a' - b'))
          (Real.sqrt_le_sqrt (by linarith : a' - b' ≤ a'))
        rw [Real.sq_sqrt ha'_nn, Real.sq_sqrt (by linarith : 0 ≤ a' - b')] at hcube
        linarith
    have h2 : (2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 ≤ (Real.sqrt a') ^ 3 := by
      have hsq : Real.sqrt (2 * ε / (1 + ε)) * |Real.cos ((N : ℝ) * ζ / 2)| ≤ Real.sqrt a' := by
        calc Real.sqrt (2 * ε / (1 + ε)) * |Real.cos ((N : ℝ) * ζ / 2)|
            = Real.sqrt (2 * ε / (1 + ε)) * Real.sqrt ((Real.cos ((N : ℝ) * ζ / 2)) ^ 2) := by
              rw [Real.sqrt_sq_eq_abs]
          _ = Real.sqrt ((2 * ε / (1 + ε)) * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ ≤ Real.sqrt a' := Real.sqrt_le_sqrt ha'_ge
      have hpow := pow_le_pow_left₀ (by positivity) hsq 3
      rw [mul_pow] at hpow
      have hrpow : (Real.sqrt (2 * ε / (1 + ε))) ^ 3 = (2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hrpow] at hpow
    have h3 : (3 / 2 : ℝ) * Real.sqrt a' * b' ≤ 3 * Real.sqrt (2 * ε) * δ := by
      have hs : Real.sqrt a' ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt ha'_le
      nlinarith [Real.sqrt_nonneg a', Real.sqrt_nonneg (2 * ε)]
    linarith
  · simp only [xiStar, hdiff_eq]
    have hmax_le : max 0 (a' - b') ≤ 2 * ε * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2 := by
      refine max_le (by positivity) ?_
      rw [ha'_cos]
      have h1 : 2 * ε / (1 + ε - δ) ≤ 2 * ε := div_le_self (by positivity) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos ((N : ℝ) * ζ / 2)))
      linarith
    have hsq : Real.sqrt (max 0 (a' - b')) ≤ Real.sqrt (2 * ε) * |Real.cos ((N : ℝ) * ζ / 2)| := by
      calc Real.sqrt (max 0 (a' - b'))
          ≤ Real.sqrt (2 * ε * (Real.cos ((N : ℝ) * ζ / 2)) ^ 2) := Real.sqrt_le_sqrt hmax_le
        _ = Real.sqrt (2 * ε) * Real.sqrt ((Real.cos ((N : ℝ) * ζ / 2)) ^ 2) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * ε) * |Real.cos ((N : ℝ) * ζ / 2)| := by rw [Real.sqrt_sq_eq_abs]
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3
    rw [mul_pow] at hpow
    have hrpow : (Real.sqrt (2 * ε)) ^ 3 = (2 * ε) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hrpow] at hpow

private lemma twoHarmonic_num_poly_bounds {ε : ℝ} (hεpos : 0 < ε) (hε200 : ε ≤ 1 / 200) :
    1 - 15 * ε ≤ (1 - 2 * ε) ^ 2 * (1 - 2 * ε) / (1 + 2 * ε) ^ 4 ∧
    (1 - 2 * ε) ^ 2 / (1 + 2 * ε) ^ 4 ≤ 1 ∧
    (1 - 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4 ≤ 1 + 5 * ε := by
  have h1m2 : 0 < 1 - 2 * ε := by linarith
  have h1p2 : 0 < 1 + 2 * ε := by linarith
  have hε2 : ε ^ 2 ≤ ε / 200 := by nlinarith
  have hε3 : ε ^ 3 ≤ ε ^ 2 / 200 := by nlinarith [sq_nonneg ε]
  have hε4 : ε ^ 4 ≤ ε ^ 3 / 200 := by nlinarith [pow_nonneg (le_of_lt hεpos) 3]
  have hε5 : ε ^ 5 ≤ ε ^ 4 / 200 := by nlinarith [pow_nonneg (le_of_lt hεpos) 4]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (pow_pos h1p2 4)]
    have hlhs : (1 - 15 * ε) * (1 + 2 * ε) ^ 4 =
        1 - 7 * ε - 96 * ε ^ 2 - 328 * ε ^ 3 - 464 * ε ^ 4 - 240 * ε ^ 5 := by ring
    have hrhs : (1 - 2 * ε) ^ 2 * (1 - 2 * ε) = 1 - 6 * ε + 12 * ε ^ 2 - 8 * ε ^ 3 := by ring
    rw [hlhs, hrhs]; linarith [sq_nonneg ε, pow_nonneg (le_of_lt hεpos) 3, pow_nonneg (le_of_lt hεpos) 4, pow_nonneg (le_of_lt hεpos) 5]
  · rw [div_le_one (pow_pos h1p2 4)]
    have h1 : (1 + 2 * ε) ^ 4 = 1 + 8 * ε + 24 * ε ^ 2 + 32 * ε ^ 3 + 16 * ε ^ 4 := by ring
    have h2 : (1 - 2 * ε) ^ 2 = 1 - 4 * ε + 4 * ε ^ 2 := by ring
    rw [h1, h2]; linarith [pow_nonneg (le_of_lt hεpos) 3, pow_nonneg (le_of_lt hεpos) 4]
  · rw [div_le_iff₀ (pow_pos h1m2 4)]
    have h1 : (1 - 2 * ε) ^ 2 = 1 - 4 * ε + 4 * ε ^ 2 := by ring
    have h2 : (1 + 5 * ε) * (1 - 2 * ε) ^ 4 =
        1 - 3 * ε - 16 * ε ^ 2 + 88 * ε ^ 3 - 144 * ε ^ 4 + 80 * ε ^ 5 := by ring
    rw [h1, h2]; linarith [pow_nonneg (le_of_lt hεpos) 3, pow_nonneg (le_of_lt hεpos) 4, pow_nonneg (le_of_lt hεpos) 5]

private lemma twoHarmonic_numL_alg_ge {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 16)
    (hsmall : ε + δ / ε + |ι| / (N : ℝ) ≤ 1 / 200) :
    ((4 * Real.pi ^ 2) / (1 - 2 * ε) ^ 2) *
      ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) *
        (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ)))) ≤
      (δ * Real.pi / (3 * (1 + 2 * ε) ^ 4)) *
        ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) - 3 * Real.sqrt (2 * ε) * δ * (2 * Real.pi)) -
      (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
        ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) * (2 * Real.pi) := by
  have hεpos : 0 < ε := lt_trans hδ hδε
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1m2 : 0 < 1 - 2 * ε := by linarith
  have h1p2 : 0 < 1 + 2 * ε := by linarith
  have hpi_lt : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  have h2ε : (2 * ε) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hεpos)]
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h23]
  have h2ε_div : (2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) ≥ (1 - 2 * ε) * (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by linarith), h2ε]
    have h1p : (1 + ε) ^ (3 / 2 : ℝ) ≤ (1 + ε) ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + ε) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      simpa [Real.rpow_two] using this
    have hdiv : (1 - 2 * ε) ≤ 1 / (1 + ε) ^ (3 / 2 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have : (1 - 2 * ε) * (1 + ε) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε]
      nlinarith [mul_le_mul_of_nonneg_left h1p (le_of_lt h1m2)]
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))
    linarith [show 1 / (1 + ε) ^ (3 / 2 : ℝ) * (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ)) =
      2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) / (1 + ε) ^ (3 / 2 : ℝ) by ring]
  have hs2ε : Real.sqrt (2 * ε) * δ = Real.sqrt 2 * (δ / ε) * ε ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow ε]
    have h32 : ε ^ (3 / 2 : ℝ) = ε * ε ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hεpos, Real.rpow_one]
    rw [h32]; field_simp [ne_of_gt hεpos]
  rw [h2ε, show 3 * Real.sqrt (2 * ε) * δ = 3 * (Real.sqrt (2 * ε) * δ) by ring, hs2ε]
  set K0 : ℝ := δ * ε ^ (3 / 2 : ℝ)
  have hK0_pos : 0 < K0 := mul_pos hδ (Real.rpow_pos_of_pos hεpos _)
  have hε200 : ε ≤ 1 / 200 := by
    linarith [div_nonneg (le_of_lt hδ) (le_of_lt hεpos), div_nonneg (abs_nonneg ι) (le_of_lt hNpos)]
  obtain ⟨hfrac1, hfrac2, hfrac3⟩ := twoHarmonic_num_poly_bounds hεpos hε200
  suffices h : (4 * Real.sqrt 2 / (9 * Real.pi)) * (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ))) * K0 ≤
      ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
        ((δ * Real.pi / (3 * (1 + 2 * ε) ^ 4)) *
          ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) - 3 * (Real.sqrt 2 * (δ / ε) * ε ^ (3 / 2 : ℝ)) * (2 * Real.pi)) -
        (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
          (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) * (2 * Real.pi)) by
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4 * Real.pi ^ 2) / (1 - 2 * ε) ^ 2)
    have hcancel : (4 * Real.pi ^ 2 / (1 - 2 * ε) ^ 2) * ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) = 1 := by
      field_simp [Real.pi_ne_zero, ne_of_gt h1m2]
    rw [← mul_assoc (4 * Real.pi ^ 2 / (1 - 2 * ε) ^ 2) ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)), hcancel, one_mul] at hmul
    calc ((4 * Real.pi ^ 2) / (1 - 2 * ε) ^ 2) *
          ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ))))
        = ((4 * Real.pi ^ 2) / (1 - 2 * ε) ^ 2) *
          ((4 * Real.sqrt 2 / (9 * Real.pi)) * (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ))) * K0) := by
          simp only [K0]; ring
      _ ≤ _ := hmul
  have hrhs_ge : ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
      ((δ * Real.pi / (3 * (1 + 2 * ε) ^ 4)) *
        (((1 - 2 * ε) * (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))) * (8 / 3 : ℝ) -
          3 * (Real.sqrt 2 * (δ / ε) * ε ^ (3 / 2 : ℝ)) * (2 * Real.pi)) -
      (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
        (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) * (2 * Real.pi)) ≤
      ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
      ((δ * Real.pi / (3 * (1 + 2 * ε) ^ 4)) *
        ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) -
          3 * (Real.sqrt 2 * (δ / ε) * ε ^ (3 / 2 : ℝ)) * (2 * Real.pi)) -
      (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
        (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) * (2 * Real.pi)) := by
    gcongr
  refine le_trans ?_ hrhs_ge
  have hrew : ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
      ((δ * Real.pi / (3 * (1 + 2 * ε) ^ 4)) *
        (((1 - 2 * ε) * (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ))) * (8 / 3 : ℝ) -
          3 * (Real.sqrt 2 * (δ / ε) * ε ^ (3 / 2 : ℝ)) * (2 * Real.pi)) -
      (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
        (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) * (2 * Real.pi)) =
      (((1 - 2 * ε) ^ 2 * (1 - 2 * ε) / (1 + 2 * ε) ^ 4) * (4 * Real.sqrt 2 / (9 * Real.pi)) -
        ((1 - 2 * ε) ^ 2 / (1 + 2 * ε) ^ 4) * (Real.sqrt 2 / 2) * (δ / ε) -
        ((1 - 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4) * (48 * Real.sqrt 2 / 45) * (|ι| / (N : ℝ))) * K0 := by
    simp only [K0]
    field_simp [Real.pi_ne_zero, ne_of_gt h1p2, ne_of_gt h1m2]
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hK0_pos)
  have hc1 : (Real.sqrt 2 / 2) ≤ (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 9 * Real.pi)]
    have h1 : (9 * Real.pi) / 2 ≤ 48 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    linarith
  have hc2 : (1 + 5 * ε) * (48 * Real.sqrt 2 / 45) ≤ (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 9 * Real.pi)]
    have h1 : (1 + 5 * ε) * (48 / 45 : ℝ) * (9 * Real.pi) ≤ 48 := by
      have ha : (1 + 5 * ε) * (48 / 45 : ℝ) ≤ (1 + 5 / 200 : ℝ) * (48 / 45) := by linarith
      have hb : 9 * Real.pi ≤ 9 * (3.2 : ℝ) := by linarith
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    linarith
  have h1 : (1 - 15 * ε) * (4 * Real.sqrt 2 / (9 * Real.pi)) ≤
      ((1 - 2 * ε) ^ 2 * (1 - 2 * ε) / (1 + 2 * ε) ^ 4) * (4 * Real.sqrt 2 / (9 * Real.pi)) :=
    mul_le_mul_of_nonneg_right hfrac1 (by positivity)
  have h2 : ((1 - 2 * ε) ^ 2 / (1 + 2 * ε) ^ 4) * (Real.sqrt 2 / 2) * (δ / ε) ≤
      (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 * (δ / ε) := by
    have h2a := mul_le_mul_of_nonneg_right hfrac2 (by positivity : 0 ≤ Real.sqrt 2 / 2)
    rw [one_mul] at h2a
    exact mul_le_mul_of_nonneg_right (le_trans h2a hc1) (by positivity)
  have h3 : ((1 - 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4) * (48 * Real.sqrt 2 / 45) * (|ι| / (N : ℝ)) ≤
      (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 * (|ι| / (N : ℝ)) := by
    have h3a := mul_le_mul_of_nonneg_right hfrac3 (by positivity : 0 ≤ 48 * Real.sqrt 2 / 45)
    exact mul_le_mul_of_nonneg_right (le_trans h3a hc2) (by positivity)
  have h5 : (4 * Real.sqrt 2 / (9 * Real.pi)) * (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ))) ≤
      (1 - 15 * ε) * (4 * Real.sqrt 2 / (9 * Real.pi)) -
      (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 * (δ / ε) -
      (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 * (|ι| / (N : ℝ)) := by
    have hdiff : (1 - 15 * ε) * (4 * Real.sqrt 2 / (9 * Real.pi)) -
        (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 * (δ / ε) -
        (4 * Real.sqrt 2 / (9 * Real.pi)) * 12 * (|ι| / (N : ℝ)) -
        (4 * Real.sqrt 2 / (9 * Real.pi)) * (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ))) =
        (4 * Real.sqrt 2 / (9 * Real.pi)) * (15 * ε + 18 * (δ / ε) + 18 * (|ι| / (N : ℝ))) := by ring
    have hnn : 0 ≤ (4 * Real.sqrt 2 / (9 * Real.pi)) * (15 * ε + 18 * (δ / ε) + 18 * (|ι| / (N : ℝ))) := by
      positivity
    linarith
  linarith

private lemma twoHarmonic_cellNum_lb {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 16)
    (hsmall : ε + δ / ε + |ι| / (N : ℝ) ≤ 1 / 200) :
    let hε4 : ε < 1 / 4 := by linarith
    (4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) *
      (1 - 30 * (ε + δ / ε + |ι| / (N : ℝ))) ≤
      twoHarmonicCellNum ε δ ι N hδ hδε hε4 := by
  intro hε4
  set S := twoHarmonicSurface ε δ ι N hδ hδε hε4
  have hεpos : 0 < ε := lt_trans hδ hδε
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hBstar_pos : 0 < 1 + ε - δ := by linarith
  have hZ := twoHarmonic_Z_bounds (ι := ι) (N := N) hδ hδε hε4
  have hs_diff := fun θ ζ => twoHarmonic_sCell_sub_sin_le (ι := ι) hN θ ζ
  have hxiS_bounds := fun θ ζ => twoHarmonic_xiStar_cube_bounds (N := N) hδ hδε hε4 θ ζ
  have hI_box : ∀ (g : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
      (∃ K, ∀ p ∈ torusBox, |g p.1 p.2| ≤ K) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    intro g hg ⟨K, hK⟩
    refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable K ?_
    rw [MeasureTheory.Measure.prod_restrict,
      MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by simpa only [Real.norm_eq_abs] using hK p hp
  have hzc_m : Measurable (zetaCenter N) := by
    unfold zetaCenter
    exact (measurable_from_top.comp (Int.measurable_floor.comp (((measurable_const.mul measurable_id).div_const _).add_const _))).mul_const _
  have hs_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2) :=
    Real.continuous_sin.measurable.comp
      (measurable_fst.sub (measurable_const.mul (measurable_snd.sub (hzc_m.comp measurable_snd))))
  have hxiS_c : Continuous (fun p : ℝ × ℝ => xiStar ε δ N p.1 p.2) :=
    Real.continuous_sqrt.comp (continuous_const.max
      (continuous_const.sub (continuous_const.mul S.B_smooth.continuous)))
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  have hsq2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt : Real.sqrt 2 < (1.5 : ℝ) := by
    rw [show (1.5 : ℝ) = Real.sqrt (1.5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set η : ℝ := ε + δ / ε + |ι| / (N : ℝ)
  have hη_nn : 0 ≤ η := by positivity
  show (4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η) ≤
      twoHarmonicCellNum ε δ ι N hδ hδε hε4
  -- Pointwise lower bound on the integrand of twoHarmonicCellNum:
  set NumF : ℝ → ℝ → ℝ := fun θ ζ =>
    sCell ι N θ ζ * S.gamma θ ζ *
      ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5)) / (S.B θ ζ) ^ 2
  set NumL : ℝ → ℝ → ℝ := fun θ ζ =>
    (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
      ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ) -
    (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
      ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ)
  have hpt_num : ∀ θ ζ : ℝ, NumL θ ζ ≤ NumF θ ζ := by
    intro θ ζ
    simp only [NumF]
    rw [show S.gamma θ ζ = δ * Real.sin θ / S.B θ ζ from twoHarmonic_gamma hδ hδε hε4 θ ζ]
    set x := xiStar ε δ N θ ζ
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_le1 : x ^ 2 ≤ 1 := by
      simp only [x, xiStar]; rw [Real.sq_sqrt (le_max_left _ _)]
      refine max_le (by norm_num) ?_
      have : 0 ≤ (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt hBstar_pos)) (le_of_lt (S.B_pos θ ζ))
      linarith
    have hB_hi : S.B θ ζ ≤ 1 + 2 * ε := by linarith [(twoHarmonic_B_bounds (ι := ι) (N := N) hδ hδε hε4 θ ζ).2]
    have hB_lo : 1 - 2 * ε ≤ S.B θ ζ := by linarith [(twoHarmonic_B_bounds (ι := ι) (N := N) hδ hδε hε4 θ ζ).1]
    have h1m2 : 0 < 1 - 2 * ε := by linarith
    have h1p2 : 0 < 1 + 2 * ε := by linarith
    have hB4_hi : (S.B θ ζ) ^ 4 ≤ (1 + 2 * ε) ^ 4 := pow_le_pow_left₀ (le_of_lt (S.B_pos θ ζ)) hB_hi 4
    have hB4_lo : (1 - 2 * ε) ^ 4 ≤ (S.B θ ζ) ^ 4 := pow_le_pow_left₀ (le_of_lt h1m2) hB_lo 4
    have hrew : sCell ι N θ ζ * (δ * Real.sin θ / S.B θ ζ) * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5)) / (S.B θ ζ) ^ 2 =
        (δ * (Real.sin θ) ^ 2) * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) +
        δ * (sCell ι N θ ζ - Real.sin θ) * Real.sin θ * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) := by
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      field_simp [hBne]; ring
    rw [hrew]
    have hterm1 : (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
        ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ) ≤
        (δ * (Real.sin θ) ^ 2) * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) := by
      have hfac_ge : x ^ 3 / (3 * (1 + 2 * ε) ^ 4) ≤ x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4) := by
        refine div_le_div₀ (by positivity) ?_ (mul_pos (by norm_num) (pow_pos (S.B_pos θ ζ) 4)) (by linarith)
        nlinarith [pow_nonneg hx_nn 3]
      have h1 : ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ) /
          (3 * (1 + 2 * ε) ^ 4) ≤ x ^ 3 / (3 * (1 + 2 * ε) ^ 4) :=
        div_le_div_of_nonneg_right (hxiS_bounds θ ζ).1 (by positivity)
      have h2 := le_trans h1 hfac_ge
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δ * (Real.sin θ) ^ 2)
      linarith [show (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
          ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ) =
          (δ * (Real.sin θ) ^ 2) * (((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 -
            3 * Real.sqrt (2 * ε) * δ) / (3 * (1 + 2 * ε) ^ 4)) by ring]
    have hterm2 : -((δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
        ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ)) ≤
        δ * (sCell ι N θ ζ - Real.sin θ) * Real.sin θ * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) := by
      have habs : |δ * (sCell ι N θ ζ - Real.sin θ) * Real.sin θ * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4))| ≤
          (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
            ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ,
          abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hx_nn 3) (by positivity)) (by positivity))]
        have h1 : |sCell ι N θ ζ - Real.sin θ| * |Real.sin θ| ≤ |ι| * Real.pi / (N : ℝ) := by
          calc |sCell ι N θ ζ - Real.sin θ| * |Real.sin θ|
              ≤ (|ι| * Real.pi / (N : ℝ)) * 1 := mul_le_mul (hs_diff θ ζ) (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
            _ = |ι| * Real.pi / (N : ℝ) := mul_one _
        have h2 : x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4) ≤
            ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ) / (3 * (1 - 2 * ε) ^ 4) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
          exact mul_le_mul (hxiS_bounds θ ζ).2 (by linarith) (by positivity) (by positivity)
        have h3 : δ * (|sCell ι N θ ζ - Real.sin θ| * |Real.sin θ|) * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) ≤
            δ * (|ι| * Real.pi / (N : ℝ)) *
              (((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ) / (3 * (1 - 2 * ε) ^ 4)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (le_of_lt hδ)) h2 (by positivity) (by positivity)
        linarith [show δ * |sCell ι N θ ζ - Real.sin θ| * |Real.sin θ| * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) =
            δ * (|sCell ι N θ ζ - Real.sin θ| * |Real.sin θ|) * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)) by ring,
          show δ * (|ι| * Real.pi / (N : ℝ)) * (((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ) /
            (3 * (1 - 2 * ε) ^ 4)) =
            (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
              ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ) by ring]
      linarith [neg_abs_le (δ * (sCell ι N θ ζ - Real.sin θ) * Real.sin θ * (x ^ 3 * (1 + x ^ 2 / 5) / (3 * (S.B θ ζ) ^ 4)))]
    simp only [NumL]; linarith
  -- Integrate NumL over [0, 2π]²:
  have hNumL_int : torusIntegral NumL =
      (δ * Real.pi / (3 * (1 + 2 * ε) ^ 4)) *
        ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) - 3 * Real.sqrt (2 * ε) * δ * (2 * Real.pi)) -
      (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
        ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) * (2 * Real.pi) := by
    unfold torusIntegral NumL
    have hinner : ∀ θ : ℝ,
        ∫ ζ in (0 : ℝ)..(2 * Real.pi),
          ((δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
            ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ) -
          (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
            ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ)) =
          (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
            ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) - 3 * Real.sqrt (2 * ε) * δ * (2 * Real.pi)) -
          (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
            ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) * (6 / 5 : ℝ) := by
      intro θ
      have hcos_c : Continuous (fun ζ : ℝ => |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) :=
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).abs.pow 3
      have h1 : IntervalIntegrable (fun ζ => (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
          ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 - 3 * Real.sqrt (2 * ε) * δ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_const.mul hcos_c).sub continuous_const)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun ζ => (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
          ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (continuous_const.mul hcos_c)).mul continuous_const).intervalIntegrable _ _
      have hcos_int : IntervalIntegrable (fun ζ : ℝ => (2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul hcos_c).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hcos_int intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_abs_cos_N_half_cube hN,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hrew2 : (fun ζ => (δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
          ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) * (6 / 5 : ℝ)) =
          fun ζ => ((δ * (|ι| * Real.pi / (N : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) * (2 * ε) ^ (3 / 2 : ℝ) * (6 / 5 : ℝ)) *
            |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 := by ext ζ; ring
      rw [hrew2, intervalIntegral.integral_const_mul, integral_abs_cos_N_half_cube hN]
      ring
    simp_rw [hinner]
    have h1 : IntervalIntegrable (fun θ => (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
        ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) - 3 * Real.sqrt (2 * ε) * δ * (2 * Real.pi)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (((continuous_const.mul (Real.continuous_sin.pow 2)).div_const _).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hrew1 : (fun θ => (δ * (Real.sin θ) ^ 2 / (3 * (1 + 2 * ε) ^ 4)) *
        ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) - 3 * Real.sqrt (2 * ε) * δ * (2 * Real.pi))) =
        fun θ => (δ / (3 * (1 + 2 * ε) ^ 4) * ((2 * ε / (1 + ε)) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ) -
          3 * Real.sqrt (2 * ε) * δ * (2 * Real.pi))) * (Real.sin θ) ^ 2 := by ext θ; ring
    rw [hrew1, intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]
    ring
  -- Monotonicity of torusIntegral (NumL ≤ NumF):
  have hNum_le_int : torusIntegral NumL ≤ torusIntegral NumF := by
    have hNumL_c : Continuous (fun p : ℝ × ℝ => NumL p.1 p.2) := by
      have hcos_c : Continuous (fun p : ℝ × ℝ => |Real.cos ((N : ℝ) * p.2 / 2)| ^ 3) :=
        (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).div_const 2)).abs.pow 3
      exact (((continuous_const.mul ((Real.continuous_sin.comp continuous_fst).pow 2)).div_const _).mul
        ((continuous_const.mul hcos_c).sub continuous_const)).sub
        ((continuous_const.mul (continuous_const.mul hcos_c)).mul continuous_const)
    have hIL : MeasureTheory.Integrable (fun p : ℝ × ℝ => NumL p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hNumL_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hIF : MeasureTheory.Integrable (fun p : ℝ × ℝ => NumF p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
        unfold BoozerSurface.gamma
        exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
          (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
          (continuous_const.mul S.B_smooth.continuous)
          (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
      refine hI_box NumF ?_ ?_
      · exact ((hs_m.mul hγ_c.measurable).mul
          (((hxiS_c.measurable.pow_const 3).div (measurable_const.mul S.B_smooth.continuous.measurable)).mul
            (measurable_const.add ((hxiS_c.measurable.pow_const 2).div_const 5)))).div
          (S.B_smooth.continuous.measurable.pow_const 2)
      · have hc : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2 *
            ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) * (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5)) /
              (S.B p.1 p.2) ^ 2) :=
          (hγ_c.mul (((hxiS_c.pow 3).div (continuous_const.mul S.B_smooth.continuous)
            (fun p => mul_ne_zero (by norm_num) (ne_of_gt (S.B_pos p.1 p.2)))).mul
            (continuous_const.add ((hxiS_c.pow 2).div_const 5)))).div (S.B_smooth.continuous.pow 2)
            (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
        rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
        refine ⟨K, fun p hp => ?_⟩
        have h1 : |S.gamma p.1 p.2 * ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) *
            (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5)) / (S.B p.1 p.2) ^ 2| ≤ K := by
          simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
        have hrew : NumF p.1 p.2 = sCell ι N p.1 p.2 * (S.gamma p.1 p.2 *
            ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) * (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5)) /
              (S.B p.1 p.2) ^ 2) := by simp only [NumF]; ring
        rw [hrew, abs_mul]
        calc |sCell ι N p.1 p.2| * |S.gamma p.1 p.2 * ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) *
              (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5)) / (S.B p.1 p.2) ^ 2|
            ≤ 1 * K := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
          _ = K := one_mul K
    unfold torusIntegral
    simp_rw [intervalIntegral.integral_of_le h2pi]
    rw [← MeasureTheory.integral_prod _ hIL, ← MeasureTheory.integral_prod _ hIF]
    exact MeasureTheory.integral_mono hIL hIF (fun p => hpt_num p.1 p.2)
  -- Lower bound Z⁻¹ ≥ (1 - 2ε)² / (4π²) and simplify!
  have h1m2 : 0 < 1 - 2 * ε := by linarith
  have hZinv_lo : (1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2) ≤ S.Z⁻¹ := by
    have h1 : S.Z ≤ 4 * Real.pi ^ 2 / (1 - 2 * ε) ^ 2 := by
      refine le_trans hZ.2 ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hinv := inv_anti₀ (Z_pos S) h1
    rwa [inv_div] at hinv
  have hNumL_ge : ((4 * Real.pi ^ 2) / (1 - 2 * ε) ^ 2) *
      ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η)) ≤ torusIntegral NumL := by
    rw [hNumL_int]
    exact twoHarmonic_numL_alg_ge hN hδ hδε hε hsmall
  have hNumL_nn : 0 ≤ torusIntegral NumL := by
    refine le_trans ?_ hNumL_ge
    have h1m : 0 ≤ 1 - 30 * η := by linarith
    positivity
  change _ ≤ S.Z⁻¹ * torusIntegral NumF
  calc (4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η)
      = ((1 - 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
          (((4 * Real.pi ^ 2) / (1 - 2 * ε) ^ 2) *
            ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η))) := by
        field_simp [Real.pi_ne_zero, ne_of_gt h1m2]
    _ ≤ S.Z⁻¹ * torusIntegral NumF :=
        mul_le_mul hZinv_lo (le_trans hNumL_ge hNum_le_int) (by
          have h1m : 0 ≤ 1 - 30 * η := by linarith
          positivity) (inv_nonneg.mpr (le_of_lt (Z_pos S)))

private lemma twoHarmonic_cellDen_ub {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 16)
    (hsmall : ε + δ / ε + |ι| / (N : ℝ) ≤ 1 / 200) :
    let hε4 : ε < 1 / 4 := by linarith
    twoHarmonicCellDen ε δ ι N hδ hδε hε4 ≤
      (8 * Real.sqrt 2 / (9 * Real.pi)) * ε ^ (3 / 2 : ℝ) *
        (1 + 40 * (ε + δ / ε + |ι| / (N : ℝ))) := by
  intro hε4
  set S := twoHarmonicSurface ε δ ι N hδ hδε hε4
  have hεpos : 0 < ε := lt_trans hδ hδε
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hBstar_pos : 0 < 1 + ε - δ := by linarith
  have hZ := twoHarmonic_Z_bounds (ι := ι) (N := N) hδ hδε hε4
  have hs_diff := fun θ ζ => twoHarmonic_sCell_sub_sin_le (ι := ι) hN θ ζ
  have hxiS_bounds := fun θ ζ => twoHarmonic_xiStar_cube_bounds (N := N) hδ hδε hε4 θ ζ
  have hI_box : ∀ (g : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
      (∃ K, ∀ p ∈ torusBox, |g p.1 p.2| ≤ K) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    intro g hg ⟨K, hK⟩
    refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable K ?_
    rw [MeasureTheory.Measure.prod_restrict,
      MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by simpa only [Real.norm_eq_abs] using hK p hp
  have hzc_m : Measurable (zetaCenter N) := by
    unfold zetaCenter
    exact (measurable_from_top.comp (Int.measurable_floor.comp (((measurable_const.mul measurable_id).div_const _).add_const _))).mul_const _
  have hs_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2) :=
    Real.continuous_sin.measurable.comp
      (measurable_fst.sub (measurable_const.mul (measurable_snd.sub (hzc_m.comp measurable_snd))))
  have hxiS_c : Continuous (fun p : ℝ × ℝ => xiStar ε δ N p.1 p.2) :=
    Real.continuous_sqrt.comp (continuous_const.max
      (continuous_const.sub (continuous_const.mul S.B_smooth.continuous)))
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  set η : ℝ := ε + δ / ε + |ι| / (N : ℝ)
  show twoHarmonicCellDen ε δ ι N hδ hδε hε4 ≤
      (8 * Real.sqrt 2 / (9 * Real.pi)) * ε ^ (3 / 2 : ℝ) * (1 + 40 * η)
  set DenF : ℝ → ℝ → ℝ := fun θ ζ =>
    (sCell ι N θ ζ) ^ 2 *
      (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)) / (S.B θ ζ) ^ 2
  set DenU : ℝ → ℝ → ℝ := fun θ ζ =>
    ((Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2) *
      (2 * ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) / (3 * (1 - 2 * ε) ^ 4))
  have hpt_den : ∀ θ ζ : ℝ, DenF θ ζ ≤ DenU θ ζ := by
    intro θ ζ
    simp only [DenF, DenU]
    have hs2 : (sCell ι N θ ζ) ^ 2 ≤ (Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2 := by
      have hdiff := hs_diff θ ζ
      have h1 : |sCell ι N θ ζ| ≤ |Real.sin θ| + |ι| * Real.pi / (N : ℝ) := by
        have := abs_sub_abs_le_abs_sub (sCell ι N θ ζ) (Real.sin θ); linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, add_sq, sq_abs] at hsq
      nlinarith [Real.abs_sin_le_one θ, show 0 ≤ |ι| * Real.pi / (N : ℝ) by positivity]
    have hB_lo : 1 - 2 * ε ≤ S.B θ ζ := by linarith [(twoHarmonic_B_bounds (ι := ι) (N := N) hδ hδε hε4 θ ζ).1]
    have h1m2 : 0 < 1 - 2 * ε := by linarith
    have hB4 : (1 - 2 * ε) ^ 4 ≤ (S.B θ ζ) ^ 4 := pow_le_pow_left₀ (le_of_lt h1m2) hB_lo 4
    have hfac_le : 2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2) / (S.B θ ζ) ^ 2 ≤
        2 * ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) / (3 * (1 - 2 * ε) ^ 4) := by
      have hrew : 2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2) / (S.B θ ζ) ^ 2 =
          2 * (xiStar ε δ N θ ζ) ^ 3 * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2) / (3 * (S.B θ ζ) ^ 4) := by
        have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ); field_simp [hBne]
      rw [hrew]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      have h1m : 1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (xiStar ε δ N θ ζ)]
      have h3 := (hxiS_bounds θ ζ).2
      have hnn : 0 ≤ (xiStar ε δ N θ ζ) ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
      nlinarith
    have hfac_nn : 0 ≤ 2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2) / (S.B θ ζ) ^ 2 := by
      have hx2 : (xiStar ε δ N θ ζ) ^ 2 ≤ 1 := by
        unfold xiStar; rw [Real.sq_sqrt (le_max_left _ _)]
        refine max_le (by norm_num) ?_
        have : 0 ≤ (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hBstar_pos)) (le_of_lt (S.B_pos θ ζ))
        linarith
      have : 0 ≤ 1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2 := by linarith
      have hxnn : 0 ≤ xiStar ε δ N θ ζ := Real.sqrt_nonneg _
      positivity
    have hrew2 : (sCell ι N θ ζ) ^ 2 *
        (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)) / (S.B θ ζ) ^ 2 =
        (sCell ι N θ ζ) ^ 2 * (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) *
          (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2) / (S.B θ ζ) ^ 2) := by ring
    rw [hrew2]
    exact mul_le_mul hs2 hfac_le hfac_nn (by positivity)
  -- Integrate DenU over [0, 2π]²:
  have hDenU_int : torusIntegral DenU =
      (Real.pi + 2 * Real.pi * (2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2)) *
        (2 * ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) := by
    unfold torusIntegral DenU
    have hinner : ∀ θ : ℝ,
        ∫ ζ in (0 : ℝ)..(2 * Real.pi),
          ((Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2) *
            (2 * ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) / (3 * (1 - 2 * ε) ^ 4)) =
          ((Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2) *
            (2 * ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) := by
      intro θ
      have hrew : ∀ ζ,
          ((Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2) *
            (2 * ((2 * ε) ^ (3 / 2 : ℝ) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3) / (3 * (1 - 2 * ε) ^ 4)) =
          (((Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2) *
            (2 * (2 * ε) ^ (3 / 2 : ℝ) / (3 * (1 - 2 * ε) ^ 4))) * |Real.cos ((N : ℝ) * ζ / 2)| ^ 3 := fun ζ => by ring
      simp_rw [hrew, intervalIntegral.integral_const_mul, integral_abs_cos_N_half_cube hN]; ring
    simp_rw [hinner]
    have hrew2 : ∀ θ,
        ((Real.sin θ) ^ 2 + 2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2) *
          (2 * ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) =
        (2 * ((2 * ε) ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) / (3 * (1 - 2 * ε) ^ 4)) *
          ((Real.sin θ) ^ 2 + (2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2)) := fun θ => by ring
    simp_rw [hrew2, intervalIntegral.integral_const_mul]
    have hsin2_int : IntervalIntegrable (fun θ : ℝ => (Real.sin θ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hsin2_int intervalIntegrable_const,
      integral_sin_sq_two_pi, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hDen_le_int : torusIntegral DenF ≤ torusIntegral DenU := by
    have hDenU_c : Continuous (fun p : ℝ × ℝ => DenU p.1 p.2) :=
      ((((Real.continuous_sin.comp continuous_fst).pow 2).add continuous_const).add continuous_const).mul
        ((continuous_const.mul (continuous_const.mul
          ((Real.continuous_cos.comp ((continuous_const.mul continuous_snd).div_const 2)).abs.pow 3))).div_const _)
    have hIU : MeasureTheory.Integrable (fun p : ℝ × ℝ => DenU p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hDenU_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hIF : MeasureTheory.Integrable (fun p : ℝ × ℝ => DenF p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      refine hI_box DenF ?_ ?_
      · exact ((hs_m.pow_const 2).mul
          (((measurable_const.mul (hxiS_c.measurable.pow_const 3)).div
            (measurable_const.mul (S.B_smooth.continuous.measurable.pow_const 2))).mul
            (measurable_const.sub (measurable_const.mul (hxiS_c.measurable.pow_const 2))))).div
          (S.B_smooth.continuous.measurable.pow_const 2)
      · have hc : Continuous (fun p : ℝ × ℝ =>
            2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
              (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2) / (S.B p.1 p.2) ^ 2) :=
          (((continuous_const.mul (hxiS_c.pow 3)).div
            (continuous_const.mul (S.B_smooth.continuous.pow 2))
            (fun p => mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2))))).mul
            (continuous_const.sub (continuous_const.mul (hxiS_c.pow 2)))).div
            (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
        rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
        refine ⟨K, fun p hp => ?_⟩
        have h1 : |2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
            (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2) / (S.B p.1 p.2) ^ 2| ≤ K := by
          simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
        have hrew : DenF p.1 p.2 = (sCell ι N p.1 p.2) ^ 2 *
            (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
              (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2) / (S.B p.1 p.2) ^ 2) := by simp only [DenF]; ring
        rw [hrew, abs_mul, abs_pow]
        have hsin2 : |sCell ι N p.1 p.2| ^ 2 ≤ 1 := by
          simp only [sCell]
          nlinarith [Real.abs_sin_le_one (p.1 - ι * (p.2 - zetaCenter N p.2)), abs_nonneg (Real.sin (p.1 - ι * (p.2 - zetaCenter N p.2)))]
        calc |sCell ι N p.1 p.2| ^ 2 * |2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
              (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2) / (S.B p.1 p.2) ^ 2|
            ≤ 1 * K := mul_le_mul hsin2 h1 (abs_nonneg _) zero_le_one
          _ = K := one_mul K
    unfold torusIntegral
    simp_rw [intervalIntegral.integral_of_le h2pi]
    rw [← MeasureTheory.integral_prod _ hIF, ← MeasureTheory.integral_prod _ hIU]
    exact MeasureTheory.integral_mono hIF hIU (fun p => hpt_den p.1 p.2)
  have hZinv_hi : S.Z⁻¹ ≤ (1 + 2 * ε) ^ 2 / (4 * Real.pi ^ 2) := by
    have h1 : 4 * Real.pi ^ 2 / (1 + 2 * ε) ^ 2 ≤ S.Z := by
      refine le_trans ?_ hZ.1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hinv := inv_anti₀ (by positivity : 0 < 4 * Real.pi ^ 2 / (1 + 2 * ε) ^ 2) h1
    rwa [inv_div] at hinv
  have hDenF_nn : 0 ≤ torusIntegral DenF := by
    have h := fsa_nonneg S (f := fun θ ζ => (sCell ι N θ ζ) ^ 2 *
      (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)))
      (fun θ ζ => by
      have hx2 : (xiStar ε δ N θ ζ) ^ 2 ≤ 1 := by
        unfold xiStar; rw [Real.sq_sqrt (le_max_left _ _)]
        refine max_le (by norm_num) ?_
        have : 0 ≤ (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt hBstar_pos)) (le_of_lt (S.B_pos θ ζ))
        linarith
      have : 0 ≤ 1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2 := by linarith
      have hxnn : 0 ≤ xiStar ε δ N θ ζ := Real.sqrt_nonneg _
      positivity)
    unfold BoozerSurface.fsa at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.mpr (Z_pos S))
  have hle1 : twoHarmonicCellDen ε δ ι N hδ hδε hε4 ≤
      ((1 + 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) * torusIntegral DenU := by
    change S.Z⁻¹ * torusIntegral DenF ≤ _
    exact mul_le_mul hZinv_hi hDen_le_int hDenF_nn (by positivity)
  refine le_trans hle1 ?_
  rw [hDenU_int]
  have h2ε : (2 * ε) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hεpos)]
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h23]
  rw [h2ε]
  have h1m2 : 0 < 1 - 2 * ε := by linarith
  have hrew : ((1 + 2 * ε) ^ 2 / (4 * Real.pi ^ 2)) *
      ((Real.pi + 2 * Real.pi * (2 * (|ι| * Real.pi / (N : ℝ)) + (|ι| * Real.pi / (N : ℝ)) ^ 2)) *
        (2 * (2 * Real.sqrt 2 * ε ^ (3 / 2 : ℝ) * (8 / 3 : ℝ)) / (3 * (1 - 2 * ε) ^ 4))) =
      (8 * Real.sqrt 2 / (9 * Real.pi)) * ε ^ (3 / 2 : ℝ) *
        (((1 + 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4) *
          (1 + 4 * (|ι| * Real.pi / (N : ℝ)) + 2 * (|ι| * Real.pi / (N : ℝ)) ^ 2)) := by
    field_simp [Real.pi_ne_zero, ne_of_gt h1m2]; ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfac1 : (1 + 2 * ε) ^ 2 / (1 - 2 * ε) ^ 4 ≤ 1 + 24 * ε := by
    rw [div_le_iff₀ (pow_pos h1m2 4)]
    nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
  have hιN_le : |ι| / (N : ℝ) ≤ 1 / 200 := by linarith [div_nonneg (le_of_lt hδ) (le_of_lt hεpos)]
  have hfac2 : 1 + 4 * (|ι| * Real.pi / (N : ℝ)) + 2 * (|ι| * Real.pi / (N : ℝ)) ^ 2 ≤ 1 + 14 * (|ι| / (N : ℝ)) := by
    have h1 : |ι| * Real.pi / (N : ℝ) = Real.pi * (|ι| / (N : ℝ)) := by ring
    rw [h1]
    have hu_nn : 0 ≤ |ι| / (N : ℝ) := div_nonneg (abs_nonneg ι) (le_of_lt hNpos)
    have hpiu : Real.pi * (|ι| / (N : ℝ)) ≤ 3.2 * (1 / 200) := by nlinarith
    have hpiu_nn : 0 ≤ Real.pi * (|ι| / (N : ℝ)) := by positivity
    nlinarith
  have hprod := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  refine le_trans hprod ?_
  have hε200 : ε ≤ 1 / 200 := by linarith [div_nonneg (le_of_lt hδ) (le_of_lt hεpos), div_nonneg (abs_nonneg ι) (le_of_lt hNpos)]
  simp only [η]
  nlinarith [div_nonneg (le_of_lt hδ) (le_of_lt hεpos), div_nonneg (abs_nonneg ι) (le_of_lt hNpos)]

private lemma twoHarmonic_cellDen_pos {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 16)
    (hsmall : ε + δ / ε + |ι| / (N : ℝ) ≤ 1 / 200) :
    let hε4 : ε < 1 / 4 := by linarith
    0 < twoHarmonicCellDen ε δ ι N hδ hδε hε4 := by
  intro hε4
  set S := twoHarmonicSurface ε δ ι N hδ hδε hε4
  have hεpos : 0 < ε := lt_trans hδ hδε
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hBstar_pos : 0 < 1 + ε - δ := by linarith
  have hZ := twoHarmonic_Z_bounds (ι := ι) (N := N) hδ hδε hε4
  have hs_diff := fun θ ζ => twoHarmonic_sCell_sub_sin_le (ι := ι) hN θ ζ
  have hxiS_bounds := fun θ ζ => twoHarmonic_xiStar_cube_bounds (N := N) hδ hδε hε4 θ ζ
  have hI_box : ∀ (g : ℝ → ℝ → ℝ), Measurable (fun p : ℝ × ℝ => g p.1 p.2) →
      (∃ K, ∀ p ∈ torusBox, |g p.1 p.2| ≤ K) →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => g p.1 p.2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    intro g hg ⟨K, hK⟩
    refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable K ?_
    rw [MeasureTheory.Measure.prod_restrict,
      MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun p hp => by simpa only [Real.norm_eq_abs] using hK p hp
  have hzc_m : Measurable (zetaCenter N) := by
    unfold zetaCenter
    exact (measurable_from_top.comp (Int.measurable_floor.comp (((measurable_const.mul measurable_id).div_const _).add_const _))).mul_const _
  have hs_m : Measurable (fun p : ℝ × ℝ => sCell ι N p.1 p.2) :=
    Real.continuous_sin.measurable.comp
      (measurable_fst.sub (measurable_const.mul (measurable_snd.sub (hzc_m.comp measurable_snd))))
  have hxiS_c : Continuous (fun p : ℝ × ℝ => xiStar ε δ N p.1 p.2) :=
    Real.continuous_sqrt.comp (continuous_const.max
      (continuous_const.sub (continuous_const.mul S.B_smooth.continuous)))
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  set η : ℝ := ε + δ / ε + |ι| / (N : ℝ)
  have hNum_lb := twoHarmonic_cellNum_lb (ι := ι) hN hδ hδε hε hsmall
  have hNum_pos : 0 < twoHarmonicCellNum ε δ ι N hδ hδε hε4 :=
    lt_of_lt_of_le (by
      have h1m : 0 < 1 - 30 * η := by linarith
      have hε32 : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hεpos _
      positivity) hNum_lb
  have hDen_nn : 0 ≤ twoHarmonicCellDen ε δ ι N hδ hδε hε4 := fsa_nonneg S (fun θ ζ => by
    have hx2 : (xiStar ε δ N θ ζ) ^ 2 ≤ 1 := by
      unfold xiStar; rw [Real.sq_sqrt (le_max_left _ _)]
      refine max_le (by norm_num) ?_
      have : 0 ≤ (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt hBstar_pos)) (le_of_lt (S.B_pos θ ζ))
      linarith
    have : 0 ≤ 1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2 := by linarith
    have hxnn : 0 ≤ xiStar ε δ N θ ζ := Real.sqrt_nonneg _
    positivity)
  refine lt_of_le_of_ne hDen_nn fun h0 => ?_
  -- If Den = 0 then for EVERY θ ζ, the integrand of Den is 0 (wait: apply AM-GM with h = 0 and arbitrary t > 0!)
  -- Actually even simpler: directly use hhardy_pt + AM-GM with t = 1 against a fixed continuous upper bound!
  -- For ANY t > 0: 2 t * Num ≤ ⟨κ_2 γ²⟩ + t² * Den = ⟨κ_2 γ²⟩, impossible as t → ∞ since Num > 0!
  have hDen0 : twoHarmonicCellDen ε δ ι N hδ hδε hε4 = 0 := h0.symm
  set M := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
  -- Choose t = (M + 1) / Num > 0 and apply pointwise AM–GM on torusBox!
  set t := (M + 1) / twoHarmonicCellNum ε δ ι N hδ hδε hε4
  have hM_nn : 0 ≤ M := fsa_nonneg S (fun θ ζ => mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))
  have ht_pos : 0 < t := div_pos (by linarith) hNum_pos
  -- Pointwise: 2 * t * Num_integrand ≤ κ_2 γ² + t² * Den_integrand
  have hpt : ∀ θ ζ : ℝ,
      2 * t * (sCell ι N θ ζ * S.gamma θ ζ * ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5))) ≤
        kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 +
          t ^ 2 * ((sCell ι N θ ζ) ^ 2 * (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2))) := by
    intro θ ζ
    -- By law3_hardy_1d + Cauchy-Schwarz at (θ, ζ):
    set x := xiStar ε δ N θ ζ
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hBmax := twoHarmonic_Bmax (ι := ι) hN hδ hδε hε4
    have hx_le_xit : x ≤ S.xi_t θ ζ := by
      unfold BoozerSurface.xi_t; simp only [x, xiStar]
      refine Real.sqrt_le_sqrt ?_; rw [hBmax]
      refine max_le (by rw [sub_nonneg, div_le_one (by linarith)]; exact (twoHarmonic_B_bounds hδ hδε hε4 θ ζ).2) ?_
      have hle : (1 + ε + δ)⁻¹ ≤ (1 + ε - δ)⁻¹ := inv_anti₀ hBstar_pos (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (S.B_pos θ ζ))
      have hdiv : S.B θ ζ / (1 + ε + δ) = (1 + ε + δ)⁻¹ * S.B θ ζ := by ring
      change 1 - (1 + ε - δ)⁻¹ * S.B θ ζ ≤ 1 - S.B θ ζ / (1 + ε + δ)
      linarith
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx_le_xit (xi_t_bounds S θ ζ).2
    have h1d := law3_hardy_1d hx_nn hx_lt1
      (w := fun ξ => (x ^ 2 - ξ ^ 2) / S.B θ ζ) (w' := fun ξ => (-2 * ξ) / S.B θ ζ)
      (fun ξ _ => by have h1 := ((hasDerivAt_const ξ (x ^ 2)).sub (hasDerivAt_pow 2 ξ)).div_const (S.B θ ζ); convert h1 using 1; ring)
      (by fun_prop) (by ring)
    have hI1 : ∫ ξ in (0 : ℝ)..x, ((x ^ 2 - ξ ^ 2) / S.B θ ζ) * ((1 + ξ ^ 2) / 2) =
        x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5) := by
      have h1 : ∀ ξ, ((x ^ 2 - ξ ^ 2) / S.B θ ζ) * ((1 + ξ ^ 2) / 2) =
          (S.B θ ζ)⁻¹ * ((x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)) := fun ξ => by ring
      simp_rw [h1, intervalIntegral.integral_const_mul]
      have hd2 : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (x ^ 2 * t + ((x ^ 2 - 1) / 3) * t ^ 3 - t ^ 5 / 5))
            ((x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)) ξ := by
        intro ξ _
        have h := (((hasDerivAt_id' ξ).const_mul (x ^ 2)).add
          ((hasDerivAt_pow 3 ξ).const_mul ((x ^ 2 - 1) / 3)) |>.sub
          ((hasDerivAt_pow 5 ξ).div_const 5)).const_mul (1 / 2 : ℝ)
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        ((by fun_prop : Continuous fun ξ : ℝ => (x ^ 2 - ξ ^ 2) * ((1 + ξ ^ 2) / 2)).intervalIntegrable _ _)]
      field_simp [ne_of_gt (S.B_pos θ ζ)]; ring
    have hI2 : (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, (1 - ξ ^ 2) * ((-2 * ξ) / S.B θ ζ) ^ 2 =
        2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2) := by
      have h1 : ∀ ξ, (1 - ξ ^ 2) * ((-2 * ξ) / S.B θ ζ) ^ 2 =
          (2 / (S.B θ ζ) ^ 2) * ((1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2) := fun ξ => by ring
      simp_rw [h1, intervalIntegral.integral_const_mul]
      have hd2 : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3 - (2 / 5 : ℝ) * t ^ 5)
            ((1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2) ξ := by
        intro ξ _
        have h := ((hasDerivAt_pow 3 ξ).const_mul (2 / 3 : ℝ)).sub ((hasDerivAt_pow 5 ξ).const_mul (2 / 5 : ℝ))
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        ((by fun_prop : Continuous fun ξ : ℝ => (1 / 2 : ℝ) * (1 - ξ ^ 2) * (-2 * ξ) ^ 2).intervalIntegrable _ _)]
      field_simp [ne_of_gt (S.B_pos θ ζ)]; ring
    rw [hI1, hI2] at h1d
    have hκ_mono : kappa2 x ≤ kappa2 (S.xi_t θ ζ) := by
      rw [kappa2_eq_integral hx_nn hx_lt1, kappa2_eq_integral (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2]
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := S.xi_t θ ζ)
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hx_nn]
          exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun ξ hξ => by nlinarith [hξ.1, hξ.2])))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hx_le_xit]
          exact ContinuousOn.div (by fun_prop) (by fun_prop)
            (fun ξ hξ => by nlinarith [hξ.1, hξ.2, (xi_t_bounds S θ ζ).2])))]
      have hnn : 0 ≤ ∫ ξ in x..(S.xi_t θ ζ), 2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2) :=
        intervalIntegral.integral_nonneg hx_le_xit fun ξ hξ => by
          have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2, (xi_t_bounds S θ ζ).2]
          positivity
      linarith
    have hDp_nn : 0 ≤ 2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2) := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ 1 - (3 / 5 : ℝ) * x ^ 2 := by linarith
      positivity
    have hsq : (sCell ι N θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5))) ^ 2 ≤
        kappa2 (S.xi_t θ ζ) * ((sCell ι N θ ζ) ^ 2 * (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2))) := by
      have h1 := le_trans h1d (mul_le_mul_of_nonneg_right hκ_mono hDp_nn)
      rw [mul_pow]; nlinarith [sq_nonneg (sCell ι N θ ζ)]
    have hκ_nn := kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2
    have hD_nn : 0 ≤ (sCell ι N θ ζ) ^ 2 * (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2)) :=
      mul_nonneg (sq_nonneg _) hDp_nn
    have habs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hκ_nn] at habs
    have hle := le_abs_self (2 * t * (sCell ι N θ ζ * S.gamma θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5))))
    have habs_eq : |2 * t * (sCell ι N θ ζ * S.gamma θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5)))| =
        2 * t * |S.gamma θ ζ| * |sCell ι N θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5))| := by
      have hrew : 2 * t * (sCell ι N θ ζ * S.gamma θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5))) =
          (2 * t) * S.gamma θ ζ * (sCell ι N θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5))) := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
    rw [habs_eq] at hle
    have hsq_nn : 0 ≤ (Real.sqrt (kappa2 (S.xi_t θ ζ)) * |S.gamma θ ζ| -
        t * Real.sqrt ((sCell ι N θ ζ) ^ 2 * (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2)))) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hκ_nn, Real.sq_sqrt hD_nn, sq_abs] at hsq_nn
    have hcs1 : 2 * t * |S.gamma θ ζ| * |sCell ι N θ ζ * (x ^ 3 / (3 * S.B θ ζ) * (1 + x ^ 2 / 5))| ≤
        2 * t * |S.gamma θ ζ| * (Real.sqrt (kappa2 (S.xi_t θ ζ)) *
          Real.sqrt ((sCell ι N θ ζ) ^ 2 * (2 * x ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * x ^ 2)))) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    linarith
  -- Integrate hpt on torusBox to get 2 * t * Num ≤ M + t² * Den = M, contradicting 2 * (M + 1) ≤ M!
  have hγ_c : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
    unfold BoozerSurface.gamma
    exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
      (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
      (continuous_const.mul S.B_smooth.continuous)
      (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
  set gL : ℝ → ℝ → ℝ := fun θ ζ =>
    2 * t * (sCell ι N θ ζ * S.gamma θ ζ * ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5))) / (S.B θ ζ) ^ 2
  set gR1 : ℝ → ℝ → ℝ := fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2 / (S.B θ ζ) ^ 2
  set gR2 : ℝ → ℝ → ℝ := fun θ ζ =>
    t ^ 2 * ((sCell ι N θ ζ) ^ 2 * (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2))) / (S.B θ ζ) ^ 2
  have hIL := hI_box gL
    ((measurable_const.mul ((hs_m.mul hγ_c.measurable).mul
      (((hxiS_c.measurable.pow_const 3).div (measurable_const.mul S.B_smooth.continuous.measurable)).mul
        (measurable_const.add ((hxiS_c.measurable.pow_const 2).div_const 5))))).div
      (S.B_smooth.continuous.measurable.pow_const 2))
    (by
      have hc : Continuous (fun p : ℝ × ℝ => 2 * t * (S.gamma p.1 p.2 *
          ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) * (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5))) / (S.B p.1 p.2) ^ 2) :=
        (continuous_const.mul (hγ_c.mul (((hxiS_c.pow 3).div (continuous_const.mul S.B_smooth.continuous)
          (fun p => mul_ne_zero (by norm_num) (ne_of_gt (S.B_pos p.1 p.2)))).mul
          (continuous_const.add ((hxiS_c.pow 2).div_const 5))))).div
          (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun p hp => ?_⟩
      have h1 : |2 * t * (S.gamma p.1 p.2 * ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) *
          (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5))) / (S.B p.1 p.2) ^ 2| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hrew : gL p.1 p.2 = sCell ι N p.1 p.2 * (2 * t * (S.gamma p.1 p.2 *
          ((xiStar ε δ N p.1 p.2) ^ 3 / (3 * S.B p.1 p.2) * (1 + (xiStar ε δ N p.1 p.2) ^ 2 / 5))) / (S.B p.1 p.2) ^ 2) := by
        simp only [gL]; ring
      rw [hrew, abs_mul]
      calc |sCell ι N p.1 p.2| * _ ≤ 1 * K := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
        _ = K := one_mul K)
  have hIR1 : MeasureTheory.Integrable (fun p : ℝ × ℝ => gR1 p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hc : Continuous (fun p : ℝ × ℝ => gR1 p.1 p.2) :=
      ((continuous_kappa2_xi_t S).mul (hγ_c.pow 2)).div (S.B_smooth.continuous.pow 2)
        (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hIR2 := hI_box gR2
    ((measurable_const.mul ((hs_m.pow_const 2).mul
      (((measurable_const.mul (hxiS_c.measurable.pow_const 3)).div
        (measurable_const.mul (S.B_smooth.continuous.measurable.pow_const 2))).mul
        (measurable_const.sub (measurable_const.mul (hxiS_c.measurable.pow_const 2)))))).div
      (S.B_smooth.continuous.measurable.pow_const 2))
    (by
      have hc : Continuous (fun p : ℝ × ℝ => t ^ 2 *
          (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) /
            (S.B p.1 p.2) ^ 2) :=
        (continuous_const.mul (((continuous_const.mul (hxiS_c.pow 3)).div
          (continuous_const.mul (S.B_smooth.continuous.pow 2))
          (fun p => mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2))))).mul
          (continuous_const.sub (continuous_const.mul (hxiS_c.pow 2))))).div
          (S.B_smooth.continuous.pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn with ⟨K, hK⟩
      refine ⟨K, fun p hp => ?_⟩
      have h1 : |t ^ 2 * (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
          (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) / (S.B p.1 p.2) ^ 2| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
      have hrew : gR2 p.1 p.2 = (sCell ι N p.1 p.2) ^ 2 * (t ^ 2 * (2 * (xiStar ε δ N p.1 p.2) ^ 3 / (3 * (S.B p.1 p.2) ^ 2) *
          (1 - (3 / 5 : ℝ) * (xiStar ε δ N p.1 p.2) ^ 2)) / (S.B p.1 p.2) ^ 2) := by simp only [gR2]; ring
      rw [hrew, abs_mul, abs_pow]
      have hsin2 : |sCell ι N p.1 p.2| ^ 2 ≤ 1 := by
        simp only [sCell]
        nlinarith [Real.abs_sin_le_one (p.1 - ι * (p.2 - zetaCenter N p.2)), abs_nonneg (Real.sin (p.1 - ι * (p.2 - zetaCenter N p.2)))]
      calc |sCell ι N p.1 p.2| ^ 2 * _ ≤ 1 * K := mul_le_mul hsin2 h1 (abs_nonneg _) zero_le_one
        _ = K := one_mul K)
  have hint_le : torusIntegral gL ≤ torusIntegral gR1 + torusIntegral gR2 := by
    unfold torusIntegral; simp_rw [intervalIntegral.integral_of_le h2pi]
    rw [← MeasureTheory.integral_prod _ hIL, ← MeasureTheory.integral_prod _ hIR1,
      ← MeasureTheory.integral_prod _ hIR2, ← MeasureTheory.integral_add hIR1 hIR2]
    refine MeasureTheory.integral_mono hIL (hIR1.add hIR2) fun p => ?_
    simp only [gL, gR1, gR2]; rw [← add_div]
    exact div_le_div_of_nonneg_right (hpt p.1 p.2) (sq_nonneg _)
  have hcomb := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt (Z_pos S)))
  rw [mul_add] at hcomb
  have hL_eq : S.Z⁻¹ * torusIntegral gL = 2 * t * twoHarmonicCellNum ε δ ι N hδ hδε hε4 := by
    simp only [twoHarmonicCellNum, twoHarmonicCellNumS, BoozerSurface.fsa]
    have hfun : gL = fun θ ζ => (2 * t) * (sCell ι N θ ζ * S.gamma θ ζ *
        ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5)) / (S.B θ ζ) ^ 2) := by
      ext θ ζ; simp only [gL]; ring
    rw [hfun, torusIntegral_const_mul]; ring
  have hR2_eq : S.Z⁻¹ * torusIntegral gR2 = t ^ 2 * twoHarmonicCellDen ε δ ι N hδ hδε hε4 := by
    simp only [twoHarmonicCellDen, twoHarmonicCellDenS, BoozerSurface.fsa]
    have hfun : gR2 = fun θ ζ => (t ^ 2) * ((sCell ι N θ ζ) ^ 2 *
        (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) * (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)) / (S.B θ ζ) ^ 2) := by
      ext θ ζ; simp only [gR2]; ring
    rw [hfun, torusIntegral_const_mul]; ring
  rw [hL_eq, hR2_eq, hDen0, mul_zero, add_zero] at hcomb
  have h2t : 2 * t * twoHarmonicCellNum ε δ ι N hδ hδε hε4 = 2 * (M + 1) := by
    simp only [t]; field_simp [ne_of_gt hNum_pos]
  change _ ≤ M at hcomb
  linarith

/-- **Law 3(ii) Quantitative Lower Bound on Cell Trial Quotient (and `law3ContourInf`):**
For `0 < δ < ε ≤ 1 / 16`, `N ≥ 1`, and `η := ε + δ / ε + |ι| / N ≤ 1 / 200`:
`0 < twoHarmonicCellDen` and
`(2√2 / (9π)) δ² ε^(3/2) * (1 - 120 * (ε + δ / ε + |ι| / N)) ≤ twoHarmonicCellNum² / twoHarmonicCellDen ≤ law3ContourInf S`! -/
theorem law3_twoHarmonic_lower_bound {ε δ ι : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 16)
    (hsmall : ε + δ / ε + |ι| / (N : ℝ) ≤ 1 / 200) :
    let hε4 : ε < 1 / 4 := by linarith
    let S := twoHarmonicSurface ε δ ι N hδ hδε hε4
    0 < twoHarmonicCellDen ε δ ι N hδ hδε hε4 ∧
    (2 * Real.sqrt 2 / (9 * Real.pi)) * δ ^ 2 * ε ^ (3 / 2 : ℝ) *
      (1 - 120 * (ε + δ / ε + |ι| / (N : ℝ))) ≤
      (twoHarmonicCellNum ε δ ι N hδ hδε hε4) ^ 2 / twoHarmonicCellDen ε δ ι N hδ hδε hε4 ∧
    (twoHarmonicCellNum ε δ ι N hδ hδε hε4) ^ 2 / twoHarmonicCellDen ε δ ι N hδ hδε hε4 ≤
      law3ContourInf S := by
  intro hε4 S
  have hεpos : 0 < ε := lt_trans hδ hδε
  set η : ℝ := ε + δ / ε + |ι| / (N : ℝ)
  have hNum_lb := twoHarmonic_cellNum_lb (ι := ι) hN hδ hδε hε hsmall
  have hDen_ub := twoHarmonic_cellDen_ub (ι := ι) hN hδ hδε hε hsmall
  have hDen_pos := twoHarmonic_cellDen_pos (ι := ι) hN hδ hδε hε hsmall
  -- 4. Combine Num² / Den lower bound and twoHarmonic_cell_le_contourInf!
  refine ⟨hDen_pos, ?_, twoHarmonic_cell_le_contourInf hN hδ hδε hε4 hDen_pos⟩
  have h1m30_pos : 0 < 1 - 30 * η := by linarith
  have h1p40_pos : 0 < 1 + 40 * η := by positivity
  have hNum_sq : ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η)) ^ 2 ≤
      (twoHarmonicCellNum ε δ ι N hδ hδε hε4) ^ 2 :=
    pow_le_pow_left₀ (by have := Real.rpow_pos_of_pos hεpos (3 / 2 : ℝ); positivity) hNum_lb 2
  have hquot : ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η)) ^ 2 /
      ((8 * Real.sqrt 2 / (9 * Real.pi)) * ε ^ (3 / 2 : ℝ) * (1 + 40 * η)) ≤
      (twoHarmonicCellNum ε δ ι N hδ hδε hε4) ^ 2 / twoHarmonicCellDen ε δ ι N hδ hδε hε4 :=
    div_le_div₀ (sq_nonneg _) hNum_sq hDen_pos hDen_ub
  refine le_trans ?_ hquot
  have hε32_pos : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hεpos _
  have hrew : ((4 * Real.sqrt 2 / (9 * Real.pi)) * δ * ε ^ (3 / 2 : ℝ) * (1 - 30 * η)) ^ 2 /
      ((8 * Real.sqrt 2 / (9 * Real.pi)) * ε ^ (3 / 2 : ℝ) * (1 + 40 * η)) =
      (2 * Real.sqrt 2 / (9 * Real.pi)) * δ ^ 2 * ε ^ (3 / 2 : ℝ) * ((1 - 30 * η) ^ 2 / (1 + 40 * η)) := by
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hsq2, ne_of_gt hε32_pos, ne_of_gt h1p40_pos]
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ h1p40_pos]
  have hη_nn : 0 ≤ η := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    simp only [η]; positivity
  nlinarith [sq_nonneg η]

/-- **Theorem 5.1(ii) — Constant-1 Asymptotic Sharpness Limit (Eq. (28)):**
Along any sequence `(ε_k, δ_k, N_k)` with `0 < δ_k < ε_k < 1/4`, `N_k ≥ 1`,
`ε_k → 0⁺`, `δ_k / ε_k → 0⁺`, and `N_k → ∞` (fixed `ι`), the normalized cell Rayleigh
quotient, `law3ContourInf`, `law3TwoTermInf`, and `⟨κ_2(ξ_t) γ²⟩_ψ` ALL converge to `1`
when divided by `(2√2 / (9π)) δ_k² ε_k^(3/2)`! -/
theorem law3_twoHarmonic_sharpness_limit (ι : ℝ)
    (ε δ : ℕ → ℝ) (N : ℕ → ℕ)
    (hδ : ∀ k, 0 < δ k) (hδε : ∀ k, δ k < ε k) (hε4 : ∀ k, ε k < 1 / 4) (hN : ∀ k, 1 ≤ N k)
    (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hδε_lim : Filter.Tendsto (fun k => δ k / ε k) Filter.atTop (nhds 0))
    (hN_lim : Filter.Tendsto (fun k => (N k : ℝ)) Filter.atTop Filter.atTop) :
    let scale := fun k => (2 * Real.sqrt 2 / (9 * Real.pi)) * (δ k) ^ 2 * (ε k) ^ (3 / 2 : ℝ)
    Filter.Tendsto (fun k =>
      ((twoHarmonicCellNum (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) ^ 2 /
        twoHarmonicCellDen (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k)
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun k =>
      law3ContourInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k)
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun k =>
      law3TwoTermInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k)
      Filter.atTop (nhds 1) := by
  intro scale
  have hιN_lim : Filter.Tendsto (fun k => |ι| / (N k : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := |ι|)).mul (tendsto_inv_atTop_zero.comp hN_lim)
  set η : ℕ → ℝ := fun k => ε k + δ k / ε k + |ι| / (N k : ℝ)
  have hη_lim : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have h := (hε_lim.add hδε_lim).add hιN_lim
    simpa [η] using h
  have hev : ∀ᶠ k in Filter.atTop, ε k ≤ 1 / 16 ∧ η k ≤ 1 / 200 := by
    have h1 : ∀ᶠ k in Filter.atTop, ε k < 1 / 16 :=
      hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
    have h2 : ∀ᶠ k in Filter.atTop, η k < 1 / 200 :=
      hη_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200))
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨le_of_lt hk1, le_of_lt hk2⟩
  have hscale_pos : ∀ k, 0 < scale k := fun k => by
    have hδk : 0 < δ k := hδ k
    have hεpos : 0 < ε k := lt_trans (hδ k) (hδε k)
    have hε32 : 0 < (ε k) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hεpos _
    simp only [scale]; positivity
  have hlo_lim : Filter.Tendsto (fun k => 1 - 120 * η k) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hη_lim.const_mul 120)
  have hhi_lim : Filter.Tendsto (fun k => 1 + 200 * η k) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hη_lim.const_mul 200)
  have hchain : ∀ᶠ k in Filter.atTop,
      1 - 120 * η k ≤
        ((twoHarmonicCellNum (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) ^ 2 /
          twoHarmonicCellDen (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k ∧
      ((twoHarmonicCellNum (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) ^ 2 /
        twoHarmonicCellDen (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k ≤
        law3ContourInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k ∧
      law3ContourInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k ≤
        law3TwoTermInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k ∧
      law3TwoTermInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) / scale k ≤
        1 + 200 * η k := by
    filter_upwards [hev] with k ⟨hk1, hk2⟩
    have hlo := law3_twoHarmonic_lower_bound (ι := ι) (hN k) (hδ k) (hδε k) hk1 hk2
    have hup := law3_twoHarmonic_upper_bound (ι := ι) (hN k) (hδ k) (hδε k) hk1
    have hsp := hscale_pos k
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ hsp).mpr (by simpa only [scale, η, mul_comm (1 - 120 * η k)] using hlo.2.1)
    · exact div_le_div_of_nonneg_right hlo.2.2 (le_of_lt hsp)
    · exact div_le_div_of_nonneg_right hup.1 (le_of_lt hsp)
    · have hη_ge : ε k + δ k / ε k ≤ η k := by simp only [η]; linarith [div_nonneg (abs_nonneg ι) (Nat.cast_nonneg (N k))]
      have hup' := le_trans hup.2.1 hup.2.2
      have hup'' : law3TwoTermInf (twoHarmonicSurface (ε k) (δ k) ι (N k) (hδ k) (hδε k) (hε4 k)) ≤
          scale k * (1 + 200 * η k) :=
        le_trans hup' (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hsp))
      exact (div_le_iff₀ hsp).mpr (by simpa only [mul_comm (1 + 200 * η k)] using hup'')
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hchain.mono fun k hk => hk.1)
      (hchain.mono fun k hk => le_trans hk.2.1 (le_trans hk.2.2.1 hk.2.2.2))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hchain.mono fun k hk => le_trans hk.1 hk.2.1)
      (hchain.mono fun k hk => le_trans hk.2.2.1 hk.2.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hchain.mono fun k hk => le_trans hk.1 (le_trans hk.2.1 hk.2.2.1))
      (hchain.mono fun k hk => hk.2.2.2)

end TwoHarmonicSharpness

end NeoclassicalLaws
