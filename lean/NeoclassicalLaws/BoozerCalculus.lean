-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Concrete Boozer Toroidal Calculus, `L²(Σ_ψ)` Bridge, and Elementary Kernels

Proves all concrete geometric, periodic-IBP, and elementary 1D calculus identities
used across Lemma 2.1 and Laws 1, 3, 4:
1. Elementary 1D kernels: `hasDerivAt_kappa2`, `kappa2_eq_integral`, `kappa2_nonneg`,
   `kappa2_asymptotic_bounds`, `nemov_ibp_deriv`, `nemov_normalization_factor`.
2. Smooth `2π`-periodic helper API (`hasDerivAt_dθ`/`hasDerivAt_dζ`, smoothness & periodicity of partial derivatives,
   `torusIntegral` linearity and Fubini swap).
3. Boozer surface bounds: `0 < Bmin ≤ B ≤ Bmax`, `0 < Z`, `B2Avg = 4π² / Z`, `0 < B2Avg`.
4. Periodic 2D integration by parts: `torusIntegral (dθ f) = 0`, `torusIntegral (dζ f) = 0`,
   `fsa S (gamma S) = 0`.
5. **Lemma 2.1(b):** Existence and uniqueness of smooth normalized `h_PS` (`lemma2_1b_existsUnique_hPS`).
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

section ElementaryCalculus

/-- Exact derivative of `κ_2(x)` on `(-1, 1)`:
`κ_2'(x) = 2 (x / 2 + x³ / 6)² / (1 - x²)`. -/
theorem hasDerivAt_kappa2 {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt kappa2 (2 * (x / 2 + x ^ 3 / 6) ^ 2 / (1 - x ^ 2)) x := by
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hdiv_pos : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  have hartanh : HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
    have hEq : Real.artanh =ᶠ[nhds x] fun t => (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)) := by
      filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) ⟨hx0, hx1⟩] with t ht
      have hpos : 0 ≤ (1 + t) / (1 - t) := div_nonneg (by linarith [ht.1]) (by linarith [ht.2])
      unfold Real.artanh
      rw [Real.log_sqrt hpos]; ring
    have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hquot : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      hnum.div hden (ne_of_gt h1mx)
    have hlog := (hquot.log (ne_of_gt hdiv_pos)).const_mul (1 / 2 : ℝ)
    have hderiv : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)))
        (1 / (1 - x ^ 2)) x := by
      convert hlog using 1
      field_simp [ne_of_gt h1px, ne_of_gt h1mx, h1mx2]
      ring
    exact hderiv.congr_of_eventuallyEq hEq
  unfold kappa2
  have h1 := hartanh.const_mul (16 : ℝ)
  have h2 := (hasDerivAt_id' x).const_mul (16 : ℝ)
  have h3 := (hasDerivAt_pow 3 x).const_mul (7 / 3 : ℝ)
  have h4 := (hasDerivAt_pow 5 x).const_mul (1 / 5 : ℝ)
  have hcomb : HasDerivAt
      (fun t : ℝ => (1 / 18 : ℝ) * (16 * Real.artanh t - 16 * t - 7 / 3 * t ^ 3 - 1 / 5 * t ^ 5))
      ((1 / 18 : ℝ) * (16 * (1 / (1 - x ^ 2)) - 16 * 1 - 7 / 3 * (3 * x ^ 2) - 1 / 5 * (5 * x ^ 4))) x := by
    have h3' : HasDerivAt (fun t : ℝ => 7 / 3 * t ^ 3) (7 / 3 * (3 * x ^ 2)) x := h3
    have h4' : HasDerivAt (fun t : ℝ => 1 / 5 * t ^ 5) (1 / 5 * (5 * x ^ 4)) x := h4
    exact (((h1.sub h2).sub h3').sub h4').const_mul (1 / 18 : ℝ)
  convert hcomb using 1
  field_simp [h1mx2]
  ring

/-- **Law 3(i) Elementary Identity (Eq. (24)):**
For every `x ∈ [0, 1)`, `κ_2(x) = ∫_0^x 2 (ξ/2 + ξ³/6)² / (1 - ξ²) dξ`. -/
theorem kappa2_eq_integral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    kappa2 x = ∫ ξ in (0 : ℝ)..x, 2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2) := by
  have h0 : kappa2 0 = 0 := by
    unfold kappa2 Real.artanh
    norm_num
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt kappa2 (2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2)) ξ := by
    intro ξ hξ
    rw [Set.uIcc_of_le hx0] at hξ
    exact hasDerivAt_kappa2 (by linarith [hξ.1]) (by linarith [hξ.2])
  have hcont : ContinuousOn (fun ξ : ℝ => 2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2))
      (Set.uIcc (0 : ℝ) x) := by
    rw [Set.uIcc_of_le hx0]
    refine ContinuousOn.div ?_ ?_ fun ξ hξ => by nlinarith [hξ.1, hξ.2]
    · fun_prop
    · fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  linarith [hftc, h0]

/-- Non-negativity of `κ_2(x)` on `[0, 1)`. -/
theorem kappa2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ kappa2 x := by
  rw [kappa2_eq_integral hx0 hx1]
  refine intervalIntegral.integral_nonneg hx0 fun ξ hξ => ?_
  have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  positivity

/-- Leading Taylor bound for `κ_2(x)` on `[0, 1/2]`:
`x³ / 6 ≤ κ_2(x) ≤ x³ / 6 + x⁵ / 3`. -/
theorem kappa2_asymptotic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ^ 3 / 6 ≤ kappa2 x ∧ kappa2 x ≤ x ^ 3 / 6 + x ^ 5 / 3 := by
  have hxlt : x < 1 := by linarith
  rw [kappa2_eq_integral hx0 hxlt]
  have hint_low : IntervalIntegrable (fun ξ : ℝ => ξ ^ 2 / 2) MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun ξ : ℝ => ξ ^ 2 / 2).intervalIntegrable 0 x
  have hint_up : IntervalIntegrable (fun ξ : ℝ => ξ ^ 2 / 2 + (5 / 3 : ℝ) * ξ ^ 4)
      MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun ξ : ℝ => ξ ^ 2 / 2 + (5 / 3 : ℝ) * ξ ^ 4).intervalIntegrable 0 x
  have hlow_int : ∫ ξ in (0 : ℝ)..x, ξ ^ 2 / 2 = x ^ 3 / 6 := by
    have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => t ^ 3 / 6) (ξ ^ 2 / 2) ξ := by
      intro ξ _
      have h := (hasDerivAt_pow 3 ξ).div_const (6 : ℝ)
      convert h using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_low
    simpa using hftc
  have hup_int : ∫ ξ in (0 : ℝ)..x, (ξ ^ 2 / 2 + (5 / 3 : ℝ) * ξ ^ 4) = x ^ 3 / 6 + x ^ 5 / 3 := by
    have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => t ^ 3 / 6 + t ^ 5 / 3) (ξ ^ 2 / 2 + (5 / 3 : ℝ) * ξ ^ 4) ξ := by
      intro ξ _
      have h := ((hasDerivAt_pow 3 ξ).div_const (6 : ℝ)).add ((hasDerivAt_pow 5 ξ).div_const (3 : ℝ))
      convert h using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_up
    simpa using hftc
  have hcont_mid : IntervalIntegrable (fun ξ : ℝ => 2 * (ξ / 2 + ξ ^ 3 / 6) ^ 2 / (1 - ξ ^ 2))
      MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx0]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ => by nlinarith [hξ.1, hξ.2]
  constructor
  · rw [← hlow_int]
    refine intervalIntegral.integral_mono_on hx0 hint_low hcont_mid fun ξ hξ => ?_
    have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  · rw [← hup_int]
    refine intervalIntegral.integral_mono_on hx0 hcont_mid hint_up fun ξ hξ => ?_
    have hden : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    rw [div_le_iff₀ hden]
    have hξ4 : ξ ^ 2 ≤ 1 / 4 := by nlinarith [hξ.1, hξ.2]
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]

/-- **Law 1(i) Fixed-`(θ, ζ)` IBP Derivative Identity (§3 Step 4):**
`d/dλ [-(1/6)(4 - λ b) √(1 - λ b)] = b (2 - λ b) / (4 √(1 - λ b))` for `λ b < 1`. -/
theorem nemov_ibp_deriv {b lam : ℝ} (hlt : lam * b < 1) :
    HasDerivAt (fun t : ℝ => -(1 / 6 : ℝ) * (4 - t * b) * Real.sqrt (1 - t * b))
      (b * (2 - lam * b) / (4 * Real.sqrt (1 - lam * b))) lam := by
  have hpos : 0 < 1 - lam * b := by linarith
  have h1 : HasDerivAt (fun t : ℝ => -(1 / 6 : ℝ) * (4 - t * b)) ((1 / 6 : ℝ) * b) lam := by
    have h := ((hasDerivAt_const lam (4 : ℝ)).sub ((hasDerivAt_id' lam).mul_const b)).const_mul (-(1 / 6 : ℝ))
    convert h using 1; ring
  have hin : HasDerivAt (fun t : ℝ => 1 - t * b) (-b) lam := by
    have h := (hasDerivAt_const lam (1 : ℝ)).sub ((hasDerivAt_id' lam).mul_const b)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * b))
      ((-b) / (2 * Real.sqrt (1 - lam * b))) lam := by
    have hrpow := hin.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
    have hEq : (fun t : ℝ => Real.sqrt (1 - t * b)) = (fun t : ℝ => (1 - t * b) ^ (1 / 2 : ℝ)) := by
      ext t; exact Real.sqrt_eq_rpow (1 - t * b)
    rw [hEq]
    convert hrpow using 1
    have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h12, Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow]
    have hsq_ne : Real.sqrt (1 - lam * b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hsq_ne]
  have hprod := h1.mul h2
  convert hprod using 1
  set s : ℝ := Real.sqrt (1 - lam * b)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs_sq : s ^ 2 = 1 - lam * b := Real.sq_sqrt (le_of_lt hpos)
  have hden_ne : 4 * s ≠ 0 := mul_ne_zero (by norm_num) hs_ne
  rw [div_eq_iff hden_ne]
  have h1 : (1 / 6 * b * s + -(1 / 6) * (4 - lam * b) * (-b / (2 * s))) * (4 * s) =
      (2 / 3 : ℝ) * b * s ^ 2 + (1 / 3 : ℝ) * b * (4 - lam * b) := by
    field_simp [hs_ne]
    ring
  rw [h1, hs_sq]
  ring

/-- **Law 1(i) Exact Nemov Prefactor Identity (§3 Step 4):**
`(2 √2 / (9 π ν)) * (π / (8 √2)) = 1 / (36 ν)` for `ν ≠ 0`. -/
theorem nemov_normalization_factor {ν : ℝ} (hν : ν ≠ 0) :
    (2 * Real.sqrt 2 / (9 * Real.pi * ν)) * (Real.pi / (8 * Real.sqrt 2)) = 1 / (36 * ν) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hν, hpi, hsq]
  ring

end ElementaryCalculus

section Smooth2DHelpers

lemma hasDerivAt_dθ {f : ℝ → ℝ → ℝ} (hs : IsSmooth2D f) (θ ζ : ℝ) :
    HasDerivAt (fun t : ℝ => f t ζ) (dθ f θ ζ) θ := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (θ, ζ) :=
    (hs.differentiable (by simp)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ => (t, ζ)) (1, 0) θ :=
    (hasDerivAt_id' θ).prodMk (hasDerivAt_const θ ζ)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt θ hline
  have hd : dθ f θ ζ = fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (θ, ζ) (1, 0) := hcomp.deriv
  rwa [hd]

lemma hasDerivAt_dζ {f : ℝ → ℝ → ℝ} (hs : IsSmooth2D f) (θ ζ : ℝ) :
    HasDerivAt (fun z : ℝ => f θ z) (dζ f θ ζ) ζ := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (θ, ζ) :=
    (hs.differentiable (by simp)).differentiableAt
  have hline : HasDerivAt (fun z : ℝ => (θ, z)) (0, 1) ζ :=
    (hasDerivAt_const ζ θ).prodMk (hasDerivAt_id' ζ)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt ζ hline
  have hd : dζ f θ ζ = fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (θ, ζ) (0, 1) := hcomp.deriv
  rwa [hd]

lemma isSmooth2D_dθ {f : ℝ → ℝ → ℝ} (hs : IsSmooth2D f) : IsSmooth2D (dθ f) := by
  unfold IsSmooth2D
  have heq : (fun p : ℝ × ℝ => dθ f p.1 p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (1, 0) := by
    ext ⟨θ, ζ⟩
    have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (θ, ζ) :=
      (hs.differentiable (by simp)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ => (t, ζ)) (1, 0) θ :=
      (hasDerivAt_id' θ).prodMk (hasDerivAt_const θ ζ)
    exact (hf.hasFDerivAt.comp_hasDerivAt θ hline).deriv
  rw [heq]
  exact (hs.fderiv_right (by simp)).clm_apply contDiff_const

lemma isSmooth2D_dζ {f : ℝ → ℝ → ℝ} (hs : IsSmooth2D f) : IsSmooth2D (dζ f) := by
  unfold IsSmooth2D
  have heq : (fun p : ℝ × ℝ => dζ f p.1 p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (0, 1) := by
    ext ⟨θ, ζ⟩
    have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (θ, ζ) :=
      (hs.differentiable (by simp)).differentiableAt
    have hline : HasDerivAt (fun z : ℝ => (θ, z)) (0, 1) ζ :=
      (hasDerivAt_const ζ θ).prodMk (hasDerivAt_id' ζ)
    exact (hf.hasFDerivAt.comp_hasDerivAt ζ hline).deriv
  rw [heq]
  exact (hs.fderiv_right (by simp)).clm_apply contDiff_const

lemma isPeriodic2Pi_dθ {f : ℝ → ℝ → ℝ} (hp : IsPeriodic2Pi f) : IsPeriodic2Pi (dθ f) := by
  intro θ ζ
  constructor
  · unfold dθ
    have hcomp : (fun t => f t ζ) = fun t => f (t + 2 * Real.pi) ζ := by
      ext t; exact (hp t ζ).1.symm
    conv_rhs => rw [hcomp]
    exact (deriv_comp_add_const (fun t => f t ζ) (2 * Real.pi) θ).symm
  · unfold dθ
    have hcomp : (fun t => f t (ζ + 2 * Real.pi)) = fun t => f t ζ := by
      ext t; exact (hp t ζ).2
    rw [hcomp]

lemma isPeriodic2Pi_dζ {f : ℝ → ℝ → ℝ} (hp : IsPeriodic2Pi f) : IsPeriodic2Pi (dζ f) := by
  intro θ ζ
  constructor
  · unfold dζ
    have hcomp : (fun z => f (θ + 2 * Real.pi) z) = fun z => f θ z := by
      ext z; exact (hp θ z).1
    rw [hcomp]
  · unfold dζ
    have hcomp : (fun z => f θ z) = fun z => f θ (z + 2 * Real.pi) := by
      ext z; exact (hp θ z).2.symm
    conv_rhs => rw [hcomp]
    exact (deriv_comp_add_const (fun z => f θ z) (2 * Real.pi) ζ).symm

/-- Fubini swap on `[0, 2π]²` for any continuous function `f : ℝ → ℝ → ℝ`. -/
lemma torusIntegral_swap {f : ℝ → ℝ → ℝ} (hc : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    torusIntegral f =
      ∫ ζ in (0 : ℝ)..(2 * Real.pi), (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ζ) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold torusIntegral
  simp_rw [intervalIntegral.integral_of_le h2pi]
  have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma torusIntegral_dθ_eq_zero {f : ℝ → ℝ → ℝ} (hs : IsSmooth2D f) (hp : IsPeriodic2Pi f) :
    torusIntegral (dθ f) = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ => dθ f p.1 p.2) := (isSmooth2D_dθ hs).continuous
  rw [torusIntegral_swap hcont]
  have hinner : ∀ ζ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), dθ f θ ζ = 0 := by
    intro ζ
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t => f t ζ) (dθ f θ ζ) θ :=
      fun θ _ => hasDerivAt_dθ hs θ ζ
    have hci : IntervalIntegrable (fun θ => dθ f θ ζ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    simpa using sub_eq_zero.mpr (hp 0 ζ).1
  simp [hinner]

lemma torusIntegral_dζ_eq_zero {f : ℝ → ℝ → ℝ} (hs : IsSmooth2D f) (hp : IsPeriodic2Pi f) :
    torusIntegral (dζ f) = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ => dζ f p.1 p.2) := (isSmooth2D_dζ hs).continuous
  unfold torusIntegral
  have hinner : ∀ θ : ℝ, ∫ ζ in (0 : ℝ)..(2 * Real.pi), dζ f θ ζ = 0 := by
    intro θ
    have hd : ∀ ζ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun z => f θ z) (dζ f θ ζ) ζ :=
      fun ζ _ => hasDerivAt_dζ hs θ ζ
    have hci : IntervalIntegrable (fun ζ => dζ f θ ζ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    simpa using sub_eq_zero.mpr (hp θ 0).2
  simp [hinner]

lemma torusIntegral_const (c : ℝ) : torusIntegral (fun _ _ => c) = c * (4 * Real.pi ^ 2) := by
  unfold torusIntegral
  simp [intervalIntegral.integral_const]
  ring

lemma torusIntegral_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    torusIntegral (fun θ ζ => c * f θ ζ) = c * torusIntegral f := by
  unfold torusIntegral
  simp only [intervalIntegral.integral_const_mul]

lemma torusIntegral_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    torusIntegral (fun θ ζ => f θ ζ + g θ ζ) = torusIntegral f + torusIntegral g := by
  unfold torusIntegral
  have hinner : ∀ θ : ℝ,
      ∫ ζ in (0 : ℝ)..(2 * Real.pi), (f θ ζ + g θ ζ) =
        (∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ) + (∫ ζ in (0 : ℝ)..(2 * Real.pi), g θ ζ) := by
    intro θ
    have hf1 : IntervalIntegrable (fun ζ => f θ ζ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hg1 : IntervalIntegrable (fun ζ => g θ ζ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    exact intervalIntegral.integral_add hf1 hg1
  simp_rw [hinner]
  have hf2 : IntervalIntegrable (fun θ => ∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 (2 * Real.pi)).intervalIntegrable _ _
  have hg2 : IntervalIntegrable (fun θ => ∫ ζ in (0 : ℝ)..(2 * Real.pi), g θ ζ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * Real.pi)).intervalIntegrable _ _
  exact intervalIntegral.integral_add hf2 hg2

lemma torusIntegral_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    torusIntegral (fun θ ζ => f θ ζ - g θ ζ) = torusIntegral f - torusIntegral g := by
  have h1 := torusIntegral_add (f := f) (g := fun θ ζ => -g θ ζ) hf hg.neg
  have h2 : torusIntegral (fun θ ζ => -g θ ζ) = -torusIntegral g := by
    have := torusIntegral_const_mul (-1) g
    simpa using this
  simpa [sub_eq_add_neg, h2] using h1

end Smooth2DHelpers

section BoozerSurfaceProps

variable (S : BoozerSurface)

lemma B_continuous : Continuous (fun p : ℝ × ℝ => S.B p.1 p.2) :=
  S.B_smooth.continuous

lemma B_periodic_nat (m n : ℕ) (θ ζ : ℝ) :
    S.B (θ + (m : ℝ) * (2 * Real.pi)) (ζ + (n : ℝ) * (2 * Real.pi)) = S.B θ ζ := by
  have hθ : ∀ k : ℕ, ∀ x y : ℝ, S.B (x + (k : ℝ) * (2 * Real.pi)) y = S.B x y := by
    intro k
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      push_cast
      have : x + ((k : ℝ) + 1) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [this, (S.B_periodic _ _).1, ih]
  have hζ : ∀ k : ℕ, ∀ x y : ℝ, S.B x (y + (k : ℝ) * (2 * Real.pi)) = S.B x y := by
    intro k
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      push_cast
      have : y + ((k : ℝ) + 1) * (2 * Real.pi) = (y + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [this, (S.B_periodic _ _).2, ih]
  rw [hθ m, hζ n]

lemma B_periodic_int (m n : ℤ) (θ ζ : ℝ) :
    S.B (θ + (m : ℝ) * (2 * Real.pi)) (ζ + (n : ℝ) * (2 * Real.pi)) = S.B θ ζ := by
  have hθ : ∀ k : ℤ, ∀ x y : ℝ, S.B (x + (k : ℝ) * (2 * Real.pi)) y = S.B x y := by
    intro k
    cases k with
    | ofNat a =>
      intro x y
      simpa using B_periodic_nat S a 0 x y
    | negSucc a =>
      intro x y
      have h := B_periodic_nat S (a + 1) 0 (x + (Int.negSucc a : ℝ) * (2 * Real.pi)) y
      have hcast : (Int.negSucc a : ℝ) = -((a + 1 : ℕ) : ℝ) := by
        simp [Int.cast_negSucc]
      have hadd : x + (Int.negSucc a : ℝ) * (2 * Real.pi) + ((a + 1 : ℕ) : ℝ) * (2 * Real.pi) = x := by
        rw [hcast]; ring
      rw [hadd] at h
      simpa using h.symm
  have hζ : ∀ k : ℤ, ∀ x y : ℝ, S.B x (y + (k : ℝ) * (2 * Real.pi)) = S.B x y := by
    intro k
    cases k with
    | ofNat a =>
      intro x y
      simpa using B_periodic_nat S 0 a x y
    | negSucc a =>
      intro x y
      have h := B_periodic_nat S 0 (a + 1) x (y + (Int.negSucc a : ℝ) * (2 * Real.pi))
      have hcast : (Int.negSucc a : ℝ) = -((a + 1 : ℕ) : ℝ) := by
        simp [Int.cast_negSucc]
      have hadd : y + (Int.negSucc a : ℝ) * (2 * Real.pi) + ((a + 1 : ℕ) : ℝ) * (2 * Real.pi) = y := by
        rw [hcast]; ring
      rw [hadd] at h
      simpa using h.symm
  rw [hθ m, hζ n]

lemma exists_in_box_B_eq (θ ζ : ℝ) :
    ∃ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      S.B p.1 p.2 = S.B θ ζ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set m : ℤ := ⌊θ / (2 * Real.pi)⌋
  set n : ℤ := ⌊ζ / (2 * Real.pi)⌋
  refine ⟨(θ - (m : ℝ) * (2 * Real.pi), ζ - (n : ℝ) * (2 * Real.pi)), ⟨?_, ?_⟩, ?_⟩
  · constructor
    · have := Int.floor_le (θ / (2 * Real.pi))
      nlinarith [(le_div_iff₀ h2pi).mp this]
    · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      nlinarith [(div_lt_iff₀ h2pi).mp this]
  · constructor
    · have := Int.floor_le (ζ / (2 * Real.pi))
      nlinarith [(le_div_iff₀ h2pi).mp this]
    · have := Int.lt_floor_add_one (ζ / (2 * Real.pi))
      nlinarith [(div_lt_iff₀ h2pi).mp this]
  · have h := B_periodic_int S (-m) (-n) θ ζ
    simpa [sub_eq_add_neg, neg_mul] using h

lemma B_range_eq_image_box :
    Set.range (fun p : ℝ × ℝ => S.B p.1 p.2) =
      (fun p : ℝ × ℝ => S.B p.1 p.2) '' (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  ext y
  constructor
  · rintro ⟨⟨θ, ζ⟩, rfl⟩
    rcases exists_in_box_B_eq S θ ζ with ⟨p, hp, hpeq⟩
    exact ⟨p, hp, hpeq⟩
  · rintro ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩

lemma Bmin_pos_and_le :
    0 < S.Bmin ∧ (∀ θ ζ : ℝ, S.Bmin ≤ S.B θ ζ) ∧ (∀ θ ζ : ℝ, S.B θ ζ ≤ S.Bmax) := by
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => S.B p.1 p.2) K := (B_continuous S).continuousOn
  rcases hKcomp.exists_isMinOn hKne hcont with ⟨pmin, hpmin, hmin⟩
  rcases hKcomp.exists_isMaxOn hKne hcont with ⟨pmax, hpmax, hmax⟩
  have hBmin_eq : S.Bmin = S.B pmin.1 pmin.2 := by
    unfold BoozerSurface.Bmin
    rw [B_range_eq_image_box]
    apply le_antisymm
    · exact csInf_le ⟨S.B pmin.1 pmin.2, by rintro _ ⟨q, hq, rfl⟩; exact hmin hq⟩ ⟨pmin, hpmin, rfl⟩
    · exact le_csInf (hKne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)
  have hBmax_eq : S.Bmax = S.B pmax.1 pmax.2 := by
    unfold BoozerSurface.Bmax
    rw [B_range_eq_image_box]
    apply le_antisymm
    · exact csSup_le (hKne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)
    · exact le_csSup ⟨S.B pmax.1 pmax.2, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩ ⟨pmax, hpmax, rfl⟩
  refine ⟨by rw [hBmin_eq]; exact S.B_pos pmin.1 pmin.2, fun θ ζ => ?_, fun θ ζ => ?_⟩
  · rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
    rw [hBmin_eq, ← hqeq]; exact hmin hq
  · rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
    rw [hBmax_eq, ← hqeq]; exact hmax hq

lemma Z_pos : 0 < S.Z := by
  unfold BoozerSurface.Z torusIntegral
  have hBmax_pos : 0 < S.Bmax := lt_of_lt_of_le (Bmin_pos_and_le S).1
    (le_trans ((Bmin_pos_and_le S).2.1 0 0) ((Bmin_pos_and_le S).2.2 0 0))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlow : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (2 * Real.pi) * (S.Bmax)⁻¹ ^ 2 ≤ ∫ ζ in (0 : ℝ)..(2 * Real.pi), (S.B θ ζ)⁻¹ ^ 2 := by
    intro θ _
    have hcont : Continuous (fun ζ : ℝ => (S.B θ ζ)⁻¹ ^ 2) := by
      have h1 : Continuous (fun ζ : ℝ => S.B θ ζ) :=
        (B_continuous S).comp (continuous_const.prodMk continuous_id)
      exact (h1.inv₀ fun ζ => ne_of_gt (S.B_pos θ ζ)).pow 2
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt h2pi)
      intervalIntegrable_const (hcont.intervalIntegrable _ _)
      fun ζ _ => by
        have hB : S.B θ ζ ≤ S.Bmax := (Bmin_pos_and_le S).2.2 θ ζ
        have hinv : (S.Bmax)⁻¹ ≤ (S.B θ ζ)⁻¹ :=
          inv_anti₀ (S.B_pos θ ζ) hB
        exact pow_le_pow_left₀ (by positivity) hinv 2
    simpa [intervalIntegral.integral_const] using hle
  have houter_cont : Continuous (fun θ : ℝ => ∫ ζ in (0 : ℝ)..(2 * Real.pi), (S.B θ ζ)⁻¹ ^ 2) := by
    have h2cont : Continuous (fun p : ℝ × ℝ => (S.B p.1 p.2)⁻¹ ^ 2) :=
      ((B_continuous S).inv₀ fun p => ne_of_gt (S.B_pos p.1 p.2)).pow 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2cont 0 (2 * Real.pi)
  have hle2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (le_of_lt h2pi)
    intervalIntegrable_const (houter_cont.intervalIntegrable _ _) hlow
  have hpos_const : 0 < (2 * Real.pi) * ((2 * Real.pi) * (S.Bmax)⁻¹ ^ 2) := by positivity
  have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * (S.Bmax)⁻¹ ^ 2 =
      (2 * Real.pi) * ((2 * Real.pi) * (S.Bmax)⁻¹ ^ 2) := by
    simp [intervalIntegral.integral_const]
  linarith

lemma fsa_B2_eq : S.B2Avg = 4 * Real.pi ^ 2 / S.Z := by
  unfold BoozerSurface.B2Avg BoozerSurface.fsa torusIntegral
  have h1 : (fun θ ζ : ℝ => (S.B θ ζ) ^ 2 / (S.B θ ζ) ^ 2) = fun _ _ => (1 : ℝ) := by
    ext θ ζ; exact div_self (pow_ne_zero 2 (ne_of_gt (S.B_pos θ ζ)))
  rw [h1]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

lemma B2Avg_pos : 0 < S.B2Avg := by
  rw [fsa_B2_eq S]
  have hZ := Z_pos S
  positivity

/-- **Exact Geodesic-Curvature Mean Zero:** `⟨γ⟩_ψ = 0` on every smooth Boozer surface (§2). -/
theorem fsa_gamma_eq_zero : S.fsa S.gamma = 0 := by
  unfold BoozerSurface.fsa
  set invB2 : ℝ → ℝ → ℝ := fun θ ζ => (S.B θ ζ)⁻¹ ^ 2
  have hinv2_smooth : IsSmooth2D invB2 :=
    (S.B_smooth.inv fun p => ne_of_gt (S.B_pos p.1 p.2)).pow 2
  have hinv2_per : IsPeriodic2Pi invB2 := fun θ ζ =>
    ⟨by simp [invB2, (S.B_periodic θ ζ).1], by simp [invB2, (S.B_periodic θ ζ).2]⟩
  have hident : (fun θ ζ => S.gamma θ ζ / (S.B θ ζ) ^ 2) =
      fun θ ζ => -(1 / (2 * S.C_B)) * (S.G * dθ invB2 θ ζ - S.I * dζ invB2 θ ζ) := by
    ext θ ζ
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    have hdθ_inv2 : dθ invB2 θ ζ = -2 * dθ S.B θ ζ / (S.B θ ζ) ^ 3 := by
      have h1 := ((hasDerivAt_dθ S.B_smooth θ ζ).inv hBne).pow 2
      have hd : dθ invB2 θ ζ = (2 : ℕ) * (S.B θ ζ)⁻¹ ^ (2 - 1) * (-(dθ S.B θ ζ) / (S.B θ ζ) ^ 2) :=
        h1.deriv
      rw [hd]; norm_num; field_simp [hBne]
    have hdζ_inv2 : dζ invB2 θ ζ = -2 * dζ S.B θ ζ / (S.B θ ζ) ^ 3 := by
      have h1 := ((hasDerivAt_dζ S.B_smooth θ ζ).inv hBne).pow 2
      have hd : dζ invB2 θ ζ = (2 : ℕ) * (S.B θ ζ)⁻¹ ^ (2 - 1) * (-(dζ S.B θ ζ) / (S.B θ ζ) ^ 2) :=
        h1.deriv
      rw [hd]; norm_num; field_simp [hBne]
    rw [hdθ_inv2, hdζ_inv2]
    unfold BoozerSurface.gamma
    field_simp [hBne, hCB]
    ring
  rw [hident, torusIntegral_const_mul]
  have hc1 : Continuous (fun p : ℝ × ℝ => S.G * dθ invB2 p.1 p.2) :=
    continuous_const.mul (isSmooth2D_dθ hinv2_smooth).continuous
  have hc2 : Continuous (fun p : ℝ × ℝ => S.I * dζ invB2 p.1 p.2) :=
    continuous_const.mul (isSmooth2D_dζ hinv2_smooth).continuous
  rw [torusIntegral_sub hc1 hc2, torusIntegral_const_mul, torusIntegral_const_mul,
    torusIntegral_dθ_eq_zero hinv2_smooth hinv2_per,
    torusIntegral_dζ_eq_zero hinv2_smooth hinv2_per]
  ring

/-- **Lemma 2.1(b) — Existence and Uniqueness of Smooth Pfirsch–Schlüter Potential `h_PS`:**
Under `DiophantineMDESolvable S` and `IrrationalFlowErgodic S`, there exists a unique
smooth `2π`-periodic `h_PS` solving `B · ∇h_PS = γ` with `⟨B² h_PS⟩_ψ = 0`. -/
theorem lemma2_1b_existsUnique_hPS
    (hDioph : DiophantineMDESolvable S) (hErg : IrrationalFlowErgodic S) :
    ∃ hPS : ℝ → ℝ → ℝ, S.IsHPS hPS ∧
      ∀ hPS' : ℝ → ℝ → ℝ, S.IsHPS hPS' → ∀ θ ζ : ℝ, hPS' θ ζ = hPS θ ζ := by
  set rhs : ℝ → ℝ → ℝ := fun θ ζ => S.C_B * (S.gamma θ ζ / (S.B θ ζ) ^ 2)
  have hrhs_smooth : IsSmooth2D rhs := by
    unfold IsSmooth2D rhs
    have hgam : IsSmooth2D S.gamma := by
      unfold IsSmooth2D BoozerSurface.gamma
      exact ((contDiff_const.mul (isSmooth2D_dθ S.B_smooth)).sub
        (contDiff_const.mul (isSmooth2D_dζ S.B_smooth))).div
        (contDiff_const.mul S.B_smooth)
        (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))
    exact contDiff_const.mul (hgam.div (S.B_smooth.pow 2)
      (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2))))
  have hrhs_per : IsPeriodic2Pi rhs := by
    intro θ ζ
    have hdθ_per := isPeriodic2Pi_dθ S.B_periodic θ ζ
    have hdζ_per := isPeriodic2Pi_dζ S.B_periodic θ ζ
    constructor <;> simp [rhs, BoozerSurface.gamma, (S.B_periodic θ ζ).1, (S.B_periodic θ ζ).2,
      hdθ_per.1, hdθ_per.2, hdζ_per.1, hdζ_per.2]
  have hrhs_zero : torusIntegral rhs = 0 := by
    have hg0 := fsa_gamma_eq_zero S
    unfold BoozerSurface.fsa at hg0
    have hZne : S.Z⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Z_pos S))
    have ht0 : torusIntegral (fun θ ζ => S.gamma θ ζ / (S.B θ ζ) ^ 2) = 0 :=
      (mul_eq_zero.mp hg0).resolve_left hZne
    change torusIntegral (fun θ ζ => S.C_B * (S.gamma θ ζ / (S.B θ ζ) ^ 2)) = 0
    rw [torusIntegral_const_mul, ht0, mul_zero]
  rcases hDioph rhs hrhs_smooth hrhs_per hrhs_zero with ⟨u₀, hu₀_sm, hu₀_per, hu₀_eq⟩
  set c₀ : ℝ := S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * u₀ θ ζ) / S.B2Avg
  set hPS : ℝ → ℝ → ℝ := fun θ ζ => u₀ θ ζ - c₀
  have hPS_sm : IsSmooth2D hPS := hu₀_sm.sub contDiff_const
  have hPS_per : IsPeriodic2Pi hPS := fun θ ζ =>
    ⟨by simp [hPS, (hu₀_per θ ζ).1], by simp [hPS, (hu₀_per θ ζ).2]⟩
  have hPS_pde : ∀ θ ζ : ℝ, S.BdotGrad hPS θ ζ = S.gamma θ ζ := by
    intro θ ζ
    have hdθ : dθ hPS θ ζ = dθ u₀ θ ζ := by
      have h := (hasDerivAt_dθ hu₀_sm θ ζ).sub (hasDerivAt_const θ c₀)
      have h' := h.deriv
      simp only [sub_zero] at h'
      exact h'
    have hdζ : dζ hPS θ ζ = dζ u₀ θ ζ := by
      have h := (hasDerivAt_dζ hu₀_sm θ ζ).sub (hasDerivAt_const ζ c₀)
      have h' := h.deriv
      simp only [sub_zero] at h'
      exact h'
    unfold BoozerSurface.BdotGrad BoozerSurface.parDeriv
    rw [hdθ, hdζ, hu₀_eq θ ζ]
    simp only [rhs]
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    field_simp [hBne, hCB]
  have hPS_norm : S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ) = 0 := by
    have hfun : (fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ / (S.B θ ζ) ^ 2) =
        fun θ ζ => u₀ θ ζ - c₀ := by
      ext θ ζ
      exact mul_div_cancel_left₀ (hPS θ ζ) (pow_ne_zero 2 (ne_of_gt (S.B_pos θ ζ)))
    have hfun0 : (fun θ ζ => (S.B θ ζ) ^ 2 * u₀ θ ζ / (S.B θ ζ) ^ 2) = u₀ := by
      ext θ ζ
      exact mul_div_cancel_left₀ (u₀ θ ζ) (pow_ne_zero 2 (ne_of_gt (S.B_pos θ ζ)))
    have hc₀_eq : c₀ = S.Z⁻¹ * torusIntegral u₀ / S.B2Avg := by
      simp only [c₀, BoozerSurface.fsa, hfun0]
    unfold BoozerSurface.fsa
    rw [hfun, torusIntegral_sub hu₀_sm.continuous continuous_const, torusIntegral_const]
    have hB2 := fsa_B2_eq S
    have hZne : S.Z ≠ 0 := ne_of_gt (Z_pos S)
    rw [hc₀_eq, hB2]
    field_simp [hZne, Real.pi_ne_zero]
    ring
  refine ⟨hPS, ⟨hPS_sm, hPS_per, hPS_pde, hPS_norm⟩, ?_⟩
  intro hPS' ⟨hsm', hper', hpde', hnorm'⟩ θ ζ
  set d : ℝ → ℝ → ℝ := fun t z => hPS' t z - hPS t z
  have hd_sm : IsSmooth2D d := hsm'.sub hPS_sm
  have hd_per : IsPeriodic2Pi d := fun t z =>
    ⟨by simp [d, (hper' t z).1, (hPS_per t z).1], by simp [d, (hper' t z).2, (hPS_per t z).2]⟩
  have hd_zero : ∀ t z : ℝ, S.ι * dθ d t z + dζ d t z = 0 := by
    intro t z
    have h1 := hpde' t z
    have h2 := hPS_pde t z
    have hdiffθ : dθ d t z = dθ hPS' t z - dθ hPS t z :=
      ((hasDerivAt_dθ hsm' t z).sub (hasDerivAt_dθ hPS_sm t z)).deriv
    have hdiffζ : dζ d t z = dζ hPS' t z - dζ hPS t z :=
      ((hasDerivAt_dζ hsm' t z).sub (hasDerivAt_dζ hPS_sm t z)).deriv
    unfold BoozerSurface.BdotGrad BoozerSurface.parDeriv at h1 h2
    have hfac : S.B t z * (S.B t z / S.C_B) ≠ 0 :=
      mul_ne_zero (ne_of_gt (S.B_pos t z)) (div_ne_zero (ne_of_gt (S.B_pos t z)) (ne_of_gt S.C_B_pos))
    have heq : S.B t z * (S.B t z / S.C_B) * (S.ι * dθ hPS' t z + dζ hPS' t z) =
        S.B t z * (S.B t z / S.C_B) * (S.ι * dθ hPS t z + dζ hPS t z) := by
      linarith
    have hlin := mul_left_cancel₀ hfac heq
    rw [hdiffθ, hdiffζ]; linarith
  rcases hErg.smooth_const d hd_sm hd_per hd_zero with ⟨c, hc⟩
  have hc0 : c = 0 := by
    have hsub : (fun t z => (S.B t z) ^ 2 * hPS' t z / (S.B t z) ^ 2) =
        fun t z => hPS t z + c := by
      ext t z
      have hpt : hPS' t z = hPS t z + c := by
        have := hc t z; simp only [d] at this; linarith
      rw [hpt]
      exact mul_div_cancel_left₀ (hPS t z + c) (pow_ne_zero 2 (ne_of_gt (S.B_pos t z)))
    have hsub0 : (fun t z => (S.B t z) ^ 2 * hPS t z / (S.B t z) ^ 2) = hPS := by
      ext t z
      exact mul_div_cancel_left₀ (hPS t z) (pow_ne_zero 2 (ne_of_gt (S.B_pos t z)))
    unfold BoozerSurface.fsa at hnorm' hPS_norm
    rw [hsub] at hnorm'
    rw [hsub0] at hPS_norm
    have hZne : S.Z⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Z_pos S))
    have ht1 : torusIntegral (fun t z => hPS t z + c) = 0 := (mul_eq_zero.mp hnorm').resolve_left hZne
    have ht0 : torusIntegral hPS = 0 := (mul_eq_zero.mp hPS_norm).resolve_left hZne
    rw [torusIntegral_add hPS_sm.continuous continuous_const, torusIntegral_const, ht0, zero_add] at ht1
    exact (mul_eq_zero.mp ht1).resolve_right (by positivity)
  have hpt := hc θ ζ
  simp only [d, hc0] at hpt
  linarith

end BoozerSurfaceProps

end NeoclassicalLaws
