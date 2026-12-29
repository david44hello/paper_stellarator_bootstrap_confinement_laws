-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.L2Bridge
public import NeoclassicalLaws.ErgodicFlow
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Proof of `DiophantineMDESolvable S` Directly from `S.IsDiophantine`

Eliminates the `DiophantineMDESolvable S` external-PDE hypothesis completely by constructing
the smooth `2π`-biperiodic Fourier-series solution `u ∈ C^∞(𝕋²)` of
`(ι ∂_θ + ∂_ζ) u = f` directly from the standing Diophantine condition `S.IsDiophantine`:
1. Repeated integration by parts on `[0, 2π]²` gives rapid polynomial decay of `f̂(m, n)`
   for every `f ∈ C^∞(𝕋²)`.
2. Dividing by `i (ι m + n)` under `|ι m + n| ≥ c₀ (|m| + |n|)^{-τ}` preserves rapid decay.
3. `contDiff_tsum` proves `u ∈ C^∞(𝕋²)` with zero custom axioms.
4. Orthogonality of 2D Fourier modes + `integral_tsum` + 2D Parseval uniqueness prove
   `(ι ∂_θ + ∂_ζ) u = f` everywhere on `ℝ²`.
-/

@[expose] public section

open scoped ContDiff BigOperators

namespace NeoclassicalLaws

section Fourier2D

/-- 2D complex Fourier coefficient `f̂(m, n) = (2π)⁻² ∬_{[0,2π]²} f(θ, ζ) e^{-i(mθ + nζ)} dθ dζ`. -/
noncomputable def fourierCoeff2D (f : ℝ → ℝ → ℝ) (m n : ℤ) : ℂ :=
  ((2 * Real.pi)⁻¹ ^ 2 : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ ζ in (0 : ℝ)..(2 * Real.pi),
        (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))

private lemma continuous_exp_neg_mn (m n : ℤ) :
    Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).neg)

private lemma norm_exp_neg_mn (m n : ℤ) (θ ζ : ℝ) :
    ‖Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))‖ = 1 := by
  have harg : -(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))) =
      ((-((m : ℝ) * θ + (n : ℝ) * ζ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_pos_mn (m n : ℤ) (θ ζ : ℝ) :
    ‖Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))‖ = 1 := by
  have harg : Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)) =
      (((m : ℝ) * θ + (n : ℝ) * ζ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma integral_exp_pos_two_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by simpa using h1.const_mul c
      have h3 := (h2.cexp).const_mul c⁻¹
      refine h3.congr_deriv ?_; field_simp [hc]
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hfun : (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        fun x : ℝ => Complex.exp (c * (x : ℂ)) := by ext x; simp only [c]
    rw [hfun, hftc]
    have hexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]; simp

private lemma fourierCoeff2D_eq_torusBox {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (m n : ℤ) :
    fourierCoeff2D f m n =
      ((2 * Real.pi)⁻¹ ^ 2 : ℂ) *
        ∫ p in torusBox, (f p.1 p.2 : ℂ) *
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) := by
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hprod : MeasureTheory.volume.restrict torusBox = μI.prod μI := by
    simp only [μI, torusBox]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
  have hcont : Continuous (fun p : ℝ × ℝ =>
      (f p.1 p.2 : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) :=
    (Complex.continuous_ofReal.comp hf).mul (continuous_exp_neg_mn m n)
  have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      (f p.1 p.2 : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))))
      (μI.prod μI) := by
    rw [← hprod]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  unfold fourierCoeff2D
  congr 1
  rw [hprod, MeasureTheory.integral_prod _ hint]
  rw [intervalIntegral.integral_of_le h2pi_le]
  congr 1; ext θ
  rw [intervalIntegral.integral_of_le h2pi_le]

private lemma fourierCoeff2D_bound {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℤ, ‖fourierCoeff2D f m n‖ ≤ C := by
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn with ⟨M, hM⟩
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM (0, 0) ⟨⟨le_rfl, h2pi_le⟩, ⟨le_rfl, h2pi_le⟩⟩)
  refine ⟨M, hMnn, fun m n => ?_⟩
  unfold fourierCoeff2D
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2pi_pos)]
  have hinner : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∫ ζ in (0 : ℝ)..(2 * Real.pi),
        (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))‖ ≤
        M * (2 * Real.pi) := by
    intro θ hθ
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun ζ => (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))))
      (C := M) fun ζ hζ => by
        rw [Set.uIoc_of_le h2pi_le] at hζ
        rw [norm_mul, Complex.norm_real, norm_exp_neg_mn, mul_one]
        exact hM (θ, ζ) ⟨hθ, ⟨le_of_lt hζ.1, hζ.2⟩⟩
    rwa [sub_zero, abs_of_pos h2pi_pos] at hle
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (C := M * (2 * Real.pi)) fun θ hθ => by
      rw [Set.uIoc_of_le h2pi_le] at hθ
      exact hinner θ ⟨le_of_lt hθ.1, hθ.2⟩
  rw [sub_zero, abs_of_pos h2pi_pos] at houter
  have hfac : ((2 * Real.pi)⁻¹ ^ 2) * (M * (2 * Real.pi) * (2 * Real.pi)) = M := by
    field_simp [ne_of_gt h2pi_pos]
  calc (2 * Real.pi)⁻¹ ^ 2 *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ ζ in (0 : ℝ)..(2 * Real.pi),
            (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))‖
      ≤ (2 * Real.pi)⁻¹ ^ 2 * (M * (2 * Real.pi) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = M := hfac

/-- Integration by parts in `ζ`: `fourierCoeff2D (dζ f) m n = i n * fourierCoeff2D f m n`. -/
private lemma fourierCoeff2D_dζ {f : ℝ → ℝ → ℝ} (hsm : IsSmooth2D f) (hper : IsPeriodic2Pi f)
    (m n : ℤ) :
    fourierCoeff2D (dζ f) m n = Complex.I * (n : ℂ) * fourierCoeff2D f m n := by
  unfold fourierCoeff2D
  have hinner : ∀ θ : ℝ,
      ∫ ζ in (0 : ℝ)..(2 * Real.pi),
        (dζ f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) =
      Complex.I * (n : ℂ) *
        ∫ ζ in (0 : ℝ)..(2 * Real.pi),
          (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) := by
    intro θ
    set E : ℝ → ℂ := fun ζ => Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))
    have hE_d : ∀ ζ : ℝ, HasDerivAt E (-(Complex.I * (n : ℂ)) * E ζ) ζ := by
      intro ζ
      have h1 : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 ζ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ => -(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (z : ℂ))))
          (-(Complex.I * (n : ℂ))) ζ := by
        have h := (((h1.const_mul (n : ℂ)).const_add ((m : ℂ) * (θ : ℂ))).const_mul Complex.I).neg
        refine h.congr_deriv ?_; ring
      have h3 := h2.cexp
      refine h3.congr_deriv ?_; simp only [E]; ring
    have hf_d : ∀ ζ : ℝ, HasDerivAt (fun z : ℝ => (f θ z : ℂ)) (dζ f θ ζ : ℂ) ζ := fun ζ =>
      (hasDerivAt_dζ hsm θ ζ).ofReal_comp
    have hprod_d : ∀ ζ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun z : ℝ => (f θ z : ℂ) * E z)
          ((dζ f θ ζ : ℂ) * E ζ - (Complex.I * (n : ℂ)) * ((f θ ζ : ℂ) * E ζ)) ζ := by
      intro ζ _
      have h := (hf_d ζ).mul (hE_d ζ)
      refine h.congr_deriv ?_; ring
    have hE_c : Continuous E :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).neg)
    have hi1 : IntervalIntegrable (fun ζ => (dζ f θ ζ : ℂ) * E ζ) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp ((isSmooth2D_dζ hsm).continuous.comp
        (continuous_const.prodMk continuous_id))).mul hE_c).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ζ => (Complex.I * (n : ℂ)) * ((f θ ζ : ℂ) * E ζ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp (hsm.continuous.comp
        (continuous_const.prodMk continuous_id))).mul hE_c)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hi1.sub hi2)
    have hE_per : E (2 * Real.pi) = E 0 := by
      simp only [E]
      have harg : -(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) =
          -(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * ((0 : ℝ) : ℂ))) +
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hf_per : f θ (2 * Real.pi) = f θ 0 := by simpa using (hper θ 0).2
    rw [hf_per, hE_per, sub_self, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul] at hftc
    exact sub_eq_zero.mp hftc
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  ring

/-- Integration by parts in `θ`: `fourierCoeff2D (dθ f) m n = i m * fourierCoeff2D f m n`. -/
private lemma fourierCoeff2D_dθ {f : ℝ → ℝ → ℝ} (hsm : IsSmooth2D f) (hper : IsPeriodic2Pi f)
    (m n : ℤ) :
    fourierCoeff2D (dθ f) m n = Complex.I * (m : ℂ) * fourierCoeff2D f m n := by
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hswap : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ ζ in (0 : ℝ)..(2 * Real.pi),
          (g θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) =
      ∫ ζ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) := by
    intro g hg
    have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
        (g p.1 p.2 : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))))
        (μI.prod μI) := by
      have hprod : MeasureTheory.volume.restrict torusBox = μI.prod μI := by
        simp only [μI, torusBox]
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
      rw [← hprod]
      exact (((Complex.continuous_ofReal.comp hg).mul (continuous_exp_neg_mn m n)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp_rw [intervalIntegral.integral_of_le h2pi_le]
    exact MeasureTheory.integral_integral_swap hint
  unfold fourierCoeff2D
  rw [hswap (dθ f) (isSmooth2D_dθ hsm).continuous, hswap f hsm.continuous]
  have hinner : ∀ ζ : ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (dθ f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) =
      Complex.I * (m : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) := by
    intro ζ
    set E : ℝ → ℂ := fun θ => Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))
    have hE_d : ∀ θ : ℝ, HasDerivAt E (-(Complex.I * (m : ℂ)) * E θ) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => -(Complex.I * ((m : ℂ) * (t : ℂ) + (n : ℂ) * (ζ : ℂ))))
          (-(Complex.I * (m : ℂ))) θ := by
        have h := (((h1.const_mul (m : ℂ)).add_const ((n : ℂ) * (ζ : ℂ))).const_mul Complex.I).neg
        refine h.congr_deriv ?_; ring
      have h3 := h2.cexp
      refine h3.congr_deriv ?_; simp only [E]; ring
    have hf_d : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => (f t ζ : ℂ)) (dθ f θ ζ : ℂ) θ := fun θ =>
      (hasDerivAt_dθ hsm θ ζ).ofReal_comp
    have hprod_d : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => (f t ζ : ℂ) * E t)
          ((dθ f θ ζ : ℂ) * E θ - (Complex.I * (m : ℂ)) * ((f θ ζ : ℂ) * E θ)) θ := by
      intro θ _
      have h := (hf_d θ).mul (hE_d θ)
      refine h.congr_deriv ?_; ring
    have hE_c : Continuous E :=
      Complex.continuous_exp.comp
        ((continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)).neg)
    have hi1 : IntervalIntegrable (fun θ => (dθ f θ ζ : ℂ) * E θ) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp ((isSmooth2D_dθ hsm).continuous.comp
        (continuous_id.prodMk continuous_const))).mul hE_c).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => (Complex.I * (m : ℂ)) * ((f θ ζ : ℂ) * E θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp (hsm.continuous.comp
        (continuous_id.prodMk continuous_const))).mul hE_c)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hi1.sub hi2)
    have hE_per : E (2 * Real.pi) = E 0 := by
      simp only [E]
      have harg : -(Complex.I * ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) + (n : ℂ) * (ζ : ℂ))) =
          -(Complex.I * ((m : ℂ) * ((0 : ℝ) : ℂ) + (n : ℂ) * (ζ : ℂ))) +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hf_per : f (2 * Real.pi) ζ = f 0 ζ := by simpa using (hper 0 ζ).1
    rw [hf_per, hE_per, sub_self, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul] at hftc
    exact sub_eq_zero.mp hftc
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  ring

/-- Rapid polynomial decay of 2D Fourier coefficients for smooth `2π`-biperiodic `f`. -/
private lemma fourierCoeff2D_rapid_decay {f : ℝ → ℝ → ℝ} (hsm : IsSmooth2D f) (hper : IsPeriodic2Pi f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℤ,
      ‖fourierCoeff2D f m n‖ * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k ≤ C := by
  have hdθ_iter : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℤ,
      ‖fourierCoeff2D f m n‖ * |(m : ℝ)| ^ j ≤ C := by
    intro j
    have hind : ∀ j : ℕ, IsSmooth2D (dθ^[j] f) ∧ IsPeriodic2Pi (dθ^[j] f) ∧
        ∀ m n : ℤ, fourierCoeff2D (dθ^[j] f) m n = (Complex.I * (m : ℂ)) ^ j * fourierCoeff2D f m n := by
      intro j; induction j with
      | zero => exact ⟨hsm, hper, fun _ _ => by simp⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨isSmooth2D_dθ ih.1, isPeriodic2Pi_dθ ih.2.1, fun m n => ?_⟩
        rw [fourierCoeff2D_dθ ih.1 ih.2.1, ih.2.2, pow_succ']; ring
    rcases fourierCoeff2D_bound (hind j).1.continuous with ⟨C, hCnn, hC⟩
    refine ⟨C, hCnn, fun m n => ?_⟩
    have h := hC m n
    rw [(hind j).2.2 m n, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, mul_comm] at h
    exact h
  have hdζ_iter : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℤ,
      ‖fourierCoeff2D f m n‖ * |(n : ℝ)| ^ j ≤ C := by
    intro j
    have hind : ∀ j : ℕ, IsSmooth2D (dζ^[j] f) ∧ IsPeriodic2Pi (dζ^[j] f) ∧
        ∀ m n : ℤ, fourierCoeff2D (dζ^[j] f) m n = (Complex.I * (n : ℂ)) ^ j * fourierCoeff2D f m n := by
      intro j; induction j with
      | zero => exact ⟨hsm, hper, fun _ _ => by simp⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨isSmooth2D_dζ ih.1, isPeriodic2Pi_dζ ih.2.1, fun m n => ?_⟩
        rw [fourierCoeff2D_dζ ih.1 ih.2.1, ih.2.2, pow_succ']; ring
    rcases fourierCoeff2D_bound (hind j).1.continuous with ⟨C, hCnn, hC⟩
    refine ⟨C, hCnn, fun m n => ?_⟩
    have h := hC m n
    rw [(hind j).2.2 m n, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, mul_comm] at h
    exact h
  rcases fourierCoeff2D_bound hsm.continuous with ⟨C0, hC0nn, hC0⟩
  rcases hdθ_iter k with ⟨C1, hC1nn, hC1⟩
  rcases hdζ_iter k with ⟨C2, hC2nn, hC2⟩
  refine ⟨3 ^ k * (C0 + C1 + C2), by positivity, fun m n => ?_⟩
  set M : ℝ := max (max (1 : ℝ) |(m : ℝ)|) |(n : ℝ)|
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsum_le : 1 + |(m : ℝ)| + |(n : ℝ)| ≤ 3 * M := by
    have h1 : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : |(m : ℝ)| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : |(n : ℝ)| ≤ M := le_max_right _ _
    linarith
  have hMpow : M ^ k ≤ 1 + |(m : ℝ)| ^ k + |(n : ℝ)| ^ k := by
    rcases le_total (max (1 : ℝ) |(m : ℝ)|) |(n : ℝ)| with h | h
    · rw [show M = |(n : ℝ)| from max_eq_right h]
      linarith [pow_nonneg (abs_nonneg (m : ℝ)) k]
    · rw [show M = max (1 : ℝ) |(m : ℝ)| from max_eq_left h]
      rcases le_total (1 : ℝ) |(m : ℝ)| with h' | h'
      · rw [max_eq_right h']
        linarith [pow_nonneg (abs_nonneg (n : ℝ)) k]
      · rw [max_eq_left h', one_pow]
        linarith [pow_nonneg (abs_nonneg (m : ℝ)) k, pow_nonneg (abs_nonneg (n : ℝ)) k]
  have hpow : (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k ≤ 3 ^ k * (1 + |(m : ℝ)| ^ k + |(n : ℝ)| ^ k) := by
    calc (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k
        ≤ (3 * M) ^ k := pow_le_pow_left₀ (by positivity) hsum_le k
      _ = 3 ^ k * M ^ k := mul_pow 3 M k
      _ ≤ 3 ^ k * (1 + |(m : ℝ)| ^ k + |(n : ℝ)| ^ k) := mul_le_mul_of_nonneg_left hMpow (by positivity)
  calc ‖fourierCoeff2D f m n‖ * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k
      ≤ ‖fourierCoeff2D f m n‖ * (3 ^ k * (1 + |(m : ℝ)| ^ k + |(n : ℝ)| ^ k)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 3 ^ k * (‖fourierCoeff2D f m n‖ + ‖fourierCoeff2D f m n‖ * |(m : ℝ)| ^ k +
          ‖fourierCoeff2D f m n‖ * |(n : ℝ)| ^ k) := by ring
    _ ≤ 3 ^ k * (C0 + C1 + C2) := by
        have := hC0 m n; have := hC1 m n; have := hC2 m n
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]

private lemma summable_inv_one_add_abs_sq_int :
    Summable (fun m : ℤ => (1 + |(m : ℝ)|)⁻¹ ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ))⁻¹ ^ 2) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      simp
    have h2 := h1.comp_injective Nat.succ_injective
    refine h2.congr fun n => ?_
    simp [add_comm, inv_pow]
  refine ⟨hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
    hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩

private lemma summable_inv_one_add_abs_sq_prod :
    Summable (fun p : ℤ × ℤ => (1 + |(p.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2 : ℝ)|)⁻¹ ^ 2) :=
  summable_inv_one_add_abs_sq_int.mul_of_nonneg summable_inv_one_add_abs_sq_int
    (fun _ => by positivity) (fun _ => by positivity)

/-- Derivative norm bound `‖iteratedFDeriv ℝ k (fun p => c * exp (L p)) p‖ ≤ ‖c‖ * ‖L‖ ^ k`
for any purely imaginary continuous ℝ-linear functional `L : ℝ × ℝ →L[ℝ] ℂ`. -/
private lemma norm_iteratedFDeriv_exp_imag_linear (L : (ℝ × ℝ) →L[ℝ] ℂ)
    (hre : ∀ q : ℝ × ℝ, (L q).re = 0) (k : ℕ) (c : ℂ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => c * Complex.exp (L q)) p‖ ≤ ‖c‖ * ‖L‖ ^ k := by
  induction k generalizing p with
  | zero =>
    rw [norm_iteratedFDeriv_zero, norm_mul, Complex.norm_exp, hre p, Real.exp_zero,
      mul_one, pow_zero, mul_one]
  | succ k ih =>
    -- Build M : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) sending z ↦ (v ↦ z * L v), with ‖M‖ ≤ ‖L‖!
    let mulL : ℂ →ₗ[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
      { toFun := fun z =>
          LinearMap.mkContinuous
            { toFun := fun v => z * L v
              map_add' := fun u v => by simp [mul_add]
              map_smul' := fun r v => by simp [Complex.real_smul]; ring }
            (‖z‖ * ‖L‖)
            (fun v => by
              change ‖z * L v‖ ≤ ‖z‖ * ‖L‖ * ‖v‖
              rw [norm_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg z))
        map_add' := fun z1 z2 => by
          apply ContinuousLinearMap.ext; intro v
          change (z1 + z2) * L v = z1 * L v + z2 * L v; ring
        map_smul' := fun r z => by
          apply ContinuousLinearMap.ext; intro v
          change ((r : ℂ) * z) * L v = (r : ℂ) * (z * L v); ring }
    let M : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
      mulL.mkContinuous ‖L‖ (fun z => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        change ‖z * L v‖ ≤ ‖L‖ * ‖z‖ * ‖v‖
        rw [norm_mul]
        calc ‖z‖ * ‖L v‖ ≤ ‖z‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg z)
          _ = ‖L‖ * ‖z‖ * ‖v‖ := by ring)
    have hM_norm : ‖M‖ ≤ ‖L‖ := mulL.mkContinuous_norm_le (norm_nonneg L) _
    have hfderiv : fderiv ℝ (fun q : ℝ × ℝ => c * Complex.exp (L q)) =
        fun q : ℝ × ℝ => M (c * Complex.exp (L q)) := by
      funext q
      have hfd : HasFDerivAt (fun x : ℝ × ℝ => c * Complex.exp (L x))
          (M (c * Complex.exp (L q))) q := by
        have hexp : HasFDerivAt Complex.exp
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L q))) (L q) :=
          (Complex.hasDerivAt_exp (L q)).hasFDerivAt
        have hcomp : HasFDerivAt (fun x : ℝ × ℝ => Complex.exp (L x))
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L q))).restrictScalars ℝ |>.comp L) q :=
          (hexp.restrictScalars ℝ).comp q L.hasFDerivAt
        have h2 := hcomp.const_mul c
        refine h2.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        change c * (L w * Complex.exp (L q)) = (c * Complex.exp (L q)) * L w
        ring
      exact hfd.fderiv
    have hcont : ContDiff ℝ ∞ (fun q : ℝ × ℝ => c * Complex.exp (L q)) :=
      contDiff_const.mul L.contDiff.cexp
    rw [← norm_iteratedFDeriv_fderiv, hfderiv]
    have hcomp := M.norm_iteratedFDeriv_comp_left
      (f := fun q : ℝ × ℝ => c * Complex.exp (L q)) (n := k) (x := p)
      ((hcont.contDiffAt (x := p)).of_le (m := (k : ℕ)) (by simp))
    calc ‖iteratedFDeriv ℝ k (fun q => M (c * Complex.exp (L q))) p‖
        ≤ ‖M‖ * ‖iteratedFDeriv ℝ k (fun q => c * Complex.exp (L q)) p‖ := hcomp le_rfl
      _ ≤ ‖L‖ * (‖c‖ * ‖L‖ ^ k) := mul_le_mul hM_norm (ih p) (norm_nonneg _) (norm_nonneg L)
      _ = ‖c‖ * ‖L‖ ^ (k + 1) := by ring

/-- 2D Fourier uniqueness for continuous `2π`-biperiodic functions on `ℝ²`. -/
private lemma eq_zero_of_fourierCoeff2D_eq_zero {h : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) (hper : IsPeriodic2Pi h)
    (h0 : ∀ m n : ℤ, fourierCoeff2D h m n = 0) :
    ∀ θ ζ : ℝ, h θ ζ = 0 := by
  have h02pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h02pi
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h02pi
  set μbox : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict torusBox
  set μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hμbox_eq : μbox = μI.prod μI := by
    simp only [μbox, μI, torusBox]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
  have hμI_fin : MeasureTheory.IsFiniteMeasure μI :=
    ⟨by simp [μI, Real.volume_Ioc]; exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
  set w : ℝ × ℝ → ℂ := fun p => (h p.1 p.2 : ℂ)
  have hw_c : Continuous w := Complex.continuous_ofReal.comp hc
  have h2d0 : ∀ m n : ℤ,
      ∫ p in torusBox, Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * w p = 0 := by
    intro m n
    have hm := h0 m n
    rw [fourierCoeff2D_eq_torusBox hc m n] at hm
    have hfac : ((2 * Real.pi)⁻¹ ^ 2 : ℂ) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (inv_ne_zero h2pi_ne))
    have hi := (mul_eq_zero.mp hm).resolve_left hfac
    have hcomm : (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * w p) =
        fun p : ℝ × ℝ => (h p.1 p.2 : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) := by
      ext p; exact mul_comm _ _
    rw [hcomm]; exact hi
  have hfour_coe : ∀ (k : ℤ) (x : ℝ),
      AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi)) =
        Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
    intro k x
    have : Fact (0 < 2 * Real.pi) := ⟨h02pi⟩
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hgn_zero : ∀ n : ℤ, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      AddCircle.fourierCoeffOn h02pi (fun ζ => w (θ, ζ)) n = 0 := by
    intro n
    set gn : ℝ → ℂ := fun θ => AddCircle.fourierCoeffOn h02pi (fun ζ => w (θ, ζ)) n
    have hgn_eq : ∀ θ : ℝ, gn θ =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ ζ, Complex.exp (-(Complex.I * (n : ℂ) * (ζ : ℂ))) * w (θ, ζ) ∂μI := by
      intro θ
      dsimp only [gn]
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, intervalIntegral.integral_of_le h2pi_le]
      simp_rw [hfour_coe, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      rfl
    have hgn_cont : Continuous gn := by
      have h1 : Continuous (Function.uncurry fun θ ζ : ℝ =>
          Complex.exp (-(Complex.I * (n : ℂ) * (ζ : ℂ))) * w (θ, ζ)) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg)).mul hw_c
      have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) h1 0 (2 * Real.pi)
      refine ((continuous_const (y := ((2 * Real.pi)⁻¹ : ℂ))).mul h2).congr fun θ => ?_
      rw [hgn_eq θ]; dsimp only [Pi.mul_apply]; rw [intervalIntegral.integral_of_le h2pi_le]
    have hgn_L2 : MeasureTheory.MemLp gn 2 μI := by
      rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hgn_cont.aestronglyMeasurable]
      exact ((hgn_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hgn_c0 : ∀ m : ℤ, AddCircle.fourierCoeffOn h02pi gn m = 0 := by
      intro m
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, intervalIntegral.integral_of_le h2pi_le]
      simp_rw [hfour_coe, hgn_eq, smul_eq_mul, Complex.real_smul]
      have hpull : ∀ θ : ℝ,
          Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
            (((2 * Real.pi)⁻¹ : ℂ) * ∫ ζ, Complex.exp (-(Complex.I * (n : ℂ) * (ζ : ℂ))) * w (θ, ζ) ∂μI) =
          ((2 * Real.pi)⁻¹ : ℂ) *
            ∫ ζ, Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) * w (θ, ζ) ∂μI := by
        intro θ
        rw [← mul_assoc, mul_comm (Complex.exp _) (((2 * Real.pi)⁻¹ : ℂ)), mul_assoc,
          ← MeasureTheory.integral_const_mul]
        congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
      simp_rw [hpull, MeasureTheory.integral_const_mul]
      have hprod_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * w p)
          (μI.prod μI) := by
        rw [← hμbox_eq]
        exact (((continuous_exp_neg_mn m n).mul hw_c).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [← MeasureTheory.integral_prod _ hprod_int, ← hμbox_eq]
      rw [show ∫ z, Complex.exp (-(Complex.I * ((m : ℂ) * (z.1 : ℂ) + (n : ℂ) * (z.2 : ℂ)))) * w z ∂μbox = 0
        from h2d0 m n]
      simp
    have hpar := AddCircle.tsum_sq_fourierCoeffOn h02pi hgn_L2
    simp only [hgn_c0, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le h2pi_le] at hpar
    have hint0 : ∫ θ, ‖gn θ‖ ^ 2 ∂μI = 0 :=
      (mul_eq_zero.mp hpar.symm).resolve_left (inv_ne_zero h2pi_ne)
    intro θ hθ
    have hsq0 : ‖gn θ‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖gn θ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hopen : IsOpen { t : ℝ | 0 < ‖gn t‖ ^ 2 } :=
        isOpen_lt continuous_const (hgn_cont.norm.pow 2)
      rcases Metric.isOpen_iff.mp hopen θ hpos with ⟨δ, hδ_pos, hball⟩
      set a := max (0 : ℝ) (θ - δ / 2)
      set b := min (2 * Real.pi) (θ + δ / 2)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨h02pi, by linarith [hθ.2]⟩, ⟨by linarith [hθ.1], by linarith⟩⟩
      have hsub : Set.Ioo a b ⊆ { t : ℝ | t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) ∧ ‖gn t‖ ^ 2 ≠ 0 } := by
        intro t ht
        refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) ht.1, le_trans (le_of_lt ht.2) (min_le_left _ _)⟩,
          ne_of_gt (hball ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, le_max_right (0 : ℝ) (θ - δ / 2)],
               by linarith [ht.2, min_le_right (2 * Real.pi) (θ + δ / 2)]⟩
      have hae : ∀ᵐ t ∂μI, ‖gn t‖ ^ 2 = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun t => sq_nonneg ‖gn t‖) hgn_L2.norm.integrable_sq).mp hint0
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae
      have hnull : MeasureTheory.volume { t : ℝ | t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) ∧ ‖gn t‖ ^ 2 ≠ 0 } = 0 := by
        have h := MeasureTheory.ae_iff.mp hae
        simpa [not_imp, and_assoc] using h
      have hpos_vol : 0 < MeasureTheory.volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact (ne_of_gt hpos_vol) (MeasureTheory.measure_mono_null hsub hnull)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  -- Now for every θ ∈ [0, 2π], all Fourier coeffs of ζ ↦ w (θ, ζ) vanish, so h θ ζ = 0 for all ζ ∈ [0, 2π]!
  have hbox0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ ζ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), h θ ζ = 0 := by
    intro θ hθ
    have hL2 : MeasureTheory.MemLp (fun ζ => w (θ, ζ)) 2 μI := by
      have hcζ : Continuous (fun ζ => w (θ, ζ)) := hw_c.comp (continuous_const.prodMk continuous_id)
      rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hcζ.aestronglyMeasurable]
      exact ((hcζ.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hpar := AddCircle.tsum_sq_fourierCoeffOn h02pi hL2
    simp only [hgn_zero _ θ hθ, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le h2pi_le] at hpar
    have hint0 : ∫ ζ, ‖w (θ, ζ)‖ ^ 2 ∂μI = 0 :=
      (mul_eq_zero.mp hpar.symm).resolve_left (inv_ne_zero h2pi_ne)
    have hae : ∀ᵐ ζ ∂μI, ‖w (θ, ζ)‖ ^ 2 = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (fun ζ => sq_nonneg ‖w (θ, ζ)‖) hL2.norm.integrable_sq).mp hint0
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae
    have hcζ : Continuous (fun ζ => ‖w (θ, ζ)‖ ^ 2) :=
      (hw_c.comp (continuous_const.prodMk continuous_id)).norm.pow 2
    intro ζ hζ
    have hsq0 : ‖w (θ, ζ)‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖w (θ, ζ)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      rcases Metric.isOpen_iff.mp (isOpen_lt continuous_const hcζ) ζ hpos with ⟨δ, hδ_pos, hball⟩
      set a := max (0 : ℝ) (ζ - δ / 2)
      set b := min (2 * Real.pi) (ζ + δ / 2)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨h02pi, by linarith [hζ.2]⟩, ⟨by linarith [hζ.1], by linarith⟩⟩
      have hsub : Set.Ioo a b ⊆ { t : ℝ | t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) ∧ ‖w (θ, t)‖ ^ 2 ≠ 0 } := by
        intro t ht
        refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) ht.1, le_trans (le_of_lt ht.2) (min_le_left _ _)⟩,
          ne_of_gt (hball ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, le_max_right (0 : ℝ) (ζ - δ / 2)],
               by linarith [ht.2, min_le_right (2 * Real.pi) (ζ + δ / 2)]⟩
      have hnull : MeasureTheory.volume { t : ℝ | t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) ∧ ‖w (θ, t)‖ ^ 2 ≠ 0 } = 0 := by
        have h := MeasureTheory.ae_iff.mp hae
        simpa [not_imp, and_assoc] using h
      have hpos_vol : 0 < MeasureTheory.volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact (ne_of_gt hpos_vol) (MeasureTheory.measure_mono_null hsub hnull)
    exact Complex.ofReal_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  -- Extend to all of ℝ² by 2π-biperiodicity!
  intro θ ζ
  set m : ℤ := ⌊θ / (2 * Real.pi)⌋
  set n : ℤ := ⌊ζ / (2 * Real.pi)⌋
  set θ' : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  set ζ' : ℝ := ζ - (n : ℝ) * (2 * Real.pi)
  have hθ' : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := Int.floor_le (θ / (2 * Real.pi)); nlinarith [(le_div_iff₀ h02pi).mp this],
     by have := Int.lt_floor_add_one (θ / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h02pi).mp this]⟩
  have hζ' : ζ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := Int.floor_le (ζ / (2 * Real.pi)); nlinarith [(le_div_iff₀ h02pi).mp this],
     by have := Int.lt_floor_add_one (ζ / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h02pi).mp this]⟩
  have heq : h θ' ζ' = h θ ζ := by
    have := periodic2Pi_shift_int hper (-m) (-n) θ ζ
    simpa [θ', ζ', sub_eq_add_neg, neg_mul] using this
  rw [← heq]
  exact hbox0 θ' hθ' ζ' hζ'

end Fourier2D

/-- **Main Theorem of `DiophantineMDE.lean`:**
On any smooth Boozer surface satisfying the standing Diophantine condition `S.IsDiophantine`,
the magnetic differential equation `(ι ∂_θ + ∂_ζ) u = f` admits a smooth `2π`-biperiodic
solution for every smooth `2π`-biperiodic zero-mean forcing `f`. -/
theorem diophantineMDESolvable_of_isDiophantine (S : BoozerSurface) (hD : S.IsDiophantine) :
    DiophantineMDESolvable S := by
  rcases hD with ⟨hIrr, c₀, τ, hc₀_pos, hτ_ge1, hDioph⟩
  intro f hsm hper hf0
  have h02pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h02pi
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h02pi
  -- Step 1: Define Fourier coefficients uCoeff(m, n) = f̂(m, n) / (i (ι m + n)) for (m, n) ≠ (0, 0)
  set uCoeff : ℤ × ℤ → ℂ := fun mn =>
    if mn.1 = 0 ∧ mn.2 = 0 then 0
    else fourierCoeff2D f mn.1 mn.2 / (Complex.I * ((S.ι * (mn.1 : ℝ) + (mn.2 : ℝ) : ℝ) : ℂ))
  -- Rapid decay of uCoeff via IsDiophantine + fourierCoeff2D_rapid_decay:
  set T : ℕ := ⌈τ⌉₊
  have hτ_le_T : τ ≤ (T : ℝ) := Nat.le_ceil τ
  have huCoeff_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ mn : ℤ × ℤ,
      ‖uCoeff mn‖ * (1 + |(mn.1 : ℝ)| + |(mn.2 : ℝ)|) ^ k ≤ C := by
    intro k
    rcases fourierCoeff2D_rapid_decay hsm hper (k + T) with ⟨C, hCnn, hC⟩
    refine ⟨C / c₀, by positivity, fun ⟨m, n⟩ => ?_⟩
    simp only [uCoeff]
    split_ifs with h0
    · simp; positivity
    · have hmn : m ≠ 0 ∨ n ≠ 0 := not_and_or.mp h0
      have hsum_pos : (0 : ℝ) < |(m : ℝ)| + |(n : ℝ)| := by
        rcases hmn with hm | hn
        · exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hm)) (le_add_of_nonneg_right (abs_nonneg _))
        · exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) (le_add_of_nonneg_left (abs_nonneg _))
      have hsum_ge1 : (1 : ℝ) ≤ |(m : ℝ)| + |(n : ℝ)| := by
        rcases hmn with hm | hn
        · have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
          have h1R : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h1
          linarith [abs_nonneg (n : ℝ)]
        · have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
          have h1R : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
          linarith [abs_nonneg (m : ℝ)]
      have hdi := hDioph m n hmn
      have hden_pos : 0 < |S.ι * (m : ℝ) + (n : ℝ)| :=
        lt_of_lt_of_le (mul_pos hc₀_pos (Real.rpow_pos_of_pos hsum_pos (-τ))) hdi
      have hnorm_den : ‖Complex.I * ((S.ι * (m : ℝ) + (n : ℝ) : ℝ) : ℂ)‖ = |S.ι * (m : ℝ) + (n : ℝ)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, hnorm_den]
      have hinv_le : |S.ι * (m : ℝ) + (n : ℝ)|⁻¹ ≤ c₀⁻¹ * (|(m : ℝ)| + |(n : ℝ)|) ^ τ := by
        have h1 : (c₀ * (|(m : ℝ)| + |(n : ℝ)|) ^ (-τ))⁻¹ = c₀⁻¹ * (|(m : ℝ)| + |(n : ℝ)|) ^ τ := by
          rw [mul_inv, Real.rpow_neg (le_of_lt hsum_pos), inv_inv]
        rw [← h1]
        exact inv_anti₀ (mul_pos hc₀_pos (Real.rpow_pos_of_pos hsum_pos (-τ))) hdi
      have hrpow_le : (|(m : ℝ)| + |(n : ℝ)|) ^ τ ≤ (1 + |(m : ℝ)| + |(n : ℝ)|) ^ T := by
        calc (|(m : ℝ)| + |(n : ℝ)|) ^ τ
            ≤ (|(m : ℝ)| + |(n : ℝ)|) ^ (T : ℝ) := Real.rpow_le_rpow_of_exponent_le hsum_ge1 hτ_le_T
          _ = (|(m : ℝ)| + |(n : ℝ)|) ^ T := Real.rpow_natCast _ T
          _ ≤ (1 + |(m : ℝ)| + |(n : ℝ)|) ^ T :=
              pow_le_pow_left₀ (le_of_lt hsum_pos) (by linarith) T
      calc ‖fourierCoeff2D f m n‖ / |S.ι * (m : ℝ) + (n : ℝ)| * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k
          = ‖fourierCoeff2D f m n‖ * |S.ι * (m : ℝ) + (n : ℝ)|⁻¹ * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k := by
              rw [div_eq_mul_inv]
        _ ≤ ‖fourierCoeff2D f m n‖ * (c₀⁻¹ * (|(m : ℝ)| + |(n : ℝ)|) ^ τ) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k := by
              gcongr
        _ ≤ ‖fourierCoeff2D f m n‖ * (c₀⁻¹ * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ T) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ k := by
              gcongr
        _ = c₀⁻¹ * (‖fourierCoeff2D f m n‖ * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (k + T)) := by
              rw [pow_add]; ring
        _ ≤ c₀⁻¹ * C := mul_le_mul_of_nonneg_left (hC m n) (inv_nonneg.mpr (le_of_lt hc₀_pos))
        _ = C / c₀ := by ring
  -- Step 2: Define the linear maps L_{m,n}(θ, ζ) = i(m θ + n ζ) and series uC(p) = ∑' mn, uCoeff mn * exp(L mn p)
  let L : ℤ × ℤ → ((ℝ × ℝ) →L[ℝ] ℂ) := fun mn =>
    LinearMap.mkContinuous
      { toFun := fun p => Complex.I * ((mn.1 : ℂ) * (p.1 : ℂ) + (mn.2 : ℂ) * (p.2 : ℂ))
        map_add' := fun p q => by simp; ring
        map_smul' := fun r p => by simp [Complex.real_smul]; ring }
      (|(mn.1 : ℝ)| + |(mn.2 : ℝ)|)
      (fun p => by
        change ‖Complex.I * ((mn.1 : ℂ) * (p.1 : ℂ) + (mn.2 : ℂ) * (p.2 : ℂ))‖ ≤
          (|(mn.1 : ℝ)| + |(mn.2 : ℝ)|) * ‖p‖
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖(mn.1 : ℂ) * (p.1 : ℂ) + (mn.2 : ℂ) * (p.2 : ℂ)‖
            ≤ ‖(mn.1 : ℂ) * (p.1 : ℂ)‖ + ‖(mn.2 : ℂ) * (p.2 : ℂ)‖ := norm_add_le _ _
          _ = |(mn.1 : ℝ)| * |p.1| + |(mn.2 : ℝ)| * |p.2| := by
              simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |(mn.1 : ℝ)| * ‖p‖ + |(mn.2 : ℝ)| * ‖p‖ := by
              have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
              have h2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
              gcongr
          _ = (|(mn.1 : ℝ)| + |(mn.2 : ℝ)|) * ‖p‖ := by ring)
  have hL_norm : ∀ mn : ℤ × ℤ, ‖L mn‖ ≤ |(mn.1 : ℝ)| + |(mn.2 : ℝ)| := fun mn =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hL_re : ∀ (mn : ℤ × ℤ) (p : ℝ × ℝ), (L mn p).re = 0 := fun mn p => by
    change (Complex.I * ((mn.1 : ℂ) * (p.1 : ℂ) + (mn.2 : ℂ) * (p.2 : ℂ))).re = 0
    have h : Complex.I * ((mn.1 : ℂ) * (p.1 : ℂ) + (mn.2 : ℂ) * (p.2 : ℂ)) =
        (((mn.1 : ℝ) * p.1 + (mn.2 : ℝ) * p.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h]; simp
  set term : ℤ × ℤ → ℝ × ℝ → ℂ := fun mn p => uCoeff mn * Complex.exp (L mn p)
  set v : ℕ → ℤ × ℤ → ℝ := fun k mn => ‖uCoeff mn‖ * (|(mn.1 : ℝ)| + |(mn.2 : ℝ)|) ^ k
  have hv_summable : ∀ k : ℕ, Summable (v k) := by
    intro k
    rcases huCoeff_decay (k + 4) with ⟨C, hCnn, hC⟩
    refine Summable.of_nonneg_of_le (fun mn => by simp only [v]; positivity) (fun mn => ?_)
      (summable_inv_one_add_abs_sq_prod.mul_left C)
    set s : ℝ := 1 + |(mn.1 : ℝ)| + |(mn.2 : ℝ)|
    have hs_pos : 0 < s := by simp only [s]; positivity
    have hprod_le : (1 + |(mn.1 : ℝ)|) ^ 2 * (1 + |(mn.2 : ℝ)|) ^ 2 ≤ s ^ 4 := by
      have h1 : 1 + |(mn.1 : ℝ)| ≤ s := by simp only [s]; linarith [abs_nonneg (mn.2 : ℝ)]
      have h2 : 1 + |(mn.2 : ℝ)| ≤ s := by simp only [s]; linarith [abs_nonneg (mn.1 : ℝ)]
      have h1sq : (1 + |(mn.1 : ℝ)|) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h2sq : (1 + |(mn.2 : ℝ)|) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      calc (1 + |(mn.1 : ℝ)|) ^ 2 * (1 + |(mn.2 : ℝ)|) ^ 2
          ≤ s ^ 2 * s ^ 2 := mul_le_mul h1sq h2sq (by positivity) (by positivity)
        _ = s ^ 4 := by ring
    have hinv_le : s⁻¹ ^ 4 ≤ (1 + |(mn.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(mn.2 : ℝ)|)⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow, inv_pow, ← mul_inv]
      exact inv_anti₀ (by positivity) hprod_le
    have hvk_le : v k mn ≤ ‖uCoeff mn‖ * s ^ k := by
      simp only [v]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by simp only [s]; linarith) k) (norm_nonneg _)
    have hC' := hC mn
    calc v k mn ≤ ‖uCoeff mn‖ * s ^ k := hvk_le
      _ = (‖uCoeff mn‖ * s ^ (k + 4)) * s⁻¹ ^ 4 := by
          rw [pow_add, inv_pow]; field_simp [ne_of_gt hs_pos]
      _ ≤ C * ((1 + |(mn.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(mn.2 : ℝ)|)⁻¹ ^ 2) :=
          mul_le_mul hC' hinv_le (by positivity) hCnn
  set uC : ℝ × ℝ → ℂ := fun p => ∑' mn : ℤ × ℤ, term mn p
  -- Step 3: Smoothness of uC via contDiff_tsum!
  have huC_smooth : ContDiff ℝ ∞ uC := by
    refine contDiff_tsum (𝕜 := ℝ) (v := v) (fun mn => ?_) (fun k _ => hv_summable k) (fun k mn p _ => ?_)
    · exact contDiff_const.mul (L mn).contDiff.cexp
    · calc ‖iteratedFDeriv ℝ k (term mn) p‖
          ≤ ‖uCoeff mn‖ * ‖L mn‖ ^ k := norm_iteratedFDeriv_exp_imag_linear (L mn) (hL_re mn) k (uCoeff mn) p
        _ ≤ ‖uCoeff mn‖ * (|(mn.1 : ℝ)| + |(mn.2 : ℝ)|) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL_norm mn) k) (norm_nonneg _)
  -- Step 4: Reality of uC (conj (uC p) = uC p) by conjugate symmetry uCoeff(-m, -n) = conj (uCoeff(m, n)):
  have hconj_f : ∀ m n : ℤ, starRingEnd ℂ (fourierCoeff2D f m n) = fourierCoeff2D f (-m) (-n) := by
    intro m n
    unfold fourierCoeff2D
    rw [map_mul, map_pow, Complex.conj_ofReal]
    congr 1
    have hinner_int : ∀ θ, IntervalIntegrable
        (fun ζ => (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))))
        MeasureTheory.volume 0 (2 * Real.pi) := fun θ =>
      ((Complex.continuous_ofReal.comp (hsm.continuous.comp (continuous_const.prodMk continuous_id))).mul
        ((continuous_exp_neg_mn m n).comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have houter_int : IntervalIntegrable
        (fun θ => ∫ ζ in (0 : ℝ)..(2 * Real.pi),
          (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      have hc1 : Continuous (Function.uncurry fun θ ζ : ℝ =>
          (f θ ζ : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))) :=
        (Complex.continuous_ofReal.comp hsm.continuous).mul (continuous_exp_neg_mn m n)
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 0 (2 * Real.pi)).intervalIntegrable _ _
    change Complex.conjCLE.toContinuousLinearMap (∫ θ in (0 : ℝ)..(2 * Real.pi), _) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm houter_int]
    congr 1; ext θ
    rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hinner_int θ)]
    congr 1; ext ζ
    change starRingEnd ℂ ((f θ ζ : ℂ) *
      Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ))))) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I, Complex.conj_ofReal]; ring
  have hconj_u : ∀ mn : ℤ × ℤ, starRingEnd ℂ (uCoeff mn) = uCoeff (-mn) := by
    rintro ⟨m, n⟩
    simp only [uCoeff, Prod.fst_neg, Prod.snd_neg, neg_eq_zero]
    split_ifs with h0
    · simp
    · rw [map_div₀, hconj_f m n, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
  have huC_real : ∀ p : ℝ × ℝ, ((uC p).re : ℂ) = uC p := by
    intro p
    rw [← Complex.conj_eq_iff_re]
    have hsum_term : Summable (fun mn : ℤ × ℤ => term mn p) :=
      Summable.of_norm_bounded (g := v 0) (hv_summable 0) fun mn => by
        simp only [term, v, pow_zero, mul_one, norm_mul, Complex.norm_exp, hL_re mn p, Real.exp_zero]
        exact le_rfl
    have h1 := Complex.conjCLE.toContinuousLinearMap.map_tsum hsum_term
    change starRingEnd ℂ (uC p) = uC p
    rw [show starRingEnd ℂ (uC p) = Complex.conjCLE.toContinuousLinearMap (∑' mn, term mn p) from rfl, h1]
    have hterm_conj : ∀ mn : ℤ × ℤ, Complex.conjCLE.toContinuousLinearMap (term mn p) = term (-mn) p := by
      intro mn
      change starRingEnd ℂ (uCoeff mn * Complex.exp (L mn p)) = _
      rw [map_mul, hconj_u mn, ← Complex.exp_conj]
      congr 2
      change starRingEnd ℂ (Complex.I * ((mn.1 : ℂ) * (p.1 : ℂ) + (mn.2 : ℂ) * (p.2 : ℂ))) =
        Complex.I * (((-mn.1 : ℤ) : ℂ) * (p.1 : ℂ) + ((-mn.2 : ℤ) : ℂ) * (p.2 : ℂ))
      simp [Complex.conj_I, Complex.conj_ofReal]; ring
    simp_rw [hterm_conj]
    exact (Equiv.neg (ℤ × ℤ)).tsum_eq (fun mn => term mn p)
  set u : ℝ → ℝ → ℝ := fun θ ζ => (uC (θ, ζ)).re
  have hu_sm : IsSmooth2D u := Complex.reCLM.contDiff.comp huC_smooth
  have hu_per : IsPeriodic2Pi u := by
    intro θ ζ
    have hterm_per : ∀ mn : ℤ × ℤ,
        term mn (θ + 2 * Real.pi, ζ) = term mn (θ, ζ) ∧
        term mn (θ, ζ + 2 * Real.pi) = term mn (θ, ζ) := by
      rintro ⟨m, n⟩
      refine ⟨?_, ?_⟩
      · simp only [term]; congr 1
        change Complex.exp (Complex.I * ((m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) + (n : ℂ) * (ζ : ℂ))) =
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))
        have harg : Complex.I * ((m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) + (n : ℂ) * (ζ : ℂ)) =
            Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)) +
              (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · simp only [term]; congr 1
        change Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * ((ζ + 2 * Real.pi : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))
        have harg : Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * ((ζ + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)) +
              (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine ⟨?_, ?_⟩
    · simp only [u, uC]; congr 1; exact tsum_congr fun mn => (hterm_per mn).1
    · simp only [u, uC]; congr 1; exact tsum_congr fun mn => (hterm_per mn).2
  -- Step 5: Compute fourierCoeff2D u m n = uCoeff (m, n) via integral_tsum!
  have hu_fc : ∀ m n : ℤ, fourierCoeff2D u m n = uCoeff (m, n) := by
    intro m n
    rw [fourierCoeff2D_eq_torusBox hu_sm.continuous m n]
    set μbox : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict torusBox
    set μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hμbox_eq : μbox = μI.prod μI := by
      simp only [μbox, μI, torusBox]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
    have hvol : MeasureTheory.volume torusBox = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
      unfold torusBox
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul h2pi_le, sq]
    have hfun : (fun p : ℝ × ℝ => (u p.1 p.2 : ℂ) *
        Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) =
        fun p : ℝ × ℝ => ∑' pq : ℤ × ℤ,
          term pq p * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) := by
      ext p
      rw [show (u p.1 p.2 : ℂ) = uC p from huC_real p]
      exact (tsum_mul_right).symm
    change ((2 * Real.pi)⁻¹ ^ 2 : ℂ) * ∫ p, _ ∂μbox = uCoeff (m, n)
    rw [hfun]
    have htsum_int : ∫ p, (∑' pq : ℤ × ℤ, term pq p *
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) ∂μbox =
        ∑' pq : ℤ × ℤ, ∫ p, term pq p *
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) ∂μbox := by
      refine MeasureTheory.integral_tsum (fun pq => ?_) ?_
      · exact ((continuous_const.mul (Complex.continuous_exp.comp (L pq).continuous)).mul
          (continuous_exp_neg_mn m n)).aestronglyMeasurable
      · have hle_tsum : ∑' pq : ℤ × ℤ, ∫⁻ p, ‖term pq p *
            Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))‖ₑ ∂μbox ≤
            ∑' pq : ℤ × ℤ, ∫⁻ _p, ENNReal.ofReal (v 0 pq) ∂μbox := by
          refine tsum_le_tsum fun pq => MeasureTheory.lintegral_mono fun p => ?_
          have h1 : ‖term pq p * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))‖ ≤ v 0 pq := by
            rw [norm_mul, norm_exp_neg_mn, mul_one]
            simp only [term, v, pow_zero, mul_one, norm_mul, Complex.norm_exp, hL_re pq p,
              Real.exp_zero, mul_one]
            exact le_rfl
          calc ‖term pq p * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))‖ₑ
              = ENNReal.ofReal ‖term pq p * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))‖ :=
                (ENNReal.ofReal_coe_nnreal (p := ‖_‖₊)).symm
            _ ≤ ENNReal.ofReal (v 0 pq) := ENNReal.ofReal_le_ofReal h1
        refine ne_of_lt (lt_of_le_of_lt hle_tsum ?_)
        have hterm_eq : ∀ pq : ℤ × ℤ, ∫⁻ _p, ENNReal.ofReal (v 0 pq) ∂μbox =
            ENNReal.ofReal (v 0 pq * (2 * Real.pi) ^ 2) := by
          intro pq
          rw [MeasureTheory.lintegral_const, show μbox Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ 2) by
            simp only [μbox, MeasureTheory.Measure.restrict_apply_univ, hvol],
            ← ENNReal.ofReal_mul (by simp only [v]; positivity)]
        simp_rw [hterm_eq]
        have hsumR : Summable (fun pq : ℤ × ℤ => v 0 pq * (2 * Real.pi) ^ 2) :=
          (hv_summable 0).mul_right ((2 * Real.pi) ^ 2)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun pq => by simp only [v]; positivity) hsumR]
        exact ENNReal.ofReal_lt_top
    rw [htsum_int]
    -- Evaluate each term integral by Fubini + orthogonality:
    have horth : ∀ pq : ℤ × ℤ,
        ∫ p, term pq p * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) ∂μbox =
        if pq = (m, n) then uCoeff (m, n) * ((2 * Real.pi : ℝ) : ℂ) ^ 2 else 0 := by
      rintro ⟨p1, p2⟩
      have hcont : Continuous (fun q : ℝ × ℝ =>
          term (p1, p2) q * Complex.exp (-(Complex.I * ((m : ℂ) * (q.1 : ℂ) + (n : ℂ) * (q.2 : ℂ))))) :=
        (continuous_const.mul (Complex.continuous_exp.comp (L (p1, p2)).continuous)).mul
          (continuous_exp_neg_mn m n)
      have hint : MeasureTheory.Integrable (fun q : ℝ × ℝ =>
          term (p1, p2) q * Complex.exp (-(Complex.I * ((m : ℂ) * (q.1 : ℂ) + (n : ℂ) * (q.2 : ℂ)))))
          (μI.prod μI) := by
        rw [← hμbox_eq]
        exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [hμbox_eq, MeasureTheory.integral_prod _ hint]
      have hfact : ∀ θ ζ : ℝ,
          term (p1, p2) (θ, ζ) * Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) =
          (uCoeff (p1, p2) * Complex.exp (Complex.I * ((p1 - m : ℤ) : ℂ) * (θ : ℂ))) *
            Complex.exp (Complex.I * ((p2 - n : ℤ) : ℂ) * (ζ : ℂ)) := by
        intro θ ζ
        simp only [term]
        rw [mul_assoc, mul_assoc]
        congr 1
        change Complex.exp (Complex.I * ((p1 : ℂ) * (θ : ℂ) + (p2 : ℂ) * (ζ : ℂ))) *
            Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) =
          Complex.exp (Complex.I * ((p1 - m : ℤ) : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((p2 - n : ℤ) : ℂ) * (ζ : ℂ))
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hfact, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
      rw [MeasureTheory.integral_const_mul]
      have hI : ∀ k : ℤ, ∫ x, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) ∂μI =
          if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := fun k => by
        rw [← intervalIntegral.integral_of_le h2pi_le]; exact integral_exp_pos_two_pi k
      rw [hI (p1 - m), hI (p2 - n)]
      by_cases h1 : p1 = m <;> by_cases h2 : p2 = n
      · subst h1; subst h2; simp [sq]; ring
      · subst h1; have : p2 - n ≠ 0 := sub_ne_zero.mpr h2; simp [h2, this]
      · subst h2; have : p1 - m ≠ 0 := sub_ne_zero.mpr h1; simp [h1, this]
      · have : p1 - m ≠ 0 := sub_ne_zero.mpr h1; simp [h1, this]
    simp_rw [horth]
    rw [tsum_ite_eq]
    have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_ne
    push_cast
    field_simp [h2piC]
  -- Step 6: Deduce fourierCoeff2D (ι dθ u + dζ u - f) m n = 0 for all m, n, hence PDE holds everywhere!
  refine ⟨u, hu_sm, hu_per, fun θ ζ => ?_⟩
  set h : ℝ → ℝ → ℝ := fun t z => S.ι * dθ u t z + dζ u t z - f t z
  have hh_sm : IsSmooth2D h :=
    ((contDiff_const.mul (isSmooth2D_dθ hu_sm)).add (isSmooth2D_dζ hu_sm)).sub hsm
  have hh_per : IsPeriodic2Pi h := fun t z =>
    ⟨by simp [h, (isPeriodic2Pi_dθ hu_per t z).1, (isPeriodic2Pi_dζ hu_per t z).1, (hper t z).1],
     by simp [h, (isPeriodic2Pi_dθ hu_per t z).2, (isPeriodic2Pi_dζ hu_per t z).2, (hper t z).2]⟩
  have hh_fc0 : ∀ m n : ℤ, fourierCoeff2D h m n = 0 := by
    intro m n
    have hlin : fourierCoeff2D h m n =
        (S.ι : ℂ) * fourierCoeff2D (dθ u) m n + fourierCoeff2D (dζ u) m n - fourierCoeff2D f m n := by
      have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hint_fc : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => g p.1 p.2) →
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            (g p.1 p.2 : ℂ) * Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))))
            (MeasureTheory.volume.restrict torusBox) := fun g hg =>
        (((Complex.continuous_ofReal.comp hg).mul (continuous_exp_neg_mn m n)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [fourierCoeff2D_eq_torusBox hh_sm.continuous,
        fourierCoeff2D_eq_torusBox (isSmooth2D_dθ hu_sm).continuous,
        fourierCoeff2D_eq_torusBox (isSmooth2D_dζ hu_sm).continuous,
        fourierCoeff2D_eq_torusBox hsm.continuous]
      have hpt : (fun p : ℝ × ℝ => (h p.1 p.2 : ℂ) *
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) =
          fun p : ℝ × ℝ =>
            ((S.ι : ℂ) * ((dθ u p.1 p.2 : ℂ) *
              Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) +
             (dζ u p.1 p.2 : ℂ) *
              Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) -
            (f p.1 p.2 : ℂ) *
              Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) := by
        ext p; simp only [h, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]; ring
      rw [hpt]
      have hi1 := (hint_fc (dθ u) (isSmooth2D_dθ hu_sm).continuous).const_mul (S.ι : ℂ)
      have hi2 := hint_fc (dζ u) (isSmooth2D_dζ hu_sm).continuous
      have hi3 := hint_fc f hsm.continuous
      have hsub := MeasureTheory.integral_sub (hi1.add hi2) hi3
      have hadd := MeasureTheory.integral_add hi1 hi2
      have hmul := MeasureTheory.integral_const_mul (S.ι : ℂ)
        (fun p : ℝ × ℝ => (dθ u p.1 p.2 : ℂ) *
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))))
        (μ := MeasureTheory.volume.restrict torusBox)
      simp only [Pi.add_apply] at hsub hadd
      rw [hsub, hadd, hmul]
      ring
    rw [hlin, fourierCoeff2D_dθ hu_sm hu_per, fourierCoeff2D_dζ hu_sm hu_per, hu_fc m n]
    by_cases h0 : m = 0 ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have hf00 : fourierCoeff2D f 0 0 = 0 := by
        unfold fourierCoeff2D
        simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
        have hcomm : ∀ θ, ∫ ζ in (0 : ℝ)..(2 * Real.pi), (f θ ζ : ℂ) =
            ((∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ : ℝ) : ℂ) := fun θ =>
          Complex.ofRealCLM.intervalIntegral_comp_comm
            ((hsm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        simp_rw [hcomm]
        have hf_unc : Continuous (Function.uncurry f) := hsm.continuous
        have hinner_c : Continuous (fun θ : ℝ => ∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := MeasureTheory.volume) hf_unc 0 (2 * Real.pi)
        have hcomm2 := Complex.ofRealCLM.intervalIntegral_comp_comm
          (hinner_c.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
        change ((2 * Real.pi)⁻¹ ^ 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ) = 0
        rw [hcomm2]
        change ((2 * Real.pi)⁻¹ ^ 2 : ℂ) * Complex.ofRealCLM (torusIntegral f) = 0
        rw [hf0, map_zero, mul_zero]
      simp [uCoeff, hf00]
    · have hmn : m ≠ 0 ∨ n ≠ 0 := not_and_or.mp h0
      have hsum_pos : (0 : ℝ) < |(m : ℝ)| + |(n : ℝ)| := by
        rcases hmn with hm | hn
        · exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hm)) (le_add_of_nonneg_right (abs_nonneg _))
        · exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) (le_add_of_nonneg_left (abs_nonneg _))
      have hden_ne : S.ι * (m : ℝ) + (n : ℝ) ≠ 0 := by
        have hpos := lt_of_lt_of_le (mul_pos hc₀_pos (Real.rpow_pos_of_pos hsum_pos (-τ))) (hDioph m n hmn)
        exact abs_pos.mp hpos
      have hdenC : Complex.I * ((S.ι * (m : ℝ) + (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hden_ne)
      simp only [uCoeff, h0, ↓reduceIte]
      have hcomb : (S.ι : ℂ) * (Complex.I * (m : ℂ) * (fourierCoeff2D f m n / (Complex.I * ((S.ι * (m : ℝ) + (n : ℝ) : ℝ) : ℂ)))) +
          Complex.I * (n : ℂ) * (fourierCoeff2D f m n / (Complex.I * ((S.ι * (m : ℝ) + (n : ℝ) : ℝ) : ℂ))) =
          (Complex.I * ((S.ι * (m : ℝ) + (n : ℝ) : ℝ) : ℂ)) *
            (fourierCoeff2D f m n / (Complex.I * ((S.ι * (m : ℝ) + (n : ℝ) : ℝ) : ℂ))) := by
        push_cast; ring
      rw [hcomb, mul_div_cancel₀ _ hdenC, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_fourierCoeff2D_eq_zero hh_sm.continuous hh_per hh_fc0 θ ζ)

end NeoclassicalLaws
