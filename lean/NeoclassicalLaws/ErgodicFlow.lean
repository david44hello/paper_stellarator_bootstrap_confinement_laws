-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.L2Bridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic

/-!
# Proof of `IrrationalFlowErgodic S` Directly from `Irrational S.ι`

Eliminates the `IrrationalFlowErgodic S` hypothesis completely by proving all three of its
fields directly from `Irrational S.ι` (using only Lean's standard logical axioms):
1. `irrationalFlow_smooth_const`: dense-orbit constancy of smooth `2π`-periodic functions
   killed by `ι ∂_θ + ∂_ζ` (via `dense_addSubgroupClosure_pair_iff`).
2. `irrationalFlow_constant_field_rational_slope`: any non-constant smooth `2π`-periodic
   function killed by a nonzero constant vector field `(a, b)` has rational slope and
   single-helicity representation `B(θ, ζ) = B̂(M θ - N ζ)` with `a M - b N = 0`.
3. `irrationalFlow_weak_continuity`: weighted weak `L²(Σ_ψ)` parallel continuity
   `⟪u, toL2 S (S.parDeriv φ)⟫ = 0` for all smooth `2π`-periodic `φ` forces `u = c • toL2 S S.B`
   (via 2D Fourier completeness `tsum_sq_fourierCoeffOn` on `(0, 2π]²`).
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

section DenseOrbit

/-- If `f : ℝ → ℝ → ℝ` is continuous, `2π`-biperiodic, invariant along the line of irrational
slope `α` (`f (θ + α t) (ζ + t) = f θ ζ`), then `f` is globally constant. -/
theorem dense_orbit_const {f : ℝ → ℝ → ℝ}
    (hcont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hper : IsPeriodic2Pi f) {α : ℝ} (hIrr : Irrational α)
    (hinv : ∀ θ ζ t : ℝ, f (θ + α * t) (ζ + t) = f θ ζ) :
    ∃ c : ℝ, ∀ θ ζ : ℝ, f θ ζ = c := by
  set G : AddSubgroup ℝ := AddSubgroup.closure {2 * Real.pi * α, 2 * Real.pi}
  have hG_inv : ∀ x ∈ G, ∀ θ : ℝ, f (θ + x) 0 = f θ 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      intro θ
      rcases hy with rfl | rfl
      · have h1 := hinv θ 0 (2 * Real.pi)
        have h2 := (hper (θ + α * (2 * Real.pi)) 0).2
        rw [zero_add] at h1 h2
        have harg : θ + 2 * Real.pi * α = θ + α * (2 * Real.pi) := by ring
        rw [harg, ← h2, h1]
      · exact (hper θ 0).1
    | zero => intro θ; simp
    | add x y _ _ hx hy =>
      intro θ
      rw [← add_assoc, hy (θ + x), hx θ]
    | neg x _ hx =>
      intro θ
      have h := hx (θ + -x)
      rw [add_assoc, neg_add_cancel, add_zero] at h
      exact h.symm
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hG_dense : Dense (G : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have hdiv : 2 * Real.pi * α / (2 * Real.pi) = α := by field_simp [h2pi_ne]
    rwa [hdiv]
  have hclosed : IsClosed { x : ℝ | f x 0 = f 0 0 } :=
    isClosed_eq (hcont.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hsub : (G : Set ℝ) ⊆ { x : ℝ | f x 0 = f 0 0 } := by
    intro x hx
    have h := hG_inv x hx 0
    rwa [zero_add] at h
  have huniv : { x : ℝ | f x 0 = f 0 0 } = Set.univ := by
    rw [← Set.univ_subset_iff, ← hG_dense.closure_eq]
    exact closure_minimal hsub hclosed
  refine ⟨f 0 0, fun θ ζ => ?_⟩
  have h1 := hinv (θ - α * ζ) 0 ζ
  have harg : θ - α * ζ + α * ζ = θ := by ring
  rw [harg, zero_add] at h1
  rw [h1]
  have hmem : θ - α * ζ ∈ { x : ℝ | f x 0 = f 0 0 } := huniv ▸ Set.mem_univ _
  exact hmem

/-- Any smooth `2π`-biperiodic function killed by `a ∂_θ + b ∂_ζ` is constant along
every characteristic line `t ↦ (θ + a t, ζ + b t)`. -/
lemma smooth_const_along_line {f : ℝ → ℝ → ℝ} (hsm : IsSmooth2D f) {a b : ℝ}
    (hkill : ∀ θ ζ : ℝ, a * dθ f θ ζ + b * dζ f θ ζ = 0) (θ ζ t : ℝ) :
    f (θ + a * t) (ζ + b * t) = f θ ζ := by
  set g : ℝ → ℝ := fun s => f (θ + a * s) (ζ + b * s)
  have hderiv0 : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    set q : ℝ × ℝ := (θ + a * s, ζ + b * s)
    have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) q :=
      (hsm.differentiable (by simp)).differentiableAt
    have hpath : HasDerivAt (fun r : ℝ => (θ + a * r, ζ + b * r)) (a, b) s :=
      (((hasDerivAt_const s θ).add ((hasDerivAt_id s).const_mul a)).congr_deriv (by ring)).prodMk
        (((hasDerivAt_const s ζ).add ((hasDerivAt_id s).const_mul b)).congr_deriv (by ring))
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hpath
    have hline1 : HasDerivAt (fun r : ℝ => (r, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hline2 : HasDerivAt (fun r : ℝ => (q.1, r)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
    have hdθ : dθ f q.1 q.2 = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) q (1, 0) := by
      unfold dθ; exact (hf.hasFDerivAt.comp_hasDerivAt q.1 hline1).deriv
    have hdζ : dζ f q.1 q.2 = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) q (0, 1) := by
      unfold dζ; exact (hf.hasFDerivAt.comp_hasDerivAt q.2 hline2).deriv
    have hvec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    refine hcomp.congr_deriv ?_
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hdθ, ← hdζ]
    exact hkill q.1 q.2
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
    (fun s => (hderiv0 s).deriv) t 0
  simpa [g] using hconst

/-- **Field 1 of `IrrationalFlowErgodic S`:** Smooth invariant constancy along `ι ∂_θ + ∂_ζ`. -/
theorem irrationalFlow_smooth_const (S : BoozerSurface) (hIrr : Irrational S.ι) :
    ∀ f : ℝ → ℝ → ℝ, IsSmooth2D f → IsPeriodic2Pi f →
      (∀ θ ζ : ℝ, S.ι * dθ f θ ζ + dζ f θ ζ = 0) →
      ∃ c : ℝ, ∀ θ ζ : ℝ, f θ ζ = c := by
  intro f hsm hper hkill
  refine dense_orbit_const hsm.continuous hper hIrr (fun θ ζ t => ?_)
  have h := smooth_const_along_line hsm (a := S.ι) (b := 1)
    (fun t z => by simpa using hkill t z) θ ζ t
  simpa using h

/-- **Field 3 of `IrrationalFlowErgodic S`:** Rational slope & single-helicity deduction. -/
theorem irrationalFlow_constant_field_rational_slope (S : BoozerSurface) :
    ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ¬ S.IsConstB →
      (∀ θ ζ : ℝ, a * dθ S.B θ ζ + b * dζ S.B θ ζ = 0) →
      ∃ M N : ℤ, S.IsSingleHelicity M N ∧ a * (M : ℝ) - b * (N : ℝ) = 0 := by
  intro a b hab hnc hkill
  have hline : ∀ θ ζ t : ℝ, S.B (θ + a * t) (ζ + b * t) = S.B θ ζ :=
    smooth_const_along_line S.B_smooth hkill
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (by simp)
    refine ⟨0, 1, ⟨Or.inr one_ne_zero, fun u => S.B 0 (-u), fun θ ζ => ?_⟩, by simp⟩
    have h := hline θ ζ (-θ / a)
    have harg : θ + a * (-θ / a) = 0 := by field_simp [ha]; ring
    rw [harg, zero_mul, add_zero] at h
    simpa using h.symm
  · set α : ℝ := a / b
    have hinv : ∀ θ ζ t : ℝ, S.B (θ + α * t) (ζ + t) = S.B θ ζ := by
      intro θ ζ t
      have h := hline θ ζ (t / b)
      have h1 : a * (t / b) = α * t := by simp only [α]; field_simp [hb]
      have h2 : b * (t / b) = t := by field_simp [hb]
      rwa [h1, h2] at h
    have hrat : ¬ Irrational α := fun hIrr =>
      hnc (dense_orbit_const S.B_smooth.continuous S.B_periodic hIrr hinv)
    rw [Irrational, not_not] at hrat
    rcases hrat with ⟨q, hq⟩
    set M : ℤ := (q.den : ℤ)
    set N : ℤ := q.num
    have hM_ne : M ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
    have hMR_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
    have hα_eq : a / b = (N : ℝ) / (M : ℝ) := by
      change α = (q.num : ℝ) / (q.den : ℝ)
      rw [← hq, Rat.cast_def]
    have hrel : a * (M : ℝ) - b * (N : ℝ) = 0 := by
      field_simp [hb, hMR_ne] at hα_eq
      linarith
    refine ⟨M, N, ⟨Or.inl hM_ne, fun u => S.B (u / (M : ℝ)) 0, fun θ ζ => ?_⟩, hrel⟩
    have h := hinv θ ζ (-ζ)
    rw [add_neg_cancel] at h
    have harg : θ + α * (-ζ) = ((M : ℝ) * θ - (N : ℝ) * ζ) / (M : ℝ) := by
      change θ + (a / b) * (-ζ) = _
      rw [hα_eq]
      field_simp [hMR_ne]
      ring
    rw [harg] at h
    exact h.symm

end DenseOrbit

section WeakContinuity

variable (S : BoozerSurface)

private lemma memLp_div_B_torusBox (u : L2Sigma S) :
    MeasureTheory.MemLp (fun p : ℝ × ℝ => (u : ℝ × ℝ → ℝ) p / S.B p.1 p.2) 2
      (MeasureTheory.volume.restrict torusBox) := by
  set uf : ℝ × ℝ → ℝ := (u : ℝ × ℝ → ℝ)
  have hu_lp : MeasureTheory.MemLp uf 2 (fsaMeasure S) := MeasureTheory.Lp.memLp u
  have hZpos : 0 < S.Z := Z_pos S
  have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
  have hw_pos : ∀ p : ℝ × ℝ, ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)) ≠ 0 := fun p =>
    (ENNReal.ofReal_pos.mpr (by have := S.B_pos p.1 p.2; positivity)).ne'
  have hu_aesm : MeasureTheory.AEStronglyMeasurable uf
      (MeasureTheory.volume.restrict torusBox) := by
    rcases hu_lp.aestronglyMeasurable with ⟨g, hg, hEq⟩
    refine ⟨g, hg, ?_⟩
    have hEq' : ∀ᵐ p ∂((MeasureTheory.volume.restrict torusBox).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)))), uf p = g p := hEq
    rw [MeasureTheory.ae_withDensity_iff hw_meas] at hEq'
    exact hEq'.mono fun p hp => hp (hw_pos p)
  have hv_aesm : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ => uf p / S.B p.1 p.2)
      (MeasureTheory.volume.restrict torusBox) := by
    have hfun : (fun p : ℝ × ℝ => uf p / S.B p.1 p.2) = fun p => uf p * (S.B p.1 p.2)⁻¹ := by
      ext p; exact div_eq_mul_inv _ _
    rw [hfun]
    exact hu_aesm.mul (S.B_smooth.continuous.inv₀ (fun p => ne_of_gt (S.B_pos p.1 p.2))).aestronglyMeasurable
  rw [MeasureTheory.memLp_two_iff_integrable_sq hv_aesm]
  have hu_sq : MeasureTheory.Integrable (fun p : ℝ × ℝ => (uf p) ^ 2) (fsaMeasure S) :=
    hu_lp.integrable_sq
  have hv_sq_aesm : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ => (uf p / S.B p.1 p.2) ^ 2)
      (MeasureTheory.volume.restrict torusBox) := hv_aesm.pow 2
  refine ⟨hv_sq_aesm, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hlin_eq :
      ∫⁻ p, ENNReal.ofReal ((uf p / S.B p.1 p.2) ^ 2) ∂(MeasureTheory.volume.restrict torusBox) =
      ENNReal.ofReal S.Z * ∫⁻ p, ENNReal.ofReal ((uf p) ^ 2) ∂(fsaMeasure S) := by
    have hwd : ∫⁻ p, ENNReal.ofReal ((uf p) ^ 2) ∂(fsaMeasure S) =
        ∫⁻ p, ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)) * ENNReal.ofReal ((uf p) ^ 2)
          ∂(MeasureTheory.volume.restrict torusBox) :=
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hu_aesm.pow 2).aemeasurable)
    rw [hwd, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_of_lt hZpos)]
    congr 1
    have hBne : S.B p.1 p.2 ≠ 0 := ne_of_gt (S.B_pos p.1 p.2)
    have hZne : S.Z ≠ 0 := ne_of_gt hZpos
    field_simp [hBne, hZne]
  rw [hlin_eq]
  have hu_lt : ∫⁻ p, ENNReal.ofReal ((uf p) ^ 2) ∂(fsaMeasure S) < ⊤ := by
    have h := hu_sq.2
    rwa [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at h
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_lt

private lemma inner_parDeriv_eq_torusBox_integral (u : L2Sigma S)
    {φ : ℝ → ℝ → ℝ} (hsm : IsSmooth2D φ) :
    ⟪u, toL2 S (S.parDeriv φ)⟫_ℝ =
      (1 / (S.Z * S.C_B)) *
        ∫ p in torusBox, ((u : ℝ × ℝ → ℝ) p / S.B p.1 p.2) *
          (S.ι * dθ φ p.1 p.2 + dζ φ p.1 p.2) := by
  have hpar_c : Continuous (fun p : ℝ × ℝ => S.parDeriv φ p.1 p.2) :=
    (isSmooth2D_parDeriv S hsm).continuous
  have hrep := toL2_coeFn_of_continuous S hpar_c
  rw [MeasureTheory.L2.inner_def]
  set uf : ℝ × ℝ → ℝ := (u : ℝ × ℝ → ℝ)
  have hcongr : ∫ p, inner ℝ (uf p) ((toL2 S (S.parDeriv φ) : ℝ × ℝ → ℝ) p) ∂(fsaMeasure S) =
      ∫ p, uf p * S.parDeriv φ p.1 p.2 ∂(fsaMeasure S) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hrep] with p hp
    simp only [hp, RCLike.inner_apply, conj_trivial]
    ring
  rw [hcongr]
  have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
  have hw_lt : ∀ᵐ p ∂(MeasureTheory.volume.restrict torusBox),
      ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change ∫ p, uf p * S.parDeriv φ p.1 p.2 ∂((MeasureTheory.volume.restrict torusBox).withDensity
      (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  have hnn : 0 ≤ 1 / (S.Z * (S.B p.1 p.2) ^ 2) := by
    have := Z_pos S; have := S.B_pos p.1 p.2; positivity
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  unfold BoozerSurface.parDeriv
  have hBne : S.B p.1 p.2 ≠ 0 := ne_of_gt (S.B_pos p.1 p.2)
  have hZne : S.Z ≠ 0 := ne_of_gt (Z_pos S)
  have hCBne : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
  field_simp [hBne, hZne, hCBne]

private lemma fourier_coe_two_pi (k : ℤ) (x : ℝ) :
    AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi)) =
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma integral_exp_int_two_pi (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) = 0 := by
  set c : ℂ := -(Complex.I * (k : ℂ))
  have hc : c ≠ 0 := by
    simp only [c, neg_ne_zero, mul_ne_zero_iff]
    exact ⟨Complex.I_ne_zero, Int.cast_ne_zero.mpr hk⟩
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using h1.const_mul c
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x := h2.cexp
    have h4 := h3.const_mul c⁻¹
    refine h4.congr_deriv ?_
    field_simp [hc]
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hfun : (fun x : ℝ => Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))) =
      fun x : ℝ => Complex.exp (c * (x : ℂ)) := by ext x; simp only [c]; ring_nf
  rw [hfun, hftc]
  have hexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : c * ((2 * Real.pi : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp]
  simp

/-- **Field 2 of `IrrationalFlowErgodic S`:**
Weak `L²(Σ_ψ)` weighted parallel continuity `⟪u, toL2 S (S.parDeriv φ)⟫ = 0` for all smooth
`2π`-periodic `φ` forces `u = c • toL2 S S.B` via 2D Fourier completeness on `(0, 2π]²`. -/
theorem irrationalFlow_weak_continuity (S : BoozerSurface) (hIrr : Irrational S.ι) :
    ∀ u : L2Sigma S,
      (∀ φ : ℝ → ℝ → ℝ, IsSmooth2D φ → IsPeriodic2Pi φ →
        ⟪u, toL2 S (S.parDeriv φ)⟫_ℝ = 0) →
      ∃ c : ℝ, u = c • toL2 S S.B := by
  intro u hu
  have h02pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h02pi
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h02pi
  set μbox : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict torusBox
  set μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hμbox_eq : μbox = μI.prod μI := by
    simp only [μbox, μI, torusBox]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
  have hμbox_fin : MeasureTheory.IsFiniteMeasure μbox := ⟨by simpa [μbox] using volume_torusBox_lt_top⟩
  have hμI_fin : MeasureTheory.IsFiniteMeasure μI :=
    ⟨by simp [μI, Real.volume_Ioc]; exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
  set v : ℝ × ℝ → ℝ := fun p => (u : ℝ × ℝ → ℝ) p / S.B p.1 p.2
  have hv_L2 : MeasureTheory.MemLp v 2 μbox := memLp_div_B_torusBox S u
  have hv_int : MeasureTheory.Integrable v μbox := hv_L2.integrable one_le_two
  -- Step 1: Test against cos(m θ + n ζ) and sin(m θ + n ζ) for all (m, n) ≠ (0, 0):
  have htrig_zero : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
      (∫ p in torusBox, v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2) = 0) ∧
      (∫ p in torusBox, v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2) = 0) := by
    intro m n hmn
    have hιmn : S.ι * (m : ℝ) + (n : ℝ) ≠ 0 := by
      intro h0
      rcases hmn with hm | hn
      · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        exact hIrr ⟨-(n : ℚ) / (m : ℚ), by push_cast; field_simp [hm']; linarith⟩
      · by_cases hm : m = 0
        · subst hm; simp at h0; exact hn (Int.cast_eq_zero.mp h0)
        · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
          exact hIrr ⟨-(n : ℚ) / (m : ℚ), by push_cast; field_simp [hm']; linarith⟩
    have hfac : 1 / (S.Z * S.C_B) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (ne_of_gt (Z_pos S)) (ne_of_gt S.C_B_pos))
    -- φ_cos(θ, ζ) = cos(m θ + n ζ) gives ∫ v * sin = 0:
    set φc : ℝ → ℝ → ℝ := fun θ ζ => Real.cos ((m : ℝ) * θ + (n : ℝ) * ζ)
    have hφc_sm : IsSmooth2D φc :=
      Real.contDiff_cos.comp
        ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
    have hφc_per : IsPeriodic2Pi φc := fun θ ζ => by
      refine ⟨?_, ?_⟩
      · simp only [φc]
        have : (m : ℝ) * (θ + 2 * Real.pi) + (n : ℝ) * ζ =
            ((m : ℝ) * θ + (n : ℝ) * ζ) + (m : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi]
      · simp only [φc]
        have : (m : ℝ) * θ + (n : ℝ) * (ζ + 2 * Real.pi) =
            ((m : ℝ) * θ + (n : ℝ) * ζ) + (n : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi]
    have hφc_dθ : ∀ θ ζ, dθ φc θ ζ = -(m : ℝ) * Real.sin ((m : ℝ) * θ + (n : ℝ) * ζ) := by
      intro θ ζ; unfold dθ φc
      have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t + (n : ℝ) * ζ) (m : ℝ) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (m : ℝ)).add_const ((n : ℝ) * ζ)
      have h2 := h1.cos
      rw [h2.deriv]; ring
    have hφc_dζ : ∀ θ ζ, dζ φc θ ζ = -(n : ℝ) * Real.sin ((m : ℝ) * θ + (n : ℝ) * ζ) := by
      intro θ ζ; unfold dζ φc
      have h1 : HasDerivAt (fun z : ℝ => (m : ℝ) * θ + (n : ℝ) * z) (n : ℝ) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (n : ℝ)).const_add ((m : ℝ) * θ)
      have h2 := h1.cos
      rw [h2.deriv]; ring
    have hsin0 : ∫ p in torusBox, v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2) = 0 := by
      have h0 := hu φc hφc_sm hφc_per
      rw [inner_parDeriv_eq_torusBox_integral S u hφc_sm] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left hfac
      have hfun : (fun p : ℝ × ℝ => v p * (S.ι * dθ φc p.1 p.2 + dζ φc p.1 p.2)) =
          fun p : ℝ × ℝ => (-(S.ι * (m : ℝ) + (n : ℝ))) *
            (v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2)) := by
        ext p; rw [hφc_dθ, hφc_dζ]; ring
      change ∫ p in torusBox, v p * (S.ι * dθ φc p.1 p.2 + dζ φc p.1 p.2) = 0 at h1
      rw [hfun, MeasureTheory.integral_const_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hιmn)
    -- φ_sin(θ, ζ) = sin(m θ + n ζ) gives ∫ v * cos = 0:
    set φs : ℝ → ℝ → ℝ := fun θ ζ => Real.sin ((m : ℝ) * θ + (n : ℝ) * ζ)
    have hφs_sm : IsSmooth2D φs :=
      Real.contDiff_sin.comp
        ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
    have hφs_per : IsPeriodic2Pi φs := fun θ ζ => by
      refine ⟨?_, ?_⟩
      · simp only [φs]
        have : (m : ℝ) * (θ + 2 * Real.pi) + (n : ℝ) * ζ =
            ((m : ℝ) * θ + (n : ℝ) * ζ) + (m : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_int_mul_two_pi]
      · simp only [φs]
        have : (m : ℝ) * θ + (n : ℝ) * (ζ + 2 * Real.pi) =
            ((m : ℝ) * θ + (n : ℝ) * ζ) + (n : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_int_mul_two_pi]
    have hφs_dθ : ∀ θ ζ, dθ φs θ ζ = (m : ℝ) * Real.cos ((m : ℝ) * θ + (n : ℝ) * ζ) := by
      intro θ ζ; unfold dθ φs
      have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t + (n : ℝ) * ζ) (m : ℝ) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (m : ℝ)).add_const ((n : ℝ) * ζ)
      have h2 := h1.sin
      rw [h2.deriv]; ring
    have hφs_dζ : ∀ θ ζ, dζ φs θ ζ = (n : ℝ) * Real.cos ((m : ℝ) * θ + (n : ℝ) * ζ) := by
      intro θ ζ; unfold dζ φs
      have h1 : HasDerivAt (fun z : ℝ => (m : ℝ) * θ + (n : ℝ) * z) (n : ℝ) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (n : ℝ)).const_add ((m : ℝ) * θ)
      have h2 := h1.sin
      rw [h2.deriv]; ring
    have hcos0 : ∫ p in torusBox, v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2) = 0 := by
      have h0 := hu φs hφs_sm hφs_per
      rw [inner_parDeriv_eq_torusBox_integral S u hφs_sm] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left hfac
      have hfun : (fun p : ℝ × ℝ => v p * (S.ι * dθ φs p.1 p.2 + dζ φs p.1 p.2)) =
          fun p : ℝ × ℝ => (S.ι * (m : ℝ) + (n : ℝ)) *
            (v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2)) := by
        ext p; rw [hφs_dθ, hφs_dζ]; ring
      change ∫ p in torusBox, v p * (S.ι * dθ φs p.1 p.2 + dζ φs p.1 p.2) = 0 at h1
      rw [hfun, MeasureTheory.integral_const_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hιmn
    exact ⟨hcos0, hsin0⟩
  -- Step 2: Subtract mean c := (2π)⁻² ∫_{torusBox} v and complexify w(p) = (v p - c : ℂ):
  set c : ℝ := (2 * Real.pi)⁻¹ ^ 2 * ∫ p in torusBox, v p
  set w : ℝ × ℝ → ℂ := fun p => ((v p - c : ℝ) : ℂ)
  have hw_L2 : MeasureTheory.MemLp w 2 μbox := by
    have hvc : MeasureTheory.MemLp (fun p => v p - c) 2 μbox :=
      hv_L2.sub (MeasureTheory.memLp_const c)
    rw [MeasureTheory.memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hvc.aestronglyMeasurable)]
    have hfun : (fun p => ‖w p‖ ^ 2) = fun p => (v p - c) ^ 2 := by
      ext p; simp only [w, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    exact hvc.integrable_sq
  have hw_int : MeasureTheory.Integrable w μbox := hw_L2.integrable one_le_two
  -- Show all 2D complex Fourier coefficients of w vanish:
  have h2d_zero : ∀ m n : ℤ,
      ∫ p in torusBox, Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * w p = 0 := by
    intro m n
    by_cases hmn : m = 0 ∧ n = 0
    · rcases hmn with ⟨rfl, rfl⟩
      simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, w]
      have hvc_int : MeasureTheory.Integrable (fun p => v p - c) μbox :=
        hv_int.sub (MeasureTheory.integrable_const c)
      have hcomm := Complex.ofRealCLM.integral_comp_comm hvc_int
      change ∫ p, Complex.ofRealCLM (v p - c) ∂μbox = 0
      rw [hcomm]
      have hreal : ∫ p in torusBox, (v p - c) = 0 := by
        rw [MeasureTheory.integral_sub hv_int (MeasureTheory.integrable_const c),
          MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
        have hvol : (MeasureTheory.volume torusBox).toReal = (2 * Real.pi) ^ 2 := by
          unfold torusBox
          rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioc,
            sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2pi_le]
          ring
        rw [hvol]
        simp only [c]
        field_simp [h2pi_ne]
        ring
      change Complex.ofRealCLM (∫ p in torusBox, (v p - c)) = 0
      rw [hreal, map_zero]
    · have hmn' : m ≠ 0 ∨ n ≠ 0 := not_and_or.mp hmn
      have htrig := htrig_zero m n hmn'
      -- Split exp(-i(mθ + nζ)) * (v - c) = exp(-i(mθ + nζ)) * v - c * exp(-i(mθ + nζ))
      have hexp_bdd : ∀ p : ℝ × ℝ,
          ‖Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))‖ = 1 := by
        intro p
        have harg : -(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))) =
            ((-((m : ℝ) * p.1 + (n : ℝ) * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hexp_cont : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).neg)
      have hv_exp_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (v p : ℂ))
          μbox := by
        refine (MeasureTheory.Integrable.bdd_mul (c := 1) ?_ hexp_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => le_of_eq (hexp_bdd p)))
        exact Complex.ofRealCLM.integrable_comp hv_int
      have hc_exp_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (c : ℂ))
          μbox :=
        (hexp_cont.mul continuous_const).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hsplit : (fun p : ℝ × ℝ =>
          Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * w p) =
          fun p : ℝ × ℝ =>
            Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (v p : ℂ) -
            Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (c : ℂ) := by
        ext p; simp only [w, Complex.ofReal_sub]; ring
      change ∫ p, _ ∂μbox = 0
      rw [hsplit, MeasureTheory.integral_sub hv_exp_int hc_exp_int]
      -- First term = 0 by Euler's formula + htrig:
      have hterm1 : ∫ p, Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (v p : ℂ) ∂μbox = 0 := by
        have heuler : ∀ p : ℝ × ℝ,
            Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (v p : ℂ) =
            ((v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2) : ℝ) : ℂ) -
            Complex.I * ((v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2) : ℝ) : ℂ) := by
          intro p
          set α : ℝ := (m : ℝ) * p.1 + (n : ℝ) * p.2
          have harg : -(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))) =
              ((-α : ℝ) : ℂ) * Complex.I := by simp only [α]; push_cast; ring
          rw [harg, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul]
          ring
        have hvc_real : MeasureTheory.Integrable
            (fun p : ℝ × ℝ => v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2)) μbox := by
          have hcos_c : Continuous (fun p : ℝ × ℝ => Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2)) :=
            Real.continuous_cos.comp
              ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
          have := hv_int.bdd_mul (c := 1) hcos_c.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
          exact this.congr (Filter.Eventually.of_forall fun p => mul_comm _ _)
        have hvs_real : MeasureTheory.Integrable
            (fun p : ℝ × ℝ => v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2)) μbox := by
          have hsin_c : Continuous (fun p : ℝ × ℝ => Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2)) :=
            Real.continuous_sin.comp
              ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
          have := hv_int.bdd_mul (c := 1) hsin_c.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
          exact this.congr (Filter.Eventually.of_forall fun p => mul_comm _ _)
        have hvc_int : MeasureTheory.Integrable
            (fun p : ℝ × ℝ => ((v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2) : ℝ) : ℂ)) μbox :=
          Complex.ofRealCLM.integrable_comp hvc_real
        have hvs_int : MeasureTheory.Integrable
            (fun p : ℝ × ℝ => Complex.I * ((v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2) : ℝ) : ℂ)) μbox :=
          MeasureTheory.Integrable.const_mul (Complex.ofRealCLM.integrable_comp hvs_real) Complex.I
        simp_rw [heuler]
        rw [MeasureTheory.integral_sub hvc_int hvs_int, MeasureTheory.integral_const_mul]
        have hc_comm := Complex.ofRealCLM.integral_comp_comm hvc_real
        have hs_comm := Complex.ofRealCLM.integral_comp_comm hvs_real
        change ∫ p, Complex.ofRealCLM (v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2)) ∂μbox -
          Complex.I * ∫ p, Complex.ofRealCLM (v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2)) ∂μbox = 0
        rw [hc_comm, hs_comm]
        change Complex.ofRealCLM (∫ p in torusBox, v p * Real.cos ((m : ℝ) * p.1 + (n : ℝ) * p.2)) -
            Complex.I * Complex.ofRealCLM (∫ p in torusBox, v p * Real.sin ((m : ℝ) * p.1 + (n : ℝ) * p.2)) = 0
        rw [htrig.1, htrig.2]
        simp
      -- Second term = 0 by Fubini + integral_exp_int_two_pi:
      have hterm2 : ∫ p, Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * (c : ℂ) ∂μbox = 0 := by
        rw [hμbox_eq, MeasureTheory.integral_prod _ (by rwa [← hμbox_eq])]
        have hfact : ∀ θ ζ : ℝ,
            Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) * (c : ℂ) =
            (Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) * (c : ℂ)) *
              Complex.exp (-(Complex.I * (n : ℂ) * (ζ : ℂ))) := by
          intro θ ζ
          rw [mul_right_comm, ← Complex.exp_add]
          congr 2; ring
        simp_rw [hfact, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
        have hI : ∀ k : ℤ, ∫ x, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) ∂μI =
            ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) := fun k => by
          rw [intervalIntegral.integral_of_le h2pi_le]
        rw [hI m, hI n]
        rcases hmn' with hm | hn
        · rw [integral_exp_int_two_pi m hm]; simp
        · rw [integral_exp_int_two_pi n hn]; simp
      rw [hterm1, hterm2, sub_zero]
  -- Step 3: Iterated 1D Parseval (tsum_sq_fourierCoeffOn) on (0, 2π]² forces w = 0 a.e.!
  have hw_sq_int : MeasureTheory.Integrable (fun p : ℝ × ℝ => ‖w p‖ ^ 2) μbox :=
    hw_L2.norm.integrable_sq
  have hw_slice_L2 : ∀ᵐ θ ∂μI, MeasureTheory.MemLp (fun ζ => w (θ, ζ)) 2 μI := by
    have hsq_ae : ∀ᵐ θ ∂μI, MeasureTheory.Integrable (fun ζ => ‖w (θ, ζ)‖ ^ 2) μI := by
      have h := hw_sq_int
      rw [hμbox_eq] at h
      exact h.prod_right_ae
    have haesm_ae : ∀ᵐ θ ∂μI, MeasureTheory.AEStronglyMeasurable (fun ζ => w (θ, ζ)) μI := by
      have h := hw_int
      rw [hμbox_eq] at h
      exact h.prod_right_ae.mono fun θ hθ => hθ.aestronglyMeasurable
    filter_upwards [hsq_ae, haesm_ae] with θ hsq haesm
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm haesm).mpr hsq
  -- For each n : ℤ, define g_n(θ) := AddCircle.fourierCoeffOn h02pi (fun ζ => w (θ, ζ)) n and prove g_n = 0 a.e.:
  have hgn_zero_ae : ∀ n : ℤ, ∀ᵐ θ ∂μI,
      AddCircle.fourierCoeffOn h02pi (fun ζ => w (θ, ζ)) n = 0 := by
    intro n
    set gn : ℝ → ℂ := fun θ => AddCircle.fourierCoeffOn h02pi (fun ζ => w (θ, ζ)) n
    have hgn_eq : ∀ θ : ℝ, gn θ =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ ζ, Complex.exp (-(Complex.I * (n : ℂ) * (ζ : ℂ))) * w (θ, ζ) ∂μI := by
      intro θ
      dsimp only [gn]
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, intervalIntegral.integral_of_le h2pi_le]
      simp_rw [fourier_coe_two_pi, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      rfl
    have hgn_aesm : MeasureTheory.AEStronglyMeasurable gn μI := by
      have hprod_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * (n : ℂ) * (p.2 : ℂ))) * w p) (μI.prod μI) := by
        rw [← hμbox_eq]
        have hcont : Continuous (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * (n : ℂ) * (p.2 : ℂ)))) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg)
        refine hw_int.bdd_mul (c := 1) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
        have harg : -(Complex.I * (n : ℂ) * (p.2 : ℂ)) = ((-(n : ℝ) * p.2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have h1 := hprod_int.integral_prod_left.aestronglyMeasurable.const_mul ((2 * Real.pi)⁻¹ : ℂ)
      exact h1.congr (Filter.Eventually.of_forall fun θ => (hgn_eq θ).symm)
    -- Bound ‖gn θ‖² ≤ (2π)⁻¹ ∫_0^{2π} ‖w (θ, ζ)‖² dζ by Parseval on ζ!
    have hgn_L2 : MeasureTheory.MemLp gn 2 μI := by
      rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hgn_aesm]
      have hsq_le : ∀ᵐ θ ∂μI, ‖gn θ‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ ζ, ‖w (θ, ζ)‖ ^ 2 ∂μI := by
        filter_upwards [hw_slice_L2] with θ hL2
        have hpar := AddCircle.hasSum_sq_fourierCoeffOn h02pi hL2
        have hle := hpar.summable.le_tsum n (fun _ _ => sq_nonneg _)
        rw [hpar.tsum_eq, sub_zero, smul_eq_mul, intervalIntegral.integral_of_le h2pi_le] at hle
        exact hle
      have hrhs_int : MeasureTheory.Integrable (fun θ => (2 * Real.pi)⁻¹ * ∫ ζ, ‖w (θ, ζ)‖ ^ 2 ∂μI) μI := by
        have h := hw_sq_int
        rw [hμbox_eq] at h
        exact h.integral_prod_left.const_mul _
      exact hrhs_int.mono' (hgn_aesm.norm.pow 2) (hsq_le.mono fun θ hθ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hθ)
    -- Every Fourier coefficient of gn vanishes by h2d_zero!
    have hgn_coeff0 : ∀ m : ℤ, AddCircle.fourierCoeffOn h02pi gn m = 0 := by
      intro m
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, intervalIntegral.integral_of_le h2pi_le]
      simp_rw [fourier_coe_two_pi, hgn_eq, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
      have hpull : ∀ θ : ℝ,
          Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
            (((2 * Real.pi)⁻¹ : ℂ) * ∫ ζ, Complex.exp (-(Complex.I * (n : ℂ) * (ζ : ℂ))) * w (θ, ζ) ∂μI) =
          ((2 * Real.pi)⁻¹ : ℂ) *
            ∫ ζ, Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ) + (n : ℂ) * (ζ : ℂ)))) * w (θ, ζ) ∂μI := by
        intro θ
        rw [← mul_assoc, mul_comm (Complex.exp _) (((2 * Real.pi)⁻¹ : ℂ)), mul_assoc,
          ← MeasureTheory.integral_const_mul]
        congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; ring
      simp_rw [hpull, MeasureTheory.integral_const_mul]
      have hprod_int : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ)))) * w p)
          (μI.prod μI) := by
        rw [← hμbox_eq]
        have hcont : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))))) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).neg)
        refine hw_int.bdd_mul (c := 1) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
        have harg : -(Complex.I * ((m : ℂ) * (p.1 : ℂ) + (n : ℂ) * (p.2 : ℂ))) =
            ((-((m : ℝ) * p.1 + (n : ℝ) * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [← MeasureTheory.integral_prod _ hprod_int, ← hμbox_eq]
      rw [show ∫ (z : ℝ × ℝ), Complex.exp (-(Complex.I * ((m : ℂ) * (z.1 : ℂ) + (n : ℂ) * (z.2 : ℂ)))) * w z ∂μbox = 0
        from h2d_zero m n]
      simp
    have hpar_gn := AddCircle.tsum_sq_fourierCoeffOn h02pi hgn_L2
    simp only [hgn_coeff0, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le h2pi_le] at hpar_gn
    have hint0 : ∫ θ, ‖gn θ‖ ^ 2 ∂μI = 0 :=
      (mul_eq_zero.mp hpar_gn.symm).resolve_left (inv_ne_zero h2pi_ne)
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun θ => sq_nonneg ‖gn θ‖) hgn_L2.norm.integrable_sq).mp hint0
    exact hae0.mono fun θ hθ => norm_eq_zero.mp (sq_eq_zero_iff.mp hθ)
  -- Step 4: Combine across all n : ℤ and apply 1D Parseval in ζ to get w = 0 a.e. on torusBox!
  have hall_n : ∀ᵐ θ ∂μI, ∀ n : ℤ, AddCircle.fourierCoeffOn h02pi (fun ζ => w (θ, ζ)) n = 0 :=
    MeasureTheory.ae_all_iff.mpr hgn_zero_ae
  have hslice_int0 : ∀ᵐ θ ∂μI, ∫ ζ, ‖w (θ, ζ)‖ ^ 2 ∂μI = 0 := by
    filter_upwards [hw_slice_L2, hall_n] with θ hL2 h0
    have hpar := AddCircle.tsum_sq_fourierCoeffOn h02pi hL2
    simp only [h0, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le h2pi_le] at hpar
    exact (mul_eq_zero.mp hpar.symm).resolve_left (inv_ne_zero h2pi_ne)
  have htot0 : ∫ p, ‖w p‖ ^ 2 ∂μbox = 0 := by
    have h := hw_sq_int
    rw [hμbox_eq] at h ⊢
    rw [MeasureTheory.integral_prod _ h, MeasureTheory.integral_eq_zero_of_ae hslice_int0]
  have hw0_ae : ∀ᵐ p ∂μbox, w p = 0 := by
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun p => sq_nonneg ‖w p‖) hw_sq_int).mp htot0
    exact hae.mono fun p hp => norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  -- Step 5: Conclude u = c • toL2 S S.B!
  refine ⟨c, ?_⟩
  apply MeasureTheory.Lp.ext
  have hBrep := toL2_coeFn_of_continuous S S.B_smooth.continuous
  have hsmul := MeasureTheory.Lp.coeFn_smul c (toL2 S S.B)
  have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
  have hw0_fsa : ∀ᵐ p ∂(fsaMeasure S), (u : ℝ × ℝ → ℝ) p = c * S.B p.1 p.2 := by
    unfold fsaMeasure
    rw [MeasureTheory.ae_withDensity_iff hw_meas]
    filter_upwards [hw0_ae] with p hp _
    have hv_eq : v p = c := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hp)
    have hBne : S.B p.1 p.2 ≠ 0 := ne_of_gt (S.B_pos p.1 p.2)
    simp only [v] at hv_eq
    exact (div_eq_iff hBne).mp hv_eq
  filter_upwards [hw0_fsa, hBrep, hsmul] with p hp hBp hsp
  simp only [hsp, Pi.smul_apply, smul_eq_mul, hBp]
  exact hp

end WeakContinuity

/-- **Main Theorem of `ErgodicFlow.lean`:**
For EVERY smooth Boozer surface `S` with irrational rotational transform `ι`,
all three fields of `IrrationalFlowErgodic S` hold unconditionally in Lean! -/
theorem irrationalFlowErgodic_of_irrational (S : BoozerSurface) (hIrr : Irrational S.ι) :
    IrrationalFlowErgodic S where
  smooth_const := irrationalFlow_smooth_const S hIrr
  weak_continuity := irrationalFlow_weak_continuity S hIrr
  constant_field_rational_slope := irrationalFlow_constant_field_rational_slope S

end NeoclassicalLaws
