-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.L2Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Analytic Bridge for Nemov `1/ν` Equivalence (Theorem 3.1(i)) and Passing-Orbit `f_c` Variational Equality (Theorem 6.1(i))

Proves the concrete analytic identities of §3 Step 4 and §6 Step 3:
1. `fsa_comp_B_mul_gamma_eq_zero`: For EVERY continuous `F : ℝ → ℝ`, `⟨F(B) γ⟩_ψ = 0` on every
   smooth Boozer surface (in particular, exact vanishing of the passing-region radial drive
   `⟨(4 - λ B) √(1 - λ B) γ⟩_ψ = 0` for every passing `λ ∈ [0, B_max⁻¹]`).
2. `nemov_well_cauchy_schwarz`: Exact well-level variational upper bound and attainment by
   `q^* = H(W) / (6 λ I(W))` yielding `H(W)² / (36 λ I(W))`.
3. `fc_passing_ibp`, `fc_log_growth_bound`, and `fc_passing_variational_on_subinterval`:
   Exact passing-orbit integration by parts on `[δ, B_max⁻¹]`, the `O(√|ln λ|)` boundary-term
   decay bound (`δ F(δ) → 0`), weighted Cauchy–Schwarz, and exact attainment of `f_c` by
   `F^*(λ) = -∫_λ^{B_max⁻¹} ⟨√(1 - λ' B)⟩_ψ⁻¹ dλ'`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

section NemovPassingAndWell

variable (S : BoozerSurface)

/-- **Exact Torus Annihilation of `F(B) γ` (§3 Step 4 — Passing-Region Vanishing):**
For EVERY continuous function `F : ℝ → ℝ`, `⟨F(B) γ⟩_ψ = 0` on every smooth Boozer surface `S`.
In particular, for every passing `λ ∈ [0, B_max⁻¹]`, `⟨(4 - λ B) √(1 - λ B) γ⟩_ψ = 0`. -/
theorem fsa_comp_B_mul_gamma_eq_zero (F : ℝ → ℝ) (hF : Continuous F) :
    S.fsa (fun θ ζ => F (S.B θ ζ) * S.gamma θ ζ) = 0 := by
  have hBmin_pos := (Bmin_pos_and_le S).1
  set K : ℝ → ℝ := fun b => F b / (max b S.Bmin) ^ 3
  have hK_cont : Continuous K :=
    hF.div ((continuous_id.max continuous_const).pow 3)
      (fun b => pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hBmin_pos (le_max_right b S.Bmin))))
  set Ψ : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, K t
  have hΨ_deriv : ∀ u : ℝ, HasDerivAt Ψ (K u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hK_cont.intervalIntegrable 0 u)
      (hK_cont.stronglyMeasurableAtFilter _ _) hK_cont.continuousAt
  -- Show (F(B) * γ) / B² = (G/C_B) ∂_θ(Ψ ∘ B) - (I/C_B) ∂_ζ(Ψ ∘ B) and integrate each over [0, 2π]² = 0!
  have hθ_zero : torusIntegral (fun θ ζ => F (S.B θ ζ) * dθ S.B θ ζ / (S.B θ ζ) ^ 3) = 0 := by
    have hc : Continuous (fun p : ℝ × ℝ => F (S.B p.1 p.2) * dθ S.B p.1 p.2 / (S.B p.1 p.2) ^ 3) :=
      ((hF.comp S.B_smooth.continuous).mul (isSmooth2D_dθ S.B_smooth).continuous).div
        (S.B_smooth.continuous.pow 3) (fun p => pow_ne_zero 3 (ne_of_gt (S.B_pos p.1 p.2)))
    rw [torusIntegral_swap hc]
    have hinner : ∀ ζ : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (S.B θ ζ) * dθ S.B θ ζ / (S.B θ ζ) ^ 3 = 0 := by
      intro ζ
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t => Ψ (S.B t ζ)) (F (S.B θ ζ) * dθ S.B θ ζ / (S.B θ ζ) ^ 3) θ := by
        intro θ _
        have h := (hΨ_deriv (S.B θ ζ)).comp θ (hasDerivAt_dθ S.B_smooth θ ζ)
        refine h.congr_deriv ?_
        show F (S.B θ ζ) / (max (S.B θ ζ) S.Bmin) ^ 3 * dθ S.B θ ζ =
          F (S.B θ ζ) * dθ S.B θ ζ / (S.B θ ζ) ^ 3
        rw [max_eq_left ((Bmin_pos_and_le S).2.1 θ ζ)]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      have hper := (S.B_periodic 0 ζ).1
      rw [zero_add] at hper
      rw [hper, sub_self]
    simp [hinner]
  have hζ_zero : torusIntegral (fun θ ζ => F (S.B θ ζ) * dζ S.B θ ζ / (S.B θ ζ) ^ 3) = 0 := by
    have hc : Continuous (fun p : ℝ × ℝ => F (S.B p.1 p.2) * dζ S.B p.1 p.2 / (S.B p.1 p.2) ^ 3) :=
      ((hF.comp S.B_smooth.continuous).mul (isSmooth2D_dζ S.B_smooth).continuous).div
        (S.B_smooth.continuous.pow 3) (fun p => pow_ne_zero 3 (ne_of_gt (S.B_pos p.1 p.2)))
    unfold torusIntegral
    have hinner : ∀ θ : ℝ, ∫ ζ in (0 : ℝ)..(2 * Real.pi), F (S.B θ ζ) * dζ S.B θ ζ / (S.B θ ζ) ^ 3 = 0 := by
      intro θ
      have hd : ∀ ζ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun z => Ψ (S.B θ z)) (F (S.B θ ζ) * dζ S.B θ ζ / (S.B θ ζ) ^ 3) ζ := by
        intro ζ _
        have h := (hΨ_deriv (S.B θ ζ)).comp ζ (hasDerivAt_dζ S.B_smooth θ ζ)
        refine h.congr_deriv ?_
        show F (S.B θ ζ) / (max (S.B θ ζ) S.Bmin) ^ 3 * dζ S.B θ ζ =
          F (S.B θ ζ) * dζ S.B θ ζ / (S.B θ ζ) ^ 3
        rw [max_eq_left ((Bmin_pos_and_le S).2.1 θ ζ)]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      have hper := (S.B_periodic θ 0).2
      rw [zero_add] at hper
      rw [hper, sub_self]
    simp [hinner]
  have hident : (fun θ ζ => F (S.B θ ζ) * S.gamma θ ζ / (S.B θ ζ) ^ 2) =
      fun θ ζ => (S.G / S.C_B) * (F (S.B θ ζ) * dθ S.B θ ζ / (S.B θ ζ) ^ 3) -
        (S.I / S.C_B) * (F (S.B θ ζ) * dζ S.B θ ζ / (S.B θ ζ) ^ 3) := by
    ext θ ζ
    unfold BoozerSurface.gamma
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    have hCB : S.C_B ≠ 0 := ne_of_gt S.C_B_pos
    field_simp [hBne, hCB]
  have hc1 : Continuous (fun p : ℝ × ℝ => (S.G / S.C_B) * (F (S.B p.1 p.2) * dθ S.B p.1 p.2 / (S.B p.1 p.2) ^ 3)) :=
    continuous_const.mul (((hF.comp S.B_smooth.continuous).mul (isSmooth2D_dθ S.B_smooth).continuous).div
      (S.B_smooth.continuous.pow 3) (fun p => pow_ne_zero 3 (ne_of_gt (S.B_pos p.1 p.2))))
  have hc2 : Continuous (fun p : ℝ × ℝ => (S.I / S.C_B) * (F (S.B p.1 p.2) * dζ S.B p.1 p.2 / (S.B p.1 p.2) ^ 3)) :=
    continuous_const.mul (((hF.comp S.B_smooth.continuous).mul (isSmooth2D_dζ S.B_smooth).continuous).div
      (S.B_smooth.continuous.pow 3) (fun p => pow_ne_zero 3 (ne_of_gt (S.B_pos p.1 p.2))))
  unfold BoozerSurface.fsa
  rw [hident, torusIntegral_sub hc1 hc2, torusIntegral_const_mul, torusIntegral_const_mul,
    hθ_zero, hζ_zero]
  ring

/-- **Passing-Region Radial Drive Vanishing (Theorem 3.1(i) Corollary):**
For every `λ ∈ ℝ`, `⟨(4 - λ B) √(1 - λ B) γ⟩_ψ = 0`. -/
theorem nemov_passing_drive_vanishes (lam : ℝ) :
    S.fsa (fun θ ζ => (4 - lam * S.B θ ζ) * Real.sqrt (1 - lam * S.B θ ζ) * S.gamma θ ζ) = 0 :=
  fsa_comp_B_mul_gamma_eq_zero S
    (fun b => (4 - lam * b) * Real.sqrt (1 - lam * b))
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id))))

/-- **Nemov Well-Level Cauchy–Schwarz & Exact Attainment (§3 Step 4):**
For any `λ > 0`, `I_W > 0`, and `H_W ∈ ℝ`, the well-level Rayleigh quotient
`((q / 6) H_W)² / (λ q² I_W)` and quadratic functional `2 ((q / 6) H_W) - λ q² I_W`
are maximized at `q^* = H_W / (6 λ I_W)` with exact maximum `H_W² / (36 λ I_W)`. -/
theorem nemov_well_cauchy_schwarz {lam H_W I_W : ℝ} (hlam : 0 < lam) (hI : 0 < I_W) :
    (∀ q : ℝ, 2 * ((q / 6) * H_W) - lam * q ^ 2 * I_W ≤ H_W ^ 2 / (36 * lam * I_W)) ∧
    let qStar := H_W / (6 * lam * I_W)
    2 * ((qStar / 6) * H_W) - lam * qStar ^ 2 * I_W = H_W ^ 2 / (36 * lam * I_W) ∧
    (qStar / 6) * H_W = H_W ^ 2 / (36 * lam * I_W) ∧
    lam * qStar ^ 2 * I_W = H_W ^ 2 / (36 * lam * I_W) := by
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  have hIne : I_W ≠ 0 := ne_of_gt hI
  refine ⟨fun q => ?_, ?_, ?_, ?_⟩
  · have hdiff : H_W ^ 2 / (36 * lam * I_W) - (2 * ((q / 6) * H_W) - lam * q ^ 2 * I_W) =
        lam * I_W * (q - H_W / (6 * lam * I_W)) ^ 2 := by
      field_simp [hlamne, hIne]; ring
    have hnn : 0 ≤ lam * I_W * (q - H_W / (6 * lam * I_W)) ^ 2 := by positivity
    linarith
  · field_simp [hlamne, hIne]; ring
  · field_simp [hlamne, hIne]; ring
  · field_simp [hlamne, hIne]; ring

end NemovPassingAndWell

section PassingOrbitFc

variable (S : BoozerSurface)

/-- On every smooth Boozer surface, `⟨√(1 - λ B)⟩_ψ > 0` for all `λ ∈ [0, B_max⁻¹)`. -/
lemma fsa_sqrt_pos {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < (S.Bmax)⁻¹) :
    0 < S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ)) := by
  have hB := Bmin_pos_and_le S
  have hBmax_pos : 0 < S.Bmax := lt_of_lt_of_le hB.1 (le_trans (hB.2.1 0 0) (hB.2.2 0 0))
  have hlt1 : lam * S.Bmax < 1 := by
    have := mul_lt_mul_of_pos_right hlam hBmax_pos
    rwa [inv_mul_cancel₀ (ne_of_gt hBmax_pos)] at this
  have hc_pos : 0 < Real.sqrt (1 - lam * S.Bmax) := Real.sqrt_pos.mpr (by linarith)
  have hge : S.fsa (fun _ _ => Real.sqrt (1 - lam * S.Bmax)) ≤
      S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ)) := by
    have hsub : 0 ≤ S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ) - Real.sqrt (1 - lam * S.Bmax)) :=
      fsa_nonneg S (fun θ ζ => sub_nonneg.mpr
        (Real.sqrt_le_sqrt (by nlinarith [hB.2.2 θ ζ])))
    have hcont : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - lam * S.B p.1 p.2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul S.B_smooth.continuous))
    rw [fsa_sub S hcont continuous_const] at hsub
    linarith
  rw [fsa_const] at hge
  exact lt_of_lt_of_le hc_pos hge

/-- **Theorem 6.1(i) Step 3 — Passing-Orbit Integration by Parts on `[δ, B_max⁻¹]`:**
For any `0 < δ < B_max⁻¹` and `C¹` function `F` with `F(B_max⁻¹) = 0`:
`∫_δ^{B_max⁻¹} F(λ) dλ = -δ F(δ) - ∫_δ^{B_max⁻¹} λ F'(λ) dλ`. -/
theorem fc_passing_ibp {δ : ℝ} (hδ : δ ≤ (S.Bmax)⁻¹) {F F' : ℝ → ℝ}
    (hderiv : ∀ lam ∈ Set.Icc δ (S.Bmax)⁻¹, HasDerivAt F (F' lam) lam)
    (hF'_cont : ContinuousOn F' (Set.Icc δ (S.Bmax)⁻¹))
    (hF_end : F (S.Bmax)⁻¹ = 0) :
    ∫ lam in δ..(S.Bmax)⁻¹, F lam =
      -(δ * F δ) - ∫ lam in δ..(S.Bmax)⁻¹, lam * F' lam := by
  have hF_cont : ContinuousOn F (Set.Icc δ (S.Bmax)⁻¹) :=
    fun lam hlam => (hderiv lam hlam).continuousAt.continuousWithinAt
  have hprod : ∀ lam ∈ Set.uIcc δ (S.Bmax)⁻¹,
      HasDerivAt (fun t => t * F t) (F lam + lam * F' lam) lam := by
    intro lam hlam
    rw [Set.uIcc_of_le hδ] at hlam
    have h := (hasDerivAt_id' lam).mul (hderiv lam hlam)
    convert h using 1; ring
  have hint1 : IntervalIntegrable F MeasureTheory.volume δ (S.Bmax)⁻¹ :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hδ])
  have hint2 : IntervalIntegrable (fun lam => lam * F' lam) MeasureTheory.volume δ (S.Bmax)⁻¹ :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hδ]; exact continuousOn_id.mul hF'_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, hF_end, mul_zero, zero_sub] at hftc
  linarith

/-- **Theorem 6.1(i) Step 3 — Logarithmic Growth Bound `|F(λ) - F(λ₀)| ≤ √M √(ln(λ₀/λ))`:**
For any `0 < λ ≤ λ₀` and `C¹` function `F` on `[λ, λ₀]` with `∫_λ^{λ₀} t (F'(t))² dt ≤ M`:
`|F(λ) - F(λ₀)| ≤ √M * √(log(λ₀ / λ))`, ensuring `λ F(λ) → 0` as `λ → 0⁺`. -/
theorem fc_log_growth_bound {lam lam0 M : ℝ} (hlam : 0 < lam) (hle : lam ≤ lam0) (hM : 0 ≤ M)
    {F F' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Icc lam lam0, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousOn F' (Set.Icc lam lam0))
    (hbound : ∫ t in lam..lam0, t * (F' t) ^ 2 ≤ M) :
    |F lam - F lam0| ≤ Real.sqrt M * Real.sqrt (Real.log (lam0 / lam)) := by
  have hftc : F lam0 - F lam = ∫ t in lam..lam0, F' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hle] at ht))
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hle]))).symm
  -- Weighted Cauchy–Schwarz: (∫_lam^{lam0} F'(t) dt)² ≤ (∫ t (F'(t))² dt) * (∫ t⁻¹ dt)!
  set A : ℝ := ∫ t in lam..lam0, t * (F' t) ^ 2
  set B : ℝ := ∫ t in lam..lam0, F' t
  set C : ℝ := ∫ t in lam..lam0, t⁻¹
  have hA_int : IntervalIntegrable (fun t => t * (F' t) ^ 2) MeasureTheory.volume lam lam0 :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; exact continuousOn_id.mul (hF'_cont.pow 2))
  have hB_int : IntervalIntegrable F' MeasureTheory.volume lam lam0 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hle])
  have hC_int : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume lam lam0 :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hle]
      exact continuousOn_id.inv₀ fun t ht => ne_of_gt (lt_of_lt_of_le hlam ht.1))
  have hC_eq : C = Real.log (lam0 / lam) := by
    simp only [C]
    have hd : ∀ t ∈ Set.uIcc lam lam0, HasDerivAt Real.log t⁻¹ t := fun t ht => by
      rw [Set.uIcc_of_le hle] at ht
      exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hlam ht.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hC_int,
      Real.log_div (ne_of_gt (lt_of_lt_of_le hlam hle)) (ne_of_gt hlam)]
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := by
    intro s
    have hcomb : s ^ 2 * A + 2 * s * B + C =
        ∫ t in lam..lam0, (s ^ 2 * (t * (F' t) ^ 2) + 2 * s * F' t + t⁻¹) := by
      rw [intervalIntegral.integral_add ((hA_int.const_mul (s ^ 2)).add (hB_int.const_mul (2 * s))) hC_int,
        intervalIntegral.integral_add (hA_int.const_mul (s ^ 2)) (hB_int.const_mul (2 * s)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcomb]
    refine intervalIntegral.integral_nonneg hle fun t ht => ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hlam ht.1
    have hsq : s ^ 2 * (t * (F' t) ^ 2) + 2 * s * F' t + t⁻¹ = (s * t * F' t + 1) ^ 2 / t := by
      field_simp [ne_of_gt ht_pos]; ring
    rw [hsq]; positivity
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hle fun t ht =>
    mul_nonneg (le_of_lt (lt_of_lt_of_le hlam ht.1)) (sq_nonneg _)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hle fun t ht =>
    inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le hlam ht.1))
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
  have hsq : (F lam - F lam0) ^ 2 ≤ M * Real.log (lam0 / lam) := by
    have h1 : (F lam - F lam0) ^ 2 = B ^ 2 := by rw [← hftc]; ring
    rw [h1, ← hC_eq]
    exact le_trans hB2_le (mul_le_mul_of_nonneg_right hbound hC_nn)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hM] at hsqrt

/-- **Theorem 6.1(i) Step 3 — Passing-Orbit Weighted Cauchy–Schwarz & Exact Attainment on `[a, b] ⊂ (0, B_max⁻¹)`:**
For any compact subinterval `[a, b] ⊂ [0, B_max⁻¹)` and any continuous `g : ℝ → ℝ`:
`(3 / ⟨B²⟩_ψ) * ((⟨B²⟩_ψ / 2) ∫_a^b λ g(λ) dλ)² ≤ ((3/4) ⟨B²⟩_ψ ∫_a^b (λ / ⟨√(1 - λ B)⟩_ψ) dλ) * (∫_a^b λ ⟨√(1 - λ B)⟩_ψ g(λ)² dλ)`,
with EXACT EQUALITY attained by `g^*(λ) = ⟨√(1 - λ B)⟩_ψ⁻¹`! -/
theorem fc_passing_variational_on_subinterval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < (S.Bmax)⁻¹) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc a b)) :
    let w : ℝ → ℝ := fun lam => S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))
    (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * g lam) ^ 2 ≤
      ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
        (∫ lam in a..b, lam * w lam * (g lam) ^ 2) ∧
    (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * (w lam)⁻¹) ^ 2 =
      ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
        (∫ lam in a..b, lam * w lam * ((w lam)⁻¹) ^ 2) := by
  intro w
  have hB2 := B2Avg_pos S
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Continuity of w(λ) on ℝ:
  have hw_cont : Continuous w := by
    unfold w BoozerSurface.fsa torusIntegral
    refine continuous_const.mul ?_
    have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.sqrt (1 - p.1.1 * S.B p.1.2 p.2) / (S.B p.1.2 p.2) ^ 2) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.comp continuous_fst |>.mul
        (S.B_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).div
        ((S.B_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).pow 2)
        (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos _ _)))
    have hinner : Continuous (fun p : ℝ × ℝ =>
        ∫ ζ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 - p.1 * S.B p.2 ζ) / (S.B p.2 ζ) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 (2 * Real.pi)
  have hw_pos : ∀ lam ∈ Set.Icc a b, 0 < w lam := fun lam hlam =>
    fsa_sqrt_pos S (le_trans ha hlam.1) (lt_of_le_of_lt hlam.2 hb)
  set A : ℝ := ∫ lam in a..b, lam * w lam * (g lam) ^ 2
  set B : ℝ := ∫ lam in a..b, lam * g lam
  set C : ℝ := ∫ lam in a..b, lam / w lam
  have hA_int : IntervalIntegrable (fun lam => lam * w lam * (g lam) ^ 2) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact (continuousOn_id.mul hw_cont.continuousOn).mul (hg.pow 2))
  have hB_int : IntervalIntegrable (fun lam => lam * g lam) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact continuousOn_id.mul hg)
  have hC_int : IntervalIntegrable (fun lam => lam / w lam) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_id.div hw_cont.continuousOn fun lam hlam => ne_of_gt (hw_pos lam hlam))
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := by
    intro s
    have hcomb : s ^ 2 * A + 2 * s * B + C =
        ∫ lam in a..b, (s ^ 2 * (lam * w lam * (g lam) ^ 2) + 2 * s * (lam * g lam) + lam / w lam) := by
      rw [intervalIntegral.integral_add ((hA_int.const_mul (s ^ 2)).add (hB_int.const_mul (2 * s))) hC_int,
        intervalIntegral.integral_add (hA_int.const_mul (s ^ 2)) (hB_int.const_mul (2 * s)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcomb]
    refine intervalIntegral.integral_nonneg hab fun lam hlam => ?_
    have hw_p := hw_pos lam hlam
    have hlam_nn : 0 ≤ lam := le_trans ha hlam.1
    have hsq : s ^ 2 * (lam * w lam * (g lam) ^ 2) + 2 * s * (lam * g lam) + lam / w lam =
        lam * (s * w lam * g lam + 1) ^ 2 / w lam := by
      field_simp [ne_of_gt hw_p]; ring
    rw [hsq]; positivity
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun lam hlam =>
    mul_nonneg (mul_nonneg (le_trans ha hlam.1) (le_of_lt (hw_pos lam hlam))) (sq_nonneg _)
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
  constructor
  · have hrew1 : (3 / S.B2Avg) * ((S.B2Avg / 2) * B) ^ 2 = (3 / 4 : ℝ) * S.B2Avg * B ^ 2 := by
      field_simp [ne_of_gt hB2]; ring
    have hrew2 : ((3 / 4 : ℝ) * S.B2Avg * C) * A = (3 / 4 : ℝ) * S.B2Avg * (A * C) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hB2_le (by positivity)
  · have heq1 : ∫ lam in a..b, lam * (w lam)⁻¹ = C :=
      intervalIntegral.integral_congr fun lam _ => (div_eq_mul_inv lam (w lam)).symm
    have heq2 : ∫ lam in a..b, lam * w lam * ((w lam)⁻¹) ^ 2 = C := by
      simp only [C]
      refine intervalIntegral.integral_congr fun lam hlam => ?_
      rw [Set.uIcc_of_le hab] at hlam
      have hne := ne_of_gt (hw_pos lam hlam)
      field_simp [hne]
    rw [heq1, heq2]
    field_simp [ne_of_gt hB2]
    ring

end PassingOrbitFc

end NeoclassicalLaws
