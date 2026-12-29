-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.ErgodicFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic

/-!
# Unconditional Proof of `TorusSardCoarea S` for Every Smooth Boozer Surface

Eliminates the `TorusSardCoarea S` hypothesis completely (0 custom axioms, 0 external inputs):
1. **2D Sard's Theorem** for `C^∞` `B : 𝕋² → ℝ`: splits critical points in `[0, 2π]²` into
   - `C₂` (where 1st and 2nd partials all vanish): 3rd-order Taylor bound on an `n × n` grid
     gives `volume (B '' C₂) ≤ C / n → 0`;
   - `C₁₂ = Crit \ C₂` (where some 2nd partial is nonzero): 2D IFT reduces `Crit` locally to a
     smooth 1D curve on which `B` has derivative `0`, and Mathlib's
     `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` + second-countability give
     `volume (B '' C₁₂) = 0`.
2. **Global-map Fubini slicing** of any null set `E ⊆ ℝ²`: the global smooth maps
   `Φ₁(x, y) = (x, B(x, y))` and `Φ₂(x, y) = (B(x, y), y)` send `E` to null sets
   (`addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`), so Fubini yields null
   value sets `N₁, N₂ ⊆ ℝ` outside which `B⁻¹(c) \ E` is dense in every regular level `B⁻¹(c)`.
3. **Density of `B⁻¹(R)` in `V_reg`** via openness along `∇B` and `volume (CritVals ∪ N₁ ∪ N₂) = 0`.
4. **Rational slope on regular level sets** via local IFT straight-line constancy and
   dense-orbit contradiction for irrational slopes.
-/

@[expose] public section

open scoped ContDiff BigOperators

namespace NeoclassicalLaws

section SardHelpers

lemma hasFDerivAt_smooth2D {F : ℝ → ℝ → ℝ} (hF : IsSmooth2D F) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (dθ F p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dζ F p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hs := (hF.differentiable (by simp)).differentiableAt (x := p) |>.hasFDerivAt
  have hline1 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hline2 : HasDerivAt (fun z : ℝ => (p.1, z)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have hα : dθ F p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) p (1, 0) := by
    unfold dθ; exact (hs.comp_hasDerivAt p.1 hline1).deriv
  have hβ : dζ F p.1 p.2 = fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) p (0, 1) := by
    unfold dζ; exact (hs.comp_hasDerivAt p.2 hline2).deriv
  have heq : fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) p =
      dθ F p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dζ F p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    have hv : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hα, ← hβ]
    simp; ring
  rwa [← heq]

lemma hasDerivAt_along_seg {F : ℝ → ℝ → ℝ} (hF : IsSmooth2D F) (p v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (p.1 + s * v.1) (p.2 + s * v.2))
      (v.1 * dθ F (p.1 + t * v.1) (p.2 + t * v.2) +
        v.2 * dζ F (p.1 + t * v.1) (p.2 + t * v.2)) t := by
  have hfd := hasFDerivAt_smooth2D hF (p.1 + t * v.1, p.2 + t * v.2)
  have hpath : HasDerivAt (fun s : ℝ => (p.1 + s * v.1, p.2 + s * v.2)) (v.1, v.2) t :=
    (((hasDerivAt_const t p.1).add ((hasDerivAt_id t).mul_const v.1)).congr_deriv (by ring)).prodMk
      (((hasDerivAt_const t p.2).add ((hasDerivAt_id t).mul_const v.2)).congr_deriv (by ring))
  have hcomp := hfd.comp_hasDerivAt t hpath
  refine hcomp.congr_deriv ?_
  simp; ring

/-- Local 2D IFT chart for `Φ(x, y) = (x, F(x, y))` near `p` when `dζ F p ≠ 0`. -/
lemma ift_local_chart_y {F : ℝ → ℝ → ℝ} (hF : IsSmooth2D F) {p : ℝ × ℝ}
    (hdζ : dζ F p.1 p.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ e.source ∧
      (∀ q ∈ e.source, e q = (q.1, F q.1 q.2)) ∧
      (∀ q ∈ e.source, dζ F q.1 q.2 ≠ 0) ∧
      (∀ w ∈ e.target,
        let q := e.symm w
        HasFDerivAt e.symm
          (ContinuousLinearMap.fst ℝ ℝ ℝ |>.prod
            ((-(dθ F q.1 q.2 / dζ F q.1 q.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (dζ F q.1 q.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) w) := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, F q.1 q.2)
  let mkL : ∀ q : ℝ × ℝ, dζ F q.1 q.2 ≠ 0 →
      (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun q hq =>
    { toFun := fun v => (v.1, dθ F q.1 q.2 * v.1 + dζ F q.1 q.2 * v.2)
      invFun := fun w => (w.1, (w.2 - dθ F q.1 q.2 * w.1) / dζ F q.1 q.2)
      map_add' := fun u v => by ext <;> simp; ring
      map_smul' := fun r v => by ext <;> simp; ring
      left_inv := fun v => by ext; rfl; simp; field_simp [hq]
      right_inv := fun w => by ext; rfl; simp; field_simp [hq]; ring
      continuous_toFun := continuous_fst.prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (((continuous_snd.sub (continuous_const.mul continuous_fst))).div_const (dζ F q.1 q.2)) }
  have hΦ_sm : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hF
  have hΦ_strict : ∀ q : ℝ × ℝ, (hq : dζ F q.1 q.2 ≠ 0) →
      HasStrictFDerivAt Φ ((mkL q hq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    intro q hq
    have hfd : HasFDerivAt Φ ((mkL q hq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
      have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).prodMk (hasFDerivAt_smooth2D hF q)
      have hLeq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (dθ F q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + dζ F q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          ((mkL q hq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
        apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩; ext <;> simp [mkL]
      rwa [← hLeq]
    exact (hΦ_sm.contDiffAt (x := q)).hasStrictFDerivAt hfd (by simp)
  set e0 := (hΦ_strict p hdζ).toOpenPartialHomeomorph Φ
  set U : Set (ℝ × ℝ) := { q : ℝ × ℝ | dζ F q.1 q.2 ≠ 0 }
  have hU_open : IsOpen U := isOpen_ne.preimage (isSmooth2D_dζ hF).continuous
  set e := e0.restrOpen U hU_open
  refine ⟨e, ⟨(hΦ_strict p hdζ).mem_toOpenPartialHomeomorph_source, hdζ⟩,
    fun q _ => rfl, fun q hq => hq.2, fun w hw => ?_⟩
  dsimp only
  set q := e.symm w
  have hq_src : q ∈ e.source := e.map_target hw
  have hq_dζ : dζ F q.1 q.2 ≠ 0 := hq_src.2
  have hΦq : Φ q = w := e.right_inv hw
  have hleft : ∀ᶠ z in nhds q, e.symm (Φ z) = z := by
    filter_upwards [e.open_source.mem_nhds hq_src] with z hz
    exact e.left_inv hz
  have huniq := (hΦ_strict q hq_dζ).localInverse_unique hleft
  rw [hΦq] at huniq
  have hloc := (hΦ_strict q hq_dζ).to_localInverse
  rw [hΦq] at hloc
  have hfd_symm := (hloc.congr_of_eventuallyEq (huniq.mono fun _ h => h.symm)).hasFDerivAt
  have hLeq : ((mkL q hq_dζ).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-(dθ F q.1 q.2 / dζ F q.1 q.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (dζ F q.1 q.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    ext
    · change dx = dx; rfl
    · change (dy - dθ F q.1 q.2 * dx) / dζ F q.1 q.2 =
        -(dθ F q.1 q.2 / dζ F q.1 q.2) * dx + (dζ F q.1 q.2)⁻¹ * dy
      field_simp [hq_dζ]; ring
  rwa [← hLeq]

/-- Local 2D IFT chart for `Φ(x, y) = (F(x, y), y)` near `p` when `dθ F p ≠ 0`. -/
lemma ift_local_chart_x {F : ℝ → ℝ → ℝ} (hF : IsSmooth2D F) {p : ℝ × ℝ}
    (hdθ : dθ F p.1 p.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ e.source ∧
      (∀ q ∈ e.source, e q = (F q.1 q.2, q.2)) ∧
      (∀ q ∈ e.source, dθ F q.1 q.2 ≠ 0) ∧
      (∀ w ∈ e.target,
        let q := e.symm w
        HasFDerivAt e.symm
          (((dθ F q.1 q.2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-(dζ F q.1 q.2 / dθ F q.1 q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) w) := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (F q.1 q.2, q.2)
  let mkL : ∀ q : ℝ × ℝ, dθ F q.1 q.2 ≠ 0 →
      (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun q hq =>
    { toFun := fun v => (dθ F q.1 q.2 * v.1 + dζ F q.1 q.2 * v.2, v.2)
      invFun := fun w => ((w.1 - dζ F q.1 q.2 * w.2) / dθ F q.1 q.2, w.2)
      map_add' := fun u v => by ext <;> simp; ring
      map_smul' := fun r v => by ext <;> simp; ring
      left_inv := fun v => by ext; simp; field_simp [hq]; rfl
      right_inv := fun w => by ext; simp; field_simp [hq]; ring; rfl
      continuous_toFun := ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).prodMk continuous_snd
      continuous_invFun := (((continuous_fst.sub (continuous_const.mul continuous_snd))).div_const
        (dθ F q.1 q.2)).prodMk continuous_snd }
  have hΦ_sm : ContDiff ℝ ∞ Φ := hF.prodMk contDiff_snd
  have hΦ_strict : ∀ q : ℝ × ℝ, (hq : dθ F q.1 q.2 ≠ 0) →
      HasStrictFDerivAt Φ ((mkL q hq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    intro q hq
    have hfd : HasFDerivAt Φ ((mkL q hq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
      have hprod := (hasFDerivAt_smooth2D hF q).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
      have hLeq : (dθ F q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          dζ F q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
          ((mkL q hq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
        apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩; ext <;> simp [mkL]
      rwa [← hLeq]
    exact (hΦ_sm.contDiffAt (x := q)).hasStrictFDerivAt hfd (by simp)
  set e0 := (hΦ_strict p hdθ).toOpenPartialHomeomorph Φ
  set U : Set (ℝ × ℝ) := { q : ℝ × ℝ | dθ F q.1 q.2 ≠ 0 }
  have hU_open : IsOpen U := isOpen_ne.preimage (isSmooth2D_dθ hF).continuous
  set e := e0.restrOpen U hU_open
  refine ⟨e, ⟨(hΦ_strict p hdθ).mem_toOpenPartialHomeomorph_source, hdθ⟩,
    fun q _ => rfl, fun q hq => hq.2, fun w hw => ?_⟩
  dsimp only
  set q := e.symm w
  have hq_src : q ∈ e.source := e.map_target hw
  have hq_dθ : dθ F q.1 q.2 ≠ 0 := hq_src.2
  have hΦq : Φ q = w := e.right_inv hw
  have hleft : ∀ᶠ z in nhds q, e.symm (Φ z) = z := by
    filter_upwards [e.open_source.mem_nhds hq_src] with z hz
    exact e.left_inv hz
  have huniq := (hΦ_strict q hq_dθ).localInverse_unique hleft
  rw [hΦq] at huniq
  have hloc := (hΦ_strict q hq_dθ).to_localInverse
  rw [hΦq] at hloc
  have hfd_symm := (hloc.congr_of_eventuallyEq (huniq.mono fun _ h => h.symm)).hasFDerivAt
  have hLeq : ((mkL q hq_dθ).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      ((dθ F q.1 q.2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(dζ F q.1 q.2 / dθ F q.1 q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    ext
    · change (dx - dζ F q.1 q.2 * dy) / dθ F q.1 q.2 =
        (dθ F q.1 q.2)⁻¹ * dx + -(dζ F q.1 q.2 / dθ F q.1 q.2) * dy
      field_simp [hq_dθ]; ring
    · change dy = dy; rfl
  rwa [← hLeq]

end SardHelpers

section Sard2D

variable (S : BoozerSurface)

/-- Cubic Taylor bound at points where 1st and 2nd partials of `S.B` all vanish. -/
private lemma cubic_taylor_bound_C2 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ p q : ℝ × ℝ,
        p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) →
        q ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) →
        dθ S.B p.1 p.2 = 0 → dζ S.B p.1 p.2 = 0 →
        dθ (dθ S.B) p.1 p.2 = 0 → dζ (dθ S.B) p.1 p.2 = 0 →
        dθ (dζ S.B) p.1 p.2 = 0 → dζ (dζ S.B) p.1 p.2 = 0 →
        |S.B q.1 q.2 - S.B p.1 p.2| ≤ C * (max |q.1 - p.1| |q.2 - p.2|) ^ 3 := by
  set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have h1θ := isSmooth2D_dθ S.B_smooth
  have h1ζ := isSmooth2D_dζ S.B_smooth
  have h2θθ := isSmooth2D_dθ h1θ
  have h2ζθ := isSmooth2D_dζ h1θ
  have h2θζ := isSmooth2D_dθ h1ζ
  have h2ζζ := isSmooth2D_dζ h1ζ
  have h3_1 := (isSmooth2D_dθ h2θθ).continuous
  have h3_2 := (isSmooth2D_dζ h2θθ).continuous
  have h3_3 := (isSmooth2D_dθ h2ζθ).continuous
  have h3_4 := (isSmooth2D_dζ h2ζθ).continuous
  have h3_5 := (isSmooth2D_dθ h2θζ).continuous
  have h3_6 := (isSmooth2D_dζ h2θζ).continuous
  have h3_7 := (isSmooth2D_dθ h2ζζ).continuous
  have h3_8 := (isSmooth2D_dζ h2ζζ).continuous
  rcases hKcomp.exists_bound_of_continuousOn h3_1.continuousOn with ⟨M1, hM1⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_2.continuousOn with ⟨M2, hM2⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_3.continuousOn with ⟨M3, hM3⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_4.continuousOn with ⟨M4, hM4⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_5.continuousOn with ⟨M5, hM5⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_6.continuousOn with ⟨M6, hM6⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_7.continuousOn with ⟨M7, hM7⟩
  rcases hKcomp.exists_bound_of_continuousOn h3_8.continuousOn with ⟨M8, hM8⟩
  set M : ℝ := max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))
  have hMnn : 0 ≤ M := by
    have h0 : (0 : ℝ) ≤ |dθ (dθ (dθ S.B)) 0 0| := abs_nonneg _
    have h0in : ((0 : ℝ), (0 : ℝ)) ∈ Kbox := ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
    have h1 := hM1 (0, 0) h0in
    rw [Real.norm_eq_abs] at h1
    have hle1 : M1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith
  refine ⟨8 * M, by positivity, fun p q hp hq hd1 hd2 hd3 hd4 hd5 hd6 => ?_⟩
  set dx : ℝ := q.1 - p.1
  set dy : ℝ := q.2 - p.2
  set r : ℝ := max |dx| |dy|
  have hrnn : 0 ≤ r := le_trans (abs_nonneg dx) (le_max_left _ _)
  have hdx_le : |dx| ≤ r := le_max_left _ _
  have hdy_le : |dy| ≤ r := le_max_right _ _
  set seg : ℝ → ℝ × ℝ := fun t => (p.1 + t * dx, p.2 + t * dy)
  have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Kbox := by
    intro t ⟨ht0, ht1⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [seg, dx]; nlinarith [hp.1.1, hq.1.1]
    · simp only [seg, dx]; nlinarith [hp.1.2, hq.1.2]
    · simp only [seg, dy]; nlinarith [hp.2.1, hq.2.1]
    · simp only [seg, dy]; nlinarith [hp.2.2, hq.2.2]
  set g : ℝ → ℝ := fun t => S.B (seg t).1 (seg t).2
  set g1 : ℝ → ℝ := fun t => dx * dθ S.B (seg t).1 (seg t).2 + dy * dζ S.B (seg t).1 (seg t).2
  set g2 : ℝ → ℝ := fun t =>
    dx * (dx * dθ (dθ S.B) (seg t).1 (seg t).2 + dy * dζ (dθ S.B) (seg t).1 (seg t).2) +
    dy * (dx * dθ (dζ S.B) (seg t).1 (seg t).2 + dy * dζ (dζ S.B) (seg t).1 (seg t).2)
  set g3 : ℝ → ℝ := fun t =>
    dx * (dx * (dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 + dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2) +
          dy * (dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 + dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2)) +
    dy * (dx * (dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2 + dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2) +
          dy * (dx * dθ (dζ (dζ S.B)) (seg t).1 (seg t).2 + dy * dζ (dζ (dζ S.B)) (seg t).1 (seg t).2))
  have hg_d : ∀ t : ℝ, HasDerivAt g (g1 t) t := fun t => hasDerivAt_along_seg S.B_smooth p (dx, dy) t
  have hg1_d : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := fun t =>
    ((hasDerivAt_along_seg h1θ p (dx, dy) t).const_mul dx).add
      ((hasDerivAt_along_seg h1ζ p (dx, dy) t).const_mul dy)
  have hg2_d : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := fun t =>
    ((((hasDerivAt_along_seg h2θθ p (dx, dy) t).const_mul dx).add
      ((hasDerivAt_along_seg h2ζθ p (dx, dy) t).const_mul dy)).const_mul dx).add
    ((((hasDerivAt_along_seg h2θζ p (dx, dy) t).const_mul dx).add
      ((hasDerivAt_along_seg h2ζζ p (dx, dy) t).const_mul dy)).const_mul dy)
  have hseg_cont : Continuous seg :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hg3_cont : Continuous g3 := by
    unfold g3
    fun_prop
  have hg2_cont : Continuous g2 := continuous_iff_continuousAt.mpr fun t => (hg2_d t).continuousAt
  have hg1_cont : Continuous g1 := continuous_iff_continuousAt.mpr fun t => (hg1_d t).continuousAt
  have hg3_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g3 t| ≤ 8 * M * r ^ 3 := by
    intro t ht
    have hm := hseg_in t ht
    have b1 : |dθ (dθ (dθ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM1 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    have b2 : |dζ (dθ (dθ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM2 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    have b3 : |dθ (dζ (dθ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM3 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have b4 : |dζ (dζ (dθ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM4 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    have b5 : |dθ (dθ (dζ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM5 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    have b6 : |dζ (dθ (dζ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM6 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    have b7 : |dθ (dζ (dζ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM7 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    have b8 : |dζ (dζ (dζ S.B)) (seg t).1 (seg t).2| ≤ M := by
      have := hM8 (seg t) hm; rw [Real.norm_eq_abs] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    have term_le : ∀ a b c v : ℝ, |a| ≤ r → |b| ≤ r → |c| ≤ r → |v| ≤ M →
        |a * b * c * v| ≤ M * r ^ 3 := by
      intro a b c v ha hb hc hv
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |a| * |b| * |c| ≤ r ^ 3 := by
        calc |a| * |b| * |c| ≤ r * r * r := by gcongr
          _ = r ^ 3 := by ring
      calc |a| * |b| * |c| * |v| ≤ r ^ 3 * M := by gcongr
        _ = M * r ^ 3 := by ring
    have hexp : g3 t =
        dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
        dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
        dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
        dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
        dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
        dy * dx * dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
        dy * dy * dx * dθ (dζ (dζ S.B)) (seg t).1 (seg t).2 +
        dy * dy * dy * dζ (dζ (dζ S.B)) (seg t).1 (seg t).2 := by simp only [g3]; ring
    rw [hexp]
    have t1 := term_le dx dx dx _ hdx_le hdx_le hdx_le b1
    have t2 := term_le dx dx dy _ hdx_le hdx_le hdy_le b2
    have t3 := term_le dx dy dx _ hdx_le hdy_le hdx_le b3
    have t4 := term_le dx dy dy _ hdx_le hdy_le hdy_le b4
    have t5 := term_le dy dx dx _ hdy_le hdx_le hdx_le b5
    have t6 := term_le dy dx dy _ hdy_le hdx_le hdy_le b6
    have t7 := term_le dy dy dx _ hdy_le hdy_le hdx_le b7
    have t8 := term_le dy dy dy _ hdy_le hdy_le hdy_le b8
    calc |dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
          dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
          dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
          dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
          dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
          dy * dx * dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
          dy * dy * dx * dθ (dζ (dζ S.B)) (seg t).1 (seg t).2 +
          dy * dy * dy * dζ (dζ (dζ S.B)) (seg t).1 (seg t).2|
        ≤ |dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2| +
          |dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2| +
          |dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2| +
          |dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2| +
          |dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2| +
          |dy * dx * dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2| +
          |dy * dy * dx * dθ (dζ (dζ S.B)) (seg t).1 (seg t).2| +
          |dy * dy * dy * dζ (dζ (dζ S.B)) (seg t).1 (seg t).2| := by
            linarith [abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
                dy * dx * dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
                dy * dy * dx * dθ (dζ (dζ S.B)) (seg t).1 (seg t).2)
              (dy * dy * dy * dζ (dζ (dζ S.B)) (seg t).1 (seg t).2),
              abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2 +
                dy * dx * dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2)
              (dy * dy * dx * dθ (dζ (dζ S.B)) (seg t).1 (seg t).2),
              abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2)
              (dy * dx * dy * dζ (dθ (dζ S.B)) (seg t).1 (seg t).2),
              abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2)
              (dy * dx * dx * dθ (dθ (dζ S.B)) (seg t).1 (seg t).2),
              abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2)
              (dx * dy * dy * dζ (dζ (dθ S.B)) (seg t).1 (seg t).2),
              abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2 +
                dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2)
              (dx * dy * dx * dθ (dζ (dθ S.B)) (seg t).1 (seg t).2),
              abs_add_le (dx * dx * dx * dθ (dθ (dθ S.B)) (seg t).1 (seg t).2)
              (dx * dx * dy * dζ (dθ (dθ S.B)) (seg t).1 (seg t).2)]
      _ ≤ 8 * M * r ^ 3 := by linarith
  have hg2_0 : g2 0 = 0 := by simp [g2, seg, hd3, hd4, hd5, hd6]
  have hg1_0 : g1 0 = 0 := by simp [g1, seg, hd1, hd2]
  have hg2_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g2 t| ≤ 8 * M * r ^ 3 := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hg2_d s) (hg3_cont.intervalIntegrable 0 t)
    rw [hg2_0, sub_zero] at hftc
    rw [← hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := 8 * M * r ^ 3) fun s hs => by
        rw [Set.uIoc_of_le ht.1] at hs
        rw [Real.norm_eq_abs]
        exact hg3_bdd s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
    exact le_trans hnorm (mul_le_of_le_one_right (by positivity) ht.2)
  have hg1_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g1 t| ≤ 8 * M * r ^ 3 := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hg1_d s) (hg2_cont.intervalIntegrable 0 t)
    rw [hg1_0, sub_zero] at hftc
    rw [← hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := 8 * M * r ^ 3) fun s hs => by
        rw [Set.uIoc_of_le ht.1] at hs
        rw [Real.norm_eq_abs]
        exact hg2_bdd s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
    exact le_trans hnorm (mul_le_of_le_one_right (by positivity) ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hg_d s) (hg1_cont.intervalIntegrable 0 1)
  have hg1_val : g 1 - g 0 = S.B q.1 q.2 - S.B p.1 p.2 := by simp [g, seg, dx, dy]
  rw [hg1_val] at hftc
  rw [← hftc]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := 8 * M * r ^ 3) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs]
      exact hg1_bdd s ⟨le_of_lt hs.1, hs.2⟩
  simpa [Real.norm_eq_abs] using hnorm

/-- **2D Sard's Theorem for `S.B`:** The set of critical values of `S.B` has 1D Lebesgue measure 0. -/
theorem sard_crit_values_measure_zero :
    MeasureTheory.volume
      ((fun p : ℝ × ℝ => S.B p.1 p.2) '' { p : ℝ × ℝ | dθ S.B p.1 p.2 = 0 ∧ dζ S.B p.1 p.2 = 0 }) = 0 := by
  set Crit : Set (ℝ × ℝ) := { p : ℝ × ℝ | dθ S.B p.1 p.2 = 0 ∧ dζ S.B p.1 p.2 = 0 }
  set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  -- By 2π-periodicity, B '' Crit = B '' (Crit ∩ Kbox):
  have hper_eq : (fun p : ℝ × ℝ => S.B p.1 p.2) '' Crit =
      (fun p : ℝ × ℝ => S.B p.1 p.2) '' (Crit ∩ Kbox) := by
    apply Set.Subset.antisymm _ (Set.image_mono Set.inter_subset_left)
    rintro y ⟨p, hp, rfl⟩
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    set m : ℤ := ⌊p.1 / (2 * Real.pi)⌋
    set n : ℤ := ⌊p.2 / (2 * Real.pi)⌋
    set q : ℝ × ℝ := (p.1 - (m : ℝ) * (2 * Real.pi), p.2 - (n : ℝ) * (2 * Real.pi))
    have hq_box : q ∈ Kbox := ⟨⟨by have := Int.floor_le (p.1 / (2 * Real.pi)); nlinarith [(le_div_iff₀ h2pi_pos).mp this],
      by have := Int.lt_floor_add_one (p.1 / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h2pi_pos).mp this]⟩,
      ⟨by have := Int.floor_le (p.2 / (2 * Real.pi)); nlinarith [(le_div_iff₀ h2pi_pos).mp this],
      by have := Int.lt_floor_add_one (p.2 / (2 * Real.pi)); nlinarith [(div_lt_iff₀ h2pi_pos).mp this]⟩⟩
    have hBeq : S.B q.1 q.2 = S.B p.1 p.2 := by
      have := B_periodic_int S (-m) (-n) p.1 p.2
      simpa [q, sub_eq_add_neg, neg_mul] using this
    have hdθeq : dθ S.B q.1 q.2 = dθ S.B p.1 p.2 := by
      have := periodic2Pi_shift_int (isPeriodic2Pi_dθ S.B_periodic) (-m) (-n) p.1 p.2
      simpa [q, sub_eq_add_neg, neg_mul] using this
    have hdζeq : dζ S.B q.1 q.2 = dζ S.B p.1 p.2 := by
      have := periodic2Pi_shift_int (isPeriodic2Pi_dζ S.B_periodic) (-m) (-n) p.1 p.2
      simpa [q, sub_eq_add_neg, neg_mul] using this
    exact ⟨q, ⟨⟨by rw [hdθeq]; exact hp.1, by rw [hdζeq]; exact hp.2⟩, hq_box⟩, hBeq⟩
  rw [hper_eq]
  -- Split Crit ∩ Kbox = C₂ ∪ C₁₂:
  set C2 : Set (ℝ × ℝ) := { p ∈ Crit ∩ Kbox |
    dθ (dθ S.B) p.1 p.2 = 0 ∧ dζ (dθ S.B) p.1 p.2 = 0 ∧
    dθ (dζ S.B) p.1 p.2 = 0 ∧ dζ (dζ S.B) p.1 p.2 = 0 }
  set C12 : Set (ℝ × ℝ) := (Crit ∩ Kbox) \ C2
  have hsplit : Crit ∩ Kbox ⊆ C2 ∪ C12 := fun p hp => by
    by_cases h2 : p ∈ C2
    · exact Or.inl h2
    · exact Or.inr ⟨hp, h2⟩
  -- Part 1: volume (B '' C2) = 0 via cubic Taylor on n × n grid:
  have hC2_null : MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' C2) = 0 := by
    rcases cubic_taylor_bound_C2 S with ⟨C, hCnn, hC⟩
    have hle_n : ∀ n : ℕ, 0 < n →
        MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' C2) ≤
          ENNReal.ofReal (2 * C * (2 * Real.pi) ^ 3 / (n : ℝ)) := by
      intro n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      set h : ℝ := 2 * Real.pi / (n : ℝ)
      have hh_pos : 0 < h := by positivity
      set Q : Fin n × Fin n → Set (ℝ × ℝ) := fun ij =>
        Set.Icc ((ij.1 : ℝ) * h) (((ij.1 : ℕ) + 1 : ℝ) * h) ×ˢ
        Set.Icc ((ij.2 : ℝ) * h) (((ij.2 : ℕ) + 1 : ℝ) * h)
      have hcov : C2 ⊆ ⋃ ij : Fin n × Fin n, C2 ∩ Q ij := by
        intro p hp
        have hpK := hp.1.2
        have ex1 : ∃ i : Fin n, p.1 ∈ Set.Icc ((i : ℝ) * h) (((i : ℕ) + 1 : ℝ) * h) := by
          by_cases htop : p.1 = 2 * Real.pi
          · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
            · have : ((n - 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := by
                have hle : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hh_pos)
              have hnh : (n : ℝ) * h = 2 * Real.pi := by simp only [h]; field_simp [ne_of_gt hnR]
              linarith
            · have hsucc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
                have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
                exact_mod_cast this
              have hnh : (n : ℝ) * h = 2 * Real.pi := by simp only [h]; field_simp [ne_of_gt hnR]
              rw [hsucc, hnh, htop]
          · have hlt : p.1 < 2 * Real.pi := lt_of_le_of_ne hpK.1.2 htop
            have hdiv_lt : p.1 / h < (n : ℝ) := by
              rw [div_lt_iff₀ hh_pos]
              have hnh : (n : ℝ) * h = 2 * Real.pi := by simp only [h]; field_simp [ne_of_gt hnR]
              linarith
            have hdiv_nn : 0 ≤ p.1 / h := div_nonneg hpK.1.1 (le_of_lt hh_pos)
            set iN : ℕ := ⌊p.1 / h⌋₊
            have hiN_lt : iN < n := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
            refine ⟨⟨iN, hiN_lt⟩, ?_, ?_⟩
            · have := Nat.floor_le hdiv_nn; exact (le_div_iff₀ hh_pos).mp this
            · have := Nat.lt_floor_add_one (p.1 / h); exact le_of_lt ((div_lt_iff₀ hh_pos).mp this)
        have ex2 : ∃ j : Fin n, p.2 ∈ Set.Icc ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h) := by
          by_cases htop : p.2 = 2 * Real.pi
          · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
            · have : ((n - 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := by
                have hle : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hh_pos)
              have hnh : (n : ℝ) * h = 2 * Real.pi := by simp only [h]; field_simp [ne_of_gt hnR]
              linarith
            · have hsucc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
                have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn
                exact_mod_cast this
              have hnh : (n : ℝ) * h = 2 * Real.pi := by simp only [h]; field_simp [ne_of_gt hnR]
              rw [hsucc, hnh, htop]
          · have hlt : p.2 < 2 * Real.pi := lt_of_le_of_ne hpK.2.2 htop
            have hdiv_lt : p.2 / h < (n : ℝ) := by
              rw [div_lt_iff₀ hh_pos]
              have hnh : (n : ℝ) * h = 2 * Real.pi := by simp only [h]; field_simp [ne_of_gt hnR]
              linarith
            have hdiv_nn : 0 ≤ p.2 / h := div_nonneg hpK.2.1 (le_of_lt hh_pos)
            set jN : ℕ := ⌊p.2 / h⌋₊
            have hjN_lt : jN < n := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
            refine ⟨⟨jN, hjN_lt⟩, ?_, ?_⟩
            · have := Nat.floor_le hdiv_nn; exact (le_div_iff₀ hh_pos).mp this
            · have := Nat.lt_floor_add_one (p.2 / h); exact le_of_lt ((div_lt_iff₀ hh_pos).mp this)
        rcases ex1 with ⟨i, hi⟩; rcases ex2 with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨(i, j), hp, hi, hj⟩
      have hcell : ∀ ij : Fin n × Fin n,
          MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' (C2 ∩ Q ij)) ≤
            ENNReal.ofReal (2 * C * h ^ 3) := by
        intro ij
        by_cases hne : (C2 ∩ Q ij).Nonempty
        · rcases hne with ⟨p₀, hp₀C, hp₀Q⟩
          have hsub : (fun p : ℝ × ℝ => S.B p.1 p.2) '' (C2 ∩ Q ij) ⊆
              Set.Icc (S.B p₀.1 p₀.2 - C * h ^ 3) (S.B p₀.1 p₀.2 + C * h ^ 3) := by
            rintro _ ⟨q, ⟨hqC, hqQ⟩, rfl⟩
            have hdist : max |q.1 - p₀.1| |q.2 - p₀.2| ≤ h := by
              refine max_le ?_ ?_
              · rw [abs_le]; constructor <;> linarith [hp₀Q.1.1, hp₀Q.1.2, hqQ.1.1, hqQ.1.2]
              · rw [abs_le]; constructor <;> linarith [hp₀Q.2.1, hp₀Q.2.2, hqQ.2.1, hqQ.2.2]
            have htb := hC p₀ q hp₀C.1.2 hqC.1.2 hp₀C.1.1.1 hp₀C.1.1.2
              hp₀C.2.1 hp₀C.2.2.1 hp₀C.2.2.2.1 hp₀C.2.2.2.2
            have hpow : (max |q.1 - p₀.1| |q.2 - p₀.2|) ^ 3 ≤ h ^ 3 :=
              pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hdist 3
            have habs : |S.B q.1 q.2 - S.B p₀.1 p₀.2| ≤ C * h ^ 3 :=
              le_trans htb (mul_le_mul_of_nonneg_left hpow hCnn)
            rw [abs_le] at habs
            exact ⟨by linarith, by linarith⟩
          calc MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' (C2 ∩ Q ij))
              ≤ MeasureTheory.volume (Set.Icc (S.B p₀.1 p₀.2 - C * h ^ 3) (S.B p₀.1 p₀.2 + C * h ^ 3)) :=
                MeasureTheory.measure_mono hsub
            _ = ENNReal.ofReal (2 * C * h ^ 3) := by rw [Real.volume_Icc]; congr 1; ring
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, MeasureTheory.measure_empty]
          exact bot_le
      calc MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' C2)
          ≤ MeasureTheory.volume (⋃ ij : Fin n × Fin n, (fun p : ℝ × ℝ => S.B p.1 p.2) '' (C2 ∩ Q ij)) := by
            rw [← Set.image_iUnion]; exact MeasureTheory.measure_mono (Set.image_mono hcov)
        _ ≤ ∑ ij : Fin n × Fin n, MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' (C2 ∩ Q ij)) :=
            MeasureTheory.measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ij : Fin n × Fin n, ENNReal.ofReal (2 * C * h ^ 3) := Finset.sum_le_sum fun ij _ => hcell ij
        _ = ((n * n : ℕ) : ENNReal) * ENNReal.ofReal (2 * C * h ^ 3) := by
            simp [Finset.sum_const, Fintype.card_prod]
        _ = ENNReal.ofReal (2 * C * (2 * Real.pi) ^ 3 / (n : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; simp only [h]; field_simp [ne_of_gt hnR]
    have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 * C * (2 * Real.pi) ^ 3 / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun n : ℕ => 2 * C * (2 * Real.pi) ^ 3 / (n : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hcomp
    exact le_antisymm
      (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun n hn => hle_n n hn⟩)) bot_le
  -- Part 2: volume (B '' C12) = 0 via local 1D IFT curves + Mathlib 1D Sard!
  have hlocal_curve : ∀ p ∈ C12, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧
      MeasureTheory.volume ((fun q : ℝ × ℝ => S.B q.1 q.2) '' (U ∩ Crit)) = 0 := by
    intro p ⟨⟨hpCrit, _⟩, hpnotC2⟩
    -- Some 2nd partial of B is nonzero at p!
    have hex2 : (dθ (dθ S.B) p.1 p.2 ≠ 0 ∨ dζ (dθ S.B) p.1 p.2 ≠ 0) ∨
        (dθ (dζ S.B) p.1 p.2 ≠ 0 ∨ dζ (dζ S.B) p.1 p.2 ≠ 0) := by
      by_contra hnot; push Not at hnot
      exact hpnotC2 ⟨⟨hpCrit, by assumption⟩, hnot.1.1, hnot.1.2, hnot.2.1, hnot.2.2⟩
    have hfromF : ∀ (F : ℝ → ℝ → ℝ), IsSmooth2D F → (∀ q ∈ Crit, F q.1 q.2 = 0) →
        (dθ F p.1 p.2 ≠ 0 ∨ dζ F p.1 p.2 ≠ 0) →
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧
          MeasureTheory.volume ((fun q : ℝ × ℝ => S.B q.1 q.2) '' (U ∩ Crit)) = 0 := by
      intro F hF hFC hgrad
      rcases hgrad with hdθF | hdζF
      · rcases ift_local_chart_x hF hdθF with ⟨e, hp_src, he_eq, _, he_symm_fd⟩
        refine ⟨e.source, e.open_source, hp_src, ?_⟩
        set s : Set ℝ := { y : ℝ | (0, y) ∈ e.target ∧ e.symm (0, y) ∈ Crit }
        set g : ℝ → ℝ := fun y => S.B (e.symm (0, y)).1 (e.symm (0, y)).2
        have hsub : (fun q : ℝ × ℝ => S.B q.1 q.2) '' (e.source ∩ Crit) ⊆ g '' s := by
          rintro _ ⟨q, ⟨hq_src, hq_C⟩, rfl⟩
          have heq : e q = (0, q.2) := by rw [he_eq q hq_src, hFC q hq_C]
          have hmem_t : (0, q.2) ∈ e.target := by rw [← heq]; exact e.map_source hq_src
          have hsym : e.symm (0, q.2) = q := by rw [← heq]; exact e.left_inv hq_src
          refine ⟨q.2, ⟨hmem_t, by rw [hsym]; exact hq_C⟩, ?_⟩
          simp only [g, hsym]
        refine MeasureTheory.measure_mono_null hsub ?_
        refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
          (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) MeasureTheory.volume (fun y hy => ?_) (fun _ _ => by simp)
        have hpath : HasFDerivAt (fun t : ℝ => ((0 : ℝ), t))
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y :=
          (hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y)
        have hγ := (he_symm_fd (0, y) hy.1).comp y hpath
        have hB0 : HasFDerivAt (fun q : ℝ × ℝ => S.B q.1 q.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (e.symm (0, y)) := by
          have h := hasFDerivAt_smooth2D S.B_smooth (e.symm (0, y))
          rw [hy.2.1, hy.2.2, zero_smul, zero_smul, add_zero] at h
          exact h
        have hcomp := hB0.comp y hγ
        rw [ContinuousLinearMap.zero_comp] at hcomp
        exact hcomp.hasFDerivWithinAt
      · rcases ift_local_chart_y hF hdζF with ⟨e, hp_src, he_eq, _, he_symm_fd⟩
        refine ⟨e.source, e.open_source, hp_src, ?_⟩
        set s : Set ℝ := { x : ℝ | (x, 0) ∈ e.target ∧ e.symm (x, 0) ∈ Crit }
        set g : ℝ → ℝ := fun x => S.B (e.symm (x, 0)).1 (e.symm (x, 0)).2
        have hsub : (fun q : ℝ × ℝ => S.B q.1 q.2) '' (e.source ∩ Crit) ⊆ g '' s := by
          rintro _ ⟨q, ⟨hq_src, hq_C⟩, rfl⟩
          have heq : e q = (q.1, 0) := by rw [he_eq q hq_src, hFC q hq_C]
          have hmem_t : (q.1, 0) ∈ e.target := by rw [← heq]; exact e.map_source hq_src
          have hsym : e.symm (q.1, 0) = q := by rw [← heq]; exact e.left_inv hq_src
          refine ⟨q.1, ⟨hmem_t, by rw [hsym]; exact hq_C⟩, ?_⟩
          simp only [g, hsym]
        refine MeasureTheory.measure_mono_null hsub ?_
        refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
          (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) MeasureTheory.volume (fun x hx => ?_) (fun _ _ => by simp)
        have hpath : HasFDerivAt (fun t : ℝ => (t, (0 : ℝ)))
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)
        have hγ := (he_symm_fd (x, 0) hx.1).comp x hpath
        have hB0 : HasFDerivAt (fun q : ℝ × ℝ => S.B q.1 q.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (e.symm (x, 0)) := by
          have h := hasFDerivAt_smooth2D S.B_smooth (e.symm (x, 0))
          rw [hx.2.1, hx.2.2, zero_smul, zero_smul, add_zero] at h
          exact h
        have hcomp := hB0.comp x hγ
        rw [ContinuousLinearMap.zero_comp] at hcomp
        exact hcomp.hasFDerivWithinAt
    rcases hex2 with h1 | h2
    · exact hfromF (dθ S.B) (isSmooth2D_dθ S.B_smooth) (fun q hq => hq.1) h1
    · exact hfromF (dζ S.B) (isSmooth2D_dζ S.B_smooth) (fun q hq => hq.2) h2
  have hC12_null : MeasureTheory.volume ((fun p : ℝ × ℝ => S.B p.1 p.2) '' C12) = 0 := by
    choose U hU_open hU_mem hU_null using hlocal_curve
    have hcov : C12 ⊆ ⋃ p : C12, U p.1 p.2 := fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hU_mem p hp⟩
    rcases TopologicalSpace.isOpen_iUnion_countable (fun p : C12 => U p.1 p.2) (fun p => hU_open p.1 p.2) with
      ⟨T, hT_cnt, hT_eq⟩
    have hsub : (fun q : ℝ × ℝ => S.B q.1 q.2) '' C12 ⊆
        ⋃ p ∈ T, (fun q : ℝ × ℝ => S.B q.1 q.2) '' (U p.1 p.2 ∩ Crit) := by
      rintro _ ⟨q, hq, rfl⟩
      have hmem : q ∈ ⋃ p ∈ T, U p.1 p.2 := hT_eq ▸ hcov hq
      rcases Set.mem_iUnion₂.mp hmem with ⟨p, hpT, hqU⟩
      exact Set.mem_iUnion₂.mpr ⟨p, hpT, q, ⟨hqU, hq.1.1⟩, rfl⟩
    refine MeasureTheory.measure_mono_null hsub ?_
    exact (MeasureTheory.measure_biUnion_null_iff hT_cnt).mpr fun p _ => hU_null p.1 p.2
  have hunion : (fun p : ℝ × ℝ => S.B p.1 p.2) '' (Crit ∩ Kbox) ⊆
      (fun p : ℝ × ℝ => S.B p.1 p.2) '' C2 ∪ (fun p : ℝ × ℝ => S.B p.1 p.2) '' C12 := by
    rw [← Set.image_union]; exact Set.image_mono hsplit
  exact MeasureTheory.measure_mono_null hunion (MeasureTheory.measure_union_null hC2_null hC12_null)

/-- Global-map Fubini slicing of any null set `E ⊆ ℝ²` along regular level sets of `S.B`. -/
private lemma fubini_slice_null_sets {E : Set (ℝ × ℝ)} (hE : MeasureTheory.volume E = 0) :
    ∃ N : Set ℝ, MeasureTheory.volume N = 0 ∧
      ∀ c : ℝ, c ∉ N → ∀ p : ℝ × ℝ, S.B p.1 p.2 = c →
        (dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0) →
        p ∈ closure { q : ℝ × ℝ | S.B q.1 q.2 = c ∧ q ∉ E } := by
  set Φ1 : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, S.B q.1 q.2)
  set Φ2 : ℝ × ℝ → ℝ × ℝ := fun q => (S.B q.1 q.2, q.2)
  have hΦ1_diff : Differentiable ℝ Φ1 :=
    (contDiff_fst.prodMk S.B_smooth).differentiable (by simp)
  have hΦ2_diff : Differentiable ℝ Φ2 :=
    (S.B_smooth.prodMk contDiff_snd).differentiable (by simp)
  have : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod]; infer_instance
  have h1_null : MeasureTheory.volume (Φ1 '' E) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      MeasureTheory.volume hΦ1_diff.differentiableOn hE
  have h2_null : MeasureTheory.volume (Φ2 '' E) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      MeasureTheory.volume hΦ2_diff.differentiableOn hE
  rcases MeasureTheory.exists_measurable_superset_of_null h1_null with ⟨F1, hF1_sub, hF1_meas, hF1_null⟩
  rcases MeasureTheory.exists_measurable_superset_of_null h2_null with ⟨F2, hF2_sub, hF2_meas, hF2_null⟩
  set N1 : Set ℝ := { c : ℝ | MeasureTheory.volume { x : ℝ | (x, c) ∈ F1 } ≠ 0 }
  set N2 : Set ℝ := { c : ℝ | MeasureTheory.volume { y : ℝ | (c, y) ∈ F2 } ≠ 0 }
  have hN1_null : MeasureTheory.volume N1 = 0 := by
    have h0 : ∫⁻ c : ℝ, MeasureTheory.volume { x : ℝ | (x, c) ∈ F1 } = 0 := by
      have hprod := MeasureTheory.Measure.prod_apply_symm (μ := MeasureTheory.volume)
        (ν := MeasureTheory.volume) hF1_meas
      rw [← MeasureTheory.Measure.volume_eq_prod, hF1_null] at hprod
      exact hprod.symm
    have hae := (MeasureTheory.lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hF1_meas)).mp h0
    exact MeasureTheory.ae_iff.mp hae
  have hN2_null : MeasureTheory.volume N2 = 0 := by
    have h0 : ∫⁻ c : ℝ, MeasureTheory.volume { y : ℝ | (c, y) ∈ F2 } = 0 := by
      have hprod := MeasureTheory.Measure.prod_apply (μ := MeasureTheory.volume)
        (ν := MeasureTheory.volume) hF2_meas
      rw [← MeasureTheory.Measure.volume_eq_prod, hF2_null] at hprod
      exact hprod.symm
    have hae := (MeasureTheory.lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hF2_meas)).mp h0
    exact MeasureTheory.ae_iff.mp hae
  refine ⟨N1 ∪ N2, MeasureTheory.measure_union_null hN1_null hN2_null, fun c hcN p hBp hgrad => ?_⟩
  rw [mem_closure_iff]
  intro W hW_open hpW
  rcases hgrad with hdθ | hdζ
  · rcases ift_local_chart_x S.B_smooth hdθ with ⟨e, hp_src, he_eq, _, _⟩
    have hp_in : p ∈ W ∩ e.source := ⟨hpW, hp_src⟩
    have himg_open : IsOpen (e '' (W ∩ e.source)) :=
      e.isOpen_image_of_subset_source (hW_open.inter e.open_source) Set.inter_subset_right
    have hmem : (c, p.2) ∈ e '' (W ∩ e.source) :=
      ⟨p, hp_in, by rw [he_eq p hp_src, hBp]⟩
    rcases Metric.isOpen_iff.mp himg_open (c, p.2) hmem with ⟨δ, hδ_pos, hball⟩
    have hI_pos : 0 < MeasureTheory.volume (Set.Ioo (p.2 - δ) (p.2 + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hslice0 : MeasureTheory.volume { y : ℝ | (c, y) ∈ F2 } = 0 := by
      by_contra hne; exact hcN (Or.inr hne)
    have hnot_sub : ¬ (Set.Ioo (p.2 - δ) (p.2 + δ) ⊆ { y : ℝ | (c, y) ∈ F2 }) := fun hsub =>
      (ne_of_gt hI_pos) (MeasureTheory.measure_mono_null hsub hslice0)
    rcases Set.not_subset.mp hnot_sub with ⟨y, hyI, hy_notF2⟩
    have hcy_in : (c, y) ∈ e '' (W ∩ e.source) := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have habs : |y - p.2| < δ := abs_lt.mpr ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
      exact max_lt hδ_pos habs
    rcases hcy_in with ⟨q, ⟨hqW, hq_src⟩, hqe⟩
    have hΦq : Φ2 q = (c, y) := by change (S.B q.1 q.2, q.2) = (c, y); rw [← he_eq q hq_src]; exact hqe
    have hBq : S.B q.1 q.2 = c := congrArg Prod.fst hΦq
    have hq_notE : q ∉ E := fun hqE => hy_notF2 (hF2_sub ⟨q, hqE, hΦq⟩)
    exact ⟨q, hqW, hBq, hq_notE⟩
  · rcases ift_local_chart_y S.B_smooth hdζ with ⟨e, hp_src, he_eq, _, _⟩
    have hp_in : p ∈ W ∩ e.source := ⟨hpW, hp_src⟩
    have himg_open : IsOpen (e '' (W ∩ e.source)) :=
      e.isOpen_image_of_subset_source (hW_open.inter e.open_source) Set.inter_subset_right
    have hmem : (p.1, c) ∈ e '' (W ∩ e.source) :=
      ⟨p, hp_in, by rw [he_eq p hp_src, hBp]⟩
    rcases Metric.isOpen_iff.mp himg_open (p.1, c) hmem with ⟨δ, hδ_pos, hball⟩
    have hI_pos : 0 < MeasureTheory.volume (Set.Ioo (p.1 - δ) (p.1 + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hslice0 : MeasureTheory.volume { x : ℝ | (x, c) ∈ F1 } = 0 := by
      by_contra hne; exact hcN (Or.inl hne)
    have hnot_sub : ¬ (Set.Ioo (p.1 - δ) (p.1 + δ) ⊆ { x : ℝ | (x, c) ∈ F1 }) := fun hsub =>
      (ne_of_gt hI_pos) (MeasureTheory.measure_mono_null hsub hslice0)
    rcases Set.not_subset.mp hnot_sub with ⟨x, hxI, hx_notF1⟩
    have hxc_in : (x, c) ∈ e '' (W ∩ e.source) := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have habs : |x - p.1| < δ := abs_lt.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      exact max_lt habs hδ_pos
    rcases hxc_in with ⟨q, ⟨hqW, hq_src⟩, hqe⟩
    have hΦq : Φ1 q = (x, c) := by change (q.1, S.B q.1 q.2) = (x, c); rw [← he_eq q hq_src]; exact hqe
    have hBq : S.B q.1 q.2 = c := congrArg Prod.snd hΦq
    have hq_notE : q ∉ E := fun hqE => hx_notF1 (hF1_sub ⟨q, hqE, hΦq⟩)
    exact ⟨q, hqW, hBq, hq_notE⟩

/-- Straight-line constancy along a regular level set `B⁻¹(c)` with constant tangent `(a, b) ≠ 0`. -/
private lemma regular_level_contains_line {c a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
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
    rcases hab with ha | hb
    · have hdζq : dζ S.B q.1 q.2 ≠ 0 := by
        intro h0
        have h1 := htan q hBq
        rw [h0, mul_zero, add_zero] at h1
        exact (hreg q hBq).elim (fun h => h ((mul_eq_zero.mp h1).resolve_left ha)) (fun h => h h0)
      rcases ift_local_chart_y S.B_smooth hdζq with ⟨e, hq_src, he_eq, he_dζ, he_symm_fd⟩
      have hq_tgt : (q.1, c) ∈ e.target := by
        have h := e.map_source hq_src; rwa [he_eq q hq_src, hBq] at h
      have hopen : IsOpen { x : ℝ | (x, c) ∈ e.target } :=
        e.open_target.preimage (continuous_id.prodMk continuous_const)
      rcases Metric.isOpen_iff.mp hopen q.1 hq_tgt with ⟨δ, hδ_pos, hball⟩
      set φ : ℝ → ℝ := fun x => (e.symm (x, c)).2
      have hφ_eq : ∀ x ∈ Metric.ball q.1 δ, (e.symm (x, c)).1 = x ∧ S.B x (φ x) = c := by
        intro x hx
        have hxt : (x, c) ∈ e.target := hball hx
        have hri := e.right_inv hxt
        rw [he_eq _ (e.map_target hxt)] at hri
        have h1 : (e.symm (x, c)).1 = x := congrArg Prod.fst hri
        have h2 : S.B (e.symm (x, c)).1 (e.symm (x, c)).2 = c := congrArg Prod.snd hri
        rw [h1] at h2
        exact ⟨h1, h2⟩
      have hφ_deriv : ∀ x ∈ Metric.ball q.1 δ, HasDerivAt φ (b / a) x := by
        intro x hx
        have hxt : (x, c) ∈ e.target := hball hx
        have hpath : HasDerivAt (fun t : ℝ => (t, c)) (1, 0) x :=
          (hasDerivAt_id' x).prodMk (hasDerivAt_const x c)
        have hhd := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := e.symm (x, c))).comp (x, c)
          (he_symm_fd (x, c) hxt)).comp_hasDerivAt x hpath
        refine hhd.congr_deriv ?_
        set qx := e.symm (x, c)
        have hqx_dζ : dζ S.B qx.1 qx.2 ≠ 0 := he_dζ qx (e.map_target hxt)
        have hqx_B : S.B qx.1 qx.2 = c := by
          have h := (hφ_eq x hx).2; dsimp only [φ] at h
          have h1 := (hφ_eq x hx).1
          change S.B (e.symm (x, c)).1 (e.symm (x, c)).2 = c
          rwa [h1]
        have htan_qx := htan qx hqx_B
        change -(dθ S.B qx.1 qx.2 / dζ S.B qx.1 qx.2) * 1 + (dζ S.B qx.1 qx.2)⁻¹ * 0 = b / a
        field_simp [ha, hqx_dζ]
        linarith
      have hφ_lin : ∀ x ∈ Metric.ball q.1 δ, φ x = q.2 + (b / a) * (x - q.1) := by
        intro x hx
        have hseg : Set.uIcc q.1 x ⊆ Metric.ball q.1 δ := by
          intro s hs
          rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
          rcases le_total q.1 x with hle | hle
          · rw [Set.uIcc_of_le hle] at hs
            rw [abs_of_nonneg (by linarith [hs.1])]
            linarith [hs.2, abs_of_nonneg (by linarith : 0 ≤ x - q.1)]
          · rw [Set.uIcc_of_ge hle] at hs
            rw [abs_of_nonpos (by linarith [hs.2])]
            have hx' : q.1 - x < δ := by linarith [abs_of_nonpos (by linarith : x - q.1 ≤ 0)]
            linarith [hs.1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.1) (b := x)
          (fun s hs => hφ_deriv s (hseg hs)) intervalIntegrable_const
        rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
        have hφq : φ q.1 = q.2 := by
          have h := e.left_inv hq_src
          rw [he_eq q hq_src, hBq] at h
          exact congrArg Prod.snd h
        rw [hφq] at hftc; linarith
      refine Metric.mem_nhds_iff.mpr ⟨δ / |a|, div_pos hδ_pos (abs_pos.mpr ha), fun t ht => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hx_in : p₀.1 + t * a ∈ Metric.ball q.1 δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : p₀.1 + t * a - q.1 = (t - t₀) * a := by simp only [q]; ring
        rw [hsub, abs_mul]; exact (lt_div_iff₀ (abs_pos.mpr ha)).mp ht
      have hpt := (hφ_eq (p₀.1 + t * a) hx_in).2
      rw [hφ_lin (p₀.1 + t * a) hx_in] at hpt
      have hy_eq : q.2 + (b / a) * (p₀.1 + t * a - q.1) = p₀.2 + t * b := by
        simp only [q]; field_simp [ha]; ring
      rwa [hy_eq] at hpt
    · have hdθq : dθ S.B q.1 q.2 ≠ 0 := by
        intro h0
        have h1 := htan q hBq
        rw [h0, mul_zero, zero_add] at h1
        exact (hreg q hBq).elim (fun h => h h0) (fun h => h ((mul_eq_zero.mp h1).resolve_left hb))
      rcases ift_local_chart_x S.B_smooth hdθq with ⟨e, hq_src, he_eq, he_dθ, he_symm_fd⟩
      have hq_tgt : (c, q.2) ∈ e.target := by
        have h := e.map_source hq_src; rwa [he_eq q hq_src, hBq] at h
      have hopen : IsOpen { y : ℝ | (c, y) ∈ e.target } :=
        e.open_target.preimage (continuous_const.prodMk continuous_id)
      rcases Metric.isOpen_iff.mp hopen q.2 hq_tgt with ⟨δ, hδ_pos, hball⟩
      set φ : ℝ → ℝ := fun y => (e.symm (c, y)).1
      have hφ_eq : ∀ y ∈ Metric.ball q.2 δ, (e.symm (c, y)).2 = y ∧ S.B (φ y) y = c := by
        intro y hy
        have hyt : (c, y) ∈ e.target := hball hy
        have hri := e.right_inv hyt
        rw [he_eq _ (e.map_target hyt)] at hri
        have h1 : S.B (e.symm (c, y)).1 (e.symm (c, y)).2 = c := congrArg Prod.fst hri
        have h2 : (e.symm (c, y)).2 = y := congrArg Prod.snd hri
        rw [h2] at h1
        exact ⟨h2, h1⟩
      have hφ_deriv : ∀ y ∈ Metric.ball q.2 δ, HasDerivAt φ (a / b) y := by
        intro y hy
        have hyt : (c, y) ∈ e.target := hball hy
        have hpath : HasDerivAt (fun t : ℝ => (c, t)) (0, 1) y :=
          (hasDerivAt_const y c).prodMk (hasDerivAt_id' y)
        have hhd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := e.symm (c, y))).comp (c, y)
          (he_symm_fd (c, y) hyt)).comp_hasDerivAt y hpath
        refine hhd.congr_deriv ?_
        set qy := e.symm (c, y)
        have hqy_dθ : dθ S.B qy.1 qy.2 ≠ 0 := he_dθ qy (e.map_target hyt)
        have hqy_B : S.B qy.1 qy.2 = c := by
          have h := (hφ_eq y hy).2; dsimp only [φ] at h
          have h2 := (hφ_eq y hy).1
          change S.B (e.symm (c, y)).1 (e.symm (c, y)).2 = c
          rwa [h2]
        have htan_qy := htan qy hqy_B
        change (dθ S.B qy.1 qy.2)⁻¹ * 0 + -(dζ S.B qy.1 qy.2 / dθ S.B qy.1 qy.2) * 1 = a / b
        field_simp [hb, hqy_dθ]
        linarith
      have hφ_lin : ∀ y ∈ Metric.ball q.2 δ, φ y = q.1 + (a / b) * (y - q.2) := by
        intro y hy
        have hseg : Set.uIcc q.2 y ⊆ Metric.ball q.2 δ := by
          intro s hs
          rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
          rcases le_total q.2 y with hle | hle
          · rw [Set.uIcc_of_le hle] at hs
            rw [abs_of_nonneg (by linarith [hs.1])]
            linarith [hs.2, abs_of_nonneg (by linarith : 0 ≤ y - q.2)]
          · rw [Set.uIcc_of_ge hle] at hs
            rw [abs_of_nonpos (by linarith [hs.2])]
            have hy' : q.2 - y < δ := by linarith [abs_of_nonpos (by linarith : y - q.2 ≤ 0)]
            linarith [hs.1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q.2) (b := y)
          (fun s hs => hφ_deriv s (hseg hs)) intervalIntegrable_const
        rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
        have hφq : φ q.2 = q.1 := by
          have h := e.left_inv hq_src
          rw [he_eq q hq_src, hBq] at h
          exact congrArg Prod.fst h
        rw [hφq] at hftc; linarith
      refine Metric.mem_nhds_iff.mpr ⟨δ / |b|, div_pos hδ_pos (abs_pos.mpr hb), fun t ht => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hy_in : p₀.2 + t * b ∈ Metric.ball q.2 δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : p₀.2 + t * b - q.2 = (t - t₀) * b := by simp only [q]; ring
        rw [hsub, abs_mul]; exact (lt_div_iff₀ (abs_pos.mpr hb)).mp ht
      have hpt := (hφ_eq (p₀.2 + t * b) hy_in).2
      rw [hφ_lin (p₀.2 + t * b) hy_in] at hpt
      have hx_eq : q.1 + (a / b) * (p₀.2 + t * b - q.2) = p₀.1 + t * a := by
        simp only [q]; field_simp [hb]; ring
      rwa [hx_eq] at hpt
  have hT_ne : T.Nonempty := ⟨0, by simpa [T] using hp₀⟩
  have hT_univ : T = Set.univ := isClopen_iff.mp ⟨hT_closed, hT_open⟩ |>.resolve_left hT_ne.ne_empty
  intro t; have : t ∈ T := hT_univ ▸ Set.mem_univ t; exact this

/-- If `S.B` equals `c` along a single line of irrational slope `α`, then `S.B ≡ c` everywhere. -/
private lemma const_of_irrational_line {p₀ : ℝ × ℝ} {α c : ℝ} (hIrr : Irrational α)
    (hline : ∀ t : ℝ, S.B (p₀.1 + α * t) (p₀.2 + t) = c) :
    ∀ θ ζ : ℝ, S.B θ ζ = c := by
  intro θ ζ
  set x₀ : ℝ := p₀.1 + α * (ζ - p₀.2)
  set G : AddSubgroup ℝ := AddSubgroup.closure {2 * Real.pi * α, 2 * Real.pi}
  have hG_eq : ∀ x ∈ G, S.B (x₀ + x) ζ = c := by
    -- Express every x ∈ G as (n : ℝ) * (2π α) + (m : ℝ) * (2π) by closure_induction:
    have hform : ∀ x ∈ G, ∃ m n : ℤ, x = (n : ℝ) * (2 * Real.pi * α) + (m : ℝ) * (2 * Real.pi) := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact ⟨0, 1, by simp⟩
        · exact ⟨1, 0, by simp⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add x y _ _ hx hy =>
        rcases hx with ⟨m1, n1, rfl⟩; rcases hy with ⟨m2, n2, rfl⟩
        exact ⟨m1 + m2, n1 + n2, by push_cast; ring⟩
      | neg x _ hx =>
        rcases hx with ⟨m1, n1, rfl⟩
        exact ⟨-m1, -n1, by push_cast; ring⟩
    intro x hx
    rcases hform x hx with ⟨m, n, rfl⟩
    have h1 := hline ((ζ - p₀.2) + (n : ℝ) * (2 * Real.pi))
    have hper1 := B_periodic_int S m 0 (p₀.1 + α * (ζ - p₀.2) + (n : ℝ) * (2 * Real.pi * α)) ζ
    rw [Int.cast_zero, zero_mul, add_zero] at hper1
    have hper2 := B_periodic_int S 0 n (p₀.1 + α * (ζ - p₀.2) + (n : ℝ) * (2 * Real.pi * α)) ζ
    rw [Int.cast_zero, zero_mul, add_zero] at hper2
    have harg1 : p₀.1 + α * (ζ - p₀.2) + (n : ℝ) * (2 * Real.pi * α) + (m : ℝ) * (2 * Real.pi) =
        x₀ + ((n : ℝ) * (2 * Real.pi * α) + (m : ℝ) * (2 * Real.pi)) := by simp only [x₀]; ring
    have harg2 : p₀.1 + α * (ζ - p₀.2 + (n : ℝ) * (2 * Real.pi)) =
        p₀.1 + α * (ζ - p₀.2) + (n : ℝ) * (2 * Real.pi * α) := by ring
    have harg3 : p₀.2 + (ζ - p₀.2 + (n : ℝ) * (2 * Real.pi)) = ζ + (n : ℝ) * (2 * Real.pi) := by ring
    rw [← harg1, hper1, ← hper2, ← harg2, ← harg3]
    exact h1
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hG_dense : Dense (G : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have : 2 * Real.pi * α / (2 * Real.pi) = α := by field_simp [h2pi_ne]
    rwa [this]
  have hclosed : IsClosed { x : ℝ | S.B (x₀ + x) ζ = c } :=
    isClosed_eq (S.B_smooth.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const))
      continuous_const
  have huniv : { x : ℝ | S.B (x₀ + x) ζ = c } = Set.univ := by
    rw [← Set.univ_subset_iff, ← hG_dense.closure_eq]
    exact closure_minimal hG_eq hclosed
  have hmem : θ - x₀ ∈ { x : ℝ | S.B (x₀ + x) ζ = c } := huniv ▸ Set.mem_univ _
  have harg : x₀ + (θ - x₀) = θ := by ring
  rw [← harg]
  exact hmem

/-- **Main Theorem of `SardCoarea.lean`:**
Every smooth Boozer surface satisfies `TorusSardCoarea S` unconditionally in Lean! -/
theorem torusSardCoarea_of_boozer : TorusSardCoarea S := by
  refine ⟨fun E hE => ?_⟩
  set CritVals : Set ℝ :=
    (fun p : ℝ × ℝ => S.B p.1 p.2) '' { p : ℝ × ℝ | dθ S.B p.1 p.2 = 0 ∧ dζ S.B p.1 p.2 = 0 }
  have hCV_null : MeasureTheory.volume CritVals = 0 := sard_crit_values_measure_zero S
  rcases fubini_slice_null_sets S hE with ⟨N, hN_null, hN_dense⟩
  set Bad : Set ℝ := CritVals ∪ N
  have hBad_null : MeasureTheory.volume Bad = 0 := MeasureTheory.measure_union_null hCV_null hN_null
  set R : Set ℝ := Set.Ioo S.Bmin S.Bmax \ Bad
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · -- (1) Every c ∈ R lies in (Bmin, Bmax) and is a regular value of B:
    intro c ⟨hcIoo, hcNotBad⟩
    refine ⟨hcIoo.1, hcIoo.2, fun p hBp => ?_⟩
    by_contra hcrit; push Not at hcrit
    exact hcNotBad (Or.inl ⟨p, hcrit, hBp⟩)
  · -- (2) B⁻¹(R) is dense in V_reg = { B < Bmax ∧ ∇B ≠ 0 }:
    intro p hp_lt hp_grad
    rw [mem_closure_iff]
    intro W hW_open hpW
    rcases Metric.isOpen_iff.mp hW_open p hpW with ⟨δ, hδ_pos, hball⟩
    set gx : ℝ := dθ S.B p.1 p.2
    set gy : ℝ := dζ S.B p.1 p.2
    have hgnorm_pos : 0 < gx ^ 2 + gy ^ 2 := by
      rcases hp_grad with h | h <;> positivity
    set γ : ℝ → ℝ := fun t => S.B (p.1 + t * gx) (p.2 + t * gy)
    have hγ_d0 : HasDerivAt γ (gx ^ 2 + gy ^ 2) 0 := by
      have h := hasDerivAt_along_seg S.B_smooth p (gx, gy) 0
      simpa [γ, gx, gy, sq] using h
    -- Since γ'(0) > 0, there exists t₁ > 0 small enough that p + t₁ (gx, gy) ∈ ball p δ and γ(t₁) > γ(0)!
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), γ 0 < γ t := by
      have hlim := hγ_d0.tendsto_slope_zero_right
      have hpos_ev := hlim.eventually (lt_mem_nhds hgnorm_pos)
      filter_upwards [hpos_ev, self_mem_nhdsWithin] with t ht htpos
      have hpos' : 0 < t⁻¹ * (γ t - γ 0) := by simpa [smul_eq_mul] using ht
      have hm := mul_pos htpos hpos'
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul] at hm
      linarith
    have hM : 0 < max |gx| |gy| := by
      rcases hp_grad with h | h
      · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_left _ _)
      · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_right _ _)
    have hsmall : Set.Ioo (0 : ℝ) (δ / max |gx| |gy|) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (div_pos hδ_pos hM)
    rcases (hev.and hsmall).exists with ⟨t₁, hγ_gt, ht1_pos, ht1_lt⟩
    have hγ0_eq : γ 0 = S.B p.1 p.2 := by simp [γ]
    set hi : ℝ := min S.Bmax (γ t₁)
    have hlo_lt_hi : S.B p.1 p.2 < hi := lt_min hp_lt (by linarith [hγ0_eq])
    -- The open interval (B p, hi) ⊆ (Bmin, Bmax) has positive measure, so hits R!
    have hIoo_pos : 0 < MeasureTheory.volume (Set.Ioo (S.B p.1 p.2) hi) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnot_sub : ¬ (Set.Ioo (S.B p.1 p.2) hi ⊆ Bad) := fun hsub =>
      (ne_of_gt hIoo_pos) (MeasureTheory.measure_mono_null hsub hBad_null)
    rcases Set.not_subset.mp hnot_sub with ⟨c, hcIoo, hcNotBad⟩
    have hc_R : c ∈ R := ⟨⟨lt_of_le_of_lt ((Bmin_pos_and_le S).2.1 p.1 p.2) hcIoo.1,
      lt_of_lt_of_le hcIoo.2 (min_le_left _ _)⟩, hcNotBad⟩
    have hγ_cont : ContinuousOn γ (Set.Icc 0 t₁) :=
      (S.B_smooth.continuous.comp
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    have hc_ivt : c ∈ Set.Icc (γ 0) (γ t₁) :=
      ⟨by linarith [hγ0_eq, hcIoo.1], le_trans (le_of_lt hcIoo.2) (min_le_right _ _)⟩
    rcases intermediate_value_Icc (le_of_lt ht1_pos) hγ_cont hc_ivt with ⟨t, ⟨ht0, htt1⟩, hγt⟩
    set q : ℝ × ℝ := (p.1 + t * gx, p.2 + t * gy)
    have hq_ball : q ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |q.1 - p.1| = t * |gx| := by simp only [q, add_sub_cancel_left, abs_mul, abs_of_nonneg ht0]
      have h2 : |q.2 - p.2| = t * |gy| := by simp only [q, add_sub_cancel_left, abs_mul, abs_of_nonneg ht0]
      rw [h1, h2]
      have htm : t * max |gx| |gy| < δ := by
        calc t * max |gx| |gy| ≤ t₁ * max |gx| |gy| := mul_le_mul_of_nonneg_right htt1 (le_of_lt hM)
          _ < (δ / max |gx| |gy|) * max |gx| |gy| := mul_lt_mul_of_pos_right ht1_lt hM
          _ = δ := div_mul_cancel₀ δ (ne_of_gt hM)
      exact max_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0) htm)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0) htm)
    exact ⟨q, hball hq_ball, by show S.B q.1 q.2 ∈ R; rwa [show S.B q.1 q.2 = γ t from rfl, hγt]⟩
  · -- (3) For c ∈ R, B⁻¹(c) \ E is dense in B⁻¹(c):
    intro c ⟨_, hcNotBad⟩ p hBp
    have hreg : dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0 := by
      by_contra hcrit; push Not at hcrit
      exact hcNotBad (Or.inl ⟨p, hcrit, hBp⟩)
    exact hN_dense c (fun hcN => hcNotBad (Or.inr hcN)) p hBp hreg
  · -- (4) Any nonzero constant tangent (a, b) along B⁻¹(c) (c ∈ R) has rational slope:
    intro c ⟨hcIoo, hcNotBad⟩ a b hab htan
    have hreg : ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0 := by
      intro p hBp; by_contra hcrit; push Not at hcrit
      exact hcNotBad (Or.inl ⟨p, hcrit, hBp⟩)
    -- Pick p₀ with B(p₀) = c by IVT between global min and max of B on [0, 2π]²:
    have hex_p0 : ∃ p₀ : ℝ × ℝ, S.B p₀.1 p₀.2 = c := by
      set Kbox : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
      have hKcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
      have hKne : Kbox.Nonempty := ⟨(0, 0), ⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
      rcases hKcomp.exists_isMinOn hKne S.B_smooth.continuous.continuousOn with ⟨pmin, _, hmin⟩
      rcases hKcomp.exists_isMaxOn hKne S.B_smooth.continuous.continuousOn with ⟨pmax, _, hmax⟩
      have hBmin_eq : S.B pmin.1 pmin.2 = S.Bmin := by
        apply le_antisymm _ ((Bmin_pos_and_le S).2.1 _ _)
        unfold BoozerSurface.Bmin
        exact le_csInf ⟨S.B 0 0, (0, 0), rfl⟩ fun y ⟨⟨θ, ζ⟩, hy⟩ => by
          rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
          rw [← hy]; dsimp only; rw [← hqeq]; exact hmin hq
      have hBmax_eq : S.B pmax.1 pmax.2 = S.Bmax := by
        apply le_antisymm ((Bmin_pos_and_le S).2.2 _ _)
        unfold BoozerSurface.Bmax
        exact csSup_le ⟨S.B 0 0, (0, 0), rfl⟩ fun y ⟨⟨θ, ζ⟩, hy⟩ => by
          rcases exists_in_box_B_eq S θ ζ with ⟨q, hq, hqeq⟩
          rw [← hy]; dsimp only; rw [← hqeq]; exact hmax hq
      set γline : ℝ → ℝ := fun t =>
        S.B ((1 - t) * pmin.1 + t * pmax.1) ((1 - t) * pmin.2 + t * pmax.2)
      have hγ_cont : ContinuousOn γline (Set.Icc 0 1) :=
        (S.B_smooth.continuous.comp
          ((((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)).prodMk
           (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)))).continuousOn
      have hc_mem : c ∈ Set.Icc (γline 0) (γline 1) := by
        simp only [γline, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, hBmin_eq, hBmax_eq]
        exact ⟨le_of_lt hcIoo.1, le_of_lt hcIoo.2⟩
      rcases intermediate_value_Icc zero_le_one hγ_cont hc_mem with ⟨t, _, ht⟩
      exact ⟨((1 - t) * pmin.1 + t * pmax.1, (1 - t) * pmin.2 + t * pmax.2), ht⟩
    rcases hex_p0 with ⟨p₀, hp₀⟩
    have hline := regular_level_contains_line S hab hreg htan hp₀
    by_cases hb : b = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hb]⟩
    · set α : ℝ := a / b
      have hline' : ∀ t : ℝ, S.B (p₀.1 + α * t) (p₀.2 + t) = c := fun t => by
        have h := hline (t / b)
        have h1 : t / b * a = α * t := by simp only [α]; field_simp [hb]
        have h2 : t / b * b = t := by field_simp [hb]
        rwa [h1, h2] at h
      have hrat : ¬ Irrational α := by
        intro hIrr
        have hconst := const_of_irrational_line S hIrr hline'
        have hBmax_le : S.Bmax ≤ c := by
          unfold BoozerSurface.Bmax
          exact csSup_le ⟨S.B 0 0, (0, 0), rfl⟩ fun y ⟨⟨θ, ζ⟩, hy⟩ => by rw [← hy]; dsimp only; rw [hconst θ ζ]
        linarith [hcIoo.2]
      rw [Irrational, not_not] at hrat
      rcases hrat with ⟨q, hq⟩
      set M : ℤ := (q.den : ℤ)
      set N : ℤ := -q.num
      have hM_ne : M ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
      have hMR_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
      have hα_eq : a / b = (q.num : ℝ) / (q.den : ℝ) := by
        change α = _; rw [← hq, Rat.cast_def]
      refine ⟨M, N, Or.inl hM_ne, ?_⟩
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      field_simp [hb, hden_ne] at hα_eq
      simp only [M, N, Int.cast_natCast, Int.cast_neg]
      linarith

end Sard2D

end NeoclassicalLaws
