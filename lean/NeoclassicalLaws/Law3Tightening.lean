-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.L2Bridge
public import NeoclassicalLaws.Law3
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Exact Strict-Tightening `iff` Criterion for Theorem 5.1(i) (Law 3)

Proves the exact Hilbert-space projection characterization of strict tightening in
Theorem 5.1(i):
  `law3ContourInf S < law3TwoTermInf S ↔`
  the unique `L²(κ_2(ξ_t)(b·∇B)² dμ_ψ)`-orthogonal projection `hStar` of `γ / (b·∇B)`
  onto `law3ContourSubspace S` is not a constant multiple of `B⁻²` (`law3WeightMeasure S`-a.e.).
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace NeoclassicalLaws

section Law3Tightening

variable (S : BoozerSurface)

private lemma law3Weight_nonneg (p : ℝ × ℝ) :
    0 ≤ kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2 :=
  mul_nonneg (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2) (sq_nonneg _)

private lemma continuous_law3Weight :
    Continuous (fun p : ℝ × ℝ => kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2) :=
  (continuous_kappa2_xi_t S).mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.pow 2)

private lemma ae_mem_torusBox_fsaMeasure :
    ∀ᵐ p ∂(fsaMeasure S), p ∈ torusBox := by
  unfold fsaMeasure
  have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
  rw [MeasureTheory.ae_withDensity_iff hw_meas]
  exact (MeasureTheory.ae_restrict_mem torusBox_measurableSet).mono fun p hp _ => hp

private lemma law3WeightMeasure_isFiniteMeasure :
    MeasureTheory.IsFiniteMeasure (law3WeightMeasure S) := by
  have : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := fsaMeasure_isFiniteMeasure S
  rw [MeasureTheory.isFiniteMeasure_iff]
  unfold law3WeightMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn (continuous_law3Weight S).continuousOn with ⟨M, hM⟩
  have hle : ∀ᵐ p ∂(fsaMeasure S),
      ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2) ≤ ENNReal.ofReal M := by
    exact (ae_mem_torusBox_fsaMeasure S).mono fun p hp => ENNReal.ofReal_le_ofReal <| by
      have h := hM p (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self hp)
      rwa [Real.norm_eq_abs, abs_of_nonneg (law3Weight_nonneg S p)] at h
  calc ∫⁻ p, ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2)
        ∂(fsaMeasure S)
      ≤ ∫⁻ _, ENNReal.ofReal M ∂(fsaMeasure S) := MeasureTheory.lintegral_mono_ae hle
    _ = ENNReal.ofReal M * fsaMeasure S Set.univ := MeasureTheory.lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (MeasureTheory.measure_lt_top _ _)

private lemma continuous_gamma : Continuous (fun p : ℝ × ℝ => S.gamma p.1 p.2) := by
  unfold BoozerSurface.gamma
  exact ((continuous_const.mul (isSmooth2D_dθ S.B_smooth).continuous).sub
    (continuous_const.mul (isSmooth2D_dζ S.B_smooth).continuous)).div
    (continuous_const.mul S.B_smooth.continuous)
    (fun p => mul_ne_zero (ne_of_gt S.C_B_pos) (ne_of_gt (S.B_pos p.1 p.2)))

private lemma law3TargetL2_spec :
    (law3TargetL2 S : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S]
      fun p : ℝ × ℝ =>
        if S.parDeriv S.B p.1 p.2 = 0 then 0 else S.gamma p.1 p.2 / S.parDeriv S.B p.1 p.2 := by
  have : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := fsaMeasure_isFiniteMeasure S
  set g : ℝ × ℝ → ℝ := fun p =>
    if S.parDeriv S.B p.1 p.2 = 0 then 0 else S.gamma p.1 p.2 / S.parDeriv S.B p.1 p.2
  have hg_meas : Measurable g :=
    Measurable.ite (isClosed_eq (isSmooth2D_parDeriv S S.B_smooth).continuous continuous_const).measurableSet
      measurable_const ((continuous_gamma S).measurable.div (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable)
  have hg_L2 : MeasureTheory.MemLp g 2 (law3WeightMeasure S) := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    refine ⟨(hg_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    have hw_meas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp (continuous_law3Weight S)).measurable
    have hg2_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp (hg_meas.pow_const 2)
    unfold law3WeightMeasure
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable hg2_meas.aemeasurable]
    have hbound : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2) * ENNReal.ofReal (g p ^ 2) ≤
        ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2) := by
      intro p
      rw [← ENNReal.ofReal_mul (law3Weight_nonneg S p)]
      apply ENNReal.ofReal_le_ofReal
      simp only [g]
      split_ifs with h0
      · simp [h0]; exact mul_nonneg (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2) (sq_nonneg _)
      · have : kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2 * (S.gamma p.1 p.2 / S.parDeriv S.B p.1 p.2) ^ 2 =
            kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2 := by field_simp [h0]
        exact le_of_eq this
    have hfin : ∫⁻ p, ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2) ∂(fsaMeasure S) < ⊤ := by
      have hint := (memLp_of_continuous S (f := fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
        ((continuous_kappa2_xi_t S).mul ((continuous_gamma S).pow 2))).integrable one_le_two
      have h := hint.2
      rwa [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p : ℝ × ℝ =>
        mul_nonneg (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2) (sq_nonneg _))] at h
    exact lt_of_le_of_lt (MeasureTheory.lintegral_mono hbound) hfin
  have hex : ∃ x : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S), (x : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S] g :=
    ⟨hg_L2.toLp g, hg_L2.coeFn_toLp⟩
  unfold law3TargetL2
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd hex h

/-- Exact `L²(dν_w)` decomposition `J[h] = C_0 + ‖g - h(B)‖²` for every bounded measurable `h`. -/
private lemma law3_J_decomp {h : ℝ → ℝ} {M : ℝ} (hh : Measurable h) (hbdd : ∀ b, |h b| ≤ M)
    (f : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S))
    (hf : (f : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S] fun p => h (S.B p.1 p.2)) :
    S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) =
      (∫ p in { q : ℝ × ℝ | S.parDeriv S.B q.1 q.2 = 0 },
        kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2 ∂(fsaMeasure S)) +
      ‖law3TargetL2 S - f‖ ^ 2 := by
  have : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := fsaMeasure_isFiniteMeasure S
  have : MeasureTheory.IsFiniteMeasure (law3WeightMeasure S) := law3WeightMeasure_isFiniteMeasure S
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set E0 : Set (ℝ × ℝ) := { q : ℝ × ℝ | S.parDeriv S.B q.1 q.2 = 0 }
  have hE0_meas : MeasurableSet E0 :=
    (isClosed_eq (isSmooth2D_parDeriv S S.B_smooth).continuous continuous_const).measurableSet
  -- 1. Express S.fsa (...) as ∫ p, ... ∂(fsaMeasure S) (bounded measurable on torusBox!)
  set F : ℝ × ℝ → ℝ := fun p =>
    kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2) ^ 2
  have hF_meas : Measurable F :=
    (continuous_kappa2_xi_t S).measurable.mul
      (((continuous_gamma S).measurable.sub
        ((hh.comp S.B_smooth.continuous.measurable).mul (isSmooth2D_parDeriv S S.B_smooth).continuous.measurable)).pow_const 2)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn (continuous_kappa2_xi_t S).continuousOn with ⟨K1, hK1⟩
  rcases hcomp.exists_bound_of_continuousOn (continuous_gamma S).continuousOn with ⟨K2, hK2⟩
  rcases hcomp.exists_bound_of_continuousOn (isSmooth2D_parDeriv S S.B_smooth).continuous.continuousOn with ⟨K3, hK3⟩
  have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hbdd 0)
  have hK1nn : 0 ≤ K1 := le_trans (norm_nonneg _) (hK1 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
  have hK2nn : 0 ≤ K2 := le_trans (norm_nonneg _) (hK2 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
  have hK3nn : 0 ≤ K3 := le_trans (norm_nonneg _) (hK3 (0, 0) ⟨⟨le_rfl, h2pi⟩, ⟨le_rfl, h2pi⟩⟩)
  have hF_bdd_box : ∀ p ∈ torusBox, ‖F p‖ ≤ K1 * (K2 + M * K3) ^ 2 := by
    intro p hp
    have hq := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self hp
    have h1 : kappa2 (S.xi_t p.1 p.2) ≤ K1 := by
      have := hK1 p hq; rwa [Real.norm_eq_abs, abs_of_nonneg (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2)] at this
    have h2 : |S.gamma p.1 p.2| ≤ K2 := by simpa [Real.norm_eq_abs] using hK2 p hq
    have h3 : |S.parDeriv S.B p.1 p.2| ≤ K3 := by simpa [Real.norm_eq_abs] using hK3 p hq
    have h4 : |S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2| ≤ K2 + M * K3 := by
      calc |S.gamma p.1 p.2 - h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2|
          ≤ |S.gamma p.1 p.2| + |h (S.B p.1 p.2)| * |S.parDeriv S.B p.1 p.2| := by
            simpa [abs_mul] using abs_sub (S.gamma p.1 p.2) (h (S.B p.1 p.2) * S.parDeriv S.B p.1 p.2)
        _ ≤ K2 + M * K3 := by gcongr; exact hbdd _
    have hFnn : 0 ≤ F p := mul_nonneg (kappa2_nonneg (xi_t_bounds S p.1 p.2).1 (xi_t_bounds S p.1 p.2).2) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hFnn]
    exact mul_le_mul h1 (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2) (sq_nonneg _) hK1nn
  have hF_int_fsa : MeasureTheory.Integrable F (fsaMeasure S) :=
    MeasureTheory.Integrable.of_bound hF_meas.aestronglyMeasurable (K1 * (K2 + M * K3) ^ 2)
      ((ae_mem_torusBox_fsaMeasure S).mono hF_bdd_box)
  have hfsa_eq : S.fsa (fun θ ζ => F (θ, ζ)) = ∫ p, F p ∂(fsaMeasure S) := by
    have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
    have hw_lt : ∀ᵐ p ∂(MeasureTheory.volume.restrict torusBox),
        ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)) < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    unfold fsaMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
    have hrew : (fun p : ℝ × ℝ => (ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))).toReal • F p) =
        fun p => S.Z⁻¹ * (F p / (S.B p.1 p.2) ^ 2) := by
      ext p
      have hnn : 0 ≤ 1 / (S.Z * (S.B p.1 p.2) ^ 2) := by have := Z_pos S; have := S.B_pos p.1 p.2; positivity
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    unfold BoozerSurface.fsa torusIntegral
    congr 1
    have hprod : MeasureTheory.volume.restrict torusBox =
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
      unfold torusBox; rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_restrict]
    have htorus_fin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict torusBox) := by
      refine ⟨?_⟩
      unfold torusBox
      rw [MeasureTheory.Measure.restrict_apply_univ, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.prod_prod, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hint_box : MeasureTheory.Integrable (fun p : ℝ × ℝ => F p / (S.B p.1 p.2) ^ 2)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [← hprod]
      have hBmin := Bmin_pos_and_le S
      refine MeasureTheory.Integrable.of_bound
        (hF_meas.div (S.B_smooth.continuous.pow 2).measurable).aestronglyMeasurable
        (K1 * (K2 + M * K3) ^ 2 / S.Bmin ^ 2) ?_
      refine (MeasureTheory.ae_restrict_mem torusBox_measurableSet).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (S.B_pos p.1 p.2) 2)]
      have hF1 : |F p| ≤ K1 * (K2 + M * K3) ^ 2 := by simpa [Real.norm_eq_abs] using hF_bdd_box p hp
      have hB2 : S.Bmin ^ 2 ≤ (S.B p.1 p.2) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hBmin.1) (hBmin.2.1 p.1 p.2) 2
      exact div_le_div₀ (by positivity) hF1 (pow_pos hBmin.1 2) hB2
    rw [hprod, MeasureTheory.integral_prod _ hint_box]
    simp_rw [← intervalIntegral.integral_of_le h2pi]
  -- 2. Split ∫ F ∂(fsaMeasure S) = ∫_{E0} F + ∫_{E0ᶜ} F:
  have hsplit : ∫ p, F p ∂(fsaMeasure S) =
      (∫ p in E0, F p ∂(fsaMeasure S)) + (∫ p in E0ᶜ, F p ∂(fsaMeasure S)) :=
    (MeasureTheory.integral_add_compl hE0_meas hF_int_fsa).symm
  have hE0_eq : ∫ p in E0, F p ∂(fsaMeasure S) =
      ∫ p in E0, kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2 ∂(fsaMeasure S) := by
    refine MeasureTheory.setIntegral_congr_fun hE0_meas fun p hp => ?_
    have h0 : S.parDeriv S.B p.1 p.2 = 0 := hp
    simp [F, h0]
  -- 3. Identify ‖law3TargetL2 S - f‖² = ∫_{E0ᶜ} F ∂(fsaMeasure S)!
  have hnorm_eq : ‖law3TargetL2 S - f‖ ^ 2 = ∫ p in E0ᶜ, F p ∂(fsaMeasure S) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hsub_ae := MeasureTheory.Lp.coeFn_sub (law3TargetL2 S) f
    have htg := law3TargetL2_spec S
    have hcongr : ∫ p, inner ℝ (((law3TargetL2 S - f : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S)) : ℝ × ℝ → ℝ) p)
        (((law3TargetL2 S - f : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S)) : ℝ × ℝ → ℝ) p)
        ∂(law3WeightMeasure S) =
        ∫ p, ((if S.parDeriv S.B p.1 p.2 = 0 then 0 else S.gamma p.1 p.2 / S.parDeriv S.B p.1 p.2) -
          h (S.B p.1 p.2)) ^ 2 ∂(law3WeightMeasure S) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hsub_ae, htg, hf] with p hsp htp hfp
      rw [hsp, Pi.sub_apply, htp, hfp, RCLike.inner_apply, conj_trivial, sq]
    rw [hcongr]
    have hw_meas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp (continuous_law3Weight S)).measurable
    have hw_lt : ∀ᵐ p ∂(fsaMeasure S),
        ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2) < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    unfold law3WeightMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
    rw [← MeasureTheory.integral_indicator hE0_meas.compl]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (law3Weight_nonneg S p), smul_eq_mul]
    by_cases h0 : S.parDeriv S.B p.1 p.2 = 0
    · have hp_not : p ∉ E0ᶜ := fun hc => hc h0
      simp [h0, Set.indicator_of_notMem hp_not]
    · have hp_in : p ∈ E0ᶜ := h0
      simp only [Set.indicator_of_mem hp_in, h0, ↓reduceIte, F]
      field_simp [h0]
  rw [hfsa_eq, hsplit, hE0_eq, hnorm_eq]

/-- **Theorem 5.1(i) — Exact Strict-Tightening `iff` Criterion:**
`law3ContourInf S < law3TwoTermInf S` holds if and only if the unique `L²(dν_w)`-minimizer
`hStar := (law3ContourSubspace S).starProjection (law3TargetL2 S)` is not a constant multiple
of `B⁻²` (`law3WeightMeasure S`-a.e.). -/
theorem law3_strict_tightening_iff :
    letI : CompleteSpace (law3ContourSubspace S) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    letI : (law3ContourSubspace S).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace (law3ContourSubspace S)
    let hStar : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S) :=
      (law3ContourSubspace S).starProjection (law3TargetL2 S)
    law3ContourInf S < law3TwoTermInf S ↔
      ¬ (∃ c : ℝ, (hStar : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S]
          fun p : ℝ × ℝ => c * (S.B p.1 p.2)⁻¹ ^ 2) := by
  classical
  have : MeasureTheory.IsFiniteMeasure (law3WeightMeasure S) := law3WeightMeasure_isFiniteMeasure S
  have : CompleteSpace (law3ContourSubspace S) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : (law3ContourSubspace S).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (law3ContourSubspace S)
  intro hStar
  set C0 : ℝ := ∫ p in { q : ℝ × ℝ | S.parDeriv S.B q.1 q.2 = 0 },
    kappa2 (S.xi_t p.1 p.2) * (S.gamma p.1 p.2) ^ 2 ∂(fsaMeasure S)
  -- Helper: any bounded measurable h gives an element mkB h ∈ law3ContourSubspace S
  have mkB : ∀ (h : ℝ → ℝ) (M : ℝ), Measurable h → (∀ b, |h b| ≤ M) →
      ∃ f : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S),
        f ∈ law3ContourSubspace S ∧
        (f : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S] fun p => h (S.B p.1 p.2) := by
    intro h M hh hb
    have hL2 : MeasureTheory.MemLp (fun p : ℝ × ℝ => h (S.B p.1 p.2)) 2 (law3WeightMeasure S) :=
      MeasureTheory.MemLp.of_bound (hh.comp S.B_smooth.continuous.measurable).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
    refine ⟨hL2.toLp _, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, M, hh, hb, hL2.coeFn_toLp⟩),
      hL2.coeFn_toLp⟩
  -- Bounded measurable gauges form a submodule (closed under 0, +, smul), hence dense in law3ContourSubspace S!
  set G0 : Set (MeasureTheory.Lp ℝ 2 (law3WeightMeasure S)) :=
    { f | ∃ (h : ℝ → ℝ) (M : ℝ), Measurable h ∧ (∀ b, |h b| ≤ M) ∧
        (f : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S] fun p => h (S.B p.1 p.2) }
  have hspan_eq : (Submodule.span ℝ G0 : Set (MeasureTheory.Lp ℝ 2 (law3WeightMeasure S))) ⊆ G0 := by
    intro f hf
    refine Submodule.span_induction (fun x hx => hx)
      ⟨fun _ => 0, 0, measurable_const, fun _ => by simp, MeasureTheory.Lp.coeFn_zero _ _ _⟩
      (fun x y _ _ ⟨h1, M1, hm1, hb1, he1⟩ ⟨h2, M2, hm2, hb2, he2⟩ =>
        ⟨fun b => h1 b + h2 b, M1 + M2, hm1.add hm2,
          fun b => le_trans (abs_add_le _ _) (add_le_add (hb1 b) (hb2 b)),
          by filter_upwards [MeasureTheory.Lp.coeFn_add x y, he1, he2] with p hp h1p h2p
             rw [hp, Pi.add_apply, h1p, h2p]⟩)
      (fun c x _ ⟨h1, M1, hm1, hb1, he1⟩ =>
        ⟨fun b => c * h1 b, |c| * M1, measurable_const.mul hm1,
          fun b => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb1 b) (abs_nonneg c),
          by filter_upwards [MeasureTheory.Lp.coeFn_smul c x, he1] with p hp h1p
             rw [hp, Pi.smul_apply, smul_eq_mul, h1p]⟩) hf
  -- 1. Prove law3ContourInf S = C0 + ‖law3TargetL2 S - hStar‖²!
  have hContour_eq : law3ContourInf S = C0 + ‖law3TargetL2 S - hStar‖ ^ 2 := by
    apply le_antisymm
    · -- For every ε > 0, pick f ∈ G0 close to hStar to get law3ContourInf S ≤ C0 + ‖g - f‖² ≤ C0 + ‖g - hStar‖² + ε!
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hhStar_cl : hStar ∈ closure G0 := by
        have hmem : hStar ∈ (law3ContourSubspace S : Set _) := Submodule.starProjection_apply_mem _ _
        unfold law3ContourSubspace at hmem
        rw [Submodule.topologicalClosure_coe] at hmem
        exact closure_mono hspan_eq hmem
      set δ : ℝ := min 1 (ε / (2 * ‖law3TargetL2 S - hStar‖ + 2))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
      rcases Metric.mem_closure_iff.mp hhStar_cl δ hδ_pos with ⟨f, ⟨h, M, hh, hb, hf_ae⟩, hdist⟩
      have hle_inf : law3ContourInf S ≤ C0 + ‖law3TargetL2 S - f‖ ^ 2 := by
        rw [← law3_J_decomp S hh hb f hf_ae]
        unfold law3ContourInf
        exact csInf_le ⟨0, by rintro _ ⟨h', M', _, _, rfl⟩; exact fsa_nonneg S (fun θ ζ =>
          mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))⟩
          ⟨h, M, hh, hb, rfl⟩
      have hnorm_diff : ‖law3TargetL2 S - f‖ ≤ ‖law3TargetL2 S - hStar‖ + δ := by
        have htri : ‖law3TargetL2 S - f‖ ≤ ‖law3TargetL2 S - hStar‖ + ‖hStar - f‖ := by
          have : law3TargetL2 S - f = (law3TargetL2 S - hStar) + (hStar - f) := by abel
          rw [this]; exact norm_add_le _ _
        rw [dist_eq_norm] at hdist
        linarith
      have hsq_le : ‖law3TargetL2 S - f‖ ^ 2 ≤ ‖law3TargetL2 S - hStar‖ ^ 2 + ε := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hδ2 : δ * (2 * ‖law3TargetL2 S - hStar‖ + 2) ≤ ε := by
          have h := min_le_right 1 (ε / (2 * ‖law3TargetL2 S - hStar‖ + 2))
          exact (le_div_iff₀ (by positivity : 0 < 2 * ‖law3TargetL2 S - hStar‖ + 2)).mp h
        nlinarith [sq_nonneg δ]
      linarith
    · -- Lower bound: every f ∈ G0 lies in law3ContourSubspace S, so ‖g - hStar‖² ≤ ‖g - f‖²!
      unfold law3ContourInf
      refine le_csInf ⟨_, fun _ => 0, 0, measurable_const, fun _ => by simp, rfl⟩ ?_
      rintro _ ⟨h, M, hh, hb, rfl⟩
      rcases mkB h M hh hb with ⟨f, hf_mem, hf_ae⟩
      rw [law3_J_decomp S hh hb f hf_ae]
      have horth_f : ⟪law3TargetL2 S - hStar, hStar - f⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hf_mem)
          (Submodule.sub_starProjection_mem_orthogonal (law3TargetL2 S))
      have hsplit_f : law3TargetL2 S - f = (law3TargetL2 S - hStar) + (hStar - f) := by abel
      have hpyth_f : ‖law3TargetL2 S - f‖ ^ 2 = ‖law3TargetL2 S - hStar‖ ^ 2 + ‖hStar - f‖ ^ 2 := by
        conv_lhs => rw [hsplit_f]
        rw [norm_add_sq_real, horth_f]; ring
      linarith [sq_nonneg ‖hStar - f‖]
  -- 2. Construct basis vector b0 := (p ↦ B⁻²) ∈ law3ContourSubspace S and characterize law3TwoTermInf S!
  have hBmin := Bmin_pos_and_le S
  set hInv : ℝ → ℝ := fun b => if S.Bmin ≤ b then b⁻¹ ^ 2 else 0
  have hhInv_meas : Measurable hInv :=
    Measurable.ite measurableSet_Ici (measurable_id.inv.pow_const 2) measurable_const
  have hhInv_bdd : ∀ b, |hInv b| ≤ S.Bmin⁻¹ ^ 2 := fun b => by
    simp only [hInv]
    split_ifs with hb
    · rw [abs_of_nonneg (sq_nonneg _), inv_pow, inv_pow]
      exact inv_anti₀ (pow_pos hBmin.1 2) (pow_le_pow_left₀ (le_of_lt hBmin.1) hb 2)
    · rw [abs_zero]; positivity
  rcases mkB hInv (S.Bmin⁻¹ ^ 2) hhInv_meas hhInv_bdd with ⟨b0, hb0_mem, hb0_ae⟩
  have hb0_eq : (b0 : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S] fun p => (S.B p.1 p.2)⁻¹ ^ 2 := by
    filter_upwards [hb0_ae] with p hp
    simp only [hp, hInv, hBmin.2.1 p.1 p.2, ↓reduceIte]
  -- Evaluate law3TwoTermInf S = C0 + inf_{c : ℝ} ‖g - c • b0‖²!
  have hTwoTerm_eval : ∀ c : ℝ,
      S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ + c * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) =
      C0 + ‖law3TargetL2 S - (-c) • b0‖ ^ 2 := by
    intro c
    have hh_meas : Measurable (fun b => (-c) * hInv b) := measurable_const.mul hhInv_meas
    have hh_bdd : ∀ b, |(-c) * hInv b| ≤ |c| * S.Bmin⁻¹ ^ 2 := fun b => by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hhInv_bdd b) (abs_nonneg c)
    have hsm_ae : (((-c) • b0 : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S)) : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S]
        fun p => (-c) * hInv (S.B p.1 p.2) := by
      filter_upwards [MeasureTheory.Lp.coeFn_smul (-c) b0, hb0_ae] with p hp hbp
      rw [hp, Pi.smul_apply, smul_eq_mul, hbp]
    have hdec := law3_J_decomp S hh_meas hh_bdd ((-c) • b0) hsm_ae
    rw [← hdec]
    congr 1; ext θ ζ
    simp only [hInv, hBmin.2.1 θ ζ, ↓reduceIte, inv_pow]
    ring
  -- Pythagoras: for every c : ℝ, ‖g - c • b0‖² = ‖g - hStar‖² + ‖hStar - c • b0‖²!
  have hpyth : ∀ c : ℝ,
      ‖law3TargetL2 S - c • b0‖ ^ 2 = ‖law3TargetL2 S - hStar‖ ^ 2 + ‖hStar - c • b0‖ ^ 2 := by
    intro c
    have horth : ⟪law3TargetL2 S - hStar, hStar - c • b0⟫_ℝ = 0 := by
      have h1 : law3TargetL2 S - hStar ∈ (law3ContourSubspace S)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (law3TargetL2 S)
      have h2 : hStar - c • b0 ∈ law3ContourSubspace S :=
        Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (Submodule.smul_mem _ c hb0_mem)
      exact Submodule.inner_left_of_mem_orthogonal h2 h1
    have hsplit : law3TargetL2 S - c • b0 = (law3TargetL2 S - hStar) + (hStar - c • b0) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]; ring
  -- Conclude equivalence!
  constructor
  · rintro hlt ⟨c, hc_ae⟩
    have hhStar_eq : hStar = c • b0 := by
      apply MeasureTheory.Lp.ext
      filter_upwards [hc_ae, MeasureTheory.Lp.coeFn_smul c b0, hb0_eq] with p h1 h2 h3
      simp [h1, h2, h3]
    have hle : law3TwoTermInf S ≤ law3ContourInf S := by
      unfold law3TwoTermInf
      refine csInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact fsa_nonneg S (fun θ ζ =>
        mul_nonneg (kappa2_nonneg (xi_t_bounds S θ ζ).1 (xi_t_bounds S θ ζ).2) (sq_nonneg _))⟩ ?_
      refine ⟨-c, ?_⟩
      rw [hTwoTerm_eval (-c), neg_neg, hpyth c, ← hhStar_eq, sub_self, norm_zero, zero_pow two_ne_zero,
        add_zero, ← hContour_eq]
    linarith
  · intro hnot
    -- Minimize ‖hStar - c • b0‖² over c ∈ ℝ: minimum is achieved at cOpt = ⟪hStar, b0⟫ / ‖b0‖² (or 0 if b0 = 0),
    -- and is STRICTLY POSITIVE because hStar ≠ cOpt • b0!
    set cOpt : ℝ := if b0 = 0 then 0 else ⟪hStar, b0⟫_ℝ / ‖b0‖ ^ 2
    have hdist_pos : 0 < ‖hStar - cOpt • b0‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => hnot ⟨cOpt, ?_⟩)
      have heq : hStar = cOpt • b0 := sub_eq_zero.mp h0
      rw [heq]
      filter_upwards [MeasureTheory.Lp.coeFn_smul cOpt b0, hb0_eq] with p hp hbp
      rw [hp, Pi.smul_apply, smul_eq_mul, hbp]
    have hmin_c : ∀ c : ℝ, ‖hStar - cOpt • b0‖ ^ 2 ≤ ‖hStar - c • b0‖ ^ 2 := by
      intro c
      by_cases hb00 : b0 = 0
      · simp [cOpt, hb00]
      · simp only [cOpt, hb00, ↓reduceIte]
        have hpos : 0 < ‖b0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb00)
        rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        have hdiff : (‖hStar‖ ^ 2 - 2 * (c * ⟪hStar, b0⟫_ℝ) + c ^ 2 * ‖b0‖ ^ 2) -
            (‖hStar‖ ^ 2 - 2 * (⟪hStar, b0⟫_ℝ / ‖b0‖ ^ 2 * ⟪hStar, b0⟫_ℝ) +
              (⟪hStar, b0⟫_ℝ / ‖b0‖ ^ 2) ^ 2 * ‖b0‖ ^ 2) =
            ‖b0‖ ^ 2 * (c - ⟪hStar, b0⟫_ℝ / ‖b0‖ ^ 2) ^ 2 := by
          field_simp [ne_of_gt hpos]; ring
        have hnn : 0 ≤ ‖b0‖ ^ 2 * (c - ⟪hStar, b0⟫_ℝ / ‖b0‖ ^ 2) ^ 2 := by positivity
        linarith
    have hge : law3ContourInf S + ‖hStar - cOpt • b0‖ ^ 2 ≤ law3TwoTermInf S := by
      unfold law3TwoTermInf
      refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨c, rfl⟩
      rw [hTwoTerm_eval c, hpyth (-c), hContour_eq]
      linarith [hmin_c (-c)]
    linarith

end Law3Tightening

end NeoclassicalLaws
