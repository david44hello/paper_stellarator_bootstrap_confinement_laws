-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
public import NeoclassicalLaws.WellPosed
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Concrete `L²(Σ_ψ)` / `PhaseSpace` / `V_+` Legendre Calculus Bridge

Connects the concrete flux-surface measure `fsaMeasure S`, spatial Hilbert space `L2Sigma S`,
Legendre phase space `PhaseSpace S`, and closed graph space `V_plus S` to the smooth Boozer
torus calculus of `BoozerCalculus.lean`:
1. `fsaMeasure_isFiniteMeasure`, `fsaMeasure_integral_eq`, `memLp_of_continuous`,
   `toL2_coeFn_of_continuous`, `toL2_inner_eq_fsa`, `toL2_norm_sq_eq_fsa`, `fsa_sq_eq_zero_iff`.
2. `singleMode` inner-product and norm identities (`lp.inner_single_left`, orthogonality across `ℓ`).
3. Parallel-derivative integration by parts `fsa_BdotGrad_eq_zero`, `fsa_parDeriv_ibp`.
4. Explicit smooth `V_plus S` elements `mkVPlusP0` (`φ P_0`) and `mkVPlusP2` (`α P_2`) with
   exact norms `‖C(α P_2)‖² = (3/5) ⟨α²⟩_ψ`, `‖T(α P_2)‖² = M_2(α)`, and exact pairings with
   `sigma3L2` and `r0P2ScaledL2`.
5. Universal closed-graph identities on ALL `u ∈ V_plus S`:
   - `inner_sigma3_T_op`: `⟪σ_3, T u⟫ = -⟪(b·∇B / √15) P̂_2, C u⟫`
   - `parDeriv_B_mul_eq_zero_of_kerT_P2`: when `T u = 0` and `C u = (√(3/5) α) P̂_2`, `b·∇(B α) ≡ 0`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace NeoclassicalLaws

section L2Bridge

variable (S : BoozerSurface)

/-! ## 1. Finite Measure `fsaMeasure S` and `toL2` Integration Bridge -/

lemma volume_torusBox_lt_top : MeasureTheory.volume torusBox < ⊤ := by
  unfold torusBox
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma fsaMeasure_isFiniteMeasure : MeasureTheory.IsFiniteMeasure (fsaMeasure S) := by
  rw [MeasureTheory.isFiniteMeasure_iff]
  unfold fsaMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
  have hBmin := Bmin_pos_and_le S
  have hZpos := Z_pos S
  set C : ℝ := 1 / (S.Z * S.Bmin ^ 2)
  have hle : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)) ≤ ENNReal.ofReal C := by
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply one_div_le_one_div_of_le (mul_pos hZpos (pow_pos hBmin.1 2))
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hZpos)
    exact sq_le_sq' (by linarith [hBmin.1, hBmin.2.1 p.1 p.2]) (hBmin.2.1 p.1 p.2)
  calc ∫⁻ p in Set.univ, ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))
        ∂(MeasureTheory.volume.restrict torusBox)
      ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal C ∂(MeasureTheory.volume.restrict torusBox) :=
        MeasureTheory.lintegral_mono hle
    _ = ENNReal.ofReal C * MeasureTheory.volume torusBox := by
        simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_torusBox_lt_top

attribute [local instance] fsaMeasure_isFiniteMeasure

lemma torusBox_measurableSet : MeasurableSet torusBox :=
  measurableSet_Ioc.prod measurableSet_Ioc

lemma continuous_fsa_weight :
    Continuous (fun p : ℝ × ℝ => 1 / (S.Z * (S.B p.1 p.2) ^ 2)) := by
  exact continuous_const.div
    (continuous_const.mul ((S.B_smooth.continuous).pow 2))
    (fun p => mul_ne_zero (ne_of_gt (Z_pos S)) (pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2))))

lemma integrableOn_torusBox_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.IntegrableOn g torusBox MeasureTheory.volume := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hint : MeasureTheory.IntegrableOn g
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) MeasureTheory.volume :=
    hg.continuousOn.integrableOn_compact hcomp
  exact hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Exact identity `∫ p, f p.1 p.2 ∂(fsaMeasure S) = S.fsa f` for continuous `f`. -/
theorem fsaMeasure_integral_eq {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ∫ p, f p.1 p.2 ∂(fsaMeasure S) = S.fsa f := by
  unfold fsaMeasure
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable
  have hlt : ∀ᵐ p ∂(MeasureTheory.volume.restrict torusBox),
      ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have h :
      (fun p : ℝ × ℝ =>
        (ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2))).toReal • f p.1 p.2) =
      fun p : ℝ × ℝ => S.Z⁻¹ * (f p.1 p.2 / (S.B p.1 p.2) ^ 2) := by
    ext p
    have hnn : 0 ≤ 1 / (S.Z * (S.B p.1 p.2) ^ 2) := by
      have := Z_pos S; have := S.B_pos p.1 p.2; positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    ring
  rw [h, MeasureTheory.integral_const_mul]
  unfold BoozerSurface.fsa torusIntegral
  congr 1
  have hcont : Continuous (fun p : ℝ × ℝ => f p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
    hf.div ((S.B_smooth.continuous).pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have hint : MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 p.2 / (S.B p.1 p.2) ^ 2)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
       (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    have hEq : ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) =
        MeasureTheory.volume.restrict torusBox := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      rfl
    rw [hEq]
    exact integrableOn_torusBox_of_continuous hcont
  have hprod : MeasureTheory.volume.restrict torusBox =
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    rfl
  rw [hprod, MeasureTheory.integral_prod _ hint]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le h2pi]
  congr 1; ext θ
  rw [← intervalIntegral.integral_of_le h2pi]

/-- Every continuous function on `ℝ × ℝ` belongs to `L²(fsaMeasure S)`. -/
theorem memLp_of_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    MeasureTheory.MemLp (fun p : ℝ × ℝ => f p.1 p.2) 2 (fsaMeasure S) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn hf.continuousOn with ⟨C, hC⟩
  have hae : ∀ᵐ p ∂(fsaMeasure S), ‖f p.1 p.2‖ ≤ C := by
    have hmem : ∀ᵐ p ∂(MeasureTheory.volume.restrict torusBox), p ∈ torusBox :=
      MeasureTheory.ae_restrict_mem torusBox_measurableSet
    have hmem' : ∀ᵐ p ∂(fsaMeasure S), p ∈ torusBox := by
      unfold fsaMeasure
      exact MeasureTheory.ae_withDensity_iff
        (ENNReal.continuous_ofReal.comp (continuous_fsa_weight S)).measurable |>.mpr
        (hmem.mono fun p hp _ => hp)
    exact hmem'.mono fun p hp =>
      hC p (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self hp)
  exact MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable C hae

/-- For continuous `f`, `toL2 S f` is represented a.e. by `f`. -/
theorem toL2_coeFn_of_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    IsL2Rep S f (toL2 S f) := by
  have hmem := memLp_of_continuous S hf
  have hex : ∃ x : L2Sigma S, IsL2Rep S f x :=
    ⟨hmem.toLp (fun p : ℝ × ℝ => f p.1 p.2), hmem.coeFn_toLp⟩
  unfold toL2
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Exact `L²(Σ_ψ)` inner product identity for continuous `f, g`. -/
theorem toL2_inner_eq_fsa {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    ⟪toL2 S f, toL2 S g⟫_ℝ = S.fsa (fun θ ζ => f θ ζ * g θ ζ) := by
  rw [MeasureTheory.L2.inner_def]
  have h1 := toL2_coeFn_of_continuous S hf
  have h2 := toL2_coeFn_of_continuous S hg
  have hae : (fun p : ℝ × ℝ => ⟪(toL2 S f : ℝ × ℝ → ℝ) p, (toL2 S g : ℝ × ℝ → ℝ) p⟫_ℝ) =ᵐ[fsaMeasure S]
      (fun p : ℝ × ℝ => f p.1 p.2 * g p.1 p.2) := by
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, mul_comm]
    simp
  rw [MeasureTheory.integral_congr_ae hae]
  exact fsaMeasure_integral_eq S (f := fun θ ζ => f θ ζ * g θ ζ) (hf.mul hg)

/-- Exact `L²(Σ_ψ)` squared-norm identity for continuous `f`. -/
theorem toL2_norm_sq_eq_fsa {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ‖toL2 S f‖ ^ 2 = S.fsa (fun θ ζ => (f θ ζ) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, toL2_inner_eq_fsa S hf hf]
  congr 1; ext θ ζ; ring

lemma toL2_zero : toL2 S (fun _ _ => (0 : ℝ)) = 0 := by
  have h1 := toL2_coeFn_of_continuous S (f := fun _ _ => (0 : ℝ)) continuous_const
  exact MeasureTheory.Lp.ext (h1.trans (MeasureTheory.Lp.coeFn_zero ℝ 2 (fsaMeasure S)).symm)

lemma toL2_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    toL2 S (fun θ ζ => f θ ζ + g θ ζ) = toL2 S f + toL2 S g := by
  apply MeasureTheory.Lp.ext
  have hfg := toL2_coeFn_of_continuous S (f := fun θ ζ => f θ ζ + g θ ζ) (hf.add hg)
  have hf' := toL2_coeFn_of_continuous S hf
  have hg' := toL2_coeFn_of_continuous S hg
  have hadd := MeasureTheory.Lp.coeFn_add (toL2 S f) (toL2 S g)
  filter_upwards [hfg, hf', hg', hadd] with p h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]

lemma toL2_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    toL2 S (fun θ ζ => f θ ζ - g θ ζ) = toL2 S f - toL2 S g := by
  apply MeasureTheory.Lp.ext
  have hfg := toL2_coeFn_of_continuous S (f := fun θ ζ => f θ ζ - g θ ζ) (hf.sub hg)
  have hf' := toL2_coeFn_of_continuous S hf
  have hg' := toL2_coeFn_of_continuous S hg
  have hsub := MeasureTheory.Lp.coeFn_sub (toL2 S f) (toL2 S g)
  filter_upwards [hfg, hf', hg', hsub] with p h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]

lemma toL2_smul (c : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    toL2 S (fun θ ζ => c * f θ ζ) = c • toL2 S f := by
  apply MeasureTheory.Lp.ext
  have hcf := toL2_coeFn_of_continuous S (f := fun θ ζ => c * f θ ζ) (continuous_const.mul hf)
  have hf' := toL2_coeFn_of_continuous S hf
  have hsm := MeasureTheory.Lp.coeFn_smul c (toL2 S f)
  filter_upwards [hcf, hf', hsm] with p h1 h2 h3
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]

lemma toL2_congr {f g : ℝ → ℝ → ℝ} (h : ∀ θ ζ : ℝ, f θ ζ = g θ ζ) :
    toL2 S f = toL2 S g := by
  have heq : f = g := by ext θ ζ; exact h θ ζ
  rw [heq]

/-- Shift any real `x` by an integer multiple of `2π` into `[0, 2π]`. -/
lemma exists_shift_Icc_two_pi (x : ℝ) :
    ∃ k : ℤ, x + (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := -⌊x / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have hle : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have hm := (le_div_iff₀ h2pi).mp hle
    simp only [k, Int.cast_neg]; linarith
  · have hlt : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm := (div_lt_iff₀ h2pi).mp hlt
    simp only [k, Int.cast_neg]; linarith

lemma periodic2Pi_shift_int {f : ℝ → ℝ → ℝ} (hper : IsPeriodic2Pi f) :
    ∀ (m n : ℤ) (θ ζ : ℝ), f (θ + (m : ℝ) * (2 * Real.pi)) (ζ + (n : ℝ) * (2 * Real.pi)) = f θ ζ := by
  intro m n θ ζ
  have h1 : ∀ (k : ℤ) (t z : ℝ), f (t + (k : ℝ) * (2 * Real.pi)) z = f t z := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t z; simp
    | succ a ih =>
      intro t z
      push_cast
      have : t + ((a : ℝ) + 1) * (2 * Real.pi) = (t + (a : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [this, (hper _ _).1]
      simpa using ih t z
    | pred a ih =>
      intro t z
      push_cast
      have : t + (-(a : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + (-(a : ℝ)) * (2 * Real.pi) := by ring
      rw [← (hper (t + (-(a : ℝ) - 1) * (2 * Real.pi)) z).1, this]
      simpa using ih t z
  have h2 : ∀ (k : ℤ) (t z : ℝ), f t (z + (k : ℝ) * (2 * Real.pi)) = f t z := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t z; simp
    | succ a ih =>
      intro t z
      push_cast
      have : z + ((a : ℝ) + 1) * (2 * Real.pi) = (z + (a : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [this, (hper _ _).2]
      simpa using ih t z
    | pred a ih =>
      intro t z
      push_cast
      have : z + (-(a : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = z + (-(a : ℝ)) * (2 * Real.pi) := by ring
      rw [← (hper t (z + (-(a : ℝ) - 1) * (2 * Real.pi))).2, this]
      simpa using ih t z
  rw [h1, h2]

/-- A continuous `2π`-periodic function has `⟨f²⟩_ψ = 0` iff `f ≡ 0` everywhere. -/
theorem fsa_sq_eq_zero_iff {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hper : IsPeriodic2Pi f) :
    S.fsa (fun θ ζ => (f θ ζ) ^ 2) = 0 ↔ ∀ θ ζ : ℝ, f θ ζ = 0 := by
  constructor
  · intro h0 θ ζ
    by_contra hne
    rcases exists_shift_Icc_two_pi θ with ⟨m, hm⟩
    rcases exists_shift_Icc_two_pi ζ with ⟨n, hn⟩
    set θ' : ℝ := θ + (m : ℝ) * (2 * Real.pi)
    set ζ' : ℝ := ζ + (n : ℝ) * (2 * Real.pi)
    have hf' : f θ' ζ' ≠ 0 := by
      rw [periodic2Pi_shift_int hper m n θ ζ]; exact hne
    set g : ℝ → ℝ → ℝ := fun t z => (f t z) ^ 2 / (S.B t z) ^ 2
    have hg_cont : Continuous (fun p : ℝ × ℝ => g p.1 p.2) :=
      (hf.pow 2).div ((S.B_smooth.continuous).pow 2)
        (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
    have hg_nn : ∀ t z : ℝ, 0 ≤ g t z := fun t z => by
      unfold g; positivity
    have hg_pos : 0 < g θ' ζ' := by
      unfold g
      exact div_pos (sq_pos_of_ne_zero hf') (pow_pos (S.B_pos θ' ζ') 2)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set h : ℝ → ℝ := fun t => ∫ z in (0 : ℝ)..(2 * Real.pi), g t z
    have hh_pos : 0 < h θ' := by
      apply intervalIntegral.integral_pos h2pi
      · exact (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      · intro z _; exact hg_nn θ' z
      · exact ⟨ζ', hn, hg_pos⟩
    have hh_cont : Continuous h :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := g) hg_cont 0 (2 * Real.pi)
    have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun t =>
      intervalIntegral.integral_nonneg (le_of_lt h2pi) (fun z _ => hg_nn t z)
    have hTpos : 0 < torusIntegral g := by
      apply intervalIntegral.integral_pos h2pi hh_cont.continuousOn (fun t _ => hh_nn t)
      exact ⟨θ', hm, hh_pos⟩
    have hfsa_pos : 0 < S.fsa (fun θ ζ => (f θ ζ) ^ 2) :=
      mul_pos (inv_pos.mpr (Z_pos S)) hTpos
    linarith
  · intro hzero
    unfold BoozerSurface.fsa torusIntegral
    have h0 : (fun θ ζ => (f θ ζ) ^ 2 / (S.B θ ζ) ^ 2) = fun _ _ => 0 := by
      ext θ ζ; simp [hzero θ ζ]
    rw [h0]
    simp

/-- `S.fsa` is linear on continuous functions and nonnegative on nonnegative functions. -/
lemma fsa_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ θ ζ, 0 ≤ f θ ζ) : 0 ≤ S.fsa f := by
  unfold BoozerSurface.fsa torusIntegral
  apply mul_nonneg (inv_nonneg.mpr (le_of_lt (Z_pos S)))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  apply intervalIntegral.integral_nonneg h2pi
  intro θ _
  apply intervalIntegral.integral_nonneg h2pi
  intro ζ _
  exact div_nonneg (hf θ ζ) (sq_nonneg _)

lemma fsa_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    S.fsa (fun θ ζ => f θ ζ + g θ ζ) = S.fsa f + S.fsa g := by
  unfold BoozerSurface.fsa
  have h1 : Continuous (fun p : ℝ × ℝ => f p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
    hf.div ((S.B_smooth.continuous).pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have h2 : Continuous (fun p : ℝ × ℝ => g p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
    hg.div ((S.B_smooth.continuous).pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have hfun : (fun θ ζ => (f θ ζ + g θ ζ) / (S.B θ ζ) ^ 2) =
      fun θ ζ => f θ ζ / (S.B θ ζ) ^ 2 + g θ ζ / (S.B θ ζ) ^ 2 := by
    ext θ ζ; ring
  rw [hfun, torusIntegral_add h1 h2, mul_add]

lemma fsa_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    S.fsa (fun θ ζ => f θ ζ - g θ ζ) = S.fsa f - S.fsa g := by
  unfold BoozerSurface.fsa
  have h1 : Continuous (fun p : ℝ × ℝ => f p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
    hf.div ((S.B_smooth.continuous).pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have h2 : Continuous (fun p : ℝ × ℝ => g p.1 p.2 / (S.B p.1 p.2) ^ 2) :=
    hg.div ((S.B_smooth.continuous).pow 2) (fun p => pow_ne_zero 2 (ne_of_gt (S.B_pos p.1 p.2)))
  have hfun : (fun θ ζ => (f θ ζ - g θ ζ) / (S.B θ ζ) ^ 2) =
      fun θ ζ => f θ ζ / (S.B θ ζ) ^ 2 - g θ ζ / (S.B θ ζ) ^ 2 := by
    ext θ ζ; ring
  rw [hfun, torusIntegral_sub h1 h2, mul_sub]

lemma fsa_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    S.fsa (fun θ ζ => c * f θ ζ) = c * S.fsa f := by
  unfold BoozerSurface.fsa
  have hfun : (fun θ ζ => c * f θ ζ / (S.B θ ζ) ^ 2) =
      fun θ ζ => c * (f θ ζ / (S.B θ ζ) ^ 2) := by
    ext θ ζ; ring
  rw [hfun, torusIntegral_const_mul]; ring

lemma fsa_const (c : ℝ) : S.fsa (fun _ _ => c) = c := by
  have hZne : S.Z ≠ 0 := ne_of_gt (Z_pos S)
  unfold BoozerSurface.fsa
  have hfun : (fun θ ζ => c / (S.B θ ζ) ^ 2) = fun θ ζ => c * (1 / (S.B θ ζ) ^ 2) := by
    ext θ ζ; ring
  have hZeq : torusIntegral (fun θ ζ => 1 / (S.B θ ζ) ^ 2) = S.Z := by
    unfold BoozerSurface.Z
    congr 1; ext θ ζ; ring
  rw [hfun, torusIntegral_const_mul, hZeq]
  field_simp [hZne]

/-! ## 2. `singleMode` Inner Product & Norm Identities -/

lemma singleMode_inner_left (ℓ : ℕ) (x : L2Sigma S) (f : PhaseSpace S) :
    ⟪singleMode S ℓ x, f⟫_ℝ = ⟪x, f ℓ⟫_ℝ :=
  lp.inner_single_left ℓ x f

lemma singleMode_inner_right (ℓ : ℕ) (x : L2Sigma S) (f : PhaseSpace S) :
    ⟪f, singleMode S ℓ x⟫_ℝ = ⟪f ℓ, x⟫_ℝ :=
  lp.inner_single_right ℓ x f

lemma singleMode_inner_same (ℓ : ℕ) (x y : L2Sigma S) :
    ⟪singleMode S ℓ x, singleMode S ℓ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [singleMode_inner_left]
  unfold singleMode
  rw [lp.single_apply, Pi.single_eq_same]

lemma singleMode_inner_ne {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) (x y : L2Sigma S) :
    ⟪singleMode S ℓ₁ x, singleMode S ℓ₂ y⟫_ℝ = 0 := by
  rw [singleMode_inner_left]
  unfold singleMode
  rw [lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]

lemma singleMode_norm_sq (ℓ : ℕ) (x : L2Sigma S) :
    ‖singleMode S ℓ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, singleMode_inner_same, real_inner_self_eq_norm_sq]

/-- Exact squared norm `‖σ_3‖² = ⟨B²⟩_ψ / 3`. -/
theorem norm_sq_sigma3L2 : ‖sigma3L2 S‖ ^ 2 = S.B2Avg / 3 := by
  unfold sigma3L2
  rw [singleMode_norm_sq, toL2_norm_sq_eq_fsa S (S.B_smooth.continuous.div_const _)]
  have hfun : (fun θ ζ => (S.B θ ζ / Real.sqrt 3) ^ 2) =
      fun θ ζ => (1 / 3 : ℝ) * (S.B θ ζ) ^ 2 := by
    ext θ ζ; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [hfun, fsa_const_mul]
  unfold BoozerSurface.B2Avg
  ring

/-- Exact squared norm `‖w_PS‖² = (4/3) ⟨B² h_PS²⟩_ψ` for smooth `hPS`. -/
theorem norm_sq_wPSL2 {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS) :
    ‖wPSL2 S hPS‖ ^ 2 = (4 / 3 : ℝ) * S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * (hPS θ ζ) ^ 2) := by
  unfold wPSL2
  have hc : Continuous (fun p : ℝ × ℝ => 2 * S.B p.1 p.2 * hPS p.1 p.2 / Real.sqrt 3) :=
    ((continuous_const.mul S.B_smooth.continuous).mul hh.continuous).div_const _
  rw [singleMode_norm_sq, toL2_norm_sq_eq_fsa S hc]
  have hfun : (fun θ ζ => (2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3) ^ 2) =
      fun θ ζ => (4 / 3 : ℝ) * ((S.B θ ζ) ^ 2 * (hPS θ ζ) ^ 2) := by
    ext θ ζ; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [hfun, fsa_const_mul]

/-- Exact orthogonality `⟪w_PS, σ_3⟫ = 0` whenever `S.IsHPS hPS`. -/
theorem inner_wPS_sigma3 {hPS : ℝ → ℝ → ℝ} (hHPS : S.IsHPS hPS) :
    ⟪wPSL2 S hPS, sigma3L2 S⟫_ℝ = 0 := by
  unfold wPSL2 sigma3L2
  have hc1 : Continuous (fun p : ℝ × ℝ => 2 * S.B p.1 p.2 * hPS p.1 p.2 / Real.sqrt 3) :=
    ((continuous_const.mul S.B_smooth.continuous).mul hHPS.1.continuous).div_const _
  have hc2 : Continuous (fun p : ℝ × ℝ => S.B p.1 p.2 / Real.sqrt 3) :=
    S.B_smooth.continuous.div_const _
  rw [singleMode_inner_same, toL2_inner_eq_fsa S hc1 hc2]
  have hfun : (fun θ ζ => (2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3) * (S.B θ ζ / Real.sqrt 3)) =
      fun θ ζ => (2 / 3 : ℝ) * ((S.B θ ζ) ^ 2 * hPS θ ζ) := by
    ext θ ζ
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hfun, fsa_const_mul, hHPS.2.2.2, mul_zero]

/-! ## 3. Parallel-Derivative Calculus & Integration by Parts -/

lemma isSmooth2D_parDeriv {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) :
    IsSmooth2D (S.parDeriv f) := by
  unfold IsSmooth2D BoozerSurface.parDeriv
  exact (S.B_smooth.div_const S.C_B).mul
    ((contDiff_const.mul (isSmooth2D_dθ hf)).add (isSmooth2D_dζ hf))

lemma isPeriodic2Pi_parDeriv {f : ℝ → ℝ → ℝ} (hper : IsPeriodic2Pi f) :
    IsPeriodic2Pi (S.parDeriv f) := by
  intro θ ζ
  have hB := S.B_periodic θ ζ
  have hdθ := isPeriodic2Pi_dθ hper θ ζ
  have hdζ := isPeriodic2Pi_dζ hper θ ζ
  constructor <;> simp [BoozerSurface.parDeriv, hB.1, hB.2, hdθ.1, hdθ.2, hdζ.1, hdζ.2]

lemma parDeriv_mul {f g : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (hg : IsSmooth2D g) (θ ζ : ℝ) :
    S.parDeriv (fun t z => f t z * g t z) θ ζ =
      S.parDeriv f θ ζ * g θ ζ + f θ ζ * S.parDeriv g θ ζ := by
  have hdθ : dθ (fun t z => f t z * g t z) θ ζ = dθ f θ ζ * g θ ζ + f θ ζ * dθ g θ ζ :=
    ((hasDerivAt_dθ hf θ ζ).mul (hasDerivAt_dθ hg θ ζ)).deriv
  have hdζ : dζ (fun t z => f t z * g t z) θ ζ = dζ f θ ζ * g θ ζ + f θ ζ * dζ g θ ζ :=
    ((hasDerivAt_dζ hf θ ζ).mul (hasDerivAt_dζ hg θ ζ)).deriv
  unfold BoozerSurface.parDeriv
  rw [hdθ, hdζ]; ring

lemma parDeriv_div {f g : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (hg : IsSmooth2D g)
    (hgne : ∀ t z, g t z ≠ 0) (θ ζ : ℝ) :
    S.parDeriv (fun t z => f t z / g t z) θ ζ =
      (S.parDeriv f θ ζ * g θ ζ - f θ ζ * S.parDeriv g θ ζ) / (g θ ζ) ^ 2 := by
  have hdθ : dθ (fun t z => f t z / g t z) θ ζ =
      (dθ f θ ζ * g θ ζ - f θ ζ * dθ g θ ζ) / (g θ ζ) ^ 2 :=
    ((hasDerivAt_dθ hf θ ζ).div (hasDerivAt_dθ hg θ ζ) (hgne θ ζ)).deriv
  have hdζ : dζ (fun t z => f t z / g t z) θ ζ =
      (dζ f θ ζ * g θ ζ - f θ ζ * dζ g θ ζ) / (g θ ζ) ^ 2 :=
    ((hasDerivAt_dζ hf θ ζ).div (hasDerivAt_dζ hg θ ζ) (hgne θ ζ)).deriv
  unfold BoozerSurface.parDeriv
  rw [hdθ, hdζ]; ring

lemma parDeriv_const_mul (c : ℝ) {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (θ ζ : ℝ) :
    S.parDeriv (fun t z => c * f t z) θ ζ = c * S.parDeriv f θ ζ := by
  have hc : IsSmooth2D (fun _ _ => c) := contDiff_const
  have h := parDeriv_mul S hc hf θ ζ
  have h0 : S.parDeriv (fun _ _ => c) θ ζ = 0 := by
    unfold BoozerSurface.parDeriv dθ dζ; simp
  rw [h0, zero_mul, zero_add] at h
  exact h

/-- `⟨B · ∇φ⟩_ψ = 0` for every smooth `2π`-periodic `φ`. -/
theorem fsa_BdotGrad_eq_zero {φ : ℝ → ℝ → ℝ} (hsm : IsSmooth2D φ) (hper : IsPeriodic2Pi φ) :
    S.fsa (S.BdotGrad φ) = 0 := by
  unfold BoozerSurface.fsa BoozerSurface.BdotGrad BoozerSurface.parDeriv
  have hfun : (fun θ ζ =>
      S.B θ ζ * (S.B θ ζ / S.C_B * (S.ι * dθ φ θ ζ + dζ φ θ ζ)) / (S.B θ ζ) ^ 2) =
      fun θ ζ => S.C_B⁻¹ * (S.ι * dθ φ θ ζ + dζ φ θ ζ) := by
    ext θ ζ
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    field_simp [hBne, ne_of_gt S.C_B_pos]
  rw [hfun, torusIntegral_const_mul,
    torusIntegral_add (continuous_const.mul (isSmooth2D_dθ hsm).continuous) (isSmooth2D_dζ hsm).continuous,
    torusIntegral_const_mul, torusIntegral_dθ_eq_zero hsm hper, torusIntegral_dζ_eq_zero hsm hper]
  ring

/-- Exact parallel-derivative integration by parts on `Σ_ψ`:
`⟨f (b·∇g) + g (b·∇f) - f g (b·∇B / B)⟩_ψ = 0` for smooth `2π`-periodic `f, g`. -/
theorem fsa_parDeriv_ibp {f g : ℝ → ℝ → ℝ}
    (hf : IsSmooth2D f) (hf_per : IsPeriodic2Pi f)
    (hg : IsSmooth2D g) (hg_per : IsPeriodic2Pi g) :
    S.fsa (fun θ ζ => f θ ζ * S.parDeriv g θ ζ + g θ ζ * S.parDeriv f θ ζ -
      f θ ζ * g θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) = 0 := by
  set φ : ℝ → ℝ → ℝ := fun θ ζ => f θ ζ * g θ ζ / S.B θ ζ
  have hφ_sm : IsSmooth2D φ :=
    (hf.mul hg).div S.B_smooth (fun p => ne_of_gt (S.B_pos p.1 p.2))
  have hφ_per : IsPeriodic2Pi φ := fun θ ζ =>
    ⟨by simp [φ, (hf_per θ ζ).1, (hg_per θ ζ).1, (S.B_periodic θ ζ).1],
     by simp [φ, (hf_per θ ζ).2, (hg_per θ ζ).2, (S.B_periodic θ ζ).2]⟩
  have hident : S.BdotGrad φ = fun θ ζ =>
      f θ ζ * S.parDeriv g θ ζ + g θ ζ * S.parDeriv f θ ζ -
      f θ ζ * g θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ) := by
    ext θ ζ
    unfold BoozerSurface.BdotGrad
    have hfg : IsSmooth2D (fun t z => f t z * g t z) := hf.mul hg
    rw [parDeriv_div S hfg S.B_smooth (fun t z => ne_of_gt (S.B_pos t z)) θ ζ,
      parDeriv_mul S hf hg θ ζ]
    have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
    field_simp [hBne]
    ring
  rw [← hident]
  exact fsa_BdotGrad_eq_zero S hφ_sm hφ_per

/-! ## 4. Concrete `V_plus S` Elements `mkVPlusP0` and `mkVPlusP2` -/

lemma legCoeff_one : legCoeff 1 = 1 / Real.sqrt 3 := by
  unfold legCoeff; norm_num

lemma legCoeff_two : legCoeff 2 = 2 / Real.sqrt 15 := by
  unfold legCoeff; norm_num

lemma legCoeff_three : legCoeff 3 = 3 / Real.sqrt 35 := by
  unfold legCoeff; norm_num

lemma legEigSqrt_zero : legEigSqrt 0 = 0 := by
  unfold legEigSqrt; norm_num

lemma legEigSqrt_one : legEigSqrt 1 = 1 := by
  unfold legEigSqrt; norm_num

lemma legEigSqrt_two : legEigSqrt 2 = Real.sqrt 3 := by
  unfold legEigSqrt; norm_num

lemma legEigSqrt_three : legEigSqrt 3 = Real.sqrt 6 := by
  unfold legEigSqrt; norm_num

lemma mkVPlusP0_mem (φ : ℝ → ℝ → ℝ) (hsm : IsSmooth2D φ) (hper : IsPeriodic2Pi φ) :
    (WithLp.toLp 2 ((0 : PhaseSpace S),
      singleMode S 1 (toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3))) : GraphAmbient S) ∈
    V_plus S := by
  set a : PhaseSpace S := 0
  set b : PhaseSpace S := singleMode S 1 (toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3))
  have hpair : IsGraphPair0 S a b := by
    refine ⟨0, fun ℓ => if ℓ = 0 then φ else fun _ _ => 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro ℓ
      by_cases h0 : ℓ = 0
      · subst h0; simp [hsm, hper]
      · simp [h0, IsSmooth2D, IsPeriodic2Pi, contDiff_const]
    · intro k θ ζ; simp
    · intro ℓ hℓ θ ζ
      have hne : ℓ ≠ 0 := by omega
      simp [hne]
    · intro ℓ
      by_cases h0 : ℓ = 0
      · subst h0
        simp only [a, legEigSqrt_zero, zero_mul, toL2_zero]; rfl
      · simp only [a, h0, ↓reduceIte, mul_zero, toL2_zero]; rfl
    · intro ℓ
      by_cases h1 : ℓ = 1
      · subst h1
        have hb1 : b 1 = toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3) := by
          unfold b singleMode; rw [lp.single_apply, Pi.single_eq_same]
        rw [hb1]
        apply toL2_congr; intro θ ζ
        simp only [Nat.one_ne_zero, ↓reduceIte, legEigSqrt_one, inv_one, one_mul,
          VparLeg, legCoeff_one]
        have hp0 : S.parDeriv (fun _ _ => (0 : ℝ)) θ ζ = 0 := by
          unfold BoozerSurface.parDeriv dθ dζ; simp
        simp only [Nat.reduceEqDiff, ↓reduceIte, hp0, mul_zero, sub_zero, zero_add]
        ring
      · have hbℓ : b ℓ = 0 := by
          unfold b singleMode; rw [lp.single_apply, Pi.single_eq_of_ne h1]
        rw [hbℓ, ← toL2_zero S]
        apply toL2_congr; intro θ ζ
        by_cases h0 : ℓ = 0
        · simp [h0]
        · have hne2 : ℓ - 1 ≠ 0 := by omega
          have hp0 : S.parDeriv (fun _ _ => (0 : ℝ)) θ ζ = 0 := by
            unfold BoozerSurface.parDeriv dθ dζ; simp
          simp [h0, VparLeg, hne2, hp0]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hpair)

/-- Construct the graph pair `(0, ((b·∇φ)/√3) P̂_1) ∈ V_+` for smooth `2π`-periodic `φ`
(representing `φ P_0 ∈ C_+`). -/
noncomputable def mkVPlusP0 (φ : ℝ → ℝ → ℝ) (hsm : IsSmooth2D φ) (hper : IsPeriodic2Pi φ) :
    V_plus S :=
  ⟨WithLp.toLp 2 ((0 : PhaseSpace S),
    singleMode S 1 (toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3))),
    mkVPlusP0_mem S φ hsm hper⟩

@[simp] lemma C_op_mkVPlusP0 (φ : ℝ → ℝ → ℝ) (hsm : IsSmooth2D φ) (hper : IsPeriodic2Pi φ) :
    C_op (mkVPlusP0 S φ hsm hper) = 0 := rfl

@[simp] lemma T_op_mkVPlusP0 (φ : ℝ → ℝ → ℝ) (hsm : IsSmooth2D φ) (hper : IsPeriodic2Pi φ) :
    T_op (mkVPlusP0 S φ hsm hper) =
      singleMode S 1 (toL2 S (fun θ ζ => S.parDeriv φ θ ζ / Real.sqrt 3)) := rfl

lemma mkVPlusP2_mem (α : ℝ → ℝ → ℝ) (hsm : IsSmooth2D α) (hper : IsPeriodic2Pi α) :
    (WithLp.toLp 2 (
      singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ)),
      singleMode S 1 (toL2 S (fun θ ζ =>
        (1 / Real.sqrt 3) * ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
          (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)))) +
      singleMode S 3 (toL2 S (fun θ ζ =>
        (1 / Real.sqrt 42) * ((3 / 5 : ℝ) * (S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ))))) :
      GraphAmbient S) ∈ V_plus S := by
  set a : PhaseSpace S :=
    singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ))
  set t1 : ℝ → ℝ → ℝ := fun θ ζ =>
    (1 / Real.sqrt 3) * ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
      (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ))
  set t3 : ℝ → ℝ → ℝ := fun θ ζ =>
    (1 / Real.sqrt 42) * ((3 / 5 : ℝ) * (S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ))
  set b : PhaseSpace S := singleMode S 1 (toL2 S t1) + singleMode S 3 (toL2 S t3)
  have hpair : IsGraphPair0 S a b := by
    refine ⟨1, fun ℓ => if ℓ = 2 then (fun θ ζ => α θ ζ / Real.sqrt 5) else fun _ _ => 0,
      ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro ℓ
      by_cases h2 : ℓ = 2
      · subst h2
        refine ⟨ContDiff.div_const hsm _, fun θ ζ => ⟨by simp [(hper θ ζ).1], by simp [(hper θ ζ).2]⟩⟩
      · simp [h2, IsSmooth2D, IsPeriodic2Pi, contDiff_const]
    · intro k θ ζ
      have hne : 2 * k + 1 ≠ 2 := by omega
      simp [hne]
    · intro ℓ hℓ θ ζ
      have hne : ℓ ≠ 2 := by omega
      simp [hne]
    · intro ℓ
      by_cases h2 : ℓ = 2
      · subst h2
        have ha2 : a 2 = toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ) := by
          unfold a singleMode; rw [lp.single_apply, Pi.single_eq_same]
        rw [ha2]
        apply toL2_congr; intro θ ζ
        simp only [↓reduceIte, legEigSqrt_two]
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      · have haℓ : a ℓ = 0 := by
          unfold a singleMode; rw [lp.single_apply, Pi.single_eq_of_ne h2]
        rw [haℓ, ← toL2_zero S]
        apply toL2_congr; intro θ ζ; simp [h2]
    · intro ℓ
      by_cases h1 : ℓ = 1
      · subst h1
        have hb1 : b 1 = toL2 S t1 := by
          change singleMode S 1 (toL2 S t1) 1 + singleMode S 3 (toL2 S t3) 1 = toL2 S t1
          unfold singleMode
          rw [lp.single_apply, Pi.single_eq_same, lp.single_apply, Pi.single_eq_of_ne (by decide), add_zero]
        rw [hb1]
        apply toL2_congr; intro θ ζ
        have hp0 : S.parDeriv (fun _ _ => (0 : ℝ)) θ ζ = 0 := by
          unfold BoozerSurface.parDeriv dθ dζ; simp
        have hpα : S.parDeriv (fun t z => α t z / Real.sqrt 5) θ ζ =
            (Real.sqrt 5)⁻¹ * S.parDeriv α θ ζ := by
          have h := parDeriv_const_mul S (Real.sqrt 5)⁻¹ hsm θ ζ
          convert h using 2; ext t z; ring
        simp only [Nat.one_ne_zero, ↓reduceIte, legEigSqrt_one, inv_one, one_mul, VparLeg,
          Nat.reduceAdd, Nat.sub_self, Nat.zero_ne_add_one, hp0, mul_zero,
          add_zero, legCoeff_two, hpα, t1]
        have h15 : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        have h3ne : Real.sqrt 3 ≠ 0 := by positivity
        have h5ne : Real.sqrt 5 ≠ 0 := by positivity
        rw [h15]
        field_simp [h3ne, h5ne]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
        ring
      · by_cases h3 : ℓ = 3
        · subst h3
          have hb3 : b 3 = toL2 S t3 := by
            change singleMode S 1 (toL2 S t1) 3 + singleMode S 3 (toL2 S t3) 3 = toL2 S t3
            unfold singleMode
            rw [lp.single_apply, Pi.single_eq_of_ne (by decide), lp.single_apply, Pi.single_eq_same, zero_add]
          rw [hb3]
          apply toL2_congr; intro θ ζ
          have hp0 : S.parDeriv (fun _ _ => (0 : ℝ)) θ ζ = 0 := by
            unfold BoozerSurface.parDeriv dθ dζ; simp
          have hpα : S.parDeriv (fun t z => α t z / Real.sqrt 5) θ ζ =
              (Real.sqrt 5)⁻¹ * S.parDeriv α θ ζ := by
            have h := parDeriv_const_mul S (Real.sqrt 5)⁻¹ hsm θ ζ
            convert h using 2; ext t z; ring
          have hprod : S.parDeriv (fun t z => S.B t z * α t z) θ ζ =
              S.parDeriv S.B θ ζ * α θ ζ + S.B θ ζ * S.parDeriv α θ ζ :=
            parDeriv_mul S S.B_smooth hsm θ ζ
          simp only [Nat.reduceEqDiff, ↓reduceIte, legEigSqrt_three, VparLeg,
            Nat.reduceAdd, Nat.reduceSub, hp0, mul_zero, sub_zero, zero_add,
            legCoeff_three, hpα, t3, hprod]
          have h35 : Real.sqrt 35 = Real.sqrt 7 * Real.sqrt 5 := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
          have h42 : Real.sqrt 42 = Real.sqrt 6 * Real.sqrt 7 := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
          have h6ne : Real.sqrt 6 ≠ 0 := by positivity
          have h7ne : Real.sqrt 7 ≠ 0 := by positivity
          have h5ne : Real.sqrt 5 ≠ 0 := by positivity
          have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
          rw [h35, h42]
          field_simp [h6ne, h7ne, h5ne, hBne]
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          norm_num
          ring
        · have hbℓ : b ℓ = 0 := by
            change singleMode S 1 (toL2 S t1) ℓ + singleMode S 3 (toL2 S t3) ℓ = 0
            unfold singleMode
            rw [lp.single_apply, Pi.single_eq_of_ne h1, lp.single_apply, Pi.single_eq_of_ne h3, add_zero]
          rw [hbℓ, ← toL2_zero S]
          apply toL2_congr; intro θ ζ
          by_cases h0 : ℓ = 0
          · simp [h0]
          · have hne1 : ℓ + 1 ≠ 2 := by omega
            have hne2 : ℓ - 1 ≠ 2 := by omega
            have hp0 : S.parDeriv (fun _ _ => (0 : ℝ)) θ ζ = 0 := by
              unfold BoozerSurface.parDeriv dθ dζ; simp
            simp [h0, VparLeg, hne1, hne2, hp0]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hpair)

/-- Construct the graph pair `(C_0(α P_2), T_0(α P_2)) ∈ V_+` for smooth `2π`-periodic `α`
(where `α P_2 = (α / √5) P̂_2` in the orthonormal Legendre basis). -/
noncomputable def mkVPlusP2 (α : ℝ → ℝ → ℝ) (hsm : IsSmooth2D α) (hper : IsPeriodic2Pi α) :
    V_plus S :=
  ⟨WithLp.toLp 2 (
    singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ)),
    singleMode S 1 (toL2 S (fun θ ζ =>
      (1 / Real.sqrt 3) * ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
        (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)))) +
    singleMode S 3 (toL2 S (fun θ ζ =>
      (1 / Real.sqrt 42) * ((3 / 5 : ℝ) * (S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ))))),
    mkVPlusP2_mem S α hsm hper⟩

/-- Exact collisional norm `‖C(α P_2)‖² = (3/5) ⟨α²⟩_ψ`. -/
theorem norm_sq_C_mkVPlusP2 (α : ℝ → ℝ → ℝ) (hsm : IsSmooth2D α) (hper : IsPeriodic2Pi α) :
    ‖C_op (mkVPlusP2 S α hsm hper)‖ ^ 2 = (3 / 5 : ℝ) * S.fsa (fun θ ζ => (α θ ζ) ^ 2) := by
  change ‖singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ))‖ ^ 2 = _
  rw [singleMode_norm_sq, toL2_norm_sq_eq_fsa S (continuous_const.mul hsm.continuous)]
  have hfun : (fun θ ζ => (Real.sqrt (3 / 5) * α θ ζ) ^ 2) =
      fun θ ζ => (3 / 5 : ℝ) * (α θ ζ) ^ 2 := by
    ext θ ζ; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  rw [hfun, fsa_const_mul]

/-- Exact streaming norm `‖T(α P_2)‖² = M_2(α)`. -/
theorem norm_sq_T_mkVPlusP2 (α : ℝ → ℝ → ℝ) (hsm : IsSmooth2D α) (hper : IsPeriodic2Pi α) :
    ‖T_op (mkVPlusP2 S α hsm hper)‖ ^ 2 = S.M2 α := by
  set t1 : ℝ → ℝ → ℝ := fun θ ζ =>
    (1 / Real.sqrt 3) * ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
      (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ))
  set t3 : ℝ → ℝ → ℝ := fun θ ζ =>
    (1 / Real.sqrt 42) * ((3 / 5 : ℝ) * (S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ))
  change ‖singleMode S 1 (toL2 S t1) + singleMode S 3 (toL2 S t3)‖ ^ 2 = S.M2 α
  have horth : ⟪singleMode S 1 (toL2 S t1), singleMode S 3 (toL2 S t3)⟫_ℝ = 0 :=
    singleMode_inner_ne S (by decide) _ _
  rw [norm_add_sq_real, horth, mul_zero, add_zero, singleMode_norm_sq, singleMode_norm_sq]
  have ht1c : Continuous (fun p : ℝ × ℝ => t1 p.1 p.2) := by
    refine continuous_const.mul (((continuous_const.mul (isSmooth2D_parDeriv S hsm).continuous).sub
      ((continuous_const.mul hsm.continuous).mul
        ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
          (fun p => ne_of_gt (S.B_pos p.1 p.2))))))
  have hBα_sm : IsSmooth2D (fun t z => S.B t z * α t z) := S.B_smooth.mul hsm
  have ht3c : Continuous (fun p : ℝ × ℝ => t3 p.1 p.2) := by
    refine continuous_const.mul (continuous_const.mul
      ((isSmooth2D_parDeriv S hBα_sm).continuous.div S.B_smooth.continuous
        (fun p => ne_of_gt (S.B_pos p.1 p.2))))
  rw [toL2_norm_sq_eq_fsa S ht1c, toL2_norm_sq_eq_fsa S ht3c]
  have h1 : (fun θ ζ => (t1 θ ζ) ^ 2) = fun θ ζ =>
      (1 / 3 : ℝ) * ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
        (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) ^ 2 := by
    ext θ ζ; simp only [t1]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h3 : (fun θ ζ => (t3 θ ζ) ^ 2) = fun θ ζ =>
      (1 / 42 : ℝ) * ((3 / 5 : ℝ) / S.B θ ζ * S.parDeriv (fun t z => S.B t z * α t z) θ ζ) ^ 2 := by
    ext θ ζ; simp only [t3]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h1, h3, fsa_const_mul, fsa_const_mul]
  rfl

/-- Exact pairing `⟪r_0 P_2 / √15, C(α P_2)⟫ = (1/5) ⟨r_0 α⟩_ψ`. -/
theorem inner_r0P2Scaled_C_mkVPlusP2 {hPS : ℝ → ℝ → ℝ} (hh : IsSmooth2D hPS)
    (α : ℝ → ℝ → ℝ) (hsm : IsSmooth2D α) (hper : IsPeriodic2Pi α) :
    ⟪r0P2ScaledL2 S hPS, C_op (mkVPlusP2 S α hsm hper)⟫_ℝ =
      (1 / 5 : ℝ) * S.fsa (fun θ ζ => S.r0 hPS θ ζ * α θ ζ) := by
  change ⟪singleMode S 2 (toL2 S (fun θ ζ => S.r0 hPS θ ζ / Real.sqrt 15)),
          singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ))⟫_ℝ = _
  have hB2h : IsSmooth2D (fun t z => (S.B t z) ^ 2 * hPS t z) := (S.B_smooth.pow 2).mul hh
  have hr0_sm : IsSmooth2D (S.r0 hPS) := by
    unfold IsSmooth2D BoozerSurface.r0 BoozerSurface.BdotGrad
    exact (((S.B_smooth.inv (fun p => ne_of_gt (S.B_pos p.1 p.2))).pow 2).neg).mul
      (S.B_smooth.mul (isSmooth2D_parDeriv S hB2h))
  rw [singleMode_inner_same, toL2_inner_eq_fsa S (hr0_sm.continuous.div_const _)
    (continuous_const.mul hsm.continuous)]
  have hfun : (fun θ ζ => (S.r0 hPS θ ζ / Real.sqrt 15) * (Real.sqrt (3 / 5) * α θ ζ)) =
      fun θ ζ => (1 / 5 : ℝ) * (S.r0 hPS θ ζ * α θ ζ) := by
    ext θ ζ
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have h15 : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [h15]
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [h3ne, h5ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  rw [hfun, fsa_const_mul]

/-! ## 5. Universal Closed-Graph Identities on `V_plus S` -/

/-- The `P_2` streaming image of `σ_3`: `-(L_{≥ 2}^+)^{-1/2}(P_2 (b·∇B)) = -((b·∇B)/√15) P̂_2`. -/
noncomputable def r1P2ScaledL2 : PhaseSpace S :=
  singleMode S 2 (toL2 S (fun θ ζ => S.parDeriv S.B θ ζ / Real.sqrt 15))

/-- Exact norm `‖r1P2ScaledL2 S‖² = (1/15) ⟨(b·∇B)²⟩_ψ`. -/
theorem norm_sq_r1P2ScaledL2 :
    ‖r1P2ScaledL2 S‖ ^ 2 = (1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) := by
  unfold r1P2ScaledL2
  rw [singleMode_norm_sq, toL2_norm_sq_eq_fsa S ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _)]
  have hfun : (fun θ ζ => (S.parDeriv S.B θ ζ / Real.sqrt 15) ^ 2) =
      fun θ ζ => (1 / 15 : ℝ) * (S.parDeriv S.B θ ζ) ^ 2 := by
    ext θ ζ; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]; ring
  rw [hfun, fsa_const_mul]

/-- **Universal Closed-Graph Adjoint Identity (`σ_3` vs `T`):**
For EVERY `u ∈ V_plus S`,
`⟪σ_3, T u⟫_ℝ = -⟪((b·∇B)/√15) P̂_2, C u⟫_ℝ`.
Proved on `IsGraphPair0` generators via `fsa_parDeriv_ibp` and extended by closure continuity. -/
theorem inner_sigma3_T_op (u : V_plus S) :
    ⟪sigma3L2 S, T_op u⟫_ℝ = -⟪r1P2ScaledL2 S, C_op u⟫_ℝ := by
  have hclosed : IsClosed { p : GraphAmbient S |
      ⟪sigma3L2 S, p.snd⟫_ℝ = -⟪r1P2ScaledL2 S, p.fst⟫_ℝ } := by
    have h1 : Continuous (fun p : GraphAmbient S => ⟪sigma3L2 S, p.snd⟫_ℝ) :=
      (innerSL ℝ (sigma3L2 S)).continuous.comp
        (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous)
    have h2 : Continuous (fun p : GraphAmbient S => -⟪r1P2ScaledL2 S, p.fst⟫_ℝ) :=
      ((innerSL ℝ (r1P2ScaledL2 S)).continuous.comp
        (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous)).neg
    exact isClosed_eq h1 h2
  have hsub : (Submodule.span ℝ { p : GraphAmbient S | IsGraphPair0 S p.fst p.snd } : Set (GraphAmbient S)) ⊆
      { p : GraphAmbient S | ⟪sigma3L2 S, p.snd⟫_ℝ = -⟪r1P2ScaledL2 S, p.fst⟫_ℝ } := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro p ⟨N, u_seq, ⟨hsm, hodd, hsupp⟩, ha, hb⟩
      change ⟪sigma3L2 S, p.snd⟫_ℝ = -⟪r1P2ScaledL2 S, p.fst⟫_ℝ
      unfold sigma3L2 r1P2ScaledL2
      rw [singleMode_inner_left, singleMode_inner_left, hb 1, ha 2]
      have h0_sm : IsSmooth2D (u_seq 0) := (hsm 0).1
      have h0_per : IsPeriodic2Pi (u_seq 0) := (hsm 0).2
      have h2_sm : IsSmooth2D (u_seq 2) := (hsm 2).1
      have h2_per : IsPeriodic2Pi (u_seq 2) := (hsm 2).2
      -- Simplify the ℓ=1 mode of T_0 u_seq
      have hV1 : (fun θ ζ => if (1 : ℕ) = 0 then (0 : ℝ) else (legEigSqrt 1)⁻¹ * VparLeg S u_seq 1 θ ζ) =
          fun θ ζ =>
            (2 / Real.sqrt 15) * (S.parDeriv (u_seq 2) θ ζ - (3 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 2 θ ζ) +
            (1 / Real.sqrt 3) * S.parDeriv (u_seq 0) θ ζ := by
        ext θ ζ
        simp only [Nat.one_ne_zero, ↓reduceIte, legEigSqrt_one, inv_one, one_mul, VparLeg,
          Nat.reduceAdd, Nat.sub_self, legCoeff_two, legCoeff_one]
        ring
      rw [hV1]
      have hcB : Continuous (fun p : ℝ × ℝ => S.B p.1 p.2 / Real.sqrt 3) :=
        S.B_smooth.continuous.div_const _
      have hcT1 : Continuous (fun p : ℝ × ℝ =>
          (2 / Real.sqrt 15) * (S.parDeriv (u_seq 2) p.1 p.2 -
            (3 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * u_seq 2 p.1 p.2) +
          (1 / Real.sqrt 3) * S.parDeriv (u_seq 0) p.1 p.2) := by
        refine (continuous_const.mul ((isSmooth2D_parDeriv S h2_sm).continuous.sub
          ((continuous_const.mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.div
            S.B_smooth.continuous (fun q => ne_of_gt (S.B_pos q.1 q.2)))).mul h2_sm.continuous))).add
          (continuous_const.mul (isSmooth2D_parDeriv S h0_sm).continuous)
      have hcR1 : Continuous (fun p : ℝ × ℝ => S.parDeriv S.B p.1 p.2 / Real.sqrt 15) :=
        (isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _
      have hcC2 : Continuous (fun p : ℝ × ℝ => legEigSqrt 2 * u_seq 2 p.1 p.2) :=
        continuous_const.mul h2_sm.continuous
      rw [toL2_inner_eq_fsa S hcB hcT1, toL2_inner_eq_fsa S hcR1 hcC2]
      -- Compute by integration by parts!
      -- Term 0: ⟨(B/√3) * ((1/√3) b·∇u_0)⟩ = (1/3) ⟨B·∇u_0⟩ = 0
      have hterm0 : S.fsa (fun θ ζ => (S.B θ ζ / Real.sqrt 3) * ((1 / Real.sqrt 3) * S.parDeriv (u_seq 0) θ ζ)) = 0 := by
        have hfun : (fun θ ζ => (S.B θ ζ / Real.sqrt 3) * ((1 / Real.sqrt 3) * S.parDeriv (u_seq 0) θ ζ)) =
            fun θ ζ => (1 / 3 : ℝ) * S.BdotGrad (u_seq 0) θ ζ := by
          ext θ ζ
          unfold BoozerSurface.BdotGrad
          have h3ne : Real.sqrt 3 ≠ 0 := by positivity
          field_simp [h3ne]
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          ring
        rw [hfun, fsa_const_mul, fsa_BdotGrad_eq_zero S h0_sm h0_per, mul_zero]
      -- Term 2: IBP with f = B, g = u_2 gives ⟨B (b·∇u_2)⟩ = 0 since B(b·∇u_2) = B·∇u_2!
      have hB_u2 : S.fsa (fun θ ζ => S.B θ ζ * S.parDeriv (u_seq 2) θ ζ) = 0 :=
        fsa_BdotGrad_eq_zero S h2_sm h2_per
      -- Combine algebraically:
      have hsplit : (fun θ ζ =>
          (S.B θ ζ / Real.sqrt 3) *
            ((2 / Real.sqrt 15) * (S.parDeriv (u_seq 2) θ ζ -
              (3 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 2 θ ζ) +
             (1 / Real.sqrt 3) * S.parDeriv (u_seq 0) θ ζ)) =
          fun θ ζ =>
            ((2 / (Real.sqrt 3 * Real.sqrt 15)) * (S.B θ ζ * S.parDeriv (u_seq 2) θ ζ) -
             (3 / (Real.sqrt 3 * Real.sqrt 15)) * (S.parDeriv S.B θ ζ * u_seq 2 θ ζ)) +
            (S.B θ ζ / Real.sqrt 3) * ((1 / Real.sqrt 3) * S.parDeriv (u_seq 0) θ ζ) := by
        ext θ ζ
        have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
        have h3ne : Real.sqrt 3 ≠ 0 := by positivity
        have h15ne : Real.sqrt 15 ≠ 0 := by positivity
        field_simp [hBne, h3ne, h15ne]
      have hcA : Continuous (fun p : ℝ × ℝ =>
          (2 / (Real.sqrt 3 * Real.sqrt 15)) * (S.B p.1 p.2 * S.parDeriv (u_seq 2) p.1 p.2)) :=
        continuous_const.mul (S.B_smooth.continuous.mul (isSmooth2D_parDeriv S h2_sm).continuous)
      have hcB' : Continuous (fun p : ℝ × ℝ =>
          (3 / (Real.sqrt 3 * Real.sqrt 15)) * (S.parDeriv S.B p.1 p.2 * u_seq 2 p.1 p.2)) :=
        continuous_const.mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.mul h2_sm.continuous)
      have hc0 : Continuous (fun p : ℝ × ℝ =>
          (S.B p.1 p.2 / Real.sqrt 3) * ((1 / Real.sqrt 3) * S.parDeriv (u_seq 0) p.1 p.2)) :=
        hcB.mul (continuous_const.mul (isSmooth2D_parDeriv S h0_sm).continuous)
      rw [hsplit, fsa_add S (hcA.sub hcB') hc0, hterm0, add_zero, fsa_sub S hcA hcB',
        fsa_const_mul, fsa_const_mul, hB_u2, mul_zero, zero_sub]
      -- Match RHS: -(S.fsa ((b·∇B / √15) * (√3 * u_2)))
      have hrhs : (fun θ ζ => (S.parDeriv S.B θ ζ / Real.sqrt 15) * (legEigSqrt 2 * u_seq 2 θ ζ)) =
          fun θ ζ => (3 / (Real.sqrt 3 * Real.sqrt 15)) * (S.parDeriv S.B θ ζ * u_seq 2 θ ζ) := by
        ext θ ζ
        rw [legEigSqrt_two]
        have h3ne : Real.sqrt 3 ≠ 0 := by positivity
        have h15ne : Real.sqrt 15 ≠ 0 := by positivity
        field_simp [h3ne, h15ne]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      rw [hrhs, fsa_const_mul]
    · simp
    · intro x y _ _ hx hy
      change ⟪sigma3L2 S, x.snd⟫_ℝ = -⟪r1P2ScaledL2 S, x.fst⟫_ℝ at hx
      change ⟪sigma3L2 S, y.snd⟫_ℝ = -⟪r1P2ScaledL2 S, y.fst⟫_ℝ at hy
      change ⟪sigma3L2 S, x.snd + y.snd⟫_ℝ = -⟪r1P2ScaledL2 S, x.fst + y.fst⟫_ℝ
      rw [inner_add_right, inner_add_right]; linarith
    · intro r x _ hx
      change ⟪sigma3L2 S, x.snd⟫_ℝ = -⟪r1P2ScaledL2 S, x.fst⟫_ℝ at hx
      change ⟪sigma3L2 S, r • x.snd⟫_ℝ = -⟪r1P2ScaledL2 S, r • x.fst⟫_ℝ
      rw [real_inner_smul_right, real_inner_smul_right, hx]; ring
  exact closure_minimal hsub hclosed u.2

/-- Exact pairing `⟪σ_3, T(α P_2)⟫ = -(1/5) ⟨α (b·∇B)⟩_ψ`. -/
theorem inner_sigma3_T_mkVPlusP2 (α : ℝ → ℝ → ℝ) (hsm : IsSmooth2D α) (hper : IsPeriodic2Pi α) :
    ⟪sigma3L2 S, T_op (mkVPlusP2 S α hsm hper)⟫_ℝ =
      -(1 / 5 : ℝ) * S.fsa (fun θ ζ => α θ ζ * S.parDeriv S.B θ ζ) := by
  rw [inner_sigma3_T_op]
  change -⟪singleMode S 2 (toL2 S (fun θ ζ => S.parDeriv S.B θ ζ / Real.sqrt 15)),
           singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ))⟫_ℝ = _
  rw [singleMode_inner_same, toL2_inner_eq_fsa S ((isSmooth2D_parDeriv S S.B_smooth).continuous.div_const _)
    (continuous_const.mul hsm.continuous)]
  have hfun : (fun θ ζ => (S.parDeriv S.B θ ζ / Real.sqrt 15) * (Real.sqrt (3 / 5) * α θ ζ)) =
      fun θ ζ => (1 / 5 : ℝ) * (α θ ζ * S.parDeriv S.B θ ζ) := by
    ext θ ζ
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have h15 : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [h15]
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [h3ne, h5ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  rw [hfun, fsa_const_mul]; ring

/-- **Closed-Graph `P_3` Adjoint Identity (Key to Law 1(iii) QS Rigidity):**
If `w ∈ V_plus S` has `T_op w = 0` and `C_op w = (√(3/5) α) P̂_2` for smooth `2π`-periodic `α`,
then `b · ∇(B α) ≡ 0` everywhere on `𝕋²`!
(Because `P_0` does NOT couple to `P_3` in `V_∥`, the isotropic part drops out identically!) -/
theorem parDeriv_B_mul_eq_zero_of_kerT_P2 {w : V_plus S} {α : ℝ → ℝ → ℝ}
    (hα_sm : IsSmooth2D α) (hα_per : IsPeriodic2Pi α)
    (hTw : T_op w = 0)
    (hCw : C_op w = singleMode S 2 (toL2 S (fun θ ζ => Real.sqrt (3 / 5) * α θ ζ))) :
    ∀ θ ζ : ℝ, S.parDeriv (fun t z => S.B t z * α t z) θ ζ = 0 := by
  have htest : ∀ (ψ : ℝ → ℝ → ℝ), IsSmooth2D ψ → IsPeriodic2Pi ψ →
      S.fsa (fun θ ζ => (S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ) * ψ θ ζ) = 0 := by
    intro ψ hψ_sm hψ_per
    set g2 : ℝ → ℝ → ℝ := fun θ ζ =>
      -(legCoeff 3 / (Real.sqrt 6 * Real.sqrt 3)) *
        (S.parDeriv ψ θ ζ - 2 * ψ θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ))
    set g4 : ℝ → ℝ → ℝ := fun θ ζ =>
      -(legCoeff 4 / (Real.sqrt 6 * legEigSqrt 4)) *
        (S.parDeriv ψ θ ζ + (3 / 2 : ℝ) * ψ θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ))
    set v : PhaseSpace S := singleMode S 2 (toL2 S g2) + singleMode S 4 (toL2 S g4)
    have hclosed : IsClosed { p : GraphAmbient S |
        ⟪singleMode S 3 (toL2 S ψ), p.snd⟫_ℝ = ⟪v, p.fst⟫_ℝ } := by
      have h1 : Continuous (fun p : GraphAmbient S => ⟪singleMode S 3 (toL2 S ψ), p.snd⟫_ℝ) :=
        (innerSL ℝ (singleMode S 3 (toL2 S ψ))).continuous.comp
          (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous)
      have h2 : Continuous (fun p : GraphAmbient S => ⟪v, p.fst⟫_ℝ) :=
        (innerSL ℝ v).continuous.comp
          (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous)
      exact isClosed_eq h1 h2
    have hg2_c : Continuous (fun p : ℝ × ℝ => g2 p.1 p.2) :=
      continuous_const.mul ((isSmooth2D_parDeriv S hψ_sm).continuous.sub
        ((continuous_const.mul hψ_sm.continuous).mul
          ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
            (fun q => ne_of_gt (S.B_pos q.1 q.2)))))
    have hg4_c : Continuous (fun p : ℝ × ℝ => g4 p.1 p.2) :=
      continuous_const.mul ((isSmooth2D_parDeriv S hψ_sm).continuous.add
        ((continuous_const.mul hψ_sm.continuous).mul
          ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
            (fun q => ne_of_gt (S.B_pos q.1 q.2)))))
    have hsub : (Submodule.span ℝ { p : GraphAmbient S | IsGraphPair0 S p.fst p.snd } : Set (GraphAmbient S)) ⊆
        { p : GraphAmbient S | ⟪singleMode S 3 (toL2 S ψ), p.snd⟫_ℝ = ⟪v, p.fst⟫_ℝ } := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro p ⟨N, u_seq, ⟨hsm, hodd, hsupp⟩, ha, hb⟩
        change ⟪singleMode S 3 (toL2 S ψ), p.snd⟫_ℝ = ⟪v, p.fst⟫_ℝ
        unfold v
        rw [inner_add_left, singleMode_inner_left, singleMode_inner_left, singleMode_inner_left,
          hb 3, ha 2, ha 4]
        have h2_sm := (hsm 2).1; have h2_per := (hsm 2).2
        have h4_sm := (hsm 4).1; have h4_per := (hsm 4).2
        have hV3 : (fun θ ζ => if (3 : ℕ) = 0 then (0 : ℝ) else (legEigSqrt 3)⁻¹ * VparLeg S u_seq 3 θ ζ) =
            fun θ ζ =>
              (legCoeff 4 / Real.sqrt 6) *
                (S.parDeriv (u_seq 4) θ ζ - (5 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 4 θ ζ) +
              (legCoeff 3 / Real.sqrt 6) *
                (S.parDeriv (u_seq 2) θ ζ + (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 2 θ ζ) := by
          ext θ ζ
          simp only [Nat.reduceEqDiff, ↓reduceIte, legEigSqrt_three, VparLeg,
            Nat.reduceAdd, Nat.reduceSub]
          ring
        rw [hV3]
        have hcV3 : Continuous (fun p : ℝ × ℝ =>
            (legCoeff 4 / Real.sqrt 6) *
              (S.parDeriv (u_seq 4) p.1 p.2 - (5 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * u_seq 4 p.1 p.2) +
            (legCoeff 3 / Real.sqrt 6) *
              (S.parDeriv (u_seq 2) p.1 p.2 + (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * u_seq 2 p.1 p.2)) := by
          refine (continuous_const.mul ((isSmooth2D_parDeriv S h4_sm).continuous.sub
            ((continuous_const.mul ((isSmooth2D_parDeriv S S.B_smooth).continuous.div
              S.B_smooth.continuous (fun q => ne_of_gt (S.B_pos q.1 q.2)))).mul h4_sm.continuous))).add
            (continuous_const.mul ((isSmooth2D_parDeriv S h2_sm).continuous.add
              (((isSmooth2D_parDeriv S S.B_smooth).continuous.div
                S.B_smooth.continuous (fun q => ne_of_gt (S.B_pos q.1 q.2))).mul h2_sm.continuous)))
        rw [toL2_inner_eq_fsa S hψ_sm.continuous hcV3,
          toL2_inner_eq_fsa S hg2_c (continuous_const.mul h2_sm.continuous),
          toL2_inner_eq_fsa S hg4_c (continuous_const.mul h4_sm.continuous)]
        have hibp2 := fsa_parDeriv_ibp S hψ_sm hψ_per h2_sm h2_per
        have hibp4 := fsa_parDeriv_ibp S hψ_sm hψ_per h4_sm h4_per
        have hdiff : S.fsa (fun θ ζ =>
            (ψ θ ζ * ((legCoeff 4 / Real.sqrt 6) *
              (S.parDeriv (u_seq 4) θ ζ - (5 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 4 θ ζ) +
            (legCoeff 3 / Real.sqrt 6) *
              (S.parDeriv (u_seq 2) θ ζ + (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 2 θ ζ))) -
            (g2 θ ζ * (legEigSqrt 2 * u_seq 2 θ ζ) + g4 θ ζ * (legEigSqrt 4 * u_seq 4 θ ζ))) = 0 := by
          have hident : (fun θ ζ =>
              (ψ θ ζ * ((legCoeff 4 / Real.sqrt 6) *
                (S.parDeriv (u_seq 4) θ ζ - (5 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 4 θ ζ) +
              (legCoeff 3 / Real.sqrt 6) *
                (S.parDeriv (u_seq 2) θ ζ + (S.parDeriv S.B θ ζ / S.B θ ζ) * u_seq 2 θ ζ))) -
              (g2 θ ζ * (legEigSqrt 2 * u_seq 2 θ ζ) + g4 θ ζ * (legEigSqrt 4 * u_seq 4 θ ζ))) =
            fun θ ζ =>
              (legCoeff 3 / Real.sqrt 6) *
                (ψ θ ζ * S.parDeriv (u_seq 2) θ ζ + u_seq 2 θ ζ * S.parDeriv ψ θ ζ -
                  ψ θ ζ * u_seq 2 θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) +
              (legCoeff 4 / Real.sqrt 6) *
                (ψ θ ζ * S.parDeriv (u_seq 4) θ ζ + u_seq 4 θ ζ * S.parDeriv ψ θ ζ -
                  ψ θ ζ * u_seq 4 θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) := by
            ext θ ζ
            simp only [g2, g4, legEigSqrt_two]
            have h3ne : Real.sqrt 3 ≠ 0 := by positivity
            have h6ne : Real.sqrt 6 ≠ 0 := by positivity
            have h4ne : legEigSqrt 4 ≠ 0 := by unfold legEigSqrt; positivity
            field_simp [h3ne, h6ne, h4ne]
            ring
          rw [hident]
          have hcI2 : Continuous (fun p : ℝ × ℝ =>
              (legCoeff 3 / Real.sqrt 6) *
                (ψ p.1 p.2 * S.parDeriv (u_seq 2) p.1 p.2 + u_seq 2 p.1 p.2 * S.parDeriv ψ p.1 p.2 -
                  ψ p.1 p.2 * u_seq 2 p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2))) :=
            continuous_const.mul (((hψ_sm.continuous.mul (isSmooth2D_parDeriv S h2_sm).continuous).add
              (h2_sm.continuous.mul (isSmooth2D_parDeriv S hψ_sm).continuous)).sub
              ((hψ_sm.continuous.mul h2_sm.continuous).mul
                ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
                  (fun q => ne_of_gt (S.B_pos q.1 q.2)))))
          have hcI4 : Continuous (fun p : ℝ × ℝ =>
              (legCoeff 4 / Real.sqrt 6) *
                (ψ p.1 p.2 * S.parDeriv (u_seq 4) p.1 p.2 + u_seq 4 p.1 p.2 * S.parDeriv ψ p.1 p.2 -
                  ψ p.1 p.2 * u_seq 4 p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2))) :=
            continuous_const.mul (((hψ_sm.continuous.mul (isSmooth2D_parDeriv S h4_sm).continuous).add
              (h4_sm.continuous.mul (isSmooth2D_parDeriv S hψ_sm).continuous)).sub
              ((hψ_sm.continuous.mul h4_sm.continuous).mul
                ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
                  (fun q => ne_of_gt (S.B_pos q.1 q.2)))))
          rw [fsa_add S hcI2 hcI4, fsa_const_mul, fsa_const_mul, hibp2, hibp4, mul_zero, mul_zero, add_zero]
        have hcL : Continuous (fun p : ℝ × ℝ =>
            ψ p.1 p.2 * ((legCoeff 4 / Real.sqrt 6) *
              (S.parDeriv (u_seq 4) p.1 p.2 - (5 / 2 : ℝ) * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * u_seq 4 p.1 p.2) +
            (legCoeff 3 / Real.sqrt 6) *
              (S.parDeriv (u_seq 2) p.1 p.2 + (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2) * u_seq 2 p.1 p.2))) :=
          hψ_sm.continuous.mul hcV3
        have hcR1 : Continuous (fun p : ℝ × ℝ => g2 p.1 p.2 * (legEigSqrt 2 * u_seq 2 p.1 p.2)) :=
          hg2_c.mul (continuous_const.mul h2_sm.continuous)
        have hcR2 : Continuous (fun p : ℝ × ℝ => g4 p.1 p.2 * (legEigSqrt 4 * u_seq 4 p.1 p.2)) :=
          hg4_c.mul (continuous_const.mul h4_sm.continuous)
        have hcR : Continuous (fun p : ℝ × ℝ =>
            g2 p.1 p.2 * (legEigSqrt 2 * u_seq 2 p.1 p.2) + g4 p.1 p.2 * (legEigSqrt 4 * u_seq 4 p.1 p.2)) :=
          hcR1.add hcR2
        rw [fsa_sub S hcL hcR, fsa_add S hcR1 hcR2] at hdiff
        linarith
      · simp
      · intro x y _ _ hx hy
        change ⟪singleMode S 3 (toL2 S ψ), x.snd⟫_ℝ = ⟪v, x.fst⟫_ℝ at hx
        change ⟪singleMode S 3 (toL2 S ψ), y.snd⟫_ℝ = ⟪v, y.fst⟫_ℝ at hy
        change ⟪singleMode S 3 (toL2 S ψ), x.snd + y.snd⟫_ℝ = ⟪v, x.fst + y.fst⟫_ℝ
        rw [inner_add_right, inner_add_right]; linarith
      · intro r x _ hx
        change ⟪singleMode S 3 (toL2 S ψ), x.snd⟫_ℝ = ⟪v, x.fst⟫_ℝ at hx
        change ⟪singleMode S 3 (toL2 S ψ), r • x.snd⟫_ℝ = ⟪v, r • x.fst⟫_ℝ
        rw [real_inner_smul_right, real_inner_smul_right, hx]
    have hw_eq : ⟪singleMode S 3 (toL2 S ψ), T_op w⟫_ℝ = ⟪v, C_op w⟫_ℝ :=
      closure_minimal hsub hclosed w.2
    rw [hTw, inner_zero_right, hCw] at hw_eq
    unfold v at hw_eq
    rw [inner_add_left, singleMode_inner_same, singleMode_inner_ne S (by decide), add_zero,
      toL2_inner_eq_fsa S hg2_c (continuous_const.mul hα_sm.continuous)] at hw_eq
    have hibp := fsa_parDeriv_ibp S hψ_sm hψ_per hα_sm hα_per
    set c0 : ℝ := Real.sqrt (3 / 5) * (legCoeff 3 / (Real.sqrt 6 * Real.sqrt 3))
    have hc0_ne : c0 ≠ 0 := by
      simp only [c0, legCoeff_three]
      positivity
    have hrew : (fun θ ζ => g2 θ ζ * (Real.sqrt (3 / 5) * α θ ζ)) =
        fun θ ζ =>
          c0 * ((S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ) * ψ θ ζ) -
          c0 * (ψ θ ζ * S.parDeriv α θ ζ + α θ ζ * S.parDeriv ψ θ ζ -
            ψ θ ζ * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) := by
      ext θ ζ
      simp only [g2, c0]
      rw [parDeriv_mul S S.B_smooth hα_sm θ ζ]
      have hBne : S.B θ ζ ≠ 0 := ne_of_gt (S.B_pos θ ζ)
      field_simp [hBne]
      ring
    have hBα_sm : IsSmooth2D (fun t z => S.B t z * α t z) := S.B_smooth.mul hα_sm
    have hc1 : Continuous (fun p : ℝ × ℝ =>
        c0 * ((S.parDeriv (fun t z => S.B t z * α t z) p.1 p.2 / S.B p.1 p.2) * ψ p.1 p.2)) :=
      continuous_const.mul (((isSmooth2D_parDeriv S hBα_sm).continuous.div
        S.B_smooth.continuous (fun q => ne_of_gt (S.B_pos q.1 q.2))).mul hψ_sm.continuous)
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        c0 * (ψ p.1 p.2 * S.parDeriv α p.1 p.2 + α p.1 p.2 * S.parDeriv ψ p.1 p.2 -
          ψ p.1 p.2 * α p.1 p.2 * (S.parDeriv S.B p.1 p.2 / S.B p.1 p.2))) :=
      continuous_const.mul (((hψ_sm.continuous.mul (isSmooth2D_parDeriv S hα_sm).continuous).add
        (hα_sm.continuous.mul (isSmooth2D_parDeriv S hψ_sm).continuous)).sub
        ((hψ_sm.continuous.mul hα_sm.continuous).mul
          ((isSmooth2D_parDeriv S S.B_smooth).continuous.div S.B_smooth.continuous
            (fun q => ne_of_gt (S.B_pos q.1 q.2)))))
    rw [hrew, fsa_sub S hc1 hc2, fsa_const_mul, fsa_const_mul, hibp, mul_zero, sub_zero] at hw_eq
    exact (mul_eq_zero.mp hw_eq.symm).resolve_left hc0_ne
  set ψ : ℝ → ℝ → ℝ := fun θ ζ => S.parDeriv (fun t z => S.B t z * α t z) θ ζ / S.B θ ζ
  have hBα_sm : IsSmooth2D (fun t z => S.B t z * α t z) := S.B_smooth.mul hα_sm
  have hψ_sm : IsSmooth2D ψ :=
    (isSmooth2D_parDeriv S hBα_sm).div S.B_smooth (fun p => ne_of_gt (S.B_pos p.1 p.2))
  have hψ_per : IsPeriodic2Pi ψ := by
    intro θ ζ
    have hprod_per : IsPeriodic2Pi (fun t z => S.B t z * α t z) := fun t z =>
      ⟨by simp [(S.B_periodic t z).1, (hα_per t z).1],
       by simp [(S.B_periodic t z).2, (hα_per t z).2]⟩
    have hp := isPeriodic2Pi_parDeriv S hprod_per θ ζ
    have hB := S.B_periodic θ ζ
    exact ⟨by simp [ψ, hp.1, hB.1], by simp [ψ, hp.2, hB.2]⟩
  have hsq : S.fsa (fun θ ζ => (ψ θ ζ) ^ 2) = 0 := by
    have h := htest ψ hψ_sm hψ_per
    convert h using 2; ext θ ζ; ring
  have hψ0 := (fsa_sq_eq_zero_iff S hψ_sm.continuous hψ_per).mp hsq
  intro θ ζ
  have h := hψ0 θ ζ
  simp only [ψ] at h
  exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt (S.B_pos θ ζ))

end L2Bridge

end NeoclassicalLaws
