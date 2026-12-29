-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import NeoclassicalLaws.BoozerCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Concrete Non-Vacuous Witnesses for All Core Structures

Verifies that every core structure in `NeoclassicalLaws.Defs` admits concrete,
non-degenerate witnesses matching the physical regimes of the paper:
- `tokamakSurface`: non-constant exact axisymmetric/quasisymmetric Boozer surface
  `B(θ, ζ) = 1 - (1/4) cos θ` with irrational `ι = √2`;
- `nonQSSurface`: non-constant non-quasisymmetric Boozer surface
  `B(θ, ζ) = 1 - (1/4)(cos θ + cos ζ)` with irrational `ι = √2`;
- `twoHarmonicSurface`: the Law 3(ii) sharpness family `B(θ, ζ) = 1 - ε cos(Nζ) - δ cos θ`;
- `twoSpeciesPlasma`: quasineutral 2-species `e–i` plasma (`m = (1, 16), q = (-1, 1), n = (1, 1), T = 1`);
- `multiSpeciesZeroErWitness`: non-degenerate `MultiSpeciesZeroEr` on `tokamakSurface` with `σ_Sp > σ_nc > 0`;
- `finiteErMonoWitness`: non-degenerate `FiniteErMonoSystem` at `E_r = 1 ≠ 0` with `0 < D33 < D33_Sp`;
- `finiteErMultiSpeciesWitness`: non-degenerate `FiniteErMultiSpecies` at `E_r = 1 ≠ 0`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

namespace NeoclassicalLaws

/-! ## 1. Concrete Boozer Flux Surfaces -/

lemma isSmooth2D_B_tokamak (ε : ℝ) : IsSmooth2D (B_tokamak ε) := by
  unfold IsSmooth2D B_tokamak
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hcos : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.1) := Real.contDiff_cos.comp h1
  exact contDiff_const.sub (contDiff_const.mul hcos)

lemma isPeriodic2Pi_B_tokamak (ε : ℝ) : IsPeriodic2Pi (B_tokamak ε) := by
  intro θ ζ
  simp [B_tokamak, Real.cos_add_two_pi]

/-- Concrete non-constant exact axisymmetric (quasisymmetric) Boozer surface
`B(θ, ζ) = 1 - (1/4) cos θ`, `G = 1`, `I = 0`, `ι = √2`. -/
noncomputable def tokamakSurface : BoozerSurface where
  B := B_tokamak (1 / 4)
  G := 1
  I := 0
  ι := Real.sqrt 2
  B_smooth := isSmooth2D_B_tokamak (1 / 4)
  B_periodic := isPeriodic2Pi_B_tokamak (1 / 4)
  B_pos := fun θ _ => by
    have h := Real.cos_le_one θ
    unfold B_tokamak
    linarith
  C_B_pos := by norm_num

lemma tokamakSurface_not_const : ¬ tokamakSurface.IsConstB := by
  rintro ⟨c, hc⟩
  have h0 := hc 0 0
  have hpi := hc Real.pi 0
  simp [tokamakSurface, B_tokamak] at h0 hpi
  linarith

lemma tokamakSurface_irrational : Irrational tokamakSurface.ι := by
  simpa [tokamakSurface] using irrational_sqrt_two

lemma tokamakSurface_stellaratorSymm : tokamakSurface.IsStellaratorSymm := by
  intro θ ζ
  simp [tokamakSurface, B_tokamak, Real.cos_neg]

lemma tokamakSurface_singleHelicity : tokamakSurface.IsSingleHelicity 1 0 := by
  refine ⟨Or.inl one_ne_zero, fun x => 1 - (1 / 4 : ℝ) * Real.cos x, fun θ ζ => ?_⟩
  simp [tokamakSurface, B_tokamak]

lemma tokamakSurface_twoTermQS : tokamakSurface.IsTwoTermQS (1 / Real.sqrt 2) := by
  intro θ ζ
  have hdθ : dθ tokamakSurface.B θ ζ = (1 / 4 : ℝ) * Real.sin θ := by
    unfold dθ
    have h : HasDerivAt (fun t : ℝ => 1 - (1 / 4 : ℝ) * Real.cos t)
        (0 - (1 / 4 : ℝ) * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ (1 : ℝ)).sub ((Real.hasDerivAt_cos θ).const_mul (1 / 4 : ℝ))
    have heq : (fun t : ℝ => tokamakSurface.B t ζ) = fun t : ℝ => 1 - (1 / 4 : ℝ) * Real.cos t := rfl
    rw [heq, h.deriv]
    ring
  have hdζ : dζ tokamakSurface.B θ ζ = 0 := by
    unfold dζ
    have heq : (fun z : ℝ => tokamakSurface.B θ z) = fun _ : ℝ => 1 - (1 / 4 : ℝ) * Real.cos θ := rfl
    rw [heq, deriv_const]
  have hBpos : 0 < tokamakSurface.B θ ζ := tokamakSurface.B_pos θ ζ
  have hBne : tokamakSurface.B θ ζ ≠ 0 := ne_of_gt hBpos
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  simp only [BoozerSurface.gamma, BoozerSurface.parDeriv, BoozerSurface.C_B, hdθ, hdζ]
  change (1 * ((1 / 4) * Real.sin θ) - 0 * 0) / ((1 + Real.sqrt 2 * 0) * tokamakSurface.B θ ζ) =
    1 / Real.sqrt 2 * (tokamakSurface.B θ ζ / (1 + Real.sqrt 2 * 0) *
      (Real.sqrt 2 * ((1 / 4) * Real.sin θ) + 0)) / tokamakSurface.B θ ζ ^ 2
  field_simp [hBne, hsqrt]
  ring

lemma isSmooth2D_B_symmNonQS (ε : ℝ) : IsSmooth2D (B_symmNonQS ε) := by
  unfold IsSmooth2D B_symmNonQS
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
  exact contDiff_const.sub (contDiff_const.mul (h1.add h2))

lemma isPeriodic2Pi_B_symmNonQS (ε : ℝ) : IsPeriodic2Pi (B_symmNonQS ε) := by
  intro θ ζ
  simp [B_symmNonQS, Real.cos_add_two_pi]

/-- Concrete non-constant non-quasisymmetric Boozer surface `B(θ, ζ) = 1 - (1/4)(cos θ + cos ζ)`
with `G = 1`, `I = 0`, `ι = √2` (Law 3(i) symmetric non-QS example). -/
noncomputable def nonQSSurface : BoozerSurface where
  B := B_symmNonQS (1 / 4)
  G := 1
  I := 0
  ι := Real.sqrt 2
  B_smooth := isSmooth2D_B_symmNonQS (1 / 4)
  B_periodic := isPeriodic2Pi_B_symmNonQS (1 / 4)
  B_pos := fun θ ζ => by
    have h1 := Real.cos_le_one θ
    have h2 := Real.cos_le_one ζ
    unfold B_symmNonQS
    linarith
  C_B_pos := by norm_num

lemma nonQSSurface_not_const : ¬ nonQSSurface.IsConstB := by
  rintro ⟨c, hc⟩
  have h0 := hc 0 0
  have hpi := hc Real.pi 0
  simp [nonQSSurface, B_symmNonQS] at h0 hpi
  linarith

lemma nonQSSurface_not_QS : ¬ nonQSSurface.IsQuasisymmetric := by
  rintro ⟨K, hK⟩
  have hdθ : ∀ θ ζ, dθ nonQSSurface.B θ ζ = (1 / 4 : ℝ) * Real.sin θ := by
    intro θ ζ
    unfold dθ
    have h : HasDerivAt (fun t : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos t + Real.cos ζ))
        (0 - (1 / 4 : ℝ) * (-Real.sin θ + 0)) θ :=
      (hasDerivAt_const θ (1 : ℝ)).sub
        (((Real.hasDerivAt_cos θ).add (hasDerivAt_const θ _)).const_mul (1 / 4 : ℝ))
    have heq : (fun t : ℝ => nonQSSurface.B t ζ) =
        fun t : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos t + Real.cos ζ) := rfl
    rw [heq, h.deriv]; ring
  have hdζ : ∀ θ ζ, dζ nonQSSurface.B θ ζ = (1 / 4 : ℝ) * Real.sin ζ := by
    intro θ ζ
    unfold dζ
    have h : HasDerivAt (fun z : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos θ + Real.cos z))
        (0 - (1 / 4 : ℝ) * (0 + -Real.sin ζ)) ζ :=
      (hasDerivAt_const ζ (1 : ℝ)).sub
        (((hasDerivAt_const ζ _).add (Real.hasDerivAt_cos ζ)).const_mul (1 / 4 : ℝ))
    have heq : (fun z : ℝ => nonQSSurface.B θ z) =
        fun z : ℝ => 1 - (1 / 4 : ℝ) * (Real.cos θ + Real.cos z) := rfl
    rw [heq, h.deriv]; ring
  have h1 := hK (Real.pi / 2) 0
  have h2 := hK 0 (Real.pi / 2)
  have hB1 : nonQSSurface.B (Real.pi / 2) 0 ≠ 0 := ne_of_gt (nonQSSurface.B_pos _ _)
  have hB2 : nonQSSurface.B 0 (Real.pi / 2) ≠ 0 := ne_of_gt (nonQSSurface.B_pos _ _)
  simp only [BoozerSurface.gamma, BoozerSurface.parDeriv, BoozerSurface.C_B, hdθ, hdζ,
    Real.sin_pi_div_two, Real.sin_zero] at h1 h2
  change (1 * ((1 / 4) * 1) - 0 * ((1 / 4) * 0)) / ((1 + Real.sqrt 2 * 0) * nonQSSurface.B (Real.pi / 2) 0) =
    K * (nonQSSurface.B (Real.pi / 2) 0 / (1 + Real.sqrt 2 * 0) * (Real.sqrt 2 * ((1 / 4) * 1) + (1 / 4) * 0)) /
      nonQSSurface.B (Real.pi / 2) 0 ^ 2 at h1
  change (1 * ((1 / 4) * 0) - 0 * ((1 / 4) * 1)) / ((1 + Real.sqrt 2 * 0) * nonQSSurface.B 0 (Real.pi / 2)) =
    K * (nonQSSurface.B 0 (Real.pi / 2) / (1 + Real.sqrt 2 * 0) * (Real.sqrt 2 * ((1 / 4) * 0) + (1 / 4) * 1)) /
      nonQSSurface.B 0 (Real.pi / 2) ^ 2 at h2
  have hK0 : K = 0 := by
    field_simp [hB2] at h2
    linarith
  rw [hK0] at h1
  field_simp [hB1] at h1
  linarith

lemma isSmooth2D_B_twoHarmonic (ε δ : ℝ) (N : ℕ) : IsSmooth2D (B_twoHarmonic ε δ N) := by
  unfold IsSmooth2D B_twoHarmonic
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos ((N : ℝ) * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  exact (contDiff_const.sub (contDiff_const.mul h1)).sub (contDiff_const.mul h2)

lemma isPeriodic2Pi_B_twoHarmonic (ε δ : ℝ) (N : ℕ) : IsPeriodic2Pi (B_twoHarmonic ε δ N) := by
  intro θ ζ
  constructor
  · simp [B_twoHarmonic, Real.cos_add_two_pi]
  · unfold B_twoHarmonic
    have h : (N : ℝ) * (ζ + 2 * Real.pi) = (N : ℝ) * ζ + (N : ℕ) * (2 * Real.pi) := by ring
    rw [h, Real.cos_add_nat_mul_two_pi]

/-- Concrete Law 3(ii) two-harmonic scalar Boozer family `B(θ, ζ) = 1 - ε cos(Nζ) - δ cos θ`
with `G = 1, I = 0`, `0 < δ < ε < 1/4`, `N ≥ 1`. -/
noncomputable def twoHarmonicSurface (ε δ ι : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1 / 4) : BoozerSurface where
  B := B_twoHarmonic ε δ N
  G := 1
  I := 0
  ι := ι
  B_smooth := isSmooth2D_B_twoHarmonic ε δ N
  B_periodic := isPeriodic2Pi_B_twoHarmonic ε δ N
  B_pos := fun θ ζ => by
    have h1 := Real.cos_le_one ((N : ℝ) * ζ)
    have h2 := Real.cos_le_one θ
    unfold B_twoHarmonic
    nlinarith
  C_B_pos := by norm_num

/-! ## 2. Concrete Quasineutral Multi-Species Plasma Witness -/

/-- Concrete 2-species quasineutral `e–i` plasma (`m = (1, 16)`, `q = (-1, 1)`, `n = (1, 1)`, `T = 1`). -/
def twoSpeciesPlasma : PlasmaParams 2 where
  m := ![1, 16]
  q := ![-1, 1]
  n := ![1, 1]
  T := 1
  m_pos := fun a => by fin_cases a <;> norm_num
  q_ne_zero := fun a => by fin_cases a <;> norm_num
  n_pos := fun a => by fin_cases a <;> norm_num
  T_pos := by norm_num
  quasineutral := by simp [Fin.sum_univ_two]

/-! ## 3. Concrete Non-Vacuous Witnesses for Multi-Species and Finite-`E_r` Systems -/

/-- Parity involution `J(x₀, x₁) = (x₀, -x₁)` on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def parity2 : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  LinearMap.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (x.fst, -x.snd)
      map_add' := fun x y => by apply WithLp.ofLp_injective; ext <;> simp; ring
      map_smul' := fun r x => by apply WithLp.ofLp_injective; ext <;> simp }
    (fun x y => by simp [WithLp.prod_inner_apply])

/-- Skew-adjoint streaming operator `V(x₀, x₁) = (x₁, -x₀)` on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def skewV2 : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x.snd, -x.fst)
  map_add' x y := by apply WithLp.ofLp_injective; ext <;> simp; ring
  map_smul' r x := by apply WithLp.ofLp_injective; ext <;> simp

/-- Concrete non-degenerate `MultiSpeciesZeroEr` witness on `tokamakSurface` with
`twoSpeciesPlasma`, 1 radial drive, and strictly ordered conductivities `σ_Sp = 1 > σ_nc = 1/2 > 0`. -/
noncomputable def multiSpeciesZeroErWitness : MultiSpeciesZeroEr tokamakSurface 2 1 where
  params := twoSpeciesPlasma
  H := WithLp 2 (ℝ × ℝ)
  H_diss := WithLp 2 (ℝ × ℝ)
  embedK := LinearMap.id
  J := parity2
  J_diss := parity2
  J_invol := fun u => by apply WithLp.ofLp_injective; ext <;> simp [parity2]
  J_diss_invol := fun x => by apply WithLp.ofLp_injective; ext <;> simp [parity2]
  embedK_J := fun _ => rfl
  V := skewV2
  V_skew := fun u v => by simp [skewV2, WithLp.prod_inner_apply]
  JV_J := fun u => by apply WithLp.ofLp_injective; ext <;> simp [parity2, skewV2]
  s_rad := fun _ => WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  s_E := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  J_s_rad := fun _ => by apply WithLp.ofLp_injective; ext <;> simp [parity2]
  J_s_E := by apply WithLp.ofLp_injective; ext <;> simp [parity2]
  g_rad := fun _ => WithLp.toLp 2 ((1 / 2 : ℝ), (1 / 2 : ℝ))
  g_E := WithLp.toLp 2 (-(1 / 2 : ℝ), (1 / 2 : ℝ))
  eq_g_rad := fun _ u => by simp [skewV2, WithLp.prod_inner_apply]; ring
  eq_g_E := fun u => by simp [skewV2, WithLp.prod_inner_apply]; ring
  g_Sp := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  J_g_Sp := by apply WithLp.ofLp_injective; ext <;> simp [parity2]
  eq_g_Sp := fun u => by simp
  S_PS := ⊥
  S_PS_closed := isClosed_singleton
  S_PS_odd := fun w hw => by have hw0 : w = 0 := hw; simp [hw0]
  kerK_plus := ⊥
  kerK_plus_even := fun k hk => by have hk0 : k = 0 := hk; simp [hk0]
  kerK_plus_ann := fun k hk => by have hk0 : k = 0 := hk; simp [hk0]
  S_PS_ann_spitzer := fun w hw => by have hw0 : w = 0 := hw; simp [hw0]
  S_PS_ann_of_continuity := fun w _ hw _ => by have hw0 : w = 0 := hw; simp [hw0]
  spitzer_streaming_zero_iff := by
    constructor
    · rintro ⟨k, hk, hV⟩
      have hk0 : k = 0 := hk
      rw [hk0, add_zero] at hV
      have h0 := congrArg WithLp.fst hV
      simp [skewV2] at h0
    · intro hconst; exact False.elim (tokamakSurface_not_const hconst)

lemma multiSpeciesZeroErWitness_nondegenerate :
    multiSpeciesZeroErWitness.sigma_nc = 1 / 2 ∧
    multiSpeciesZeroErWitness.sigma_Sp = 1 ∧
    multiSpeciesZeroErWitness.L_rad 0 0 = 1 / 2 ∧
    multiSpeciesZeroErWitness.L_BS 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ⟪(WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) : WithLp 2 (ℝ × ℝ)),
      WithLp.toLp 2 (-(1 / 2 : ℝ), (1 / 2 : ℝ))⟫_ℝ = 1 / 2
    rw [WithLp.prod_inner_apply]; norm_num
  · change ⟪(WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) : WithLp 2 (ℝ × ℝ)),
      WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))⟫_ℝ = 1
    rw [WithLp.prod_inner_apply]; norm_num
  · change ⟪(WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) : WithLp 2 (ℝ × ℝ)),
      WithLp.toLp 2 ((1 / 2 : ℝ), (1 / 2 : ℝ))⟫_ℝ = 1 / 2
    rw [WithLp.prod_inner_apply]; norm_num
  · change ⟪(WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) : WithLp 2 (ℝ × ℝ)),
      WithLp.toLp 2 ((1 / 2 : ℝ), (1 / 2 : ℝ))⟫_ℝ = 1 / 2
    rw [WithLp.prod_inner_apply]; norm_num

/-- Concrete 3D Hilbert space `WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))` for finite-`E_r` witnesses. -/
abbrev R3L2 := WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))

/-- Parity involution `J(x₀, x₁, x₂) = (x₀, x₁, -x₂)` on `R3L2`. -/
noncomputable def parity3 : R3L2 →ₗᵢ[ℝ] R3L2 :=
  LinearMap.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (x.fst, WithLp.toLp 2 (x.snd.fst, -x.snd.snd))
      map_add' := fun x y => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · rfl
        · apply WithLp.ofLp_injective; ext <;> simp; ring
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · rfl
        · apply WithLp.ofLp_injective; ext <;> simp }
    (fun x y => by simp [WithLp.prod_inner_apply])

/-- Skew-adjoint finite-`E_r` operator `V_tot(Er)(x₀, x₁, x₂) = (Er x₁ + x₂, -Er x₀, -x₀)` on `R3L2`
splitting into parity-flipping `V_∥(x₀, x₁, x₂) = (x₂, 0, -x₀)` and parity-preserving
`V_E(Er)(x₀, x₁, x₂) = (Er x₁, -Er x₀, 0)`. -/
noncomputable def skewV3 (Er : ℝ) : R3L2 →ₗ[ℝ] R3L2 where
  toFun x := WithLp.toLp 2 (Er * x.snd.fst + x.snd.snd, WithLp.toLp 2 (-(Er * x.fst), -x.fst))
  map_add' x y := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · change Er * (x.snd.fst + y.snd.fst) + (x.snd.snd + y.snd.snd) =
        (Er * x.snd.fst + x.snd.snd) + (Er * y.snd.fst + y.snd.snd); ring
    · apply WithLp.ofLp_injective; ext <;> simp <;> ring
  map_smul' r x := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · change Er * (r * x.snd.fst) + r * x.snd.snd = r * (Er * x.snd.fst + x.snd.snd); ring
    · apply WithLp.ofLp_injective; ext <;> simp; ring

/-- Concrete non-degenerate `FiniteErMonoSystem` witness at `ν = 1, E_r = 1 ≠ 0` on `tokamakSurface`,
with `V_pos ≠ V_neg` and `0 < D33 < D33_Sp`. -/
noncomputable def finiteErMonoWitness : FiniteErMonoSystem tokamakSurface 1 1 where
  H := R3L2
  H_diss := R3L2
  embedDiss := LinearMap.id
  J := parity3
  J_invol := fun u => by
    apply WithLp.ofLp_injective; apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective; ext <;> simp [parity3]
  σ₁ := WithLp.toLp 2 ((1 : ℝ), WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  σ₃ := WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), Real.sqrt (tokamakSurface.B2Avg / 3)))
  J_σ₁ := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective; ext <;> simp [parity3]
  J_σ₃ := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [parity3]
    · apply WithLp.ofLp_injective; ext <;> simp [parity3]
  σ₃_norm_sq := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have hnn : 0 ≤ tokamakSurface.B2Avg / 3 := div_nonneg (le_of_lt (B2Avg_pos tokamakSurface)) (by norm_num)
    change ‖(0 : ℝ)‖ ^ 2 + (‖(0 : ℝ)‖ ^ 2 + ‖Real.sqrt (tokamakSurface.B2Avg / 3)‖ ^ 2) = tokamakSurface.B2Avg / 3
    rw [norm_zero, zero_pow two_ne_zero, zero_add, zero_add, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnn]
  L_σ₃_pairing := fun u => by simp
  g₁_pos := WithLp.toLp 2 ((1 / 3 : ℝ), WithLp.toLp 2 ((1 / 3 : ℝ), (1 / 3 : ℝ)))
  g₁_neg := WithLp.toLp 2 ((1 / 3 : ℝ), WithLp.toLp 2 (-(1 / 3 : ℝ), (1 / 3 : ℝ)))
  g₃_pos := WithLp.toLp 2 (-(Real.sqrt (tokamakSurface.B2Avg / 3) / 3),
    WithLp.toLp 2 (-(Real.sqrt (tokamakSurface.B2Avg / 3) / 3), 2 * Real.sqrt (tokamakSurface.B2Avg / 3) / 3))
  g₃_neg := WithLp.toLp 2 (-(Real.sqrt (tokamakSurface.B2Avg / 3) / 3),
    WithLp.toLp 2 (Real.sqrt (tokamakSurface.B2Avg / 3) / 3, 2 * Real.sqrt (tokamakSurface.B2Avg / 3) / 3))
  V_pos := skewV3 1
  V_neg := skewV3 (-1)
  JV_neg_J_adj := fun u v => by simp [parity3, skewV3, WithLp.prod_inner_apply]; ring
  V_pos_skew := fun u v => by simp [skewV3, WithLp.prod_inner_apply]; ring
  J_diss_iso := fun u v => parity3.inner_map_map u v
  eq_g₁_pos := fun u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g₁_neg := fun u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g₃_pos := fun u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g₃_neg := fun u => by simp [skewV3, WithLp.prod_inner_apply]; ring

lemma finiteErMonoWitness_nondegenerate :
    0 < finiteErMonoWitness.D33 ∧ finiteErMonoWitness.D33 < tokamakSurface.D33_Sp 1 := by
  have hB2 := B2Avg_pos tokamakSurface
  have hD33 : finiteErMonoWitness.D33 = (2 / 3 : ℝ) * (tokamakSurface.B2Avg / 3) := by
    change ⟪(WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), Real.sqrt (tokamakSurface.B2Avg / 3))) : R3L2),
      WithLp.toLp 2 (-(Real.sqrt (tokamakSurface.B2Avg / 3) / 3),
        WithLp.toLp 2 (-(Real.sqrt (tokamakSurface.B2Avg / 3) / 3), 2 * Real.sqrt (tokamakSurface.B2Avg / 3) / 3))⟫_ℝ = _
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
    have hsq := Real.mul_self_sqrt (div_nonneg (le_of_lt hB2) (by norm_num : (0 : ℝ) ≤ 3))
    linarith [show 2 * Real.sqrt (tokamakSurface.B2Avg / 3) / 3 * Real.sqrt (tokamakSurface.B2Avg / 3) =
      (2 / 3 : ℝ) * (Real.sqrt (tokamakSurface.B2Avg / 3) * Real.sqrt (tokamakSurface.B2Avg / 3)) by ring]
  have hSp : tokamakSurface.D33_Sp 1 = tokamakSurface.B2Avg / 3 := by
    unfold BoozerSurface.D33_Sp; ring
  rw [hD33, hSp]
  constructor <;> linarith

/-- Concrete non-degenerate `FiniteErMultiSpecies` witness at `E_r = 1 ≠ 0` on `tokamakSurface`
with `twoSpeciesPlasma` and 1 radial drive (`σ_nc = 2/3 < σ_Sp = 1`). -/
noncomputable def finiteErMultiSpeciesWitness : FiniteErMultiSpecies tokamakSurface 2 1 1 where
  params := twoSpeciesPlasma
  H := R3L2
  H_diss := R3L2
  embedK := LinearMap.id
  J := parity3
  J_invol := fun u => by
    apply WithLp.ofLp_injective; apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective; ext <;> simp [parity3]
  J_diss_iso := fun u v => parity3.inner_map_map u v
  s_rad := fun _ => WithLp.toLp 2 ((1 : ℝ), WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  s_E := WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
  J_s_rad := fun _ => by
    apply WithLp.ofLp_injective; apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective; ext <;> simp [parity3]
  J_s_E := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [parity3]
    · apply WithLp.ofLp_injective; ext <;> simp [parity3]
  V_pos := skewV3 1
  V_neg := skewV3 (-1)
  V_pos_skew := fun u v => by simp [skewV3, WithLp.prod_inner_apply]; ring
  JV_neg_J_adj := fun u v => by simp [parity3, skewV3, WithLp.prod_inner_apply]; ring
  g_rad_pos := fun _ => WithLp.toLp 2 ((1 / 3 : ℝ), WithLp.toLp 2 ((1 / 3 : ℝ), (1 / 3 : ℝ)))
  g_rad_neg := fun _ => WithLp.toLp 2 ((1 / 3 : ℝ), WithLp.toLp 2 (-(1 / 3 : ℝ), (1 / 3 : ℝ)))
  g_E_pos := WithLp.toLp 2 (-(1 / 3 : ℝ), WithLp.toLp 2 (-(1 / 3 : ℝ), (2 / 3 : ℝ)))
  g_E_neg := WithLp.toLp 2 (-(1 / 3 : ℝ), WithLp.toLp 2 ((1 / 3 : ℝ), (2 / 3 : ℝ)))
  g_Sp := WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
  eq_g_rad_pos := fun _ u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g_rad_neg := fun _ u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g_E_pos := fun u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g_E_neg := fun u => by simp [skewV3, WithLp.prod_inner_apply]; ring
  eq_g_Sp := fun u => by simp
  u_test := fun a => WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ),
    (twoSpeciesPlasma.q a / twoSpeciesPlasma.T) * tokamakSurface.B2Avg))
  u_test_sE := fun a => by simp [WithLp.prod_inner_apply]
  u_test_kerK := fun k hk => by
    have hk0 : k = 0 := hk
    refine ⟨0, fun a => ?_⟩
    rw [hk0, inner_zero_right, mul_zero]
  spitzer_streaming_zero_iff := by
    constructor
    · rintro ⟨k, hk, hV⟩
      have hk0 : k = 0 := hk
      rw [hk0, add_zero] at hV
      have h0 := congrArg WithLp.fst hV
      simp [skewV3] at h0
    · intro hconst; exact False.elim (tokamakSurface_not_const hconst)

lemma finiteErMultiSpeciesWitness_nondegenerate :
    finiteErMultiSpeciesWitness.sigma_nc = 2 / 3 ∧
    finiteErMultiSpeciesWitness.sigma_Sp = 1 := by
  constructor
  · change ⟪(WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) : R3L2),
      WithLp.toLp 2 (-(1 / 3 : ℝ), WithLp.toLp 2 (-(1 / 3 : ℝ), (2 / 3 : ℝ)))⟫_ℝ = 2 / 3
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; norm_num
  · change ⟪(WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) : R3L2),
      WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))⟫_ℝ = 1
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; norm_num

end NeoclassicalLaws
