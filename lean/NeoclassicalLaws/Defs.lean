-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Exact Variational Laws in Linearized Neoclassical Transport

This file defines all concrete geometric, analytic, Hilbert-space, and multi-species
objects appearing in the main statements of the paper (Lemma 2.1, Theorems 3.1, 4.1,
5.1, 6.1, 7.1, Corollary 3.2, and Remark 7.2).

All definitions for compared theorems live in this single module with term-only bodies
so that statement comparison against the challenge file matches every definition identically.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

noncomputable section

namespace NeoclassicalLaws

/-! ## 1. Smooth Boozer Flux Surface and Toroidal Calculus -/

/-- A function `f : ℝ → ℝ → ℝ` is `2π`-periodic in both Boozer angles `(θ, ζ)`. -/
def IsPeriodic2Pi (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ζ : ℝ, f (θ + 2 * Real.pi) ζ = f θ ζ ∧ f θ (ζ + 2 * Real.pi) = f θ ζ

/-- Smoothness (`C^∞`, not real-analytic `ω`) on `ℝ × ℝ`. -/
def IsSmooth2D (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)

/-- Poloidal partial derivative `∂_θ f`. -/
noncomputable def dθ (f : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  deriv (fun t : ℝ => f t ζ) θ

/-- Toroidal partial derivative `∂_ζ f`. -/
noncomputable def dζ (f : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  deriv (fun z : ℝ => f θ z) ζ

/-- Unweighted integral over the Boozer torus `[0, 2π]²`. -/
noncomputable def torusIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ)

/-- A smooth nested toroidal magnetic flux surface `Σ_ψ ≅ 𝕋²` in Boozer coordinates
`(θ, ζ)` with strictly positive magnetic field strength `B ∈ C^∞(𝕋²)` and oriented
Boozer Jacobian factor `C_B = G + ι I > 0` (§2, Eqs. (1)–(3)). -/
structure BoozerSurface where
  /-- Magnetic field magnitude `B(θ, ζ) = |B|`. -/
  B : ℝ → ℝ → ℝ
  /-- Boozer toroidal current flux function `G(ψ)`. -/
  G : ℝ
  /-- Boozer poloidal current flux function `I(ψ)`. -/
  I : ℝ
  /-- Rotational transform `ι(ψ)`. -/
  ι : ℝ
  /-- Smoothness `B ∈ C^∞(𝕋²)`. -/
  B_smooth : IsSmooth2D B
  /-- `2π`-biperiodicity on `𝕋²`. -/
  B_periodic : IsPeriodic2Pi B
  /-- Strict positivity `B(θ, ζ) > 0` everywhere on `𝕋²`. -/
  B_pos : ∀ θ ζ : ℝ, 0 < B θ ζ
  /-- Oriented non-degenerate Boozer Jacobian factor `C_B = G + ι I > 0`. -/
  C_B_pos : 0 < G + ι * I

namespace BoozerSurface

/-- Oriented Boozer Jacobian factor `C_B := G + ι I`. -/
def C_B (S : BoozerSurface) : ℝ := S.G + S.ι * S.I

/-- Flux-surface normalization constant `Z := ∬_{𝕋²} B^{-2} dθ dζ` (Eq. (5)). -/
noncomputable def Z (S : BoozerSurface) : ℝ :=
  torusIntegral (fun θ ζ => (S.B θ ζ)⁻¹ ^ 2)

/-- Flux-surface average `⟨F⟩_ψ := Z⁻¹ ∬_{𝕋²} F B^{-2} dθ dζ` (Eq. (5)). -/
noncomputable def fsa (S : BoozerSurface) (F : ℝ → ℝ → ℝ) : ℝ :=
  S.Z⁻¹ * torusIntegral (fun θ ζ => F θ ζ / (S.B θ ζ) ^ 2)

/-- Minimum field strength `B_min := inf_{𝕋²} B`. -/
noncomputable def Bmin (S : BoozerSurface) : ℝ :=
  sInf (Set.range (fun p : ℝ × ℝ => S.B p.1 p.2))

/-- Maximum field strength `B_max := sup_{𝕋²} B`. -/
noncomputable def Bmax (S : BoozerSurface) : ℝ :=
  sSup (Set.range (fun p : ℝ × ℝ => S.B p.1 p.2))

/-- Flux-surface average `⟨B²⟩_ψ`. -/
noncomputable def B2Avg (S : BoozerSurface) : ℝ :=
  S.fsa (fun θ ζ => (S.B θ ζ) ^ 2)

/-- Parallel unit-vector derivative `b · ∇F = (B / C_B)(ι ∂_θ + ∂_ζ) F`. -/
noncomputable def parDeriv (S : BoozerSurface) (F : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  (S.B θ ζ / S.C_B) * (S.ι * dθ F θ ζ + dζ F θ ζ)

/-- Magnetic field derivative `B · ∇F = B (b · ∇F) = (B² / C_B)(ι ∂_θ + ∂_ζ) F`. -/
noncomputable def BdotGrad (S : BoozerSurface) (F : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  S.B θ ζ * S.parDeriv F θ ζ

/-- Geodesic-curvature drift factor `γ = (G ∂_θ B - I ∂_ζ B) / (C_B B)` (Eq. (10)). -/
noncomputable def gamma (S : BoozerSurface) (θ ζ : ℝ) : ℝ :=
  (S.G * dθ S.B θ ζ - S.I * dζ S.B θ ζ) / (S.C_B * S.B θ ζ)

/-- Incompressible DKES `E × B` drift spatial operator `V_E(E_r) F` with `E_r = -Φ'(ψ)` (Eq. (7)). -/
noncomputable def VE_spatial (S : BoozerSurface) (Er : ℝ) (F : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  (-Er / S.B2Avg) * ((S.B θ ζ) ^ 2 / S.C_B) * (S.G * dθ F θ ζ - S.I * dζ F θ ζ)

/-- Constancy of the magnetic field strength `B` on `Σ_ψ`. -/
def IsConstB (S : BoozerSurface) : Prop :=
  ∃ c : ℝ, ∀ θ ζ : ℝ, S.B θ ζ = c

/-- Two-term geometric quasisymmetry `(B × ∇ψ - K_QS B) · ∇B ≡ 0` with constant `K_QS` (Eq. (19)). -/
def IsTwoTermQS (S : BoozerSurface) (K_QS : ℝ) : Prop :=
  ∀ θ ζ : ℝ, S.gamma θ ζ = K_QS * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2

/-- The flux surface is quasisymmetric in the two-term Boozer sense. -/
def IsQuasisymmetric (S : BoozerSurface) : Prop :=
  ∃ K_QS : ℝ, S.IsTwoTermQS K_QS

/-- Single-helicity Boozer representation `B(θ, ζ) = B̂(M θ - N ζ)` with `(M, N) ≠ (0, 0)`. -/
def IsSingleHelicity (S : BoozerSurface) (M N : ℤ) : Prop :=
  (M ≠ 0 ∨ N ≠ 0) ∧ ∃ Bhat : ℝ → ℝ, ∀ θ ζ : ℝ, S.B θ ζ = Bhat ((M : ℝ) * θ - (N : ℝ) * ζ)

/-- Stellarator symmetry `B(-θ, -ζ) = B(θ, ζ)`. -/
def IsStellaratorSymm (S : BoozerSurface) : Prop :=
  ∀ θ ζ : ℝ, S.B (-θ) (-ζ) = S.B θ ζ

/-- Standing Diophantine hypothesis `(H_Dioph)` on the rotational transform `ι` (Eq. (4)). -/
def IsDiophantine (S : BoozerSurface) : Prop :=
  Irrational S.ι ∧
    ∃ (c₀ τ : ℝ), 0 < c₀ ∧ 1 ≤ τ ∧
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
        c₀ * ((|(m : ℝ)| + |(n : ℝ)|) ^ (-τ)) ≤ |S.ι * (m : ℝ) + (n : ℝ)|

/-- Smooth normalized Pfirsch–Schlüter potential `h_PS` solving `B · ∇h_PS = γ`, `⟨B² h_PS⟩_ψ = 0` (Eq. (12)). -/
def IsHPS (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) : Prop :=
  IsSmooth2D hPS ∧ IsPeriodic2Pi hPS ∧
    (∀ θ ζ : ℝ, S.BdotGrad hPS θ ζ = S.gamma θ ζ) ∧
    S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ) = 0

/-- Exact fluid Pfirsch–Schlüter radial transport coefficient `D_{11}^{PS,fl}(ν)` (Eq. (16)). -/
noncomputable def D11_PS_fl (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν : ℝ) : ℝ :=
  (4 * ν / 3) * S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * (hPS θ ζ) ^ 2)

/-- Spitzer parallel conductivity benchmark `D_{33}^{Sp}(ν) = ⟨B²⟩_ψ / (3 ν)`. -/
noncomputable def D33_Sp (S : BoozerSurface) (ν : ℝ) : ℝ :=
  S.B2Avg / (3 * ν)

/-- Smooth `P_2` Pfirsch–Schlüter residual `r_0 := -B^{-2} B · ∇(B² h_PS)` (Law 3(iii)). -/
noncomputable def r0 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  -(S.B θ ζ)⁻¹ ^ 2 * S.BdotGrad (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ

/-- Parallel field gradient `r_1 := b · ∇B`. -/
noncomputable def r1 (S : BoozerSurface) (θ ζ : ℝ) : ℝ :=
  S.parDeriv S.B θ ζ

/-- `L²(Σ_ψ)`-orthogonal projection `r_⊥ := r_0 - (⟨r_0, r_1⟩_ψ / ⟨r_1, r_1⟩_ψ) r_1` (Law 3(iii)). -/
noncomputable def rPerp (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  S.r0 hPS θ ζ -
    (S.fsa (fun t z => S.r0 hPS t z * S.r1 t z) / S.fsa (fun t z => (S.r1 t z) ^ 2)) *
      S.r1 θ ζ

/-- Explicit `P_2`-streaming norm functional `M_2(α)` (Eq. (30)). -/
noncomputable def M2 (S : BoozerSurface) (α : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 3 : ℝ) * S.fsa (fun θ ζ =>
    ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
      (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) ^ 2) +
  (1 / 42 : ℝ) * S.fsa (fun θ ζ =>
    ((3 / 5 : ℝ) / S.B θ ζ * S.parDeriv (fun t z => S.B t z * α t z) θ ζ) ^ 2)

/-- Local trapped-particle pitch-angle boundary `ξ_t(θ, ζ) := √(1 - B / B_max)`. -/
noncomputable def xi_t (S : BoozerSurface) (θ ζ : ℝ) : ℝ :=
  Real.sqrt (1 - S.B θ ζ / S.Bmax)

/-- Effective circulating-particle fraction `f_c` (§6). -/
noncomputable def f_c (S : BoozerSurface) : ℝ :=
  (3 / 4 : ℝ) * S.B2Avg *
    ∫ lam in (0 : ℝ)..(S.Bmax)⁻¹,
      lam / S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))

/-- Effective trapped-particle fraction `f_t := 1 - f_c`. -/
noncomputable def f_t (S : BoozerSurface) : ℝ := 1 - S.f_c

end BoozerSurface

/-! ## 2. Elementary Kernels, Legendre Polynomials, and Concrete Test Families -/

/-- Elementary trapping kernel `κ_2(x)` (Eq. (24)). -/
noncomputable def kappa2 (x : ℝ) : ℝ :=
  (1 / 18 : ℝ) * (16 * Real.artanh x - 16 * x - (7 / 3 : ℝ) * x ^ 3 - (1 / 5 : ℝ) * x ^ 5)

/-- Legendre polynomials `P_0, P_1, P_2, P_3`. -/
def P0 (_ : ℝ) : ℝ := 1
def P1 (ξ : ℝ) : ℝ := ξ
def P2 (ξ : ℝ) : ℝ := (3 * ξ ^ 2 - 1) / 2
def P3 (ξ : ℝ) : ℝ := (5 * ξ ^ 3 - 3 * ξ) / 2

/-- Admissible two-harmonic scalar Boozer family `B(θ, ζ) = 1 - ε cos(N ζ) - δ cos θ`. -/
noncomputable def B_twoHarmonic (ε δ : ℝ) (N : ℕ) (θ ζ : ℝ) : ℝ :=
  1 - ε * Real.cos ((N : ℝ) * ζ) - δ * Real.cos θ

/-- Nearest toroidal cell center `ζ_j = 2π j / N` to `ζ`. -/
noncomputable def zetaCenter (N : ℕ) (ζ : ℝ) : ℝ :=
  ((⌊(N : ℝ) * ζ / (2 * Real.pi) + 1 / 2⌋ : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ))

/-- Cell-local field-line label `s_N(θ, ζ) := sin(θ - ι (ζ - ζ_j(ζ)))`. -/
noncomputable def sCell (ι : ℝ) (N : ℕ) (θ ζ : ℝ) : ℝ :=
  Real.sin (θ - ι * (ζ - zetaCenter N ζ))

/-- Cell-interior pitch-angle boundary `ξ_*(θ, ζ) := √(max 0 (1 - (1 + ε - δ)⁻¹ B(θ, ζ)))`. -/
noncomputable def xiStar (ε δ : ℝ) (N : ℕ) (θ ζ : ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ))

/-- Radial-drive pairing `⟨⟨w_+, σ_1⟩⟩` of the Law 3(ii) cell trial function on surface `S`. -/
noncomputable def twoHarmonicCellNumS (S : BoozerSurface) (ε δ ι : ℝ) (N : ℕ) : ℝ :=
  S.fsa (fun θ ζ =>
    sCell ι N θ ζ * S.gamma θ ζ *
      ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5)))

/-- Collisional dissipation norm `‖(L^+)^{1/2} w_+‖²` of the Law 3(ii) cell trial function on surface `S`. -/
noncomputable def twoHarmonicCellDenS (S : BoozerSurface) (ε δ ι : ℝ) (N : ℕ) : ℝ :=
  S.fsa (fun θ ζ =>
    (sCell ι N θ ζ) ^ 2 *
      (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) *
        (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)))

/-- Symmetric non-quasisymmetric surface `B(θ, ζ) = 1 - ε (cos θ + cos ζ)` (Law 3(i) example). -/
noncomputable def B_symmNonQS (ε : ℝ) (θ ζ : ℝ) : ℝ :=
  1 - ε * (Real.cos θ + Real.cos ζ)

/-- Exact axisymmetric tokamak surface `B(θ, ζ) = 1 - ε cos θ` (concrete QS witness). -/
noncomputable def B_tokamak (ε : ℝ) (θ _ : ℝ) : ℝ :=
  1 - ε * Real.cos θ

/-- Smooth streaming-plus-mirror differential expression `V_∥ f` on `𝕋² × [-1, 1]` (Eq. (6)). -/
noncomputable def VparExpr (S : BoozerSurface) (f : ℝ → ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  ξ * S.parDeriv (fun t z => f t z ξ) θ ζ -
    (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) *
      deriv (fun x : ℝ => f θ ζ x) ξ

/-- Smooth `E × B` drift differential expression `V_E(E_r) f` on `𝕋² × [-1, 1]` (Eq. (7)). -/
noncomputable def VEExpr (S : BoozerSurface) (Er : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  S.VE_spatial Er (fun t z => f t z ξ) θ ζ

/-- Smooth Lorentz pitch-angle differential expression `L f` (Eq. (8)). -/
noncomputable def Lexpr (f : ℝ → ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * deriv (fun x : ℝ => (1 - x ^ 2) * deriv (fun y : ℝ => f θ ζ y) x) ξ

/-- Normalized monoenergetic radial drive `σ_1 = ((1 + ξ²)/2) γ` (Eq. (11)). -/
noncomputable def sigma1Expr (S : BoozerSurface) (θ ζ ξ : ℝ) : ℝ :=
  ((1 + ξ ^ 2) / 2) * S.gamma θ ζ

/-- Normalized monoenergetic parallel electric drive `σ_3 = ξ B` (Eq. (11)). -/
noncomputable def sigma3Expr (S : BoozerSurface) (θ ζ ξ : ℝ) : ℝ :=
  ξ * S.B θ ζ

/-- Smooth Pfirsch–Schlüter odd flow `w_PS = 2 ξ B h_PS` (§2 Step 3). -/
noncomputable def wPSExpr (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  2 * ξ * S.B θ ζ * hPS θ ζ

/-! ## 3. Concrete Phase-Space Hilbert Space and Isometric Graph Space `V_+` -/

/-- Fundamental torus domain `(0, 2π] × (0, 2π]`. -/
def torusBox : Set (ℝ × ℝ) :=
  Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)

/-- Flux-surface probability measure `dμ_ψ = (Z B²)^{-1} dθ dζ` on `torusBox`. -/
noncomputable def fsaMeasure (S : BoozerSurface) : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict torusBox).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)))

/-- Spatial Hilbert space `L²(Σ_ψ, dμ_ψ)`. -/
abbrev L2Sigma (S : BoozerSurface) := MeasureTheory.Lp ℝ 2 (fsaMeasure S)

/-- Phase-space Hilbert space `H = L²(Σ_ψ) ⊗ L²([-1, 1], dξ/2)` in the complete
orthonormal Legendre eigenbasis `{√(2ℓ+1) P_ℓ(ξ)}_{ℓ ≥ 0}`. -/
abbrev PhaseSpace (S : BoozerSurface) := lp (fun _ : ℕ => L2Sigma S) 2

/-- Predicate that an `L²(Σ_ψ)` element `x` is represented a.e. by `f : ℝ → ℝ → ℝ`. -/
def IsL2Rep (S : BoozerSurface) (f : ℝ → ℝ → ℝ) (x : L2Sigma S) : Prop :=
  (x : ℝ × ℝ → ℝ) =ᵐ[fsaMeasure S] (fun p : ℝ × ℝ => f p.1 p.2)

/-- Canonical `L²(Σ_ψ)` representative of a function `f : ℝ → ℝ → ℝ` (returns `0` if not in `L²`). -/
noncomputable def toL2 (S : BoozerSurface) (f : ℝ → ℝ → ℝ) : L2Sigma S :=
  @dite _ (∃ x : L2Sigma S, IsL2Rep S f x) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

/-- Single Legendre mode embedding `L²(Σ_ψ) → PhaseSpace S` at degree `ℓ`. -/
noncomputable def singleMode (S : BoozerSurface) (ℓ : ℕ) (x : L2Sigma S) : PhaseSpace S :=
  lp.single 2 ℓ x

/-- Membership predicates for even, odd, isotropic `P_0`, and anisotropic even `H_{≥ 2}^+` modes. -/
def IsEvenMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  ∀ k : ℕ, f (2 * k + 1) = 0

def IsOddMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  ∀ k : ℕ, f (2 * k) = 0

def IsIsotropicMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  ∀ ℓ : ℕ, ℓ ≠ 0 → f ℓ = 0

def IsAnisoEvenMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  f 0 = 0 ∧ ∀ k : ℕ, f (2 * k + 1) = 0

/-- Orthonormal Legendre tridiagonal coupling coefficient `c_ℓ = ℓ / √((2ℓ-1)(2ℓ+1))`. -/
noncomputable def legCoeff (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else (ℓ : ℝ) / Real.sqrt ((2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1))

/-- Square root of the `ℓ`-th Legendre eigenvalue `√(ℓ(ℓ+1)/2)` of `L`. -/
noncomputable def legEigSqrt (ℓ : ℕ) : ℝ :=
  Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)

/-- Exact tridiagonal Legendre-mode action of the streaming-plus-mirror operator `V_∥`. -/
noncomputable def VparLeg (S : BoozerSurface) (u : ℕ → ℝ → ℝ → ℝ) (ℓ : ℕ) (θ ζ : ℝ) : ℝ :=
  legCoeff (ℓ + 1) *
    (S.parDeriv (u (ℓ + 1)) θ ζ -
      (((ℓ : ℝ) + 2) / 2) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (ℓ + 1) θ ζ) +
  (if ℓ = 0 then 0 else
    legCoeff ℓ *
      (S.parDeriv (u (ℓ - 1)) θ ζ +
        (((ℓ : ℝ) - 1) / 2) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (ℓ - 1) θ ζ))

/-- Exact diagonal Legendre-mode action of the `E × B` operator `V_E(E_r)`. -/
noncomputable def VELeg (S : BoozerSurface) (Er : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (ℓ : ℕ) (θ ζ : ℝ) : ℝ :=
  S.VE_spatial Er (u ℓ) θ ζ

/-- Smooth finite-Legendre even test sequence `u ∈ C_+` supported on even modes `ℓ ≤ 2 N`. -/
def IsSmoothEvenSeq (N : ℕ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ ℓ : ℕ, IsSmooth2D (u ℓ) ∧ IsPeriodic2Pi (u ℓ)) ∧
  (∀ k : ℕ, ∀ θ ζ : ℝ, u (2 * k + 1) θ ζ = 0) ∧
  (∀ ℓ : ℕ, 2 * N < ℓ → ∀ θ ζ : ℝ, u ℓ θ ζ = 0)

/-- Ambient dissipation Hilbert space `H ⊕ H` (used for the isometric graph embedding
`u ↦ (C u, T u) ∈ H_{≥ 2}^+ ⊕ H^-`). -/
abbrev GraphAmbient (S : BoozerSurface) := WithLp 2 (PhaseSpace S × PhaseSpace S)

/-- A pair `(a, b) ∈ H × H` is the graph image `(C_0 u, T_0 u)` of a smooth even
finite-Legendre test function `u ∈ C_+`. -/
def IsGraphPair0 (S : BoozerSurface) (a b : PhaseSpace S) : Prop :=
  ∃ (N : ℕ) (u : ℕ → ℝ → ℝ → ℝ),
    IsSmoothEvenSeq N u ∧
    (∀ ℓ : ℕ, a ℓ = toL2 S (fun θ ζ => legEigSqrt ℓ * u ℓ θ ζ)) ∧
    (∀ ℓ : ℕ, b ℓ = toL2 S (fun θ ζ =>
      if ℓ = 0 then 0 else (legEigSqrt ℓ)⁻¹ * VparLeg S u ℓ θ ζ))

/-- Concrete isometric graph Hilbert space `V_+` (Lemma 2.1(c)), constructed as the
topological closure of the graph pairs `(C_0 u, T_0 u)` inside `WithLp 2 (H × H)`. -/
noncomputable def V_plus (S : BoozerSurface) : Submodule ℝ (GraphAmbient S) :=
  (Submodule.span ℝ { p : GraphAmbient S | IsGraphPair0 S p.fst p.snd }).topologicalClosure

/-- Collisional graph component `C : V_+ → H` (`C u = (L^+)^{1/2} u`). -/
def C_op {S : BoozerSurface} (u : V_plus S) : PhaseSpace S := u.1.fst

/-- Streaming graph component `T : V_+ → H` (`T u = (L^-)^{-1/2} V_{-+} u`). -/
def T_op {S : BoozerSurface} (u : V_plus S) : PhaseSpace S := u.1.snd

/-- `σ_3 = ξ B = (B / √3) P̂_1` in `PhaseSpace S`. -/
noncomputable def sigma3L2 (S : BoozerSurface) : PhaseSpace S :=
  singleMode S 1 (toL2 S (fun θ ζ => S.B θ ζ / Real.sqrt 3))

/-- `(L^-)^{1/2} w_PS = w_PS = (2 B h_PS / √3) P̂_1` in `PhaseSpace S`. -/
noncomputable def wPSL2 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) : PhaseSpace S :=
  singleMode S 1 (toL2 S (fun θ ζ => 2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3))

/-- `(L_{≥ 2}^+)^{-1/2}(r_0 P_2) = (r_0 / √15) P̂_2` in `PhaseSpace S`. -/
noncomputable def r0P2ScaledL2 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) : PhaseSpace S :=
  singleMode S 2 (toL2 S (fun θ ζ => S.r0 hPS θ ζ / Real.sqrt 15))

/-- Bounded weak radial-drive functional `ℓ_1(u)` on `V_+` (Eq. (15)). -/
noncomputable def ell1Val (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (u : V_plus S) : ℝ :=
  -⟪wPSL2 S hPS, T_op u⟫_ℝ + ⟪r0P2ScaledL2 S hPS, C_op u⟫_ℝ

/-- Bounded weak electric-drive functional `ℓ_3(u) = ν⁻¹ ⟪σ_3, T u⟫` on `V_+`. -/
noncomputable def ell3Val (S : BoozerSurface) (ν : ℝ) (u : V_plus S) : ℝ :=
  ν⁻¹ * ⟪sigma3L2 S, T_op u⟫_ℝ

/-- Weak parity-split radial DKE solution `(g_1^+, g_1^-)` at collisionality `ν > 0`
(Eq. (13)), where `g1m` represents `(L^-)^{1/2} g_1^- ∈ H^-`. -/
def IsWeakSol1 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν : ℝ)
    (g1p : V_plus S) (g1m : PhaseSpace S) : Prop :=
  IsOddMode g1m ∧
  g1m = -(ν⁻¹) • T_op g1p ∧
  ∀ u : V_plus S, ν * ⟪C_op g1p, C_op u⟫_ℝ - ⟪g1m, T_op u⟫_ℝ = ell1Val S hPS u

/-- Weak parity-split electric DKE solution `(g_3^+, g_3^-)` at collisionality `ν > 0`
(Eq. (14)), where `g3m` represents `(L^-)^{1/2} g_3^- ∈ H^-`. -/
def IsWeakSol3 (S : BoozerSurface) (ν : ℝ)
    (g3p : V_plus S) (g3m : PhaseSpace S) : Prop :=
  IsOddMode g3m ∧
  g3m = ν⁻¹ • (sigma3L2 S - T_op g3p) ∧
  ∀ u : V_plus S, ν * ⟪C_op g3p, C_op u⟫_ℝ - ⟪g3m, T_op u⟫_ℝ = 0

/-- Monoenergetic transport coefficients at `E_r = 0` from weak solutions. -/
noncomputable def D11_val {S : BoozerSurface} (ν : ℝ) (g1p : V_plus S) (g1m : PhaseSpace S) : ℝ :=
  ν * ‖C_op g1p‖ ^ 2 + ν * ‖g1m‖ ^ 2

noncomputable def D33_val {S : BoozerSurface} (g3m : PhaseSpace S) : ℝ :=
  ⟪sigma3L2 S, g3m⟫_ℝ

noncomputable def D31_val {S : BoozerSurface} (g1m : PhaseSpace S) : ℝ :=
  ⟪sigma3L2 S, g1m⟫_ℝ

noncomputable def D13_val (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (g3p : V_plus S) : ℝ :=
  ell1Val S hPS g3p

/-- Normalized conductivity `σ̂(ν) = D_{33}(ν) / D_{33}^{Sp}(ν)`. -/
noncomputable def sigmaHat_val (S : BoozerSurface) (ν : ℝ) (g3m : PhaseSpace S) : ℝ :=
  D33_val g3m / S.D33_Sp ν

/-- Canonical weak electric solution `g_3^+(ν) ∈ V_+` (uniquely determined for `ν > 0`). -/
noncomputable def g3p_fn (S : BoozerSurface) (ν : ℝ) : V_plus S :=
  @dite _ (∃ p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) (Classical.propDecidable _)
    (fun h => (Classical.choose h).1) (fun _ => 0)

/-- Canonical weak electric odd solution `(L^-)^{1/2} g_3^-(ν) ∈ H^-` for `ν > 0`. -/
noncomputable def g3m_fn (S : BoozerSurface) (ν : ℝ) : PhaseSpace S :=
  @dite _ (∃ p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) (Classical.propDecidable _)
    (fun h => (Classical.choose h).2) (fun _ => 0)

/-- Normalized conductivity as a function of collisionality `ν ↦ σ̂(ν)` (Theorem 6.1). -/
noncomputable def sigmaHat_fn (S : BoozerSurface) (ν : ℝ) : ℝ :=
  sigmaHat_val S ν (g3m_fn S ν)

/-- Variational `1/ν` floor over `ker(T) ⊂ V_+`. -/
noncomputable def D11_1nu_V (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν : ℝ) : ℝ :=
  ν⁻¹ * sSup ({0} ∪ { r : ℝ | ∃ w : V_plus S,
    T_op w = 0 ∧ C_op w ≠ 0 ∧ r = (ell1Val S hPS w) ^ 2 / ‖C_op w‖ ^ 2 })

/-- Three-dimensional symmetry-breaking excess `Δ_QS(ν)` (Theorem 3.1(ii)). -/
noncomputable def Delta_QS_val (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν D11_1nu : ℝ)
    (g1p : V_plus S) (g1m g3m : PhaseSpace S) : ℝ :=
  D11_val ν g1p g1m - D11_1nu - S.D11_PS_fl hPS ν -
    (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m)

/-! ## 4. Concrete Nemov Trapped-Well Functional (Law 1(i) and Law 3) -/

/-- Left toroidal-angle endpoint of the maximal connected field-line well through `(θ, ζ)`
on which `B(θ + ι s, ζ + s) < λ⁻¹`. -/
noncomputable def wellToroidalLeft (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  sInf { a : ℝ | a ≤ 0 ∧ ∀ s ∈ Set.Icc a 0, S.B (θ + S.ι * s) (ζ + s) < lam⁻¹ }

/-- Right toroidal-angle endpoint of the maximal connected field-line well through `(θ, ζ)`
on which `B(θ + ι s, ζ + s) < λ⁻¹`. -/
noncomputable def wellToroidalRight (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  sSup { b : ℝ | 0 ≤ b ∧ ∀ s ∈ Set.Icc 0 b, S.B (θ + S.ι * s) (ζ + s) < lam⁻¹ }

/-- Nemov numerator well integral `H(W(θ, ζ, λ))` (Eq. (17)). -/
noncomputable def wellH (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  S.C_B * ∫ s in (wellToroidalLeft S θ ζ lam)..(wellToroidalRight S θ ζ lam),
    (4 - lam * S.B (θ + S.ι * s) (ζ + s)) *
      Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) *
      S.gamma (θ + S.ι * s) (ζ + s) / (S.B (θ + S.ι * s) (ζ + s)) ^ 2

/-- Nemov denominator well integral `I(W(θ, ζ, λ))` (Eq. (17)). -/
noncomputable def wellI (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  S.C_B * ∫ s in (wellToroidalLeft S θ ζ lam)..(wellToroidalRight S θ ζ lam),
    Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) /
      (S.B (θ + S.ι * s) (ζ + s)) ^ 2

/-- Torus-integrated Nemov `1/ν` functional (Eq. (17)). -/
noncomputable def nemovTorusFunctional (S : BoozerSurface) (ν : ℝ) : ℝ :=
  (1 / (36 * ν * S.Z)) *
    ∫ lam in (S.Bmax)⁻¹..(S.Bmin)⁻¹,
      lam⁻¹ * torusIntegral (fun θ ζ =>
        if S.B θ ζ < lam⁻¹ then
          (wellH S θ ζ lam / wellI S θ ζ lam) ^ 2 *
            Real.sqrt (1 - lam * S.B θ ζ) / (S.B θ ζ) ^ 2
        else 0)

/-- Contour-optimized Law 3(i) upper bound `inf_{h ∈ L^∞} ⟨κ_2(ξ_t)(γ - h(B) b·∇B)²⟩_ψ` (Eq. (25)). -/
noncomputable def law3ContourInf (S : BoozerSurface) : ℝ :=
  sInf { val : ℝ | ∃ (h : ℝ → ℝ) (M : ℝ),
    Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
    val = S.fsa (fun θ ζ =>
      kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) }

/-- Two-term quasisymmetry Law 3(i) upper bound `inf_{c̃ ∈ ℝ} ⟨κ_2(ξ_t)(γ + c̃ B^{-2} b·∇B)²⟩_ψ` (Eq. (25)). -/
noncomputable def law3TwoTermInf (S : BoozerSurface) : ℝ :=
  sInf { val : ℝ | ∃ c : ℝ,
    val = S.fsa (fun θ ζ =>
      kappa2 (S.xi_t θ ζ) *
        (S.gamma θ ζ + c * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) }

/-- Weighted finite measure `dν_w = κ_2(ξ_t) (b·∇B)² dμ_ψ` on `Σ_ψ` (Theorem 5.1(i)). -/
noncomputable def law3WeightMeasure (S : BoozerSurface) : MeasureTheory.Measure (ℝ × ℝ) :=
  (fsaMeasure S).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (kappa2 (S.xi_t p.1 p.2) * (S.parDeriv S.B p.1 p.2) ^ 2))

/-- Closed `L²(dν_w)` subspace `M_B` of `B`-measurable gauges (closure of bounded measurable `h ∘ B`). -/
noncomputable def law3ContourSubspace (S : BoozerSurface) :
    Submodule ℝ (MeasureTheory.Lp ℝ 2 (law3WeightMeasure S)) :=
  (Submodule.span ℝ { f : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S) |
    ∃ (h : ℝ → ℝ) (M : ℝ), Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
      (f : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S] fun p : ℝ × ℝ => h (S.B p.1 p.2) }).topologicalClosure

/-- Canonical `L²(dν_w)` target `g = γ / (b·∇B)` on `{b·∇B ≠ 0}` (and `0` on `{b·∇B = 0}`). -/
noncomputable def law3TargetL2 (S : BoozerSurface) :
    MeasureTheory.Lp ℝ 2 (law3WeightMeasure S) :=
  @dite _ (∃ x : MeasureTheory.Lp ℝ 2 (law3WeightMeasure S),
      (x : ℝ × ℝ → ℝ) =ᵐ[law3WeightMeasure S]
        fun p : ℝ × ℝ =>
          if S.parDeriv S.B p.1 p.2 = 0 then 0 else S.gamma p.1 p.2 / S.parDeriv S.B p.1 p.2)
    (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

/-! ## 5. Named External Textbook Inputs (`OUTSIDE_THEOREMS.md` items 2–4) -/

/-- Textbook Diophantine magnetic differential equation solvability on `𝕋²`
(Kruskal & Kulsrud 1958, §IV; Newcomb 1959, §II; Katok & Hasselblatt 1995, Ch. 4). -/
def DiophantineMDESolvable (S : BoozerSurface) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, IsSmooth2D f → IsPeriodic2Pi f → torusIntegral f = 0 →
    ∃ u : ℝ → ℝ → ℝ, IsSmooth2D u ∧ IsPeriodic2Pi u ∧
      ∀ θ ζ : ℝ, S.ι * dθ u θ ζ + dζ u θ ζ = f θ ζ

/-- Irrational linear flow constancy, weighted weak continuity, and single-helicity
characteristic-slope hypotheses on `𝕋²`. -/
structure IrrationalFlowErgodic (S : BoozerSurface) : Prop where
  /-- Smooth functions invariant along the irrational field line are constant. -/
  smooth_const : ∀ f : ℝ → ℝ → ℝ, IsSmooth2D f → IsPeriodic2Pi f →
    (∀ θ ζ : ℝ, S.ι * dθ f θ ζ + dζ f θ ζ = 0) →
    ∃ c : ℝ, ∀ θ ζ : ℝ, f θ ζ = c
  /-- Weak `L²(Σ_ψ)` weighted parallel continuity `⟨u, b · ∇φ⟩_ψ = 0` forces `u = c B` a.e. -/
  weak_continuity : ∀ u : L2Sigma S,
    (∀ φ : ℝ → ℝ → ℝ, IsSmooth2D φ → IsPeriodic2Pi φ →
      ⟪u, toL2 S (S.parDeriv φ)⟫_ℝ = 0) →
    ∃ c : ℝ, u = c • toL2 S S.B
  /-- A non-constant smooth `2π`-periodic function killed by a nonzero constant
  vector field `(a, b)` on `𝕋²` has single-helicity representation `B = B̂(Mθ - Nζ)`
  with characteristic condition `a M - b N = 0`. -/
  constant_field_rational_slope : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ¬ S.IsConstB →
    (∀ θ ζ : ℝ, a * dθ S.B θ ζ + b * dζ S.B θ ζ = 0) →
    ∃ M N : ℤ, S.IsSingleHelicity M N ∧ a * (M : ℝ) - b * (N : ℝ) = 0

/-- Sard/coarea regular-value level-set slicing hypothesis on `𝕋²`, including density
of regular levels, density of `Γ_c \ E` on regular levels, and rational-slope tangent
directions on regular level sets (used in Law 3(i) vanishing-infimum rigidity). -/
structure TorusSardCoarea (S : BoozerSurface) : Prop where
  /-- Given any null set `E` in `V_reg = {B < B_max ∧ ∇B ≠ 0}`, there is a set `R ⊆ (B_min, B_max)`
  of regular values such that:
  (1) `⋃_{c ∈ R} B⁻¹(c)` is dense in `V_reg`,
  (2) on each regular level set `Γ_c = B⁻¹(c)` (`c ∈ R`), `Γ_c \ E` is dense in `Γ_c`,
  (3) if a nonzero constant vector `(a, b)` satisfies `a ∂_θ B + b ∂_ζ B = 0` on `Γ_c` (`c ∈ R`),
  then there exist `(M, N) ∈ ℤ² \ {(0, 0)}` with `a M + b N = 0`. -/
  regular_level_slicing :
    ∀ E : Set (ℝ × ℝ), MeasureTheory.volume E = 0 →
      ∃ R : Set ℝ,
        (∀ c ∈ R, S.Bmin < c ∧ c < S.Bmax ∧
          ∀ p : ℝ × ℝ, S.B p.1 p.2 = c → dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0) ∧
        (∀ p : ℝ × ℝ, S.B p.1 p.2 < S.Bmax →
          (dθ S.B p.1 p.2 ≠ 0 ∨ dζ S.B p.1 p.2 ≠ 0) →
          p ∈ closure { q : ℝ × ℝ | S.B q.1 q.2 ∈ R }) ∧
        (∀ c ∈ R, ∀ p : ℝ × ℝ, S.B p.1 p.2 = c →
          p ∈ closure { q : ℝ × ℝ | S.B q.1 q.2 = c ∧ q ∉ E }) ∧
        (∀ c ∈ R, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
          (∀ p : ℝ × ℝ, S.B p.1 p.2 = c → a * dθ S.B p.1 p.2 + b * dζ S.B p.1 p.2 = 0) →
          ∃ M N : ℤ, (M ≠ 0 ∨ N ≠ 0) ∧ a * (M : ℝ) + b * (N : ℝ) = 0)

/-! ## 6. Multi-Species Rosenbluth–Landau Framework (Law 2 & Law 5(iv)) -/

/-- Plasma species parameters at common temperature `T > 0` with quasineutrality `∑ q_a n_a = 0`. -/
structure PlasmaParams (S_sp : ℕ) where
  /-- Species masses `m_a > 0`. -/
  m : Fin S_sp → ℝ
  /-- Species charges `q_a ≠ 0`. -/
  q : Fin S_sp → ℝ
  /-- Species densities `n_a > 0`. -/
  n : Fin S_sp → ℝ
  /-- Common flux-surface temperature `T > 0`. -/
  T : ℝ
  m_pos : ∀ a : Fin S_sp, 0 < m a
  q_ne_zero : ∀ a : Fin S_sp, q a ≠ 0
  n_pos : ∀ a : Fin S_sp, 0 < n a
  T_pos : 0 < T
  quasineutral : ∑ a : Fin S_sp, q a * n a = 0

/-- Abstract multi-species drift-kinetic operator system at `E_r = 0` (Theorem 4.1).
`H` is a real pre-Hilbert space (modeling an operator domain `Dom(V) ∩ Dom(K^{1/2})`
without requiring completeness of `H`, so unbounded skew-symmetric streaming operators
are not excluded by Hellinger–Toeplitz), while `H_diss` is the completed dissipation
Hilbert space `Ḣ_MS`. The record bundles the weak operator equations, parity relations,
Pfirsch–Schlüter subspace closedness and annihilation identities (`S_PS_closed`,
`S_PS_ann_spitzer`, `S_PS_ann_of_continuity`), and the Spitzer streaming criterion
(`spitzer_streaming_zero_iff`). -/
structure MultiSpeciesZeroEr (S : BoozerSurface) (S_sp m_drv : ℕ) where
  params : PlasmaParams S_sp
  /-- Pre-Hilbert operator domain `H ⊆ H_MS` (not required to be complete). -/
  H : Type
  [instNormH : NormedAddCommGroup H]
  [instInnerH : InnerProductSpace ℝ H]
  /-- Completed dissipation Hilbert space `Ḣ_MS` (`K^{1/2}` image completion). -/
  H_diss : Type
  [instNormD : NormedAddCommGroup H_diss]
  [instInnerD : InnerProductSpace ℝ H_diss]
  [instCompD : CompleteSpace H_diss]
  /-- Dissipation map `ι_K = K^{1/2} : Dom(K^{1/2}) → Ḣ_MS`. -/
  embedK : H →ₗ[ℝ] H_diss
  /-- Velocity-parity involution `J` (`v_∥ ↦ -v_∥`) on `H` and on `Ḣ_MS`. -/
  J : H →ₗᵢ[ℝ] H
  J_diss : H_diss →ₗᵢ[ℝ] H_diss
  J_invol : ∀ u : H, J (J u) = u
  J_diss_invol : ∀ x : H_diss, J_diss (J_diss x) = x
  embedK_J : ∀ u : H, embedK (J u) = J_diss (embedK u)
  /-- Skew-adjoint streaming-plus-mirror operator `V = diag(V_{∥,a})` flipping parity. -/
  V : H →ₗ[ℝ] H
  V_skew : ∀ u v : H, ⟪u, V v⟫_ℝ = -⟪V u, v⟫_ℝ
  JV_J : ∀ u : H, J (V u) = -V (J u)
  /-- Radial thermodynamic drives `s_α ∈ H_MS^+` and electric drive `s_E ∈ H_MS^-`. -/
  s_rad : Fin m_drv → H
  s_E : H
  J_s_rad : ∀ α : Fin m_drv, J (s_rad α) = s_rad α
  J_s_E : J s_E = -s_E
  /-- Continuum hypothesis (H1): finite-dissipation solutions `g_α, g_E` solving `(V + K) g = s`. -/
  g_rad : Fin m_drv → H
  g_E : H
  eq_g_rad : ∀ (α : Fin m_drv) (u : H),
    ⟪u, V (g_rad α)⟫_ℝ + ⟪embedK u, embedK (g_rad α)⟫_ℝ = ⟪u, s_rad α⟫_ℝ
  eq_g_E : ∀ u : H,
    ⟪u, V g_E⟫_ℝ + ⟪embedK u, embedK g_E⟫_ℝ = ⟪u, s_E⟫_ℝ
  /-- Continuum hypothesis (H2): Spitzer solution `g_Sp` (odd) solving `K^- g_Sp = s_E`. -/
  g_Sp : H
  J_g_Sp : J g_Sp = -g_Sp
  eq_g_Sp : ∀ u : H, ⟪embedK u, embedK g_Sp⟫_ℝ = ⟪u, s_E⟫_ℝ
  /-- Pfirsch–Schlüter odd subspace `S_PS ⊆ Ḣ_MS^-` spanned by `h_PS B ψ` with `K^- ψ ∈ I_odd`,
  characterized by orthogonality to `ker(K^+)`-continuity fluxes and `⟨B² h_PS⟩_ψ = 0`. -/
  S_PS : Submodule ℝ H_diss
  S_PS_closed : IsClosed (S_PS : Set H_diss)
  S_PS_odd : ∀ w ∈ S_PS, J_diss w = -w
  /-- `P_0`-continuity pairing on `ker(K^+)` (`n_1, ..., n_S, e_tot`): for any `w ∈ S_PS`,
  `⟪w, embedK g_Sp⟫ = 0` (since `⟨B² h_PS⟩_ψ = 0`) and `⟪w, embedK u⟫ = 0` whenever
  `u` has zero parallel divergence on `ker(K^+)`, in particular `∀ k ∈ ker(K^+)`, `⟪k, V u⟫ = 0`. -/
  kerK_plus : Submodule ℝ H
  kerK_plus_even : ∀ k ∈ kerK_plus, J k = k
  kerK_plus_ann : ∀ k ∈ kerK_plus, embedK k = 0
  S_PS_ann_spitzer : ∀ w ∈ S_PS, ⟪w, embedK g_Sp⟫_ℝ = 0
  S_PS_ann_of_continuity : ∀ (w : H_diss) (u : H), w ∈ S_PS →
    (∀ k ∈ kerK_plus, ⟪k, V u⟫_ℝ = 0) → ⟪w, embedK u⟫_ℝ = 0
  /-- Rotational invariance of `K^-` + quasineutrality: `V(g_Sp + k) = 0` for `k ∈ ker(K)` iff `B ≡ const`. -/
  spitzer_streaming_zero_iff : (∃ k : H, embedK k = 0 ∧ V (g_Sp + k) = 0) ↔ S.IsConstB

attribute [instance] MultiSpeciesZeroEr.instNormH MultiSpeciesZeroEr.instInnerH
  MultiSpeciesZeroEr.instNormD
  MultiSpeciesZeroEr.instInnerD MultiSpeciesZeroEr.instCompD

/-- Even bounce-invariant subspace `K_+^{MS} = {w ∈ H_MS^+ : V w = 0}` mapped into `Ḣ_MS`. -/
def MultiSpeciesZeroEr.S_1nu {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Submodule ℝ M.H_diss :=
  (Submodule.span ℝ { x : M.H_diss | ∃ w : M.H, M.J w = w ∧ M.V w = 0 ∧ x = M.embedK w }).topologicalClosure

/-- Multi-species Onsager radial matrix `(L_rad)_{αβ} = ⟨⟨s_α, g_β⟩⟩_MS`. -/
noncomputable def MultiSpeciesZeroEr.L_rad {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  Matrix.of fun α β => ⟪M.s_rad α, M.g_rad β⟫_ℝ

/-- Multi-species bootstrap vector `(L_BS)_α = ⟨⟨s_E, g_α⟩⟩_MS`. -/
noncomputable def MultiSpeciesZeroEr.L_BS {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Fin m_drv → ℝ :=
  fun α => ⟪M.s_E, M.g_rad α⟫_ℝ

/-- Multi-species neoclassical conductivity `σ_nc = ⟨⟨s_E, g_E⟩⟩_MS`. -/
noncomputable def MultiSpeciesZeroEr.sigma_nc {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : ℝ :=
  ⟪M.s_E, M.g_E⟫_ℝ

/-- Multi-species Spitzer conductivity `σ_Sp = ⟨⟨s_E, g_Sp⟩⟩_MS`. -/
noncomputable def MultiSpeciesZeroEr.sigma_Sp {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : ℝ :=
  ⟪M.s_E, M.g_Sp⟫_ℝ

/-- Multi-species `1/ν` matrix `(L_rad^{(1/ν)})_{αβ} = ⟪Π_{S_1nu} (ι_K g_α), Π_{S_1nu} (ι_K g_β)⟫`. -/
noncomputable def MultiSpeciesZeroEr.L_rad_1nu {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  letI : CompleteSpace M.S_1nu :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : M.S_1nu.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_1nu
  Matrix.of fun α β =>
    ⟪(M.S_1nu.starProjection (M.embedK (M.g_rad α)) : M.H_diss),
     (M.S_1nu.starProjection (M.embedK (M.g_rad β)) : M.H_diss)⟫_ℝ

/-- Multi-species Pfirsch–Schlüter matrix `(L_rad^{PS,fl})_{αβ} = ⟪Π_{S_PS} (ι_K g_α), Π_{S_PS} (ι_K g_β)⟫`. -/
noncomputable def MultiSpeciesZeroEr.L_rad_PS_fl {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  letI : CompleteSpace M.S_PS := M.S_PS_closed.completeSpace_coe
  letI : M.S_PS.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_PS
  Matrix.of fun α β =>
    ⟪(M.S_PS.starProjection (M.embedK (M.g_rad α)) : M.H_diss),
     (M.S_PS.starProjection (M.embedK (M.g_rad β)) : M.H_diss)⟫_ℝ

/-! ## 7. Finite-`E_r` Drift-Kinetic Framework (Law 5, Theorem 7.1 & Remark 7.2) -/

/-- Abstract monoenergetic finite-`E_r` drift-kinetic operator system at `±E_r`
(Theorem 7.1(i)–(iii)). `H` is a real pre-Hilbert operator domain (not required to be
complete). Bundles the weak operator equations at `±E_r`, parity-adjoint relations
(`JV_neg_J_adj`, `V_pos_skew`, `J_diss_iso`), and the `σ_3` normalization/pairing
identities (`σ₃_norm_sq`, `L_σ₃_pairing`). -/
structure FiniteErMonoSystem (S : BoozerSurface) (ν Er : ℝ) where
  H : Type
  [instNorm : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℝ H]
  H_diss : Type
  [instNormDiss : NormedAddCommGroup H_diss]
  [instInnerDiss : InnerProductSpace ℝ H_diss]
  [instCompDiss : CompleteSpace H_diss]
  /-- `E_ν`-embedding `ι_ν = (ν L)^{1/2} : Dom(L^{1/2}) → Ḣ_ν`. -/
  embedDiss : H →ₗ[ℝ] H_diss
  /-- Parity involution `J` (`ξ ↦ -ξ`, unitary, `J² = id`). -/
  J : H →ₗᵢ[ℝ] H
  J_invol : ∀ u : H, J (J u) = u
  /-- Drives `σ_1, σ_3 ∈ H`. -/
  σ₁ : H
  σ₃ : H
  J_σ₁ : J σ₁ = σ₁
  J_σ₃ : J σ₃ = -σ₃
  /-- `σ_3` norm: `‖σ_3‖² = ⟨B²⟩_ψ / 3`. -/
  σ₃_norm_sq : ‖σ₃‖ ^ 2 = S.B2Avg / 3
  /-- `L σ_3 = σ_3`: `⟪ι_ν u, ι_ν (ν⁻¹ • σ_3)⟫_{Ḣ_ν} = ⟪u, σ_3⟫_H`. -/
  L_σ₃_pairing : ∀ u : H, ⟪embedDiss u, embedDiss (ν⁻¹ • σ₃)⟫_ℝ = ⟪u, σ₃⟫_ℝ
  /-- Solutions `g_1(±E_r), g_3(±E_r)` in `D(V_tot(±E_r)) ∩ Dom(L^{1/2})`. -/
  g₁_pos : H
  g₁_neg : H
  g₃_pos : H
  g₃_neg : H
  /-- Total drift operators `V_tot(±E_r) = V_∥ + V_E(±E_r)`. -/
  V_pos : H →ₗ[ℝ] H
  V_neg : H →ₗ[ℝ] H
  /-- Parity adjoint relation `J V_tot(-E_r) J = V_tot(+E_r)^*` (Eq. (35)). -/
  JV_neg_J_adj : ∀ u v : H, ⟪J (V_neg (J u)), v⟫_ℝ = ⟪u, V_pos v⟫_ℝ
  /-- Skew-adjointness of `V_tot(+E_r)`. -/
  V_pos_skew : ∀ u v : H, ⟪u, V_pos v⟫_ℝ = -⟪V_pos u, v⟫_ℝ
  /-- `J`-invariance of `L`: `⟪ι_ν (J u), ι_ν (J v)⟫ = ⟪ι_ν u, ι_ν v⟫`. -/
  J_diss_iso : ∀ u v : H, ⟪embedDiss (J u), embedDiss (J v)⟫_ℝ = ⟪embedDiss u, embedDiss v⟫_ℝ
  /-- Operator DKE equations at `+E_r` and `-E_r`. -/
  eq_g₁_pos : ∀ u : H, ⟪u, V_pos g₁_pos⟫_ℝ + ⟪embedDiss u, embedDiss g₁_pos⟫_ℝ = ⟪u, σ₁⟫_ℝ
  eq_g₁_neg : ∀ u : H, ⟪u, V_neg g₁_neg⟫_ℝ + ⟪embedDiss u, embedDiss g₁_neg⟫_ℝ = ⟪u, σ₁⟫_ℝ
  eq_g₃_pos : ∀ u : H, ⟪u, V_pos g₃_pos⟫_ℝ + ⟪embedDiss u, embedDiss g₃_pos⟫_ℝ = ⟪u, σ₃⟫_ℝ
  eq_g₃_neg : ∀ u : H, ⟪u, V_neg g₃_neg⟫_ℝ + ⟪embedDiss u, embedDiss g₃_neg⟫_ℝ = ⟪u, σ₃⟫_ℝ

attribute [instance] FiniteErMonoSystem.instNorm FiniteErMonoSystem.instInner
  FiniteErMonoSystem.instNormDiss
  FiniteErMonoSystem.instInnerDiss FiniteErMonoSystem.instCompDiss

/-- Transport coefficients at `+E_r` and `-E_r` for `FiniteErMonoSystem`. -/
noncomputable def FiniteErMonoSystem.D11 {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := ⟪F.σ₁, F.g₁_pos⟫_ℝ

noncomputable def FiniteErMonoSystem.D33 {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := ⟪F.σ₃, F.g₃_pos⟫_ℝ

noncomputable def FiniteErMonoSystem.D31_pos {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := ⟪F.σ₃, F.g₁_pos⟫_ℝ

noncomputable def FiniteErMonoSystem.D31_neg {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := ⟪F.σ₃, F.g₁_neg⟫_ℝ

noncomputable def FiniteErMonoSystem.D13_pos {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := ⟪F.σ₁, F.g₃_pos⟫_ℝ

noncomputable def FiniteErMonoSystem.D31_sym {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := (F.D31_pos + F.D13_pos) / 2

noncomputable def FiniteErMonoSystem.D31_anti {S : BoozerSurface} {ν Er : ℝ}
    (F : FiniteErMonoSystem S ν Er) : ℝ := (F.D31_pos - F.D13_pos) / 2

/-- Closed-form finite-`E_r` conductivity lower bound (Theorem 7.1(iii)). -/
noncomputable def law5CondLowerBound (S : BoozerSurface) (ν Er : ℝ) : ℝ :=
  (1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg) +
    S.fsa (fun θ ζ => (S.VE_spatial Er S.B θ ζ) ^ 2) / (ν ^ 2 * S.B2Avg))⁻¹

/-- Abstract multi-species finite-`E_r` drift-kinetic operator system (Theorem 7.1(iv)).
`H` is a real pre-Hilbert operator domain (not required to be complete). Bundles the weak
operator equations at `±E_r`, parity-adjoint relations (`V_pos_skew`, `JV_neg_J_adj`,
`J_diss_iso`), the species-test pairing identities (`u_test`, `u_test_sE`, `u_test_kerK`),
and the Spitzer streaming criterion (`spitzer_streaming_zero_iff`). -/
structure FiniteErMultiSpecies (S : BoozerSurface) (S_sp m_drv : ℕ) (Er : ℝ) where
  params : PlasmaParams S_sp
  H : Type
  [instNormH : NormedAddCommGroup H]
  [instInnerH : InnerProductSpace ℝ H]
  H_diss : Type
  [instNormD : NormedAddCommGroup H_diss]
  [instInnerD : InnerProductSpace ℝ H_diss]
  [instCompD : CompleteSpace H_diss]
  embedK : H →ₗ[ℝ] H_diss
  J : H →ₗᵢ[ℝ] H
  J_invol : ∀ u : H, J (J u) = u
  J_diss_iso : ∀ u v : H, ⟪embedK (J u), embedK (J v)⟫_ℝ = ⟪embedK u, embedK v⟫_ℝ
  s_rad : Fin m_drv → H
  s_E : H
  J_s_rad : ∀ α : Fin m_drv, J (s_rad α) = s_rad α
  J_s_E : J s_E = -s_E
  V_pos : H →ₗ[ℝ] H
  V_neg : H →ₗ[ℝ] H
  V_pos_skew : ∀ u v : H, ⟪u, V_pos v⟫_ℝ = -⟪V_pos u, v⟫_ℝ
  JV_neg_J_adj : ∀ u v : H, ⟪J (V_neg (J u)), v⟫_ℝ = ⟪u, V_pos v⟫_ℝ
  g_rad_pos : Fin m_drv → H
  g_rad_neg : Fin m_drv → H
  g_E_pos : H
  g_E_neg : H
  g_Sp : H
  eq_g_rad_pos : ∀ (α : Fin m_drv) (u : H),
    ⟪u, V_pos (g_rad_pos α)⟫_ℝ + ⟪embedK u, embedK (g_rad_pos α)⟫_ℝ = ⟪u, s_rad α⟫_ℝ
  eq_g_rad_neg : ∀ (α : Fin m_drv) (u : H),
    ⟪u, V_neg (g_rad_neg α)⟫_ℝ + ⟪embedK u, embedK (g_rad_neg α)⟫_ℝ = ⟪u, s_rad α⟫_ℝ
  eq_g_E_pos : ∀ u : H, ⟪u, V_pos g_E_pos⟫_ℝ + ⟪embedK u, embedK g_E_pos⟫_ℝ = ⟪u, s_E⟫_ℝ
  eq_g_E_neg : ∀ u : H, ⟪u, V_neg g_E_neg⟫_ℝ + ⟪embedK u, embedK g_E_neg⟫_ℝ = ⟪u, s_E⟫_ℝ
  eq_g_Sp : ∀ u : H, ⟪embedK u, embedK g_Sp⟫_ℝ = ⟪u, s_E⟫_ℝ
  /-- Species test vectors `u^(a)` for the quasineutrality proof of `σ_nc(E_r) > 0` (Thm 7.1 Step 3):
  `⟪u^(a), s_E⟫ = (q_a / T) ⟨B²⟩_ψ` and for any `k ∈ ker(K)`, `⟪V_pos u^(a), k⟫ = m_a * c(k)`
  for a species-independent scalar `c(k)`. -/
  u_test : Fin S_sp → H
  u_test_sE : ∀ a : Fin S_sp, ⟪u_test a, s_E⟫_ℝ = (params.q a / params.T) * S.B2Avg
  u_test_kerK : ∀ k : H, embedK k = 0 →
    ∃ c : ℝ, ∀ a : Fin S_sp, ⟪V_pos (u_test a), k⟫_ℝ = params.m a * c
  /-- Rotational invariance of `K^-` + irrational `ι`: `V_pos(g_Sp + k) = 0` for `k ∈ ker(K)` iff `B ≡ const`. -/
  spitzer_streaming_zero_iff : (∃ k : H, embedK k = 0 ∧ V_pos (g_Sp + k) = 0) ↔ S.IsConstB

attribute [instance] FiniteErMultiSpecies.instNormH FiniteErMultiSpecies.instInnerH
  FiniteErMultiSpecies.instNormD
  FiniteErMultiSpecies.instInnerD FiniteErMultiSpecies.instCompD

noncomputable def FiniteErMultiSpecies.L_rad {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  Matrix.of fun α β => ⟪M.s_rad α, M.g_rad_pos β⟫_ℝ

noncomputable def FiniteErMultiSpecies.L_rad_sym {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  (1 / 2 : ℝ) • (M.L_rad + M.L_rad.transpose)

noncomputable def FiniteErMultiSpecies.L_BS {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : Fin m_drv → ℝ :=
  fun α => ⟪M.s_E, M.g_rad_pos α⟫_ℝ

noncomputable def FiniteErMultiSpecies.L_Ware {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : Fin m_drv → ℝ :=
  fun α => ⟪M.s_rad α, M.g_E_pos⟫_ℝ

noncomputable def FiniteErMultiSpecies.L_sym {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : Fin m_drv → ℝ :=
  fun α => (M.L_BS α + M.L_Ware α) / 2

noncomputable def FiniteErMultiSpecies.L_anti {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : Fin m_drv → ℝ :=
  fun α => (M.L_BS α - M.L_Ware α) / 2

noncomputable def FiniteErMultiSpecies.sigma_nc {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : ℝ :=
  ⟪M.s_E, M.g_E_pos⟫_ℝ

noncomputable def FiniteErMultiSpecies.sigma_Sp {S : BoozerSurface} {S_sp m_drv : ℕ} {Er : ℝ}
    (M : FiniteErMultiSpecies S S_sp m_drv Er) : ℝ :=
  ⟪M.s_E, M.g_Sp⟫_ℝ

end NeoclassicalLaws
