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

@[expose] public section

open scoped ContDiff InnerProductSpace BigOperators

noncomputable section

namespace NeoclassicalLaws

def IsPeriodic2Pi (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ζ : ℝ, f (θ + 2 * Real.pi) ζ = f θ ζ ∧ f θ (ζ + 2 * Real.pi) = f θ ζ

def IsSmooth2D (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)

noncomputable def dθ (f : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  deriv (fun t : ℝ => f t ζ) θ

noncomputable def dζ (f : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  deriv (fun z : ℝ => f θ z) ζ

noncomputable def torusIntegral (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ ζ in (0 : ℝ)..(2 * Real.pi), f θ ζ)

structure BoozerSurface where

  B : ℝ → ℝ → ℝ

  G : ℝ

  I : ℝ

  ι : ℝ

  B_smooth : IsSmooth2D B

  B_periodic : IsPeriodic2Pi B

  B_pos : ∀ θ ζ : ℝ, 0 < B θ ζ

  C_B_pos : 0 < G + ι * I

namespace BoozerSurface

def C_B (S : BoozerSurface) : ℝ := S.G + S.ι * S.I

noncomputable def Z (S : BoozerSurface) : ℝ :=
  torusIntegral (fun θ ζ => (S.B θ ζ)⁻¹ ^ 2)

noncomputable def fsa (S : BoozerSurface) (F : ℝ → ℝ → ℝ) : ℝ :=
  S.Z⁻¹ * torusIntegral (fun θ ζ => F θ ζ / (S.B θ ζ) ^ 2)

noncomputable def Bmin (S : BoozerSurface) : ℝ :=
  sInf (Set.range (fun p : ℝ × ℝ => S.B p.1 p.2))

noncomputable def Bmax (S : BoozerSurface) : ℝ :=
  sSup (Set.range (fun p : ℝ × ℝ => S.B p.1 p.2))

noncomputable def B2Avg (S : BoozerSurface) : ℝ :=
  S.fsa (fun θ ζ => (S.B θ ζ) ^ 2)

noncomputable def parDeriv (S : BoozerSurface) (F : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  (S.B θ ζ / S.C_B) * (S.ι * dθ F θ ζ + dζ F θ ζ)

noncomputable def BdotGrad (S : BoozerSurface) (F : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  S.B θ ζ * S.parDeriv F θ ζ

noncomputable def gamma (S : BoozerSurface) (θ ζ : ℝ) : ℝ :=
  (S.G * dθ S.B θ ζ - S.I * dζ S.B θ ζ) / (S.C_B * S.B θ ζ)

noncomputable def VE_spatial (S : BoozerSurface) (Er : ℝ) (F : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  (-Er / S.B2Avg) * ((S.B θ ζ) ^ 2 / S.C_B) * (S.G * dθ F θ ζ - S.I * dζ F θ ζ)

def IsConstB (S : BoozerSurface) : Prop :=
  ∃ c : ℝ, ∀ θ ζ : ℝ, S.B θ ζ = c

def IsTwoTermQS (S : BoozerSurface) (K_QS : ℝ) : Prop :=
  ∀ θ ζ : ℝ, S.gamma θ ζ = K_QS * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2

def IsQuasisymmetric (S : BoozerSurface) : Prop :=
  ∃ K_QS : ℝ, S.IsTwoTermQS K_QS

def IsSingleHelicity (S : BoozerSurface) (M N : ℤ) : Prop :=
  (M ≠ 0 ∨ N ≠ 0) ∧ ∃ Bhat : ℝ → ℝ, ∀ θ ζ : ℝ, S.B θ ζ = Bhat ((M : ℝ) * θ - (N : ℝ) * ζ)

def IsStellaratorSymm (S : BoozerSurface) : Prop :=
  ∀ θ ζ : ℝ, S.B (-θ) (-ζ) = S.B θ ζ

def IsDiophantine (S : BoozerSurface) : Prop :=
  Irrational S.ι ∧
    ∃ (c₀ τ : ℝ), 0 < c₀ ∧ 1 ≤ τ ∧
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
        c₀ * ((|(m : ℝ)| + |(n : ℝ)|) ^ (-τ)) ≤ |S.ι * (m : ℝ) + (n : ℝ)|

def IsHPS (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) : Prop :=
  IsSmooth2D hPS ∧ IsPeriodic2Pi hPS ∧
    (∀ θ ζ : ℝ, S.BdotGrad hPS θ ζ = S.gamma θ ζ) ∧
    S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * hPS θ ζ) = 0

noncomputable def D11_PS_fl (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν : ℝ) : ℝ :=
  (4 * ν / 3) * S.fsa (fun θ ζ => (S.B θ ζ) ^ 2 * (hPS θ ζ) ^ 2)

noncomputable def D33_Sp (S : BoozerSurface) (ν : ℝ) : ℝ :=
  S.B2Avg / (3 * ν)

noncomputable def r0 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  -(S.B θ ζ)⁻¹ ^ 2 * S.BdotGrad (fun t z => (S.B t z) ^ 2 * hPS t z) θ ζ

noncomputable def r1 (S : BoozerSurface) (θ ζ : ℝ) : ℝ :=
  S.parDeriv S.B θ ζ

noncomputable def rPerp (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (θ ζ : ℝ) : ℝ :=
  S.r0 hPS θ ζ -
    (S.fsa (fun t z => S.r0 hPS t z * S.r1 t z) / S.fsa (fun t z => (S.r1 t z) ^ 2)) *
      S.r1 θ ζ

noncomputable def M2 (S : BoozerSurface) (α : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 3 : ℝ) * S.fsa (fun θ ζ =>
    ((2 / 5 : ℝ) * S.parDeriv α θ ζ -
      (3 / 5 : ℝ) * α θ ζ * (S.parDeriv S.B θ ζ / S.B θ ζ)) ^ 2) +
  (1 / 42 : ℝ) * S.fsa (fun θ ζ =>
    ((3 / 5 : ℝ) / S.B θ ζ * S.parDeriv (fun t z => S.B t z * α t z) θ ζ) ^ 2)

noncomputable def xi_t (S : BoozerSurface) (θ ζ : ℝ) : ℝ :=
  Real.sqrt (1 - S.B θ ζ / S.Bmax)

noncomputable def f_c (S : BoozerSurface) : ℝ :=
  (3 / 4 : ℝ) * S.B2Avg *
    ∫ lam in (0 : ℝ)..(S.Bmax)⁻¹,
      lam / S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))

noncomputable def f_t (S : BoozerSurface) : ℝ := 1 - S.f_c

end BoozerSurface

noncomputable def kappa2 (x : ℝ) : ℝ :=
  (1 / 18 : ℝ) * (16 * Real.artanh x - 16 * x - (7 / 3 : ℝ) * x ^ 3 - (1 / 5 : ℝ) * x ^ 5)

def P0 (_ : ℝ) : ℝ := 1
def P1 (ξ : ℝ) : ℝ := ξ
def P2 (ξ : ℝ) : ℝ := (3 * ξ ^ 2 - 1) / 2
def P3 (ξ : ℝ) : ℝ := (5 * ξ ^ 3 - 3 * ξ) / 2

noncomputable def B_twoHarmonic (ε δ : ℝ) (N : ℕ) (θ ζ : ℝ) : ℝ :=
  1 - ε * Real.cos ((N : ℝ) * ζ) - δ * Real.cos θ

noncomputable def zetaCenter (N : ℕ) (ζ : ℝ) : ℝ :=
  ((⌊(N : ℝ) * ζ / (2 * Real.pi) + 1 / 2⌋ : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ))

noncomputable def sCell (ι : ℝ) (N : ℕ) (θ ζ : ℝ) : ℝ :=
  Real.sin (θ - ι * (ζ - zetaCenter N ζ))

noncomputable def xiStar (ε δ : ℝ) (N : ℕ) (θ ζ : ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - (1 + ε - δ)⁻¹ * B_twoHarmonic ε δ N θ ζ))

noncomputable def twoHarmonicCellNumS (S : BoozerSurface) (ε δ ι : ℝ) (N : ℕ) : ℝ :=
  S.fsa (fun θ ζ =>
    sCell ι N θ ζ * S.gamma θ ζ *
      ((xiStar ε δ N θ ζ) ^ 3 / (3 * S.B θ ζ) * (1 + (xiStar ε δ N θ ζ) ^ 2 / 5)))

noncomputable def twoHarmonicCellDenS (S : BoozerSurface) (ε δ ι : ℝ) (N : ℕ) : ℝ :=
  S.fsa (fun θ ζ =>
    (sCell ι N θ ζ) ^ 2 *
      (2 * (xiStar ε δ N θ ζ) ^ 3 / (3 * (S.B θ ζ) ^ 2) *
        (1 - (3 / 5 : ℝ) * (xiStar ε δ N θ ζ) ^ 2)))

noncomputable def B_symmNonQS (ε : ℝ) (θ ζ : ℝ) : ℝ :=
  1 - ε * (Real.cos θ + Real.cos ζ)

noncomputable def B_tokamak (ε : ℝ) (θ _ : ℝ) : ℝ :=
  1 - ε * Real.cos θ

noncomputable def VparExpr (S : BoozerSurface) (f : ℝ → ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  ξ * S.parDeriv (fun t z => f t z ξ) θ ζ -
    (1 / 2 : ℝ) * (S.parDeriv S.B θ ζ / S.B θ ζ) * (1 - ξ ^ 2) *
      deriv (fun x : ℝ => f θ ζ x) ξ

noncomputable def VEExpr (S : BoozerSurface) (Er : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  S.VE_spatial Er (fun t z => f t z ξ) θ ζ

noncomputable def Lexpr (f : ℝ → ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * deriv (fun x : ℝ => (1 - x ^ 2) * deriv (fun y : ℝ => f θ ζ y) x) ξ

noncomputable def sigma1Expr (S : BoozerSurface) (θ ζ ξ : ℝ) : ℝ :=
  ((1 + ξ ^ 2) / 2) * S.gamma θ ζ

noncomputable def sigma3Expr (S : BoozerSurface) (θ ζ ξ : ℝ) : ℝ :=
  ξ * S.B θ ζ

noncomputable def wPSExpr (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (θ ζ ξ : ℝ) : ℝ :=
  2 * ξ * S.B θ ζ * hPS θ ζ

def torusBox : Set (ℝ × ℝ) :=
  Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)

noncomputable def fsaMeasure (S : BoozerSurface) : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict torusBox).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (S.Z * (S.B p.1 p.2) ^ 2)))

abbrev L2Sigma (S : BoozerSurface) := MeasureTheory.Lp ℝ 2 (fsaMeasure S)

abbrev PhaseSpace (S : BoozerSurface) := lp (fun _ : ℕ => L2Sigma S) 2

def IsL2Rep (S : BoozerSurface) (f : ℝ → ℝ → ℝ) (x : L2Sigma S) : Prop :=
  (x : ℝ × ℝ → ℝ) =ᵐ[fsaMeasure S] (fun p : ℝ × ℝ => f p.1 p.2)

noncomputable def toL2 (S : BoozerSurface) (f : ℝ → ℝ → ℝ) : L2Sigma S :=
  @dite _ (∃ x : L2Sigma S, IsL2Rep S f x) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

noncomputable def singleMode (S : BoozerSurface) (ℓ : ℕ) (x : L2Sigma S) : PhaseSpace S :=
  lp.single 2 ℓ x

def IsEvenMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  ∀ k : ℕ, f (2 * k + 1) = 0

def IsOddMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  ∀ k : ℕ, f (2 * k) = 0

def IsIsotropicMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  ∀ ℓ : ℕ, ℓ ≠ 0 → f ℓ = 0

def IsAnisoEvenMode {S : BoozerSurface} (f : PhaseSpace S) : Prop :=
  f 0 = 0 ∧ ∀ k : ℕ, f (2 * k + 1) = 0

noncomputable def legCoeff (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else (ℓ : ℝ) / Real.sqrt ((2 * (ℓ : ℝ) - 1) * (2 * (ℓ : ℝ) + 1))

noncomputable def legEigSqrt (ℓ : ℕ) : ℝ :=
  Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)

noncomputable def VparLeg (S : BoozerSurface) (u : ℕ → ℝ → ℝ → ℝ) (ℓ : ℕ) (θ ζ : ℝ) : ℝ :=
  legCoeff (ℓ + 1) *
    (S.parDeriv (u (ℓ + 1)) θ ζ -
      (((ℓ : ℝ) + 2) / 2) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (ℓ + 1) θ ζ) +
  (if ℓ = 0 then 0 else
    legCoeff ℓ *
      (S.parDeriv (u (ℓ - 1)) θ ζ +
        (((ℓ : ℝ) - 1) / 2) * (S.parDeriv S.B θ ζ / S.B θ ζ) * u (ℓ - 1) θ ζ))

noncomputable def VELeg (S : BoozerSurface) (Er : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (ℓ : ℕ) (θ ζ : ℝ) : ℝ :=
  S.VE_spatial Er (u ℓ) θ ζ

def IsSmoothEvenSeq (N : ℕ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ ℓ : ℕ, IsSmooth2D (u ℓ) ∧ IsPeriodic2Pi (u ℓ)) ∧
  (∀ k : ℕ, ∀ θ ζ : ℝ, u (2 * k + 1) θ ζ = 0) ∧
  (∀ ℓ : ℕ, 2 * N < ℓ → ∀ θ ζ : ℝ, u ℓ θ ζ = 0)

abbrev GraphAmbient (S : BoozerSurface) := WithLp 2 (PhaseSpace S × PhaseSpace S)

def IsGraphPair0 (S : BoozerSurface) (a b : PhaseSpace S) : Prop :=
  ∃ (N : ℕ) (u : ℕ → ℝ → ℝ → ℝ),
    IsSmoothEvenSeq N u ∧
    (∀ ℓ : ℕ, a ℓ = toL2 S (fun θ ζ => legEigSqrt ℓ * u ℓ θ ζ)) ∧
    (∀ ℓ : ℕ, b ℓ = toL2 S (fun θ ζ =>
      if ℓ = 0 then 0 else (legEigSqrt ℓ)⁻¹ * VparLeg S u ℓ θ ζ))

noncomputable def V_plus (S : BoozerSurface) : Submodule ℝ (GraphAmbient S) :=
  (Submodule.span ℝ { p : GraphAmbient S | IsGraphPair0 S p.fst p.snd }).topologicalClosure

def C_op {S : BoozerSurface} (u : V_plus S) : PhaseSpace S := u.1.fst

def T_op {S : BoozerSurface} (u : V_plus S) : PhaseSpace S := u.1.snd

noncomputable def sigma3L2 (S : BoozerSurface) : PhaseSpace S :=
  singleMode S 1 (toL2 S (fun θ ζ => S.B θ ζ / Real.sqrt 3))

noncomputable def wPSL2 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) : PhaseSpace S :=
  singleMode S 1 (toL2 S (fun θ ζ => 2 * S.B θ ζ * hPS θ ζ / Real.sqrt 3))

noncomputable def r0P2ScaledL2 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) : PhaseSpace S :=
  singleMode S 2 (toL2 S (fun θ ζ => S.r0 hPS θ ζ / Real.sqrt 15))

noncomputable def ell1Val (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (u : V_plus S) : ℝ :=
  -⟪wPSL2 S hPS, T_op u⟫_ℝ + ⟪r0P2ScaledL2 S hPS, C_op u⟫_ℝ

noncomputable def ell3Val (S : BoozerSurface) (ν : ℝ) (u : V_plus S) : ℝ :=
  ν⁻¹ * ⟪sigma3L2 S, T_op u⟫_ℝ

def IsWeakSol1 (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν : ℝ)
    (g1p : V_plus S) (g1m : PhaseSpace S) : Prop :=
  IsOddMode g1m ∧
  g1m = -(ν⁻¹) • T_op g1p ∧
  ∀ u : V_plus S, ν * ⟪C_op g1p, C_op u⟫_ℝ - ⟪g1m, T_op u⟫_ℝ = ell1Val S hPS u

def IsWeakSol3 (S : BoozerSurface) (ν : ℝ)
    (g3p : V_plus S) (g3m : PhaseSpace S) : Prop :=
  IsOddMode g3m ∧
  g3m = ν⁻¹ • (sigma3L2 S - T_op g3p) ∧
  ∀ u : V_plus S, ν * ⟪C_op g3p, C_op u⟫_ℝ - ⟪g3m, T_op u⟫_ℝ = 0

noncomputable def D11_val {S : BoozerSurface} (ν : ℝ) (g1p : V_plus S) (g1m : PhaseSpace S) : ℝ :=
  ν * ‖C_op g1p‖ ^ 2 + ν * ‖g1m‖ ^ 2

noncomputable def D33_val {S : BoozerSurface} (g3m : PhaseSpace S) : ℝ :=
  ⟪sigma3L2 S, g3m⟫_ℝ

noncomputable def D31_val {S : BoozerSurface} (g1m : PhaseSpace S) : ℝ :=
  ⟪sigma3L2 S, g1m⟫_ℝ

noncomputable def D13_val (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (g3p : V_plus S) : ℝ :=
  ell1Val S hPS g3p

noncomputable def sigmaHat_val (S : BoozerSurface) (ν : ℝ) (g3m : PhaseSpace S) : ℝ :=
  D33_val g3m / S.D33_Sp ν

noncomputable def g3p_fn (S : BoozerSurface) (ν : ℝ) : V_plus S :=
  @dite _ (∃ p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) (Classical.propDecidable _)
    (fun h => (Classical.choose h).1) (fun _ => 0)

noncomputable def g3m_fn (S : BoozerSurface) (ν : ℝ) : PhaseSpace S :=
  @dite _ (∃ p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) (Classical.propDecidable _)
    (fun h => (Classical.choose h).2) (fun _ => 0)

noncomputable def sigmaHat_fn (S : BoozerSurface) (ν : ℝ) : ℝ :=
  sigmaHat_val S ν (g3m_fn S ν)

noncomputable def D11_1nu_V (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν : ℝ) : ℝ :=
  ν⁻¹ * sSup ({0} ∪ { r : ℝ | ∃ w : V_plus S,
    T_op w = 0 ∧ C_op w ≠ 0 ∧ r = (ell1Val S hPS w) ^ 2 / ‖C_op w‖ ^ 2 })

noncomputable def Delta_QS_val (S : BoozerSurface) (hPS : ℝ → ℝ → ℝ) (ν D11_1nu : ℝ)
    (g1p : V_plus S) (g1m g3m : PhaseSpace S) : ℝ :=
  D11_val ν g1p g1m - D11_1nu - S.D11_PS_fl hPS ν -
    (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m)

noncomputable def wellToroidalLeft (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  sInf { a : ℝ | a ≤ 0 ∧ ∀ s ∈ Set.Icc a 0, S.B (θ + S.ι * s) (ζ + s) < lam⁻¹ }

noncomputable def wellToroidalRight (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  sSup { b : ℝ | 0 ≤ b ∧ ∀ s ∈ Set.Icc 0 b, S.B (θ + S.ι * s) (ζ + s) < lam⁻¹ }

noncomputable def wellH (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  S.C_B * ∫ s in (wellToroidalLeft S θ ζ lam)..(wellToroidalRight S θ ζ lam),
    (4 - lam * S.B (θ + S.ι * s) (ζ + s)) *
      Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) *
      S.gamma (θ + S.ι * s) (ζ + s) / (S.B (θ + S.ι * s) (ζ + s)) ^ 2

noncomputable def wellI (S : BoozerSurface) (θ ζ lam : ℝ) : ℝ :=
  S.C_B * ∫ s in (wellToroidalLeft S θ ζ lam)..(wellToroidalRight S θ ζ lam),
    Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) /
      (S.B (θ + S.ι * s) (ζ + s)) ^ 2

noncomputable def nemovTorusFunctional (S : BoozerSurface) (ν : ℝ) : ℝ :=
  (1 / (36 * ν * S.Z)) *
    ∫ lam in (S.Bmax)⁻¹..(S.Bmin)⁻¹,
      lam⁻¹ * torusIntegral (fun θ ζ =>
        if S.B θ ζ < lam⁻¹ then
          (wellH S θ ζ lam / wellI S θ ζ lam) ^ 2 *
            Real.sqrt (1 - lam * S.B θ ζ) / (S.B θ ζ) ^ 2
        else 0)

noncomputable def law3ContourInf (S : BoozerSurface) : ℝ :=
  sInf { val : ℝ | ∃ (h : ℝ → ℝ) (M : ℝ),
    Measurable h ∧ (∀ b : ℝ, |h b| ≤ M) ∧
    val = S.fsa (fun θ ζ =>
      kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ - h (S.B θ ζ) * S.parDeriv S.B θ ζ) ^ 2) }

noncomputable def law3TwoTermInf (S : BoozerSurface) : ℝ :=
  sInf { val : ℝ | ∃ c : ℝ,
    val = S.fsa (fun θ ζ =>
      kappa2 (S.xi_t θ ζ) *
        (S.gamma θ ζ + c * S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2) ^ 2) }

def DiophantineMDESolvable (S : BoozerSurface) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, IsSmooth2D f → IsPeriodic2Pi f → torusIntegral f = 0 →
    ∃ u : ℝ → ℝ → ℝ, IsSmooth2D u ∧ IsPeriodic2Pi u ∧
      ∀ θ ζ : ℝ, S.ι * dθ u θ ζ + dζ u θ ζ = f θ ζ

structure IrrationalFlowErgodic (S : BoozerSurface) : Prop where

  smooth_const : ∀ f : ℝ → ℝ → ℝ, IsSmooth2D f → IsPeriodic2Pi f →
    (∀ θ ζ : ℝ, S.ι * dθ f θ ζ + dζ f θ ζ = 0) →
    ∃ c : ℝ, ∀ θ ζ : ℝ, f θ ζ = c

  weak_continuity : ∀ u : L2Sigma S,
    (∀ φ : ℝ → ℝ → ℝ, IsSmooth2D φ → IsPeriodic2Pi φ →
      ⟪u, toL2 S (S.parDeriv φ)⟫_ℝ = 0) →
    ∃ c : ℝ, u = c • toL2 S S.B

  constant_field_rational_slope : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ¬ S.IsConstB →
    (∀ θ ζ : ℝ, a * dθ S.B θ ζ + b * dζ S.B θ ζ = 0) →
    ∃ M N : ℤ, S.IsSingleHelicity M N ∧ a * (M : ℝ) - b * (N : ℝ) = 0

structure TorusSardCoarea (S : BoozerSurface) : Prop where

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

structure PlasmaParams (S_sp : ℕ) where

  m : Fin S_sp → ℝ

  q : Fin S_sp → ℝ

  n : Fin S_sp → ℝ

  T : ℝ
  m_pos : ∀ a : Fin S_sp, 0 < m a
  q_ne_zero : ∀ a : Fin S_sp, q a ≠ 0
  n_pos : ∀ a : Fin S_sp, 0 < n a
  T_pos : 0 < T
  quasineutral : ∑ a : Fin S_sp, q a * n a = 0

structure MultiSpeciesZeroEr (S : BoozerSurface) (S_sp m_drv : ℕ) where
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
  J_diss : H_diss →ₗᵢ[ℝ] H_diss
  J_invol : ∀ u : H, J (J u) = u
  J_diss_invol : ∀ x : H_diss, J_diss (J_diss x) = x
  embedK_J : ∀ u : H, embedK (J u) = J_diss (embedK u)

  V : H →ₗ[ℝ] H
  V_skew : ∀ u v : H, ⟪u, V v⟫_ℝ = -⟪V u, v⟫_ℝ
  JV_J : ∀ u : H, J (V u) = -V (J u)

  s_rad : Fin m_drv → H
  s_E : H
  J_s_rad : ∀ α : Fin m_drv, J (s_rad α) = s_rad α
  J_s_E : J s_E = -s_E

  g_rad : Fin m_drv → H
  g_E : H
  eq_g_rad : ∀ (α : Fin m_drv) (u : H),
    ⟪u, V (g_rad α)⟫_ℝ + ⟪embedK u, embedK (g_rad α)⟫_ℝ = ⟪u, s_rad α⟫_ℝ
  eq_g_E : ∀ u : H,
    ⟪u, V g_E⟫_ℝ + ⟪embedK u, embedK g_E⟫_ℝ = ⟪u, s_E⟫_ℝ

  g_Sp : H
  J_g_Sp : J g_Sp = -g_Sp
  eq_g_Sp : ∀ u : H, ⟪embedK u, embedK g_Sp⟫_ℝ = ⟪u, s_E⟫_ℝ

  S_PS : Submodule ℝ H_diss
  S_PS_closed : IsClosed (S_PS : Set H_diss)
  S_PS_odd : ∀ w ∈ S_PS, J_diss w = -w

  kerK_plus : Submodule ℝ H
  kerK_plus_even : ∀ k ∈ kerK_plus, J k = k
  kerK_plus_ann : ∀ k ∈ kerK_plus, embedK k = 0
  S_PS_ann_spitzer : ∀ w ∈ S_PS, ⟪w, embedK g_Sp⟫_ℝ = 0
  S_PS_ann_of_continuity : ∀ (w : H_diss) (u : H), w ∈ S_PS →
    (∀ k ∈ kerK_plus, ⟪k, V u⟫_ℝ = 0) → ⟪w, embedK u⟫_ℝ = 0

  spitzer_streaming_zero_iff : (∃ k : H, embedK k = 0 ∧ V (g_Sp + k) = 0) ↔ S.IsConstB

attribute [instance] MultiSpeciesZeroEr.instNormH MultiSpeciesZeroEr.instInnerH
  MultiSpeciesZeroEr.instNormD
  MultiSpeciesZeroEr.instInnerD MultiSpeciesZeroEr.instCompD

def MultiSpeciesZeroEr.S_1nu {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Submodule ℝ M.H_diss :=
  (Submodule.span ℝ { x : M.H_diss | ∃ w : M.H, M.J w = w ∧ M.V w = 0 ∧ x = M.embedK w }).topologicalClosure

noncomputable def MultiSpeciesZeroEr.L_rad {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  Matrix.of fun α β => ⟪M.s_rad α, M.g_rad β⟫_ℝ

noncomputable def MultiSpeciesZeroEr.L_BS {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Fin m_drv → ℝ :=
  fun α => ⟪M.s_E, M.g_rad α⟫_ℝ

noncomputable def MultiSpeciesZeroEr.sigma_nc {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : ℝ :=
  ⟪M.s_E, M.g_E⟫_ℝ

noncomputable def MultiSpeciesZeroEr.sigma_Sp {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : ℝ :=
  ⟪M.s_E, M.g_Sp⟫_ℝ

noncomputable def MultiSpeciesZeroEr.L_rad_1nu {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  letI : CompleteSpace M.S_1nu :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : M.S_1nu.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_1nu
  Matrix.of fun α β =>
    ⟪(M.S_1nu.starProjection (M.embedK (M.g_rad α)) : M.H_diss),
     (M.S_1nu.starProjection (M.embedK (M.g_rad β)) : M.H_diss)⟫_ℝ

noncomputable def MultiSpeciesZeroEr.L_rad_PS_fl {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) : Matrix (Fin m_drv) (Fin m_drv) ℝ :=
  letI : CompleteSpace M.S_PS := M.S_PS_closed.completeSpace_coe
  letI : M.S_PS.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace M.S_PS
  Matrix.of fun α β =>
    ⟪(M.S_PS.starProjection (M.embedK (M.g_rad α)) : M.H_diss),
     (M.S_PS.starProjection (M.embedK (M.g_rad β)) : M.H_diss)⟫_ℝ

structure FiniteErMonoSystem (S : BoozerSurface) (ν Er : ℝ) where
  H : Type
  [instNorm : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℝ H]
  H_diss : Type
  [instNormDiss : NormedAddCommGroup H_diss]
  [instInnerDiss : InnerProductSpace ℝ H_diss]
  [instCompDiss : CompleteSpace H_diss]

  embedDiss : H →ₗ[ℝ] H_diss

  J : H →ₗᵢ[ℝ] H
  J_invol : ∀ u : H, J (J u) = u

  σ₁ : H
  σ₃ : H
  J_σ₁ : J σ₁ = σ₁
  J_σ₃ : J σ₃ = -σ₃

  σ₃_norm_sq : ‖σ₃‖ ^ 2 = S.B2Avg / 3

  L_σ₃_pairing : ∀ u : H, ⟪embedDiss u, embedDiss (ν⁻¹ • σ₃)⟫_ℝ = ⟪u, σ₃⟫_ℝ

  g₁_pos : H
  g₁_neg : H
  g₃_pos : H
  g₃_neg : H

  V_pos : H →ₗ[ℝ] H
  V_neg : H →ₗ[ℝ] H

  JV_neg_J_adj : ∀ u v : H, ⟪J (V_neg (J u)), v⟫_ℝ = ⟪u, V_pos v⟫_ℝ

  V_pos_skew : ∀ u v : H, ⟪u, V_pos v⟫_ℝ = -⟪V_pos u, v⟫_ℝ

  J_diss_iso : ∀ u v : H, ⟪embedDiss (J u), embedDiss (J v)⟫_ℝ = ⟪embedDiss u, embedDiss v⟫_ℝ

  eq_g₁_pos : ∀ u : H, ⟪u, V_pos g₁_pos⟫_ℝ + ⟪embedDiss u, embedDiss g₁_pos⟫_ℝ = ⟪u, σ₁⟫_ℝ
  eq_g₁_neg : ∀ u : H, ⟪u, V_neg g₁_neg⟫_ℝ + ⟪embedDiss u, embedDiss g₁_neg⟫_ℝ = ⟪u, σ₁⟫_ℝ
  eq_g₃_pos : ∀ u : H, ⟪u, V_pos g₃_pos⟫_ℝ + ⟪embedDiss u, embedDiss g₃_pos⟫_ℝ = ⟪u, σ₃⟫_ℝ
  eq_g₃_neg : ∀ u : H, ⟪u, V_neg g₃_neg⟫_ℝ + ⟪embedDiss u, embedDiss g₃_neg⟫_ℝ = ⟪u, σ₃⟫_ℝ

attribute [instance] FiniteErMonoSystem.instNorm FiniteErMonoSystem.instInner
  FiniteErMonoSystem.instNormDiss
  FiniteErMonoSystem.instInnerDiss FiniteErMonoSystem.instCompDiss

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

noncomputable def law5CondLowerBound (S : BoozerSurface) (ν Er : ℝ) : ℝ :=
  (1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg) +
    S.fsa (fun θ ζ => (S.VE_spatial Er S.B θ ζ) ^ 2) / (ν ^ 2 * S.B2Avg))⁻¹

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

  u_test : Fin S_sp → H
  u_test_sE : ∀ a : Fin S_sp, ⟪u_test a, s_E⟫_ℝ = (params.q a / params.T) * S.B2Avg
  u_test_kerK : ∀ k : H, embedK k = 0 →
    ∃ c : ℝ, ∀ a : Fin S_sp, ⟪V_pos (u_test a), k⟫_ℝ = params.m a * c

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

theorem lemma_2_1_well_posed (S : BoozerSurface) :
    (DiophantineMDESolvable S → IrrationalFlowErgodic S →
      ∃ hPS : ℝ → ℝ → ℝ, S.IsHPS hPS ∧
        ∀ hPS' : ℝ → ℝ → ℝ, S.IsHPS hPS' → ∀ θ ζ : ℝ, hPS' θ ζ = hPS θ ζ) ∧
    (∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), 0 < ν →
      (∃! p : V_plus S × PhaseSpace S, IsWeakSol1 S hPS ν p.1 p.2) ∧
      (∃! p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2) ∧
      (∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        D13_val S hPS g3p = -D31_val g1m ∧
        D11_val ν g1p g1m = ell1Val S hPS g1p ∧
        0 ≤ D11_val ν g1p g1m ∧
        D33_val g3m = ν * ‖C_op g3p‖ ^ 2 + ν * ‖g3m‖ ^ 2 ∧
        0 ≤ D33_val g3m)) := by
  sorry

theorem theorem_3_1_law1 (S : BoozerSurface) :
    ((∀ lam : ℝ,
        S.fsa (fun θ ζ => (4 - lam * S.B θ ζ) * Real.sqrt (1 - lam * S.B θ ζ) * S.gamma θ ζ) = 0) ∧
     (∀ (lam H_W I_W : ℝ), 0 < lam → 0 < I_W →
        (∀ q : ℝ, 2 * ((q / 6) * H_W) - lam * q ^ 2 * I_W ≤ H_W ^ 2 / (36 * lam * I_W)) ∧
        let qStar := H_W / (6 * lam * I_W)
        2 * ((qStar / 6) * H_W) - lam * qStar ^ 2 * I_W = H_W ^ 2 / (36 * lam * I_W)) ∧
     (∀ ν : ℝ, ν ≠ 0 →
        (2 * Real.sqrt 2 / (9 * Real.pi * ν)) * (Real.pi / (8 * Real.sqrt 2)) = 1 / (36 * ν))) ∧
    (IrrationalFlowErgodic S →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        (D31_val g1m) ^ 2 ≤
          (S.D33_Sp ν - D33_val g3m) *
            (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν) ∧
        0 ≤ D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν ∧
        (0 < S.D33_Sp ν - D33_val g3m ↔ ¬ S.IsConstB) ∧
        (¬ S.IsConstB → 0 ≤ Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m)) ∧
    (IrrationalFlowErgodic S → Irrational S.ι →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        (¬ S.IsConstB →
          (Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m = 0 →
            S.IsQuasisymmetric ∧ (∃ M N : ℤ, S.IsSingleHelicity M N) ∧ D11_1nu_V S hPS ν = 0)) ∧
        (∀ M N : ℤ, S.IsSingleHelicity M N →
          let KQS : ℝ := (S.G * (M : ℝ) + S.I * (N : ℝ)) / (S.ι * (M : ℝ) - (N : ℝ))
          D11_1nu_V S hPS ν = 0 ∧
          D31_val g1m = -(KQS / 3) * (1 - sigmaHat_val S ν g3m) ∧
          D11_val ν g1p g1m = S.D11_PS_fl hPS ν + (ν * KQS ^ 2 / (3 * S.B2Avg)) * (1 - sigmaHat_val S ν g3m) ∧
          (¬ S.IsConstB → Delta_QS_val S hPS ν (D11_1nu_V S hPS ν) g1p g1m g3m = 0))) := by
  sorry

theorem corollary_3_2_floor_ceiling_units (S : BoozerSurface) :
    ((∀ (A B ν : ℝ), 0 ≤ A → 0 ≤ B → 0 < ν → 2 * Real.sqrt (A * B) ≤ A / ν + B * ν) ∧
     (IrrationalFlowErgodic S →
       ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
       ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
         IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
         2 * Real.sqrt ((ν * D11_1nu_V S hPS ν) * (ν⁻¹ * S.D11_PS_fl hPS ν)) ≤
           D11_val ν g1p g1m)) ∧
    (IrrationalFlowErgodic S →
      ∀ (hPS : ℝ → ℝ → ℝ) (ν : ℝ), S.IsHPS hPS → 0 < ν →
      ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
        IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
        |D31_val g1m| ≤
          Real.sqrt ((S.D33_Sp ν - D33_val g3m) *
            (D11_val ν g1p g1m - D11_1nu_V S hPS ν - S.D11_PS_fl hPS ν))) ∧
    (∀ (m q v D11 D11_1nu D11_PS D31 D31_sym D31_anti D33 D33_Sp : ℝ),
      0 < m → q ≠ 0 → 0 < v →
      let D11_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11
      let D11_1nu_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11_1nu
      let D11_PS_p := (m ^ 2 * v ^ 3 / q ^ 2) * D11_PS
      let D31_p := (m * v ^ 2 / q) * D31
      let D31_sym_p := (m * v ^ 2 / q) * D31_sym
      let D31_anti_p := (m * v ^ 2 / q) * D31_anti
      let D33_p := v * D33
      let D33_Sp_p := v * D33_Sp
      D33_p / D33_Sp_p = D33 / D33_Sp ∧
      D31_p ^ 2 / ((D33_Sp_p - D33_p) * (D11_p - D11_1nu_p - D11_PS_p)) =
        D31 ^ 2 / ((D33_Sp - D33) * (D11 - D11_1nu - D11_PS)) ∧
      (D31_sym_p ^ 2 / D33_p + D31_anti_p ^ 2 / (D33_Sp_p - D33_p)) / D11_p =
        (D31_sym ^ 2 / D33 + D31_anti ^ 2 / (D33_Sp - D33)) / D11) := by
  sorry

theorem theorem_4_1_law2 {S : BoozerSurface} {S_sp m_drv : ℕ}
    (M : MultiSpeciesZeroEr S S_sp m_drv) :
    ((M.sigma_Sp - M.sigma_nc) • (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl) -
      Matrix.vecMulVec M.L_BS M.L_BS).PosSemidef ∧
    (M.sigma_nc < M.sigma_Sp ↔ ¬ S.IsConstB) ∧
    (¬ S.IsConstB →
      (M.L_rad - M.L_rad_1nu - M.L_rad_PS_fl -
        (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_BS M.L_BS).PosSemidef) ∧
    ((∀ α : Fin m_drv, ∃ χ : M.H, M.s_rad α = M.V χ) → M.L_rad_1nu = 0) := by
  sorry

theorem theorem_5_1_law3 (S : BoozerSurface) :
    ((∀ (θ ζ lam a b : ℝ), 0 < lam → a ≤ b → ∀ (h : ℝ → ℝ), Continuous h →
        (∀ s ∈ Set.Icc a b, S.B (θ + S.ι * s) (ζ + s) ≤ lam⁻¹) →
        S.B (θ + S.ι * a) (ζ + a) = lam⁻¹ →
        S.B (θ + S.ι * b) (ζ + b) = lam⁻¹ →
        ∫ s in a..b,
          (4 - lam * S.B (θ + S.ι * s) (ζ + s)) *
            Real.sqrt (1 - lam * S.B (θ + S.ι * s) (ζ + s)) *
            (h (S.B (θ + S.ι * s) (ζ + s)) * S.parDeriv S.B (θ + S.ι * s) (ζ + s)) /
            (S.B (θ + S.ι * s) (ζ + s)) ^ 2 = 0) ∧
     (∀ (x : ℝ), 0 ≤ x → x < 1 → ∀ (w w' : ℝ → ℝ),
        (∀ ξ ∈ Set.Icc (0 : ℝ) x, HasDerivAt w (w' ξ) ξ) →
        ContinuousOn w' (Set.Icc (0 : ℝ) x) → w x = 0 →
        (∫ ξ in (0 : ℝ)..x, w ξ * ((1 + ξ ^ 2) / 2)) ^ 2 ≤
          kappa2 x * ((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, (1 - ξ ^ 2) * (w' ξ) ^ 2)) ∧
     (0 ≤ law3ContourInf S ∧ law3ContourInf S ≤ law3TwoTermInf S) ∧
     (let β : ℝ → ℝ → ℝ := fun θ ζ => S.parDeriv S.B θ ζ / (S.B θ ζ) ^ 2
      let A : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (β θ ζ) ^ 2)
      let B : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * S.gamma θ ζ * β θ ζ)
      let C : ℝ := S.fsa (fun θ ζ => kappa2 (S.xi_t θ ζ) * (S.gamma θ ζ) ^ 2)
      0 < A → law3TwoTermInf S = C - B ^ 2 / A) ∧
     (IrrationalFlowErgodic S → (law3TwoTermInf S = 0 ↔ S.IsQuasisymmetric)) ∧
     (TorusSardCoarea S → IrrationalFlowErgodic S → Irrational S.ι →
        (law3ContourInf S = 0 ↔ S.IsQuasisymmetric)) ∧
     (∃ S0 : BoozerSurface,
        S0.G = 1 ∧ S0.I = 0 ∧ S0.ι = Real.sqrt 2 ∧ S0.B = B_symmNonQS (1 / 4) ∧
        ¬ S0.IsQuasisymmetric ∧
        (IrrationalFlowErgodic S0 → 0 < law3ContourInf S0 ∧ law3ContourInf S0 = law3TwoTermInf S0))) ∧
    (∀ (ι : ℝ) (ε δ : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ k, 0 < δ k) → (∀ k, δ k < ε k) → (∀ k, ε k < 1 / 4) → (∀ k, 1 ≤ N k) →
      Filter.Tendsto ε Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => δ k / ε k) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => (N k : ℝ)) Filter.atTop Filter.atTop →
      let scale := fun k => (2 * Real.sqrt 2 / (9 * Real.pi)) * (δ k) ^ 2 * (ε k) ^ (3 / 2 : ℝ)
      ∃ (Sseq : ℕ → BoozerSurface),
        (∀ k, (Sseq k).G = 1 ∧ (Sseq k).I = 0 ∧ (Sseq k).ι = ι ∧
          (Sseq k).B = B_twoHarmonic (ε k) (δ k) (N k)) ∧
        let cellQ := fun k =>
          (twoHarmonicCellNumS (Sseq k) (ε k) (δ k) ι (N k)) ^ 2 /
            twoHarmonicCellDenS (Sseq k) (ε k) (δ k) ι (N k)
        (∀ᶠ k in Filter.atTop,
          cellQ k ≤ law3ContourInf (Sseq k) ∧ law3ContourInf (Sseq k) ≤ law3TwoTermInf (Sseq k)) ∧
        Filter.Tendsto (fun k => cellQ k / scale k) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun k => law3ContourInf (Sseq k) / scale k) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun k => law3TwoTermInf (Sseq k) / scale k) Filter.atTop (nhds 1)) ∧
    (IrrationalFlowErgodic S →
      ∀ (hPS : ℝ → ℝ → ℝ), S.IsHPS hPS →
      (¬ S.IsConstB → ((∀ θ ζ : ℝ, S.rPerp hPS θ ζ = 0) ↔ S.IsQuasisymmetric)) ∧
      (¬ S.IsQuasisymmetric → ∀ (ν : ℝ), 0 < ν →
        ∀ (g1p g3p : V_plus S) (g1m g3m : PhaseSpace S),
          IsWeakSol1 S hPS ν g1p g1m → IsWeakSol3 S ν g3p g3m →
          let rNormSq : ℝ := S.fsa (fun θ ζ => (S.rPerp hPS θ ζ) ^ 2)
          ((1 / (15 * ν)) * rNormSq) / (1 + 5 * S.M2 (S.rPerp hPS) / (3 * ν ^ 2 * rNormSq)) ≤
            D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ∧
          (DiophantineMDESolvable S →
            D11_val ν g1p g1m - S.D11_PS_fl hPS ν - (D31_val g1m) ^ 2 / (S.D33_Sp ν - D33_val g3m) ≤
              (1 / (15 * ν)) * rNormSq))) := by
  sorry

theorem theorem_6_1_law4 (S : BoozerSurface) :
    (AnalyticOnNhd ℝ (sigmaHat_fn S) (Set.Ioi (0 : ℝ)) ∧
     (∀ ν : ℝ, 0 < ν →
        HasDerivAt (sigmaHat_fn S) ((6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) ν) ∧
     (IrrationalFlowErgodic S →
        (∀ ν : ℝ, 0 < ν → (0 < (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 ↔ ¬ S.IsConstB)) ∧
        (¬ S.IsConstB → StrictMonoOn (sigmaHat_fn S) (Set.Ioi (0 : ℝ))) ∧
        Filter.Tendsto (fun ν : ℝ => ν ^ 2 * (1 - sigmaHat_fn S ν)) Filter.atTop
          (nhds (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * S.B2Avg)))) ∧
     Filter.Tendsto (sigmaHat_fn S) Filter.atTop (nhds 1) ∧
     Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0))
       (nhds ((3 / S.B2Avg) * sInf { r : ℝ | ∃ u : V_plus S, r = ‖sigma3L2 S - T_op u‖ ^ 2 })) ∧
     (Filter.Tendsto (sigmaHat_fn S) (nhdsWithin 0 (Set.Ioi 0)) (nhds S.f_c) →
       (∀ ν : ℝ, 0 < ν → S.f_c ≤ sigmaHat_fn S ν) ∧
       MeasureTheory.IntegrableOn
         (fun ν : ℝ => (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
       ∫ ν in Set.Ioi (0 : ℝ), (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 = S.f_t) ∧
     (S.IsConstB → S.f_c = 1 ∧ S.f_t = 0) ∧
     (∀ (a b : ℝ), 0 ≤ a → a ≤ b → b < (S.Bmax)⁻¹ → ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc a b) →
       let w : ℝ → ℝ := fun lam => S.fsa (fun θ ζ => Real.sqrt (1 - lam * S.B θ ζ))
       (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * g lam) ^ 2 ≤
         ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
           (∫ lam in a..b, lam * w lam * (g lam) ^ 2) ∧
       (3 / S.B2Avg) * ((S.B2Avg / 2) * ∫ lam in a..b, lam * (w lam)⁻¹) ^ 2 =
         ((3 / 4 : ℝ) * S.B2Avg * ∫ lam in a..b, lam / w lam) *
           (∫ lam in a..b, lam * w lam * ((w lam)⁻¹) ^ 2))) ∧
    ((∀ ν : ℝ, 0 < ν →
        (1 + S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg))⁻¹ ≤
          sigmaHat_fn S ν) ∧
     (IrrationalFlowErgodic S → ¬ S.IsConstB → ∀ ν : ℝ, 0 < ν →
        sigmaHat_fn S ν ≤
          1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
              (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) ∧
        1 - (S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) / (5 * ν ^ 2 * S.B2Avg)) /
            (1 + 5 * S.M2 (S.parDeriv S.B) / (3 * ν ^ 2 * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2))) < 1)) := by
  sorry

theorem theorem_7_1_law5 (S : BoozerSurface) :
    (∀ (ν Er : ℝ) (F : FiniteErMonoSystem S ν Er),
      F.D13_pos = -F.D31_neg ∧
      (∀ (S_inv : F.H →ₗᵢ[ℝ] F.H),
        (∀ u : F.H, S_inv (S_inv u) = u) →
        (∀ u : F.H, S_inv (F.V_pos (S_inv u)) = F.V_neg u) →
        (∀ u v : F.H, ⟪F.embedDiss (S_inv u), F.embedDiss (S_inv v)⟫_ℝ =
          ⟪F.embedDiss u, F.embedDiss v⟫_ℝ) →
        S_inv F.σ₁ = -F.σ₁ → S_inv F.σ₃ = -F.σ₃ →
        F.D31_neg = F.D31_pos ∧ F.D31_sym = 0) ∧
      (0 < ν →
        F.D11 * F.D33 * (S.D33_Sp ν - F.D33) ≥
          F.D31_sym ^ 2 * (S.D33_Sp ν - F.D33) + F.D31_anti ^ 2 * F.D33 ∧
        (0 < F.D33 → F.D33 < S.D33_Sp ν →
          F.D11 ≥ F.D31_sym ^ 2 / F.D33 + F.D31_anti ^ 2 / (S.D33_Sp ν - F.D33)) ∧
        (F.D31_sym = 0 → F.D31_pos ^ 2 ≤ (S.D33_Sp ν - F.D33) * F.D11) ∧
        |F.D31_pos| ≤ Real.sqrt (S.D33_Sp ν * F.D11) ∧
        (∀ (v₃ : F.H_diss),
          (∀ u : F.H, ⟪u, F.V_pos F.σ₃⟫_ℝ = ⟪F.embedDiss u, v₃⟫_ℝ) →
          ‖v₃‖ ^ 2 = ν⁻¹ *
            ((1 / 15 : ℝ) * S.fsa (fun θ ζ => (S.parDeriv S.B θ ζ) ^ 2) +
             (1 / 3 : ℝ) * S.fsa (fun θ ζ => (S.VE_spatial Er S.B θ ζ) ^ 2)) →
          F.D33 / S.D33_Sp ν ≥ law5CondLowerBound S ν Er ∧ 0 < F.D33))) ∧
    (∀ (S_sp m_drv : ℕ) (Er : ℝ) (M : FiniteErMultiSpecies S S_sp m_drv Er),
      (∀ α : Fin m_drv, M.L_Ware α = -⟪M.s_E, M.g_rad_neg α⟫_ℝ) ∧
      ((M.sigma_nc * (M.sigma_Sp - M.sigma_nc)) • M.L_rad_sym -
        (M.sigma_Sp - M.sigma_nc) • Matrix.vecMulVec M.L_sym M.L_sym -
        M.sigma_nc • Matrix.vecMulVec M.L_anti M.L_anti).PosSemidef ∧
      (0 < S_sp → 0 < M.sigma_nc) ∧
      (M.sigma_nc < M.sigma_Sp ↔ ¬ S.IsConstB) ∧
      (0 < S_sp → ¬ S.IsConstB →
        (M.L_rad_sym - M.sigma_nc⁻¹ • Matrix.vecMulVec M.L_sym M.L_sym -
          (M.sigma_Sp - M.sigma_nc)⁻¹ • Matrix.vecMulVec M.L_anti M.L_anti).PosSemidef)) ∧
    (∀ (Er : ℝ) (g : ℕ → ℝ → ℝ → ℝ) (θ ζ : ℝ),
      (DifferentiableAt ℝ (fun t => g 1 t ζ) θ ∧ DifferentiableAt ℝ (fun z => g 1 θ z) ζ) →
      (DifferentiableAt ℝ (fun t => S.B t ζ) θ ∧ DifferentiableAt ℝ (fun z => S.B θ z) ζ) →
      VparLeg S g 0 θ ζ + VELeg S Er g 0 θ ζ = (2 / 3 : ℝ) * S.gamma θ ζ →
      S.BdotGrad (fun t z => (g 1 t z / Real.sqrt 3) / S.B t z) θ ζ +
        S.VE_spatial Er (g 0) θ ζ = (2 / 3 : ℝ) * S.gamma θ ζ) := by
  sorry

end NeoclassicalLaws
