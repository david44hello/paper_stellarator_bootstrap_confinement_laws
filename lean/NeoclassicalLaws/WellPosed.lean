-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeoclassicalLaws.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-!
# Well-Posedness, Riesz Weak Solutions, and Real-Analytic Graph Resolvent (Lemma 2.1(c) & Law 4 Core)

Constructs on the concrete closed graph Hilbert space `V_plus S`:
1. Continuous linear maps `C_clm S, T_clm S : V_plus S →L[ℝ] PhaseSpace S` with `‖C_clm‖ ≤ 1`,
   `‖T_clm‖ ≤ 1`, and exact partition of unity `P_C + P_T = 1` where `P_C = C^* C`, `P_T = T^* T`.
2. The coercive symmetric graph operator `graphOp S ν = ν • P_C + ν⁻¹ • P_T : V_plus S →L[ℝ] V_plus S`,
   proved invertible (a unit in the Banach algebra `V_plus S →L[ℝ] V_plus S`) for every `ν > 0`
   via Neumann series `Units.oneSub`.
3. Unique weak solutions `(g_1^+, g_1^-)` and `(g_3^+, g_3^-)` of the parity-split DKE system
   (Eqs. (13)–(14)), exact Onsager–Casimir antisymmetry `D_{13} = -D_{31}`, and exact dissipation
   identities `D_{kk} = ν ‖C g_k^+‖² + ν ‖g_k^-‖² ≥ 0` (Lemma 2.1(c)).
4. Real-analyticity `AnalyticOnNhd ℝ (sigmaHat_fn S) (Set.Ioi 0)` via `analyticAt_inverse` and
   the exact derivative identity `dσ̂/dν = (6 ν / ⟨B²⟩_ψ) ‖C g_3^+(ν)‖²` (Theorem 6.1(i) core).
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace NeoclassicalLaws

/-! ## 0. Abstract Banach-Algebra Resolvent Lemmas (Fast, Diamond-Free) -/

section GenericGraphOp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coercive operator `ν • P + ν⁻¹ • Q` on any complete Hilbert space `E` when
`P + Q = 1`, `‖P‖ ≤ 1`, `‖Q‖ ≤ 1` is a unit in `E →L[ℝ] E` for every `ν > 0`. -/
theorem isUnit_coercivePair {P Q : E →L[ℝ] E} (hPQ : P + Q = 1)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {ν : ℝ} (hν : 0 < ν) :
    IsUnit (ν • P + ν⁻¹ • Q) := by
  by_cases h1 : 1 ≤ ν
  · set r : ℝ := 1 - ν⁻¹ ^ 2
    have hr_nn : 0 ≤ r := by
      have hinv : ν⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have hsq : ν⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (le_of_lt hν)]
      linarith
    have hr_lt : r < 1 := by
      have : 0 < ν⁻¹ ^ 2 := by positivity
      linarith
    have hnorm : ‖r • Q‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn]
      calc r * ‖Q‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hQ hr_nn
        _ = r := mul_one r
        _ < 1 := hr_lt
    have hu : IsUnit ((1 : E →L[ℝ] E) - r • Q) := ⟨Units.oneSub (r • Q) hnorm, rfl⟩
    have heq : ν • P + ν⁻¹ • Q = ν • ((1 : E →L[ℝ] E) - r • Q) := by
      rw [← hPQ]
      have hνne : ν ≠ 0 := ne_of_gt hν
      have hcoeff : ν * r = ν - ν⁻¹ := by simp only [r]; field_simp [hνne]
      calc ν • P + ν⁻¹ • Q
          = ν • P + (ν - (ν - ν⁻¹)) • Q := by congr 2; ring
        _ = ν • P + (ν • Q - (ν - ν⁻¹) • Q) := by rw [sub_smul]
        _ = ν • (P + Q) - (ν * r) • Q := by rw [smul_add, ← hcoeff]; abel
        _ = ν • ((P + Q) - r • Q) := by rw [smul_sub, smul_smul]
    rw [heq]
    have hνu : IsUnit (ν • (1 : E →L[ℝ] E)) := by
      refine ⟨⟨ν • 1, ν⁻¹ • 1, ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (ne_of_gt hν), one_smul]
      · rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (ne_of_gt hν), one_smul]
    rw [show ν • ((1 : E →L[ℝ] E) - r • Q) = (ν • (1 : E →L[ℝ] E)) * ((1 : E →L[ℝ] E) - r • Q) by
      rw [smul_mul_assoc, one_mul]]
    exact hνu.mul hu
  · push Not at h1
    set r : ℝ := 1 - ν ^ 2
    have hr_nn : 0 ≤ r := by nlinarith
    have hr_lt : r < 1 := by nlinarith
    have hnorm : ‖r • P‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn]
      calc r * ‖P‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hP hr_nn
        _ = r := mul_one r
        _ < 1 := hr_lt
    have hu : IsUnit ((1 : E →L[ℝ] E) - r • P) := ⟨Units.oneSub (r • P) hnorm, rfl⟩
    have heq : ν • P + ν⁻¹ • Q = ν⁻¹ • ((1 : E →L[ℝ] E) - r • P) := by
      rw [← hPQ]
      have hνne : ν ≠ 0 := ne_of_gt hν
      have hcoeff : ν⁻¹ * r = ν⁻¹ - ν := by simp only [r]; field_simp [hνne]
      calc ν • P + ν⁻¹ • Q
          = (ν⁻¹ - (ν⁻¹ - ν)) • P + ν⁻¹ • Q := by congr 2; ring
        _ = (ν⁻¹ • P - (ν⁻¹ - ν) • P) + ν⁻¹ • Q := by rw [sub_smul]
        _ = ν⁻¹ • (P + Q) - (ν⁻¹ * r) • P := by rw [smul_add, ← hcoeff]; abel
        _ = ν⁻¹ • ((P + Q) - r • P) := by rw [smul_sub, smul_smul]
    rw [heq]
    have hνu : IsUnit (ν⁻¹ • (1 : E →L[ℝ] E)) := by
      refine ⟨⟨ν⁻¹ • 1, ν • 1, ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (ne_of_gt hν), one_smul]
      · rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (ne_of_gt hν), one_smul]
    rw [show ν⁻¹ • ((1 : E →L[ℝ] E) - r • P) =
        (ν⁻¹ • (1 : E →L[ℝ] E)) * ((1 : E →L[ℝ] E) - r • P) by rw [smul_mul_assoc, one_mul]]
    exact hνu.mul hu

omit [CompleteSpace E] in
/-- Real-analyticity of `ν ↦ ν • P + ν⁻¹ • Q` on `(0, ∞)`. -/
theorem analyticOnNhd_coercivePair (P Q : E →L[ℝ] E) :
    AnalyticOnNhd ℝ (fun t : ℝ => t • P + t⁻¹ • Q) (Set.Ioi (0 : ℝ)) := by
  intro ν hν
  exact (analyticAt_id.smul analyticAt_const).add ((analyticAt_inv (ne_of_gt hν)).smul analyticAt_const)

/-- Real-analyticity of the resolvent `ν ↦ Ring.inverse (ν • P + ν⁻¹ • Q)` on `(0, ∞)`. -/
theorem analyticOnNhd_coercivePairInv {P Q : E →L[ℝ] E} (hPQ : P + Q = 1)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    AnalyticOnNhd ℝ (fun t : ℝ => Ring.inverse (t • P + t⁻¹ • Q)) (Set.Ioi (0 : ℝ)) := by
  intro ν hν
  have hu : IsUnit (ν • P + ν⁻¹ • Q) := isUnit_coercivePair hPQ hP hQ hν
  have hinv : AnalyticAt ℝ Ring.inverse (ν • P + ν⁻¹ • Q) := analyticAt_inverse (𝕜 := ℝ) hu.unit
  exact AnalyticAt.comp (g := Ring.inverse) (f := fun t : ℝ => t • P + t⁻¹ • Q)
    hinv (analyticOnNhd_coercivePair P Q ν hν)

/-- Real-analyticity of `t ↦ Ring.inverse (t • P + t⁻¹ • Q) b` on `(0, ∞)`. -/
theorem analyticAt_coercivePairInv_apply {P Q : E →L[ℝ] E} (hPQ : P + Q = 1)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (b : E) {ν : ℝ} (hν : 0 < ν) :
    AnalyticAt ℝ (fun t : ℝ => Ring.inverse (t • P + t⁻¹ • Q) b) ν := by
  have h1 := analyticOnNhd_coercivePairInv hPQ hP hQ ν hν
  have h2 := (ContinuousLinearMap.apply ℝ E b).analyticAt (Ring.inverse (ν • P + ν⁻¹ • Q))
  exact AnalyticAt.comp (g := ContinuousLinearMap.apply ℝ E b)
    (f := fun t : ℝ => Ring.inverse (t • P + t⁻¹ • Q)) h2 h1

/-- Real-analyticity of `t ↦ ⟪b, Ring.inverse (t • P + t⁻¹ • Q) b⟫_ℝ` on `(0, ∞)`. -/
theorem analyticAt_coercivePairInv_inner {P Q : E →L[ℝ] E} (hPQ : P + Q = 1)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (b : E) {ν : ℝ} (hν : 0 < ν) :
    AnalyticAt ℝ (fun t : ℝ => ⟪b, Ring.inverse (t • P + t⁻¹ • Q) b⟫_ℝ) ν := by
  have h1 := analyticAt_coercivePairInv_apply hPQ hP hQ b hν
  have h2 := (innerSL ℝ b).analyticAt (Ring.inverse (ν • P + ν⁻¹ • Q) b)
  exact AnalyticAt.comp (g := innerSL ℝ b)
    (f := fun t : ℝ => Ring.inverse (t • P + t⁻¹ • Q) b) h2 h1

omit [CompleteSpace E] in
/-- Derivative of `t ↦ t • P + t⁻¹ • Q` at `ν > 0`. -/
theorem hasDerivAt_coercivePair (P Q : E →L[ℝ] E) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun t : ℝ => t • P + t⁻¹ • Q) (P - (ν ^ 2)⁻¹ • Q) ν := by
  have h1 : HasDerivAt (fun t : ℝ => t • P) ((1 : ℝ) • P) ν :=
    (hasDerivAt_id ν).smul_const P
  have h2 : HasDerivAt (fun t : ℝ => t⁻¹ • Q) ((-(ν ^ 2)⁻¹) • Q) ν :=
    (hasDerivAt_inv (ne_of_gt hν)).smul_const Q
  have hadd := h1.add h2
  rw [one_smul, neg_smul, ← sub_eq_add_neg] at hadd
  exact hadd

/-- Exact derivative of `t ↦ -⟪b, Ring.inverse (t • P + t⁻¹ • Q) (t⁻¹ • b)⟫_ℝ` at `ν > 0`
for self-adjoint `P, Q` (abstract Law 4 derivative identity). -/
theorem hasDerivAt_coercivePair_quadratic {P Q : E →L[ℝ] E} (hPQ : P + Q = 1)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hPsymm : ∀ u v : E, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (hQsymm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (b : E) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt
      (fun t : ℝ => -⟪b, Ring.inverse (t • P + t⁻¹ • Q) (t⁻¹ • b)⟫_ℝ)
      (2 * ν * ⟪P (Ring.inverse (ν • P + ν⁻¹ • Q) (ν⁻¹ • b)),
        Ring.inverse (ν • P + ν⁻¹ • Q) (ν⁻¹ • b)⟫_ℝ) ν := by
  have hνne : ν ≠ 0 := ne_of_gt hν
  set A : ℝ → E →L[ℝ] E := fun t => t • P + t⁻¹ • Q
  set f : ℝ → E := fun t => Ring.inverse (A t) (t⁻¹ • b)
  have hf_eq : f =ᶠ[nhds ν] fun t : ℝ => t⁻¹ • Ring.inverse (A t) b := by
    filter_upwards [isOpen_Ioi.mem_nhds hν] with t _
    simp [f, map_smul]
  have hf_an : AnalyticAt ℝ f ν :=
    ((analyticAt_inv hνne).smul (analyticAt_coercivePairInv_apply hPQ hP hQ b hν)).congr hf_eq.symm
  have hf_diff : HasDerivAt f (deriv f ν) ν := hf_an.differentiableAt.hasDerivAt
  have hid : (fun t => A t (f t)) =ᶠ[nhds ν] (fun t => t⁻¹ • b) := by
    filter_upwards [isOpen_Ioi.mem_nhds hν] with t ht
    have hmul : A t * Ring.inverse (A t) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_coercivePair hPQ hP hQ ht)
    have happ := congrArg (fun op : E →L[ℝ] E => op (t⁻¹ • b)) hmul
    simpa [f] using happ
  have hL : HasDerivAt (fun t => A t (f t)) ((P - (ν ^ 2)⁻¹ • Q) (f ν) + A ν (deriv f ν)) ν :=
    (hasDerivAt_coercivePair P Q hν).clm_apply hf_diff
  have hR : HasDerivAt (fun t => t⁻¹ • b) ((-(ν ^ 2)⁻¹) • b) ν :=
    (hasDerivAt_inv hνne).smul_const b
  have hderiv_eq : (P - (ν ^ 2)⁻¹ • Q) (f ν) + A ν (deriv f ν) = (-(ν ^ 2)⁻¹) • b :=
    (hL.congr_of_eventuallyEq hid.symm).unique hR
  have hAfn : A ν (f ν) = ν⁻¹ • b := by
    have hmul : A ν * Ring.inverse (A ν) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_coercivePair hPQ hP hQ hν)
    have happ := congrArg (fun op : E →L[ℝ] E => op (ν⁻¹ • b)) hmul
    simpa [f] using happ
  have hAsymm : ∀ u v : E, ⟪A ν u, v⟫_ℝ = ⟪u, A ν v⟫_ℝ := by
    intro u v
    change ⟪ν • P u + ν⁻¹ • Q u, v⟫_ℝ = ⟪u, ν • P v + ν⁻¹ • Q v⟫_ℝ
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hPsymm, hQsymm]
  have hLHS : ⟪A ν (deriv f ν), f ν⟫_ℝ = ν⁻¹ * ⟪b, deriv f ν⟫_ℝ := by
    rw [hAsymm, hAfn, real_inner_smul_right, real_inner_comm (deriv f ν) b]
  have hinner_id : ⟪A ν (deriv f ν), f ν⟫_ℝ =
      -(ν ^ 2)⁻¹ * ⟪b, f ν⟫_ℝ - (⟪P (f ν), f ν⟫_ℝ - (ν ^ 2)⁻¹ * ⟪Q (f ν), f ν⟫_ℝ) := by
    have h := congrArg (fun x : E => ⟪x, f ν⟫_ℝ) hderiv_eq
    have hsub : (P - (ν ^ 2)⁻¹ • Q) (f ν) = P (f ν) - (ν ^ 2)⁻¹ • Q (f ν) := rfl
    rw [hsub, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
    linarith
  have hnorm_rel : ν * ⟪P (f ν), f ν⟫_ℝ + ν⁻¹ * ⟪Q (f ν), f ν⟫_ℝ = ν⁻¹ * ⟪b, f ν⟫_ℝ := by
    have h := congrArg (fun x : E => ⟪x, f ν⟫_ℝ) hAfn
    change ⟪ν • P (f ν) + ν⁻¹ • Q (f ν), f ν⟫_ℝ = ⟪ν⁻¹ • b, f ν⟫_ℝ at h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at h
    exact h
  have hb_deriv : -⟪b, deriv f ν⟫_ℝ = 2 * ν * ⟪P (f ν), f ν⟫_ℝ := by
    have h1 : ν⁻¹ * ⟪b, deriv f ν⟫_ℝ =
        -(ν ^ 2)⁻¹ * ⟪b, f ν⟫_ℝ - ⟪P (f ν), f ν⟫_ℝ + (ν ^ 2)⁻¹ * ⟪Q (f ν), f ν⟫_ℝ := by
      linarith
    have h2 : (ν ^ 2)⁻¹ * ⟪b, f ν⟫_ℝ = ⟪P (f ν), f ν⟫_ℝ + (ν ^ 2)⁻¹ * ⟪Q (f ν), f ν⟫_ℝ := by
      have hm := congrArg (fun x => ν⁻¹ * x) hnorm_rel
      have heq1 : ν⁻¹ * (ν * ⟪P (f ν), f ν⟫_ℝ + ν⁻¹ * ⟪Q (f ν), f ν⟫_ℝ) =
          ⟪P (f ν), f ν⟫_ℝ + (ν ^ 2)⁻¹ * ⟪Q (f ν), f ν⟫_ℝ := by field_simp [hνne]
      have heq2 : ν⁻¹ * (ν⁻¹ * ⟪b, f ν⟫_ℝ) = (ν ^ 2)⁻¹ * ⟪b, f ν⟫_ℝ := by field_simp [hνne]
      linarith
    have h3 : ν⁻¹ * ⟪b, deriv f ν⟫_ℝ = -2 * ⟪P (f ν), f ν⟫_ℝ := by linarith
    have hm := congrArg (fun x => ν * x) h3
    field_simp [hνne] at hm
    linarith
  have hderiv_inn : HasDerivAt (fun t => ⟪b, f t⟫_ℝ) ⟪b, deriv f ν⟫_ℝ ν :=
    ((innerSL ℝ b).hasFDerivAt.comp_hasDerivAt ν hf_diff)
  have hneg := hderiv_inn.neg
  rw [hb_deriv] at hneg
  exact hneg

end GenericGraphOp

/-! ## 1. Concrete Graph Hilbert Space `V_plus S` and Operators `C_clm`, `T_clm`, `graphOp` -/

section GraphSpaceSetup

variable (S : BoozerSurface)

/-- `V_plus S` is a complete Hilbert space (closed submodule of `WithLp 2 (H × H)`). -/
instance instCompleteSpaceVPlus : CompleteSpace (V_plus S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Continuous linear map `C : V_+ →L[ℝ] H`. -/
noncomputable def C_clm : V_plus S →L[ℝ] PhaseSpace S :=
  (WithLp.linearEquiv 2 ℝ (PhaseSpace S × PhaseSpace S) |>.toLinearMap
    |> fun e => (LinearMap.fst ℝ (PhaseSpace S) (PhaseSpace S)).comp e).comp
    (V_plus S).subtype
  |>.mkContinuous 1 fun u => by
    have h : ‖u.1.fst‖ ^ 2 ≤ ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 := by linarith [sq_nonneg ‖u.1.snd‖]
    have hnorm : ‖(u : GraphAmbient S)‖ ^ 2 = ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
    have hle : ‖u.1.fst‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      change ‖u.1.fst‖ ^ 2 ≤ ‖(u : GraphAmbient S)‖ ^ 2
      rw [hnorm]; exact h
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    simpa using hsqrt

/-- Continuous linear map `T : V_+ →L[ℝ] H`. -/
noncomputable def T_clm : V_plus S →L[ℝ] PhaseSpace S :=
  (WithLp.linearEquiv 2 ℝ (PhaseSpace S × PhaseSpace S) |>.toLinearMap
    |> fun e => (LinearMap.snd ℝ (PhaseSpace S) (PhaseSpace S)).comp e).comp
    (V_plus S).subtype
  |>.mkContinuous 1 fun u => by
    have h : ‖u.1.snd‖ ^ 2 ≤ ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 := by linarith [sq_nonneg ‖u.1.fst‖]
    have hnorm : ‖(u : GraphAmbient S)‖ ^ 2 = ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
    have hle : ‖u.1.snd‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      change ‖u.1.snd‖ ^ 2 ≤ ‖(u : GraphAmbient S)‖ ^ 2
      rw [hnorm]; exact h
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    simpa using hsqrt

@[simp] lemma C_clm_apply (u : V_plus S) : C_clm S u = C_op u := rfl
@[simp] lemma T_clm_apply (u : V_plus S) : T_clm S u = T_op u := rfl

lemma C_clm_opNorm_le_one : ‖C_clm S‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma T_clm_opNorm_le_one : ‖T_clm S‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma V_plus_inner_eq (u v : V_plus S) :
    ⟪u, v⟫_ℝ = ⟪C_op u, C_op v⟫_ℝ + ⟪T_op u, T_op v⟫_ℝ := by
  change ⟪(u : GraphAmbient S), (v : GraphAmbient S)⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  rfl

lemma V_plus_inner_smul_left (c : ℝ) (u v : V_plus S) :
    ⟪c • u, v⟫_ℝ = c * ⟪u, v⟫_ℝ := by
  rw [V_plus_inner_eq, V_plus_inner_eq]
  have hC : C_op (c • u) = c • C_op u := rfl
  have hT : T_op (c • u) = c • T_op u := rfl
  rw [hC, hT, real_inner_smul_left, real_inner_smul_left]
  ring

lemma V_plus_inner_smul_right (c : ℝ) (u v : V_plus S) :
    ⟪u, c • v⟫_ℝ = c * ⟪u, v⟫_ℝ := by
  rw [real_inner_comm (c • v) u, V_plus_inner_smul_left, real_inner_comm u v]

/-- `C u` always lies in `H_{≥ 2}^+` (`IsAnisoEvenMode`) and `T u` always lies in `H^-` (`IsOddMode`). -/
lemma V_plus_modes (u : V_plus S) : IsAnisoEvenMode (C_op u) ∧ IsOddMode (T_op u) := by
  have hclosed : IsClosed { p : GraphAmbient S | IsAnisoEvenMode p.fst ∧ IsOddMode p.snd } := by
    have h0 : IsClosed { p : GraphAmbient S | p.fst 0 = 0 } :=
      isClosed_eq ((lp.evalCLM ℝ (fun _ : ℕ => L2Sigma S) 2 0).continuous.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S) |>.continuous
          |> fun hc => continuous_fst.comp hc)) continuous_const
    have hodd_fst : ∀ k : ℕ, IsClosed { p : GraphAmbient S | p.fst (2 * k + 1) = 0 } := fun k =>
      isClosed_eq ((lp.evalCLM ℝ (fun _ : ℕ => L2Sigma S) 2 (2 * k + 1)).continuous.comp
        (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous))
        continuous_const
    have heven_snd : ∀ k : ℕ, IsClosed { p : GraphAmbient S | p.snd (2 * k) = 0 } := fun k =>
      isClosed_eq ((lp.evalCLM ℝ (fun _ : ℕ => L2Sigma S) 2 (2 * k)).continuous.comp
        (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace S) (PhaseSpace S)).continuous))
        continuous_const
    have hset : { p : GraphAmbient S | IsAnisoEvenMode p.fst ∧ IsOddMode p.snd } =
        { p : GraphAmbient S | p.fst 0 = 0 } ∩
        (⋂ k : ℕ, { p : GraphAmbient S | p.fst (2 * k + 1) = 0 }) ∩
        (⋂ k : ℕ, { p : GraphAmbient S | p.snd (2 * k) = 0 }) := by
      ext p; simp [IsAnisoEvenMode, IsOddMode, and_assoc]
    rw [hset]
    exact (h0.inter (isClosed_iInter hodd_fst)).inter (isClosed_iInter heven_snd)
  have htoL2_zero : toL2 S (fun _ _ => (0 : ℝ)) = 0 := by
    unfold toL2
    have hex : ∃ x : L2Sigma S, IsL2Rep S (fun _ _ => (0 : ℝ)) x :=
      ⟨0, by unfold IsL2Rep; exact MeasureTheory.Lp.coeFn_zero ℝ 2 (fsaMeasure S)⟩
    rw [dite_eq_left hex]
    have hrep : ((Classical.choose hex : L2Sigma S) : ℝ × ℝ → ℝ) =ᵐ[fsaMeasure S] (0 : L2Sigma S) :=
      (Classical.choose_spec hex).trans (MeasureTheory.Lp.coeFn_zero ℝ 2 (fsaMeasure S)).symm
    exact MeasureTheory.Lp.ext hrep
  have hsub : (Submodule.span ℝ { p : GraphAmbient S | IsGraphPair0 S p.fst p.snd } : Set (GraphAmbient S)) ⊆
      { p : GraphAmbient S | IsAnisoEvenMode p.fst ∧ IsOddMode p.snd } := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro p ⟨N, u_seq, ⟨hsmooth, hodd, hsupp⟩, ha, hb⟩
      refine ⟨⟨?_, fun k => ?_⟩, fun k => ?_⟩
      · rw [ha 0]
        have h0 : legEigSqrt 0 = 0 := by unfold legEigSqrt; norm_num
        simp only [h0, zero_mul, htoL2_zero]
      · rw [ha (2 * k + 1)]
        have hzero : (fun θ ζ => legEigSqrt (2 * k + 1) * u_seq (2 * k + 1) θ ζ) = fun _ _ => 0 := by
          ext θ ζ; simp [hodd k θ ζ]
        rw [hzero, htoL2_zero]
      · rw [hb (2 * k)]
        by_cases hk : k = 0
        · subst hk; simp [htoL2_zero]
        · have hne : 2 * k ≠ 0 := by omega
          have hV0 : ∀ θ ζ, VparLeg S u_seq (2 * k) θ ζ = 0 := by
            intro θ ζ
            unfold VparLeg
            rw [ite_eq_right hne]
            have h1 : ∀ t z, u_seq (2 * k + 1) t z = 0 := hodd k
            have h2 : ∀ t z, u_seq (2 * k - 1) t z = 0 := by
              have hsub1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
              rw [hsub1]; exact hodd (k - 1)
            have hp1 : S.parDeriv (u_seq (2 * k + 1)) θ ζ = 0 := by
              unfold BoozerSurface.parDeriv dθ dζ
              have hfun : u_seq (2 * k + 1) = fun _ _ => 0 := by ext t z; exact h1 t z
              rw [hfun]; simp
            have hp2 : S.parDeriv (u_seq (2 * k - 1)) θ ζ = 0 := by
              unfold BoozerSurface.parDeriv dθ dζ
              have hfun : u_seq (2 * k - 1) = fun _ _ => 0 := by ext t z; exact h2 t z
              rw [hfun]; simp
            rw [hp1, hp2, h1 θ ζ, h2 θ ζ]; ring
          have hfun : (fun θ ζ => if 2 * k = 0 then (0 : ℝ) else (legEigSqrt (2 * k))⁻¹ * VparLeg S u_seq (2 * k) θ ζ) =
              fun _ _ => 0 := by
            ext θ ζ; rw [ite_eq_right hne, hV0 θ ζ, mul_zero]
          rw [hfun, htoL2_zero]
    · exact ⟨⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩
    · intro x y _ _ hx hy
      exact ⟨⟨by simp [hx.1.1, hy.1.1], fun k => by simp [hx.1.2 k, hy.1.2 k]⟩,
             fun k => by simp [hx.2 k, hy.2 k]⟩
    · intro r x _ hx
      exact ⟨⟨by simp [hx.1.1], fun k => by simp [hx.1.2 k]⟩,
             fun k => by simp [hx.2 k]⟩
  exact closure_minimal hsub hclosed u.2

/-- Self-adjoint positive contraction `P_C = C^* C : V_+ →L[ℝ] V_+`. -/
noncomputable def P_C : V_plus S →L[ℝ] V_plus S :=
  (C_clm S).adjoint.comp (C_clm S)

/-- Self-adjoint positive contraction `P_T = T^* T : V_+ →L[ℝ] V_+`. -/
noncomputable def P_T : V_plus S →L[ℝ] V_plus S :=
  (T_clm S).adjoint.comp (T_clm S)

lemma P_C_inner (u v : V_plus S) : ⟪P_C S u, v⟫_ℝ = ⟪C_op u, C_op v⟫_ℝ := by
  unfold P_C
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma P_T_inner (u v : V_plus S) : ⟪P_T S u, v⟫_ℝ = ⟪T_op u, T_op v⟫_ℝ := by
  unfold P_T
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma P_C_symm (u v : V_plus S) : ⟪P_C S u, v⟫_ℝ = ⟪u, P_C S v⟫_ℝ := by
  rw [P_C_inner, real_inner_comm (P_C S v) u, P_C_inner, real_inner_comm (C_op u) (C_op v)]

lemma P_T_symm (u v : V_plus S) : ⟪P_T S u, v⟫_ℝ = ⟪u, P_T S v⟫_ℝ := by
  rw [P_T_inner, real_inner_comm (P_T S v) u, P_T_inner, real_inner_comm (T_op u) (T_op v)]

lemma P_C_add_P_T : P_C S + P_T S = 1 := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply ext_inner_right ℝ
  intro v
  have hadd : (P_C S + P_T S) u = P_C S u + P_T S u := rfl
  rw [hadd, inner_add_left, P_C_inner, P_T_inner, V_plus_inner_eq]
  rfl

lemma P_C_opNorm_le_one : ‖P_C S‖ ≤ 1 := by
  unfold P_C
  calc ‖(C_clm S).adjoint.comp (C_clm S)‖
      ≤ ‖(C_clm S).adjoint‖ * ‖C_clm S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖C_clm S‖ * ‖C_clm S‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul (C_clm_opNorm_le_one S) (C_clm_opNorm_le_one S) (norm_nonneg (C_clm S)) zero_le_one
    _ = 1 := mul_one 1

lemma P_T_opNorm_le_one : ‖P_T S‖ ≤ 1 := by
  unfold P_T
  calc ‖(T_clm S).adjoint.comp (T_clm S)‖
      ≤ ‖(T_clm S).adjoint‖ * ‖T_clm S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖T_clm S‖ * ‖T_clm S‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul (T_clm_opNorm_le_one S) (T_clm_opNorm_le_one S) (norm_nonneg (T_clm S)) zero_le_one
    _ = 1 := mul_one 1

/-- Coercive symmetric graph operator `A_ν = ν P_C + ν⁻¹ P_T : V_+ →L[ℝ] V_+`
representing the `⟨·, ·⟩_{V_+, ν}` inner product. -/
noncomputable def graphOp (ν : ℝ) : V_plus S →L[ℝ] V_plus S :=
  ν • P_C S + ν⁻¹ • P_T S

lemma graphOp_inner (ν : ℝ) (u v : V_plus S) :
    ⟪graphOp S ν u, v⟫_ℝ = ν * ⟪C_op u, C_op v⟫_ℝ + ν⁻¹ * ⟪T_op u, T_op v⟫_ℝ := by
  have heq : graphOp S ν u = ν • P_C S u + ν⁻¹ • P_T S u := rfl
  rw [heq, inner_add_left, V_plus_inner_smul_left, V_plus_inner_smul_left, P_C_inner, P_T_inner]

lemma graphOp_symm (ν : ℝ) (u v : V_plus S) :
    ⟪graphOp S ν u, v⟫_ℝ = ⟪u, graphOp S ν v⟫_ℝ := by
  rw [graphOp_inner, real_inner_comm (graphOp S ν v) u, graphOp_inner,
    real_inner_comm (C_op u) (C_op v), real_inner_comm (T_op u) (T_op v)]

/-- For every `ν > 0`, `graphOp S ν` is a unit in the Banach algebra `V_+ →L[ℝ] V_+`
(proved directly via Neumann series `Units.oneSub`, with zero external PDE axioms). -/
theorem isUnit_graphOp {ν : ℝ} (hν : 0 < ν) : IsUnit (graphOp S ν) :=
  isUnit_coercivePair (P_C_add_P_T S) (P_C_opNorm_le_one S) (P_T_opNorm_le_one S) hν

/-- Continuous inverse `A_ν⁻¹ : V_+ →L[ℝ] V_+` (using `Ring.inverse`). -/
noncomputable def graphOpInv (ν : ℝ) : V_plus S →L[ℝ] V_plus S :=
  Ring.inverse (graphOp S ν)

lemma graphOp_mul_inv {ν : ℝ} (hν : 0 < ν) :
    graphOp S ν * graphOpInv S ν = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_graphOp S hν)

lemma graphOpInv_mul {ν : ℝ} (hν : 0 < ν) :
    graphOpInv S ν * graphOp S ν = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_graphOp S hν)

lemma graphOp_apply_inv {ν : ℝ} (hν : 0 < ν) (b : V_plus S) :
    graphOp S ν (graphOpInv S ν b) = b := by
  have h := congrArg (fun f : V_plus S →L[ℝ] V_plus S => f b) (graphOp_mul_inv S hν)
  simpa using h

lemma graphOpInv_apply_graphOp {ν : ℝ} (hν : 0 < ν) (u : V_plus S) :
    graphOpInv S ν (graphOp S ν u) = u := by
  have h := congrArg (fun f : V_plus S →L[ℝ] V_plus S => f u) (graphOpInv_mul S hν)
  simpa using h

/-! ## 2. Lemma 2.1(c): Unique Weak Solutions, Onsager–Casimir, and Dissipation Identities -/

/-- Riesz representative `b_1 ∈ V_+` of `ell1Val S hPS` (`⟪b_1, u⟫_{V_+} = ell1Val S hPS u`). -/
noncomputable def ell1Riesz (hPS : ℝ → ℝ → ℝ) : V_plus S :=
  -((T_clm S).adjoint (wPSL2 S hPS)) + (C_clm S).adjoint (r0P2ScaledL2 S hPS)

lemma ell1Riesz_inner (hPS : ℝ → ℝ → ℝ) (u : V_plus S) :
    ⟪ell1Riesz S hPS, u⟫_ℝ = ell1Val S hPS u := by
  unfold ell1Riesz ell1Val
  rw [inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Riesz representative `b_3 ∈ V_+` of `u ↦ ⟪σ_3, T u⟫` (`⟪b_3, u⟫_{V_+} = ⟪σ_3, T u⟫`). -/
noncomputable def b3Riesz : V_plus S :=
  (T_clm S).adjoint (sigma3L2 S)

lemma b3Riesz_inner (u : V_plus S) :
    ⟪b3Riesz S, u⟫_ℝ = ⟪sigma3L2 S, T_op u⟫_ℝ := by
  unfold b3Riesz
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- **Lemma 2.1(c) — Existence and Uniqueness of Weak Radial Solution `(g_1^+, g_1^-)`:**
For every `ν > 0` and any `hPS`, there exists a unique `(g1p, g1m)` solving `IsWeakSol1 S hPS ν`. -/
theorem existsUnique_weakSol1 (hPS : ℝ → ℝ → ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃! p : V_plus S × PhaseSpace S, IsWeakSol1 S hPS ν p.1 p.2 := by
  set g1p : V_plus S := graphOpInv S ν (ell1Riesz S hPS)
  set g1m : PhaseSpace S := -(ν⁻¹) • T_op g1p
  refine ⟨(g1p, g1m), ⟨?_, rfl, ?_⟩, ?_⟩
  · intro k
    have hT := (V_plus_modes S g1p).2 k
    simp [g1m, hT]
  · intro u
    have h := graphOp_apply_inv S hν (ell1Riesz S hPS)
    have hinner : ⟪graphOp S ν g1p, u⟫_ℝ = ell1Val S hPS u := by
      rw [show graphOp S ν g1p = ell1Riesz S hPS from h, ell1Riesz_inner]
    rw [graphOp_inner] at hinner
    simp only [g1m, real_inner_smul_left]
    linarith
  · rintro ⟨u1p, u1m⟩ ⟨_, hu1m, hu1eq⟩
    have hp_eq : u1p = g1p := by
      apply (show graphOp S ν u1p = graphOp S ν g1p → u1p = g1p by
        intro heq
        have := congrArg (graphOpInv S ν) heq
        rwa [graphOpInv_apply_graphOp S hν, graphOpInv_apply_graphOp S hν] at this)
      apply ext_inner_right ℝ
      intro u
      have h1 := hu1eq u
      rw [hu1m, real_inner_smul_left] at h1
      rw [graphOp_inner, graphOp_apply_inv S hν, ell1Riesz_inner]
      linarith
    exact Prod.ext hp_eq (by rw [hu1m, hp_eq])

/-- **Lemma 2.1(c) — Existence and Uniqueness of Weak Electric Solution `(g_3^+, g_3^-)`:**
For every `ν > 0`, there exists a unique `(g3p, g3m)` solving `IsWeakSol3 S ν`. -/
theorem existsUnique_weakSol3 {ν : ℝ} (hν : 0 < ν) :
    ∃! p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2 := by
  set g3p : V_plus S := graphOpInv S ν (ν⁻¹ • b3Riesz S)
  set g3m : PhaseSpace S := ν⁻¹ • (sigma3L2 S - T_op g3p)
  refine ⟨(g3p, g3m), ⟨?_, rfl, ?_⟩, ?_⟩
  · intro k
    have hT := (V_plus_modes S g3p).2 k
    have hσ : sigma3L2 S (2 * k) = 0 := by
      unfold sigma3L2 singleMode
      rw [lp.single_apply, Pi.single_eq_of_ne (by omega)]
    change (ν⁻¹ • (sigma3L2 S - T_op g3p)) (2 * k) = 0
    rw [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, hσ, hT, sub_self, smul_zero]
  · intro u
    have h := graphOp_apply_inv S hν (ν⁻¹ • b3Riesz S)
    have hinner : ⟪graphOp S ν g3p, u⟫_ℝ = ν⁻¹ * ⟪sigma3L2 S, T_op u⟫_ℝ := by
      rw [show graphOp S ν g3p = ν⁻¹ • b3Riesz S from h, V_plus_inner_smul_left, b3Riesz_inner]
    rw [graphOp_inner] at hinner
    simp only [g3m, real_inner_smul_left, inner_sub_left]
    linarith
  · rintro ⟨u3p, u3m⟩ ⟨_, hu3m, hu3eq⟩
    have hp_eq : u3p = g3p := by
      apply (show graphOp S ν u3p = graphOp S ν g3p → u3p = g3p by
        intro heq
        have := congrArg (graphOpInv S ν) heq
        rwa [graphOpInv_apply_graphOp S hν, graphOpInv_apply_graphOp S hν] at this)
      apply ext_inner_right ℝ
      intro u
      have h1 := hu3eq u
      rw [hu3m, real_inner_smul_left, inner_sub_left] at h1
      rw [graphOp_inner, graphOp_apply_inv S hν, V_plus_inner_smul_left, b3Riesz_inner]
      linarith
    exact Prod.ext hp_eq (by rw [hu3m, hp_eq])

/-- Canonical weak electric solution `g3p_fn S ν, g3m_fn S ν` satisfies `IsWeakSol3 S ν`. -/
lemma isWeakSol3_fn {ν : ℝ} (hν : 0 < ν) :
    IsWeakSol3 S ν (g3p_fn S ν) (g3m_fn S ν) := by
  have hex : ∃ p : V_plus S × PhaseSpace S, IsWeakSol3 S ν p.1 p.2 :=
    (existsUnique_weakSol3 S hν).exists
  unfold g3p_fn g3m_fn
  rw [dite_eq_left hex, dite_eq_left hex]
  exact Classical.choose_spec hex

lemma g3p_fn_eq_graphOpInv {ν : ℝ} (hν : 0 < ν) :
    g3p_fn S ν = graphOpInv S ν (ν⁻¹ • b3Riesz S) := by
  have h1 := isWeakSol3_fn S hν
  have h_eq : graphOp S ν (g3p_fn S ν) = ν⁻¹ • b3Riesz S := by
    apply ext_inner_right ℝ
    intro u
    have hu := h1.2.2 u
    rw [h1.2.1, real_inner_smul_left, inner_sub_left] at hu
    rw [graphOp_inner, V_plus_inner_smul_left, b3Riesz_inner]
    linarith
  have hinv := congrArg (graphOpInv S ν) h_eq
  rwa [graphOpInv_apply_graphOp S hν] at hinv

/-- **Lemma 2.1(c) — Exact Onsager–Casimir Antisymmetry and Dissipation Identities:**
`D_{13}(ν, 0) = -D_{31}(ν, 0)`, `D_{11}(ν, 0) = ℓ_1(g_1^+) ≥ 0`, and
`D_{33}(ν, 0) = ν ‖C g_3^+‖² + ν ‖g_3^-‖² ≥ 0`. -/
theorem lemma2_1c_onsager_and_dissipation (hPS : ℝ → ℝ → ℝ) {ν : ℝ} (hν : 0 < ν)
    {g1p g3p : V_plus S} {g1m g3m : PhaseSpace S}
    (h1 : IsWeakSol1 S hPS ν g1p g1m) (h3 : IsWeakSol3 S ν g3p g3m) :
    D13_val S hPS g3p = -D31_val g1m ∧
    D11_val ν g1p g1m = ell1Val S hPS g1p ∧
    0 ≤ D11_val ν g1p g1m ∧
    D33_val g3m = ν * ‖C_op g3p‖ ^ 2 + ν * ‖g3m‖ ^ 2 ∧
    0 ≤ D33_val g3m := by
  have hOC : D13_val S hPS g3p = -D31_val g1m := by
    unfold D13_val D31_val
    have ha := h1.2.2 g3p
    have hb := h3.2.2 g1p
    rw [h1.2.1, real_inner_smul_left] at ha
    rw [h3.2.1, real_inner_smul_left, inner_sub_left] at hb
    rw [h1.2.1, real_inner_smul_right]
    rw [real_inner_comm (C_op g3p) (C_op g1p), real_inner_comm (T_op g3p) (T_op g1p)] at ha
    linarith
  have hD11 : D11_val ν g1p g1m = ell1Val S hPS g1p := by
    unfold D11_val
    have ha := h1.2.2 g1p
    rw [real_inner_self_eq_norm_sq] at ha
    have hgm : -⟪g1m, T_op g1p⟫_ℝ = ν * ‖g1m‖ ^ 2 := by
      rw [h1.2.1, real_inner_smul_left, norm_smul, norm_neg,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν), real_inner_self_eq_norm_sq]
      have hνne : ν ≠ 0 := ne_of_gt hν
      field_simp [hνne]
    linarith
  have hD11_nn : 0 ≤ D11_val ν g1p g1m := by
    unfold D11_val; positivity
  have hD33 : D33_val g3m = ν * ‖C_op g3p‖ ^ 2 + ν * ‖g3m‖ ^ 2 := by
    unfold D33_val
    have hb := h3.2.2 g3p
    rw [real_inner_self_eq_norm_sq] at hb
    have hgm : ν * ‖g3m‖ ^ 2 = ⟪sigma3L2 S - T_op g3p, g3m⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have hsm : ν * ⟪g3m, g3m⟫_ℝ = ⟪ν • g3m, g3m⟫_ℝ := (real_inner_smul_left g3m g3m ν).symm
      rw [hsm, h3.2.1, smul_smul, mul_inv_cancel₀ (ne_of_gt hν), one_smul]
    rw [inner_sub_left] at hgm
    rw [real_inner_comm (T_op g3p) g3m] at hb
    linarith
  have hD33_nn : 0 ≤ D33_val g3m := by
    rw [hD33]; positivity
  exact ⟨hOC, hD11, hD11_nn, hD33, hD33_nn⟩

/-! ## 3. Law 4 Core: Real-Analyticity & Exact Derivative Identity of `σ̂(ν)` -/

/-- Exact formula `D_{33}(ν) = ν⁻¹ (‖σ_3‖² - ⟪b_3, g_3^+(ν)⟫)` for `ν > 0`. -/
lemma D33_fn_eq {ν : ℝ} (hν : 0 < ν) :
    D33_val (g3m_fn S ν) = ν⁻¹ * (‖sigma3L2 S‖ ^ 2 - ⟪b3Riesz S, g3p_fn S ν⟫_ℝ) := by
  have h3 := isWeakSol3_fn S hν
  unfold D33_val
  rw [h3.2.1, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, b3Riesz_inner]

/-- **Theorem 6.1(i) — Real-Analyticity of `σ̂(ν)` on `(0, ∞)`:**
`AnalyticOnNhd ℝ (sigmaHat_fn S) (Set.Ioi 0)`. -/
theorem law4_sigmaHat_analytic :
    AnalyticOnNhd ℝ (sigmaHat_fn S) (Set.Ioi (0 : ℝ)) := by
  intro ν hν
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hfg : sigmaHat_fn S =ᶠ[nhds ν]
      fun t : ℝ => (3 / S.B2Avg) * (‖sigma3L2 S‖ ^ 2 - t⁻¹ * ⟪b3Riesz S, graphOpInv S t (b3Riesz S)⟫_ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hν] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    unfold sigmaHat_fn sigmaHat_val BoozerSurface.D33_Sp
    rw [D33_fn_eq S ht, g3p_fn_eq_graphOpInv S ht, map_smul, V_plus_inner_smul_right]
    field_simp [htne]
  refine AnalyticAt.congr ?_ hfg.symm
  have h_inn : AnalyticAt ℝ (fun t : ℝ => ⟪b3Riesz S, graphOpInv S t (b3Riesz S)⟫_ℝ) ν :=
    analyticAt_coercivePairInv_inner (P_C_add_P_T S) (P_C_opNorm_le_one S)
      (P_T_opNorm_le_one S) (b3Riesz S) hν
  exact analyticAt_const.mul (analyticAt_const.sub ((analyticAt_inv hνne).mul h_inn))

/-- **Theorem 6.1(i) — Exact Derivative Identity (Eq. (32)):**
For every `ν > 0`, `HasDerivAt (sigmaHat_fn S) ((6 * ν / ⟨B²⟩_ψ) * ‖C g_3^+(ν)‖²) ν`. -/
theorem law4_hasDerivAt_sigmaHat {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (sigmaHat_fn S) ((6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2) ν := by
  have hq := hasDerivAt_coercivePair_quadratic
    (P_C_add_P_T S) (P_C_opNorm_le_one S) (P_T_opNorm_le_one S)
    (P_C_symm S) (P_T_symm S) (b3Riesz S) hν
  have hsig_eq : sigmaHat_fn S =ᶠ[nhds ν]
      fun t : ℝ => (3 / S.B2Avg) * (‖sigma3L2 S‖ ^ 2 +
        (-⟪b3Riesz S, Ring.inverse (t • P_C S + t⁻¹ • P_T S) (t⁻¹ • b3Riesz S)⟫_ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hν] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    unfold sigmaHat_fn sigmaHat_val BoozerSurface.D33_Sp
    rw [D33_fn_eq S ht, g3p_fn_eq_graphOpInv S ht]
    change t⁻¹ * (‖sigma3L2 S‖ ^ 2 - ⟪b3Riesz S, graphOpInv S t (t⁻¹ • b3Riesz S)⟫_ℝ) /
      (S.B2Avg / (3 * t)) = _
    unfold graphOpInv graphOp
    field_simp [htne]
    ring
  have hd : HasDerivAt
      (fun t : ℝ => (3 / S.B2Avg) * (‖sigma3L2 S‖ ^ 2 +
        (-⟪b3Riesz S, Ring.inverse (t • P_C S + t⁻¹ • P_T S) (t⁻¹ • b3Riesz S)⟫_ℝ)))
      ((3 / S.B2Avg) * (0 + 2 * ν * ⟪P_C S (Ring.inverse (ν • P_C S + ν⁻¹ • P_T S) (ν⁻¹ • b3Riesz S)),
        Ring.inverse (ν • P_C S + ν⁻¹ • P_T S) (ν⁻¹ • b3Riesz S)⟫_ℝ)) ν :=
    ((hasDerivAt_const ν (‖sigma3L2 S‖ ^ 2)).add hq).const_mul (3 / S.B2Avg)
  have hval : (3 / S.B2Avg) * (0 + 2 * ν * ⟪P_C S (Ring.inverse (ν • P_C S + ν⁻¹ • P_T S) (ν⁻¹ • b3Riesz S)),
        Ring.inverse (ν • P_C S + ν⁻¹ • P_T S) (ν⁻¹ • b3Riesz S)⟫_ℝ) =
      (6 * ν / S.B2Avg) * ‖C_op (g3p_fn S ν)‖ ^ 2 := by
    have hg : Ring.inverse (ν • P_C S + ν⁻¹ • P_T S) (ν⁻¹ • b3Riesz S) = g3p_fn S ν :=
      (g3p_fn_eq_graphOpInv S hν).symm
    rw [hg, P_C_inner, real_inner_self_eq_norm_sq]
    ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq hsig_eq

end GraphSpaceSetup

end NeoclassicalLaws
