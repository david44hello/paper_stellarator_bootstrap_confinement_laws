# Reading Guide: Collisional Losses Cap Stellarator Bootstrap Current at Zero Radial Electric Field; Only Quasisymmetry Reaches the Cap

Dave Goel

The exact hypotheses for every compared theorem are given in the Lean theorem signatures in `NeoclassicalLaws/Paper/Statements.lean` and the definitions in `NeoclassicalLaws/Defs.lean`. All prose comments in the library, including file headers and theorem docstrings, are short descriptions only and do not always repeat every hypothesis. What is proved is the Lean statement below each comment.

## Overview and layout

Full Lean proofs of Theorems 3.1, 5.1, and 6.1 remain open (and Theorems 4.1 and 7.1 remain open in the continuum). This library formalizes core results of Theorems 3.1, 5.1, and 6.1 of *Collisional Losses Cap Stellarator Bootstrap Current at Zero Radial Electric Field; Only Quasisymmetry Reaches the Cap* (version 1) in Lean 4.37.1 (`Mathlib v4.37.1`) across three compared declarations (`theorem_3_1_law1`, `theorem_5_1_law3`, `theorem_6_1_law4`), assuming no steps of this paper's own proof. Every module in `NeoclassicalLaws/` builds with zero `sorry`, zero warnings, and zero custom Lean axioms (only Lean's standard logical axioms).

### Files in this package

- `NeoclassicalLaws/Defs.lean` — Definitions used in the compared theorem signatures (`BoozerSurface`, `fsaMeasure`, `L2Sigma`, `PhaseSpace`, `V_plus`, `IsWeakSol1`, `IsWeakSol3`, `kappa2`, `law3ContourInf`, `law3TwoTermInf`, `law3WeightMeasure`, `law3ContourSubspace`, `law3TargetL2`, `twoHarmonicCellNumS`, `twoHarmonicCellDenS`, `sigmaHat_fn`, `g3p_fn`, etc.) plus internal helper records and structures for `Paper/Additional.lean`. The definitions needed by the three compared theorems are mirrored verbatim (term-only) in `RegistryChallenge.lean`.
- `NeoclassicalLaws/Witnesses.lean` — Compiled concrete witnesses for `BoozerSurface` (`tokamakSurface`, `nonQSSurface`, `twoHarmonicSurface`), plus witnesses for the supporting structures in `Paper/Additional.lean`.
- `NeoclassicalLaws/BoozerCalculus.lean` — Elementary calculus for `κ_2`, the derivative identity used in Nemov integration by parts (`λ b < 1`), numerical prefactor identity, 2D torus calculus, `B_min`, `Z > 0`, `⟨γ⟩_ψ = 0`, and Lemma 2.1(b) (`lemma2_1b_existsUnique_hPS`).
- `NeoclassicalLaws/WellPosed.lean` — Banach-algebra coercive resolvent theory, weak well-posedness in the Lean graph-closure coordinates `V_+ × PhaseSpace` (`existsUnique_weakSol1`, `existsUnique_weakSol3`, `lemma2_1c_onsager_and_dissipation`), and real-analyticity and exact derivative of `σ̂(ν)` (`law4_sigmaHat_analytic`, `law4_hasDerivAt_sigmaHat`).
- `NeoclassicalLaws/L2Bridge.lean` — Properties of `fsaMeasure`, `L2Sigma`, and `PhaseSpace`, `P_0`/`P_2` constructors in `V_+`, and the `P_2`-specific necessary kernel condition (`parDeriv_B_mul_eq_zero_of_kerT_P2`).
- `NeoclassicalLaws/NemovAndFc.lean` — Passing-drive vanishing (`⟨F(B) γ⟩_ψ = 0` for continuous `F`), scalar well Cauchy–Schwarz attainment (`λ, I_W > 0`), and passing-orbit Cauchy–Schwarz inequality with exact attainment on compact subintervals `0 ≤ a ≤ b < (S.Bmax)⁻¹` (upper endpoint excluded) for continuous `g`.
- `NeoclassicalLaws/ErgodicFlow.lean` — Internal proof of `IrrationalFlowErgodic S` directly from `Irrational S.ι` (dense-orbit constancy via `dense_addSubgroupClosure_pair_iff`, single-helicity characteristic-slope rationality, and weighted weak parallel continuity via 2D Fourier completeness on `(0, 2π]²`).
- `NeoclassicalLaws/SardCoarea.lean` — Unconditional internal proof of `TorusSardCoarea S` for every smooth `BoozerSurface` (full 2D Sard's theorem via 3rd-order Taylor grids and 2D IFT curves, global-map Fubini null-set slicing, density of regular levels, and rational slope on regular level sets).
- `NeoclassicalLaws/DiophantineMDE.lean` — Internal proof of `DiophantineMDESolvable S` (smooth `2π`-periodic solvability of `(ι ∂_θ + ∂_ζ) u = f` for smooth `2π`-periodic zero-mean `f` with `torusIntegral f = 0`) directly from `S.IsDiophantine` (repeated IBP rapid Fourier decay, Diophantine divisor bound, `contDiff_tsum`, conjugate reality, and 2D Parseval uniqueness).
- `NeoclassicalLaws/Law1.lean` — Supporting results for `theorem_3_1_law1` and `corollary_3_2_floor_ceiling_units`: graph-floor confinement law and complete `iff` kinetic quasisymmetry rigidity.
- `NeoclassicalLaws/Law3.lean` — Supporting results for `theorem_5_1_law3`(i),(iii): continuous-gauge well identity, `C¹` 1D weighted Hardy inequality with `κ_2`, contour vs. two-term infima and quadratic evaluation (`0 < A`), vanishing-infimum QS rigidity, positive equality example on `B = 1 - (1/4)(cos θ + cos ζ)`, and two-sided `r_⊥ / M_2` bounds.
- `NeoclassicalLaws/Law3Sharpness.lean` — Supporting results for `theorem_5_1_law3`(ii): constant-1 asymptotics of the explicit cell Rayleigh quotient, `law3ContourInf`, and `law3TwoTermInf` on the two-harmonic family.
- `NeoclassicalLaws/Law3Tightening.lean` — Exact `L²(dν_w)`-projection `iff` characterization of strict tightening `law3ContourInf S < law3TwoTermInf S` in Theorem 5.1(i).
- `NeoclassicalLaws/Law4.lean` — Supporting results for `theorem_6_1_law4`: strict monotonicity for non-constant `B`, scaled high-`ν` leading coefficient, `ν → ∞` and `ν → 0⁺` limits, constant-`B` evaluation `f_c = 1, f_t = 0`, and two-sided rational enclosures.
- `NeoclassicalLaws/Law4UncondFc.lean` — Unconditional proof of `S.f_c ≤ sigmaHat_fn S ν` for all `ν > 0` (via finite Legendre recurrences, globally `C¹` cubic-Hermite passing test function with `V_∥ v ≡ 0`, and finite Bessel's inequality), unconditional improper dissipation integral `∫₀^∞ = 1 - L₀ ≤ S.f_t`, and the `O(ν⁻⁴)` high-`ν` remainder in Theorem 6.1(ii).
- `NeoclassicalLaws/Law2.lean`, `NeoclassicalLaws/Law5.lean` — Supporting abstract operator results for `Paper/Additional.lean`.
- `NeoclassicalLaws/Paper/Statements.lean` — Consolidated public statements of the three compared declarations (`theorem_3_1_law1`, `theorem_5_1_law3`, `theorem_6_1_law4`).
- `NeoclassicalLaws/Paper/Additional.lean` — Four additional compiled supporting declarations excluded from `comparator.json` and `PrintAxioms.lean`: `lemma_2_1_well_posed` and `corollary_3_2_floor_ceiling_units` (assuming no paper-proof steps), and abstract record versions `theorem_4_1_law2` and `theorem_7_1_law5` (which assume nine intermediate steps of Appendices B.3 and B.6 listed below).
- `NeoclassicalLaws.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `PrintAxioms.lean`, `CLAIM_MAP.tsv` — Root aggregator, Comparator files, axiom check, and claim map.

## Hypotheses and scope boundaries of the three compared declarations

None of the three compared declarations (`theorem_3_1_law1`, `theorem_5_1_law3`, `theorem_6_1_law4`) assumes any intermediate step of this paper's own proof:
- All hypotheses are standard geometric, standing, or regularity premises: `S : BoozerSurface` (smooth doubly `2π`-periodic positive `B` with `G + ι I > 0`), `S.IsDiophantine` and `Irrational S.ι` (the standing `(H_Dioph)` condition of Section 2, from which unique `h_PS` and unique weak solutions `(g_1, g_3)` in `V_+ × PhaseSpace` are constructed inside the conclusions of `theorem_3_1_law1` and `theorem_5_1_law3`(iii)), `0 < ν`, `Continuous h` in the well-integral gauge identity, `C¹` regularity (`HasDerivAt` and `ContinuousOn w'`) in the 1D Hardy inequality, and compact subintervals `0 ≤ a ≤ b < (S.Bmax)⁻¹` with `ContinuousOn g (Set.Icc a b)` in the passing-orbit Cauchy–Schwarz identity.

Manuscript results outside the three compared Lean declarations:
- Lemma 2.1(a) (Stone-theorem Koopman-group generation) and Lemma 2.1(d) (Friedrichs-mollification embedding `K_+/ℝ ↪ ker(T)`), graph-map injectivity, and identification of `ell1Val` with `⟨⟨σ_1, u⟩⟩`.
- Theorem 3.1(i)–(ii): both Nemov equalities — Eq. (3.3) (torus-integrated equality) and Eq. (3.4) (long-field-line / `ε_eff` limit) — and Theorem 3.1(ii)'s comparison of `D_{11}^{(1/ν)}_V` with the `K_+` floor.
- Theorem 5.1(i)–(ii): the transport-to-contour bound `D_{11}^{(1/ν)} ≤ (1/ν) law3ContourInf` (Eq. (5.2)), the `ε_eff^(3/2)` bound (Eq. (5.3)), the `ν D_{11}^{(1/ν)}` asymptotic (first half of Eq. (5.5)), discontinuous gauges in the well identity, and non-`C¹` Lipschitz Hardy test functions.
- Theorem 6.1(i): the upper-bound half `L₀ ≤ f_c` of the low-collisionality passing-orbit limit (needed to upgrade the proved `S.f_c ≤ L₀` and `∫₀^∞ = 1 - L₀ ≤ S.f_t` to `lim_{ν→0⁺} σ̂(ν) = f_c` and `∫₀^∞ = f_t`), and discontinuous `g` in the subinterval passing-orbit identity.
- Theorems 4.1 and 7.1 (continuum operator constructions remain open; `Paper/Additional.lean`, excluded from `comparator.json`, compiles abstract record versions that assume nine intermediate steps of Appendices B.3 and B.6 in `MultiSpeciesZeroEr.S_PS_closed`, `S_PS_ann_spitzer`, `S_PS_ann_of_continuity`, `spitzer_streaming_zero_iff`, radial-drive range membership `∀ α, ∃ χ, M.s_rad α = M.V χ`, the stellarator-symmetry involution `S_inv` and its five operator identities, the monoenergetic `v₃` pairing/range and norm identities `‖v₃‖² = ν⁻¹((1/15)⟨(b·∇B)²⟩ + (1/3)⟨(V_E B)²⟩)`, `FiniteErMultiSpecies.u_test`/`u_test_sE`/`u_test_kerK`, and `FiniteErMultiSpecies.spitzer_streaming_zero_iff`), Corollary 3.2 and Lemma 2.1 (compiled in `Paper/Additional.lean`, excluded from `comparator.json`), and Section 8 numerical benchmarks, tables, and figures.

## How to verify

From this directory (`lean/`):

```bash
lake build NeoclassicalLaws RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

For independent kernel checking on Linux with Lean 4.37.1, run `lake --no-cache comparator --paranoid --config=comparator.json` or standalone `nanoda`.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
