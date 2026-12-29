<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Full Lean proofs of Theorems 3.1, 5.1, and 6.1 remain open (the open continuum and endpoint parts are listed below and in `WHAT_TO_READ.md`). The three compared declarations (`theorem_3_1_law1`, `theorem_5_1_law3`, and `theorem_6_1_law4`) formalize core results of Theorems 3.1, 5.1, and 6.1 assuming no steps of this paper's own proof, using only Lean's standard logical axioms, with zero `sorry` in the proof library and zero custom Lean axioms. Every previously assumed ergodic, Sard/coarea, and Diophantine magnetic-differential-equation helper — together with existence and uniqueness of `h_PS` and of weak solutions `(g_1, g_3)` in `V_+ × PhaseSpace` — is proved inside the library from standard geometric hypotheses (`Irrational S.ι`, smooth `2π`-periodic positive `B`, and `S.IsDiophantine`), and `NeoclassicalLaws/Witnesses.lean` compiles concrete witnesses for `BoozerSurface` (including `tokamakSurface`, `nonQSSurface`, and `twoHarmonicSurface`). Four additional supporting declarations (`lemma_2_1_well_posed`, `corollary_3_2_floor_ceiling_units`, and the conditional abstract record versions `theorem_4_1_law2` and `theorem_7_1_law5`, which assume nine intermediate steps of Appendices B.3 and B.6 listed below) are compiled in `NeoclassicalLaws/Paper/Additional.lean` and are excluded from `comparator.json` and `PrintAxioms.lean`.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Elaboration and kernel verification of the three compared declarations | passed |
| nanoda | Independent proof-term checking of the exported proofs | passed |
| Comparator | The three compared declarations match their stated Lean declarations | passed |

Lean 4 source: `lean/` in this repository.
Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stellarator_bootstrap_confinement_laws/

Theorem numbers as in version 1 of the paper.
<!-- LIVE-LINKS-END -->

# Collisional Losses Cap Stellarator Bootstrap Current at Zero Radial Electric Field; Only Quasisymmetry Reaches the Cap

Dave Goel

## Scope of the proofs

Full Lean proofs of Theorems 3.1, 5.1, and 6.1 remain open (and Theorems 4.1 and 7.1 remain open in the continuum). This Lean 4.37.1 (`Mathlib v4.37.1`) package formalizes selected core results of Theorems 3.1, 5.1, and 6.1 in three compared declarations (`NeoclassicalLaws/Paper/Statements.lean`), assuming no steps of this paper's own proof. Definitions used in the compared theorem signatures live in `NeoclassicalLaws/Defs.lean` and match the self-contained definitions in `RegistryChallenge.lean`.

In particular, the library proves from scratch (with zero custom axioms):
- `NeoclassicalLaws/ErgodicFlow.lean`: dense-orbit constancy, single-helicity characteristic-slope rationality, and weighted weak parallel continuity on `𝕋²` directly from `Irrational S.ι`.
- `NeoclassicalLaws/SardCoarea.lean`: 2D Sard's theorem, global-map Fubini null-set slicing, density of regular levels, and rational slope on regular level sets unconditionally for every smooth `BoozerSurface`.
- `NeoclassicalLaws/DiophantineMDE.lean`: smooth `2π`-periodic solvability of `(ι ∂_θ + ∂_ζ) u = f` for smooth `2π`-periodic zero-mean `f` (`torusIntegral f = 0`) directly from `S.IsDiophantine`.
- `NeoclassicalLaws/Law3Tightening.lean`: exact `L²(dν_w)`-projection `iff` characterization of strict tightening `law3ContourInf S < law3TwoTermInf S` in Theorem 5.1(i).
- `NeoclassicalLaws/Law4UncondFc.lean`: unconditional passing-orbit lower bound `S.f_c ≤ sigmaHat_fn S ν`, unconditional improper dissipation integral `∫₀^∞ = 1 - L₀ ≤ S.f_t`, and the `O(ν⁻⁴)` high-`ν` remainder in Theorem 6.1(ii).

| Lean declaration | Paper place | What Lean proves, explicit hypotheses, and scope boundaries |
| --- | --- | --- |
| `NeoclassicalLaws.theorem_3_1_law1` | Theorem 3.1 (Law 1) | Theorem 3.1 is partially formalized; both Nemov equalities and passage to the paper's `K_+` floor remain open. Lean proves, with no assumed paper-proof steps: (i) passing-drive vanishing `⟨(4 - λ B)√(1 - λ B) γ⟩_ψ = 0`, algebraic scalar well optimization for arbitrary reals `H_W` and `λ, I_W > 0`, and the numerical prefactor identity `(2√2/(9πν))(π/(8√2)) = 1/(36ν)` (`ν ≠ 0`); (ii)–(iii) under `S.IsDiophantine` and `Irrational S.ι`, existence and uniqueness of the smooth normalized Pfirsch–Schlüter potential `h_PS`, and for every `ν > 0` existence and uniqueness of weak solutions `(g_1, g_3)` in `V_+ × PhaseSpace` satisfying the graph-floor multiplicative confinement inequality, non-degeneracy `D_{33}^{Sp} - D_{33} > 0 ↔ ¬ S.IsConstB`, ratio form `Δ_QS ≥ 0` using `D_{11}^{(1/ν)}_V` (for non-constant `B`), and complete `iff` kinetic quasisymmetry rigidity (for non-constant `B`, forward from `Δ_QS = 0` to `S.IsQuasisymmetric`, single helicity `∃ M N, S.IsSingleHelicity M N`, and `D_{11}^{(1/ν)}_V = 0`; converse from `S.IsSingleHelicity M N` to exact formulas for `D_{11}^{(1/ν)}_V, D_{31}, D_{11}`, plus `Δ_QS = 0` for non-constant `B`). Outside Lean: both Nemov equalities (Eq. (3.3) torus-integrated equality and Eq. (3.4) long-field-line / `ε_eff` limit), Theorem 3.1(ii)'s comparison of `D_{11}^{(1/ν)}_V` with the `K_+` floor, and identifying `ell1Val` with `⟨⟨σ_1, u⟩⟩`. |
| `NeoclassicalLaws.theorem_5_1_law3` | Theorem 5.1 (Law 3) | Theorem 5.1 is partially formalized; the transport-to-contour bound, ripple bound, and transport sharpness remain open. Lean proves, with no assumed paper-proof steps: (i) continuous-gauge well identity (`Continuous h`, `0 < λ`, `a ≤ b`, matching endpoints `B = λ⁻¹`, `B ≤ λ⁻¹` on `[a, b]`); `C¹` 1D weighted Hardy inequality with `κ_2` (`0 ≤ x < 1`, `HasDerivAt w (w' ξ) ξ` on `[0, x]`, `ContinuousOn w'`, `w(x) = 0`); `0 ≤ law3ContourInf S ≤ law3TwoTermInf S` and explicit two-term quadratic evaluation (`0 < A`); exact `L²(dν_w)`-projection strict-tightening `iff` criterion `law3ContourInf S < law3TwoTermInf S ↔ ¬ ∃ c, hStar =ᵐ c B⁻²`; vanishing-infimum QS rigidity `law3TwoTermInf S = 0 ↔ S.IsQuasisymmetric` and `law3ContourInf S = 0 ↔ S.IsQuasisymmetric` under `Irrational S.ι` alone (proving 2D Sard/coarea and ergodic flow internally); unconditional positive equality witness on `B = 1 - (1/4)(cos θ + cos ζ)` (`G = 1, I = 0, ι = √2`); (ii) constant-1 asymptotics (fixed real `ι`, `G = 1, I = 0`, positive integers `N_k ≥ 1`, `0 < δ_k < ε_k < 1/4`; `ε_k → 0, δ_k/ε_k → 0, N_k → ∞`) of the explicit cell Rayleigh quotient `twoHarmonicCellNumS² / twoHarmonicCellDenS`, `law3ContourInf`, and `law3TwoTermInf` relative to `(2√2/(9π)) δ_k² ε_k^(3/2)`; (iii) under `S.IsDiophantine` and `Irrational S.ι`, existence and uniqueness of `h_PS`, vanishing of `r_⊥` iff QS for non-constant `B`, and for non-QS surfaces and every `ν > 0`, existence and uniqueness of weak solutions `(g_1, g_3)` satisfying both the closed-form lower `r_⊥ / M_2` bound and the matching upper `(1/(15ν)) ⟨r_⊥²⟩_ψ` bound. Outside Lean: the transport-to-contour bound `D_{11}^{(1/ν)} ≤ (1/ν) law3ContourInf` (Eq. (5.2)), the `ε_eff^(3/2)` bound (Eq. (5.3)), the `ν D_{11}^{(1/ν)}` asymptotic (first half of Eq. (5.5)), discontinuous gauges in the well identity, and non-`C¹` Lipschitz Hardy test functions. |
| `NeoclassicalLaws.theorem_6_1_law4` | Theorem 6.1 (Law 4) | Theorem 6.1 is partially formalized; the exact zero-collisionality equality `lim_{ν→0⁺} σ̂(ν) = f_c` (turning `∫₀^∞ = 1 - L₀ ≤ f_t` into `= f_t`) remains open. Lean proves, with no assumed paper-proof steps: (i) real-analyticity of `σ̂` on `(0, ∞)` and exact derivative `(6ν/⟨B²⟩) ‖C g_3^+(ν)‖²`; under `Irrational S.ι`, derivative positivity iff `¬ S.IsConstB`, strict monotonicity for non-constant `B`, and scaled limit `ν²(1 - σ̂(ν)) → ⟨(b·∇B)²⟩/(5⟨B²⟩)`; `ν → ∞` limit `1` and `ν → 0⁺` limit `L₀ := (3/⟨B²⟩) inf_{u ∈ V_+} ‖σ_3 - T u‖²`; unconditional passing-orbit lower bound `S.f_c ≤ sigmaHat_fn S ν` for all `ν > 0`; unconditional endpoint bound `S.f_c ≤ L₀`, Lebesgue integrability on `(0, ∞)`, and improper dissipation integral `∫₀^∞ (6ν/⟨B²⟩) ‖C g_3^+(ν)‖² dν = 1 - L₀ ≤ S.f_t`; `f_c = 1, f_t = 0` on constant `B`; passing-orbit Cauchy–Schwarz inequality and exact attainment at `g(λ) = ⟨√(1 - λ B)⟩_ψ⁻¹` on compact subintervals `0 ≤ a ≤ b < (S.Bmax)⁻¹` (`ContinuousOn g (Icc a b)`); (ii) unconditional rational lower enclosure (`ν > 0`), and under `Irrational S.ι`, the rational upper enclosure `< 1` for non-constant `B` and the explicit `O(ν⁻⁴)` remainder `∃ C ≥ 0, ∀ ν > 0, abs(σ̂(ν) - (1 - ⟨(b·∇B)²⟩/(5ν²⟨B²⟩))) ≤ C / ν⁴`. Outside Lean: the upper-bound half of the passing-orbit limit `L₀ ≤ f_c` establishing `lim_{ν→0⁺} σ̂(ν) = f_c` and equality `= f_t` in the sum rule, and discontinuous `g` in the subinterval passing-orbit identity. |

Additional supporting declarations are compiled in `NeoclassicalLaws/Paper/Additional.lean` and excluded from `comparator.json` and `PrintAxioms.lean`: `lemma_2_1_well_posed` and `corollary_3_2_floor_ceiling_units` (assuming no paper-proof steps), and abstract record versions `theorem_4_1_law2` and `theorem_7_1_law5` (which assume nine intermediate steps of Appendices B.3 and B.6 via `MultiSpeciesZeroEr.S_PS_closed`, `S_PS_ann_spitzer`, `S_PS_ann_of_continuity`, `spitzer_streaming_zero_iff`, radial-drive range membership `∀ α, ∃ χ, M.s_rad α = M.V χ`, the stellarator-symmetry involution `S_inv` and its five operator identities, the monoenergetic `v₃` pairing/range and norm identities `‖v₃‖² = ν⁻¹((1/15)⟨(b·∇B)²⟩ + (1/3)⟨(V_E B)²⟩)`, `FiniteErMultiSpecies.u_test`/`u_test_sE`/`u_test_kerK`, and `FiniteErMultiSpecies.spitzer_streaming_zero_iff`). Numerical simulations, tables, and figures in Section 8 of the manuscript are outside this Lean formalization.

The [claim map](CLAIM_MAP.tsv) has one row per compared declaration, and the [reading guide](WHAT_TO_READ.md) explains the files, exact hypotheses, scope boundaries, and verification commands.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, and Bash. From this directory, run:

```bash
lake build NeoclassicalLaws RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

`PrintAxioms.lean` prints only Lean's three standard logical axioms for all three compared declarations. `lake comparator` compares the three declarations in `RegistryChallenge.lean` against `RegistrySolution.lean` and ends with `Your solution is okay!` The three `sorry` stubs in `RegistryChallenge.lean` are intentional comparator targets.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
