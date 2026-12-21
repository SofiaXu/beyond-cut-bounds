# Lean 4 Verification Artifact — Beyond Cut Bounds for Tensor Conversion on Networks

**Accompanying Article:** *Beyond Cut Bounds for Tensor Conversion on Networks: A Sharp Five-Site Separation and Stability under Divisible Errors*
**Theorem-to-Source Map:** [`artifact-map.md`](artifact-map.md) (1-to-1 line-level mapping of every kernel-verified theorem, proposition, corollary, lemma, and counterexample in the article)
The [MIT license](LICENSE) covers the original Lean code, scripts and supporting documentation. The paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party files retain their own terms, including [OpenAI’s Apache 2.0 license](vendor/openai-math/LICENSE) and the [fixed-point library’s MIT license](vendor/fixed-point/LICENSE).

---

## 1. Contents and Module Accounting

The repository pins the sources and prepares them with [scripts/prepare.sh](scripts/prepare.sh).

- **`NetworkArithmeticTensorGeometry.lean` and `NetworkArithmeticTensorGeometry/**` (`99` local `.lean` files):**
  - `97` local research modules under `NetworkArithmeticTensorGeometry/` transitively imported and audited by `Audit.lean` (`2,071` declarations, 100% coverage of local research modules);
  - `NetworkArithmeticTensorGeometry/Audit.lean` (automated `Lean.collectAxioms` audit driver + centralized `#print axioms` checks);
  - `NetworkArithmeticTensorGeometry.lean` (root Lake entrypoint importing `Audit.lean`).
- **Build and toolchain** `lean-toolchain`, `lakefile.lean`, `vendor/lakefile.toml`, `lake-manifest.json`.
- **Vendored sources, patches, licenses, and SHA-256 manifests (`vendor/`):**
  - `vendor/openai-math/` (163 core vendored `OAI` `.lean` modules, `patches/lemmata-lean4341.patch`, and Apache 2.0 `LICENSE`);
  - `vendor/fixed-point/` (5 vendored `FixedPointTheorems` `.lean` modules and MIT `LICENSE`);
  - `vendor/SHA256SUMS` (171 vendored file checksums) and `vendor/SPECTRAL_SHA256SUMS` (7,206 checksum-pinned `OAI` spectral-book & robust-price `.lean` modules staged into `.lake/openai-math/OAI/` by `scripts/prepare_spectral.py`).
- **Preparation & corroborative exact-rational scripts (`scripts/`):** `prepare.sh`, `prepare_spectral.py`, `verify_counterexamples.py`, `small_cases.py`.
- **Map and license** `artifact-map.md` (387 exact `File:Line` entries + Section 7 counterexample registry), `README-ARTIFACT.md`, `LICENSE`.

Across all four audited non-Mathlib packages (`NetworkArithmeticTensorGeometry`, `OAI`, `FixedPointTheorems`, `Lemmata`), `Audit.lean` checks **7,508 imported modules** and **232,769 declarations** strictly within the classical axiom whitelist `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero custom axioms, zero `native_decide`). Mathlib4 is pinned at an unmodified commit and is not individually enumerated by the audit script.

---

## 2. Pinned Dependencies and Licenses

| Component | Pinned Version / Commit | License | Notes |
|---|---|---|---|
| Lean 4 | `leanprover/lean4:v4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) | Apache 2.0 | Kernel & elaborator (`fixedToolchain = true`, `autoImplicit = false`) |
| Mathlib4 | `d13f23b723b8a846827a245b89c10fc7d3f11612` | Apache 2.0 | Standard mathematical library (unmodified) |
| `openai/math` (`OAI`) | `d8a83e95f2784780115951f4e26343f0de305676` | Apache 2.0 (`vendor/openai-math/LICENSE`) | 163 vendored + 7,206 SHA-256-pinned modules (`7,369` total) |
| `harfe/fixed-point-theorems-lean4` | `770940ddf9878cf61952ed53d910b92bca841838` | MIT (`vendor/fixed-point/LICENSE`) | 5 vendored modules supporting strict spectral comparison |
| `ZIB-IOL/lemmata` | `a2dd430f283febd755a6ee6932d0b0fdabfb330c` | Upstream (`ZIB-IOL/lemmata`) | 37 imported modules; 21 FockCircuits files patched via `vendor/openai-math/patches/lemmata-lean4341.patch` |

---

## 3. Reproduction Steps and Hardware Requirements

Run these commands at the repository root with Git, Bash, Python 3.10 or newer, and the Lean toolchain from `lean-toolchain`. The first run needs network access. A plain `lake build` also runs the preparation step before Lean reads the imports. The explicit preparation below makes it possible to inspect the checksums before the full build.

The main package is named `NetworkArithmeticTensorGeometry` so that `leanchecker` replays the local library by default. The local package in `vendor/` supplies the two upstream libraries `OAI` and `FixedPointTheorems`.

The preparation step checks the pinned Lemmata revision and applies the supplied Lean 4.34.1 patch inside `.lake/packages/lemmata`. Lake can report local changes to that dependency on later runs. The patch should account for the changes to all 21 files. For a reproducibility run, use a fresh checkout or inspect any additional local edits first.

```bash
./scripts/prepare.sh
lake exe cache get
(cd vendor && sha256sum --quiet -c SHA256SUMS)
(cd .lake/openai-math && sha256sum --quiet -c ../../vendor/SPECTRAL_SHA256SUMS)
lake build
lake env leanchecker -v
lake env lean NetworkArithmeticTensorGeometry/Audit.lean
python3 scripts/verify_counterexamples.py
python3 scripts/small_cases.py
```

- **Offline staging of `openai/math`:** Set `NATG_MATH_ARCHIVE` to a local copy of `math-d8a83e95f2784780115951f4e26343f0de305676.tar.gz` before running `./scripts/prepare.sh`. A fully offline build from an empty cache also requires pre-fetched Lake/Mathlib caches.
- **Peak RAM warning (`BorderVNP`):** Compiling the upstream planar/book existence chain (`OAI.LinearAlgebra.SpectralBooks.EveryField`, used by `K23.book_exists` and `SquareGap.single_price_maximum`) transitively compiles `BorderVNP`, which can exceed **16 GiB of peak RAM** on a cold build. On memory-constrained hosts, limit parallelism (e.g., `taskset -c 0-3 lake build` or `LEAN_NUM_THREADS=1 lake build`) while reusing compiled `.olean` caches, or build on a machine with at least 32 GiB RAM.

---

## 4. Evidence Boundaries and Noncomputability

1. **Lean 4 kernel-verified results:** Every declaration indexed in `artifact-map.md` (checked under `{propext, Classical.choice, Quot.sound}`).
2. **External exact-rational scripts (not Lean-verified):** `scripts/verify_counterexamples.py` and `scripts/small_cases.py` use strictly arbitrary-precision integer and `fractions.Fraction` arithmetic (no floating-point operations) to cross-check exhaustive tuple counts, the auxiliary H2 five-point metric (Table 2, Row 3 of the article), and small-case identities; they are purely corroborative and never injected into Lean.
3. **Analytic remarks and open conjectures:** Unformalized local analytic remarks (the local second-order perturbation calculation in Section 4.3, the illustrative zero-price semi-infinite LP non-attainment example in Section 2, the single-coordinate $\sqrt{1 - 16^{-n}}$ observation and the elementary Shannon-entropy bound $P(D) \ge 7n$ for exact entrywise-nonnegative local maps in Section 7) and open hypotheses (such as the finite book-entropy inequalities in Theorem 7.2, where only the implication is formalized) are explicitly separated in the article.
4. **Classical choice (`Classical.choice`):** Noncomputable existence results (shortest paths, Steiner minimizers, continuous LP optimal pairs, finite dual spectral certificates, CAT(0) metric completions, paired spectral prices, and synchronized ultrafilter limits) certify mathematical existence and bounds rather than executable search algorithms.
