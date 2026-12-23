# Beyond Cut Bounds for Tensor Conversion on Networks

**A Sharp Five-Site Separation and Stability under Divisible Errors**

[Yaqi Xu](https://orcid.org/0009-0005-9691-5815) · Jinan Institute of Supercomputing Technology

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Theorem index](artifact-map.md) · [Verification records](evidence/README.md) · [Reproduction guide](README-ARTIFACT.md)

For pairwise demands on at most four sites, routing along paths of minimum total edge price attains the cut bound in one shot. Five sites suffice to separate the costs. On the unit complete bipartite network $K_{2,3}$, place one binary demand on each of the four pairs within the two parts. Over every field, the asymptotic conversion cost lies strictly between the cut bound and the routing cost.

| Quantity on this network | Value | Lean declaration in the NATG namespace |
| --- | ---: | --- |
| Maximum Hilbert score | $\sqrt{31}$ | [K23.hilbert_maximum](NetworkArithmeticTensorGeometry/K23/Geometry.lean#L304) |
| Cut bound | $6$ | [K23.cutBound](NetworkArithmeticTensorGeometry/K23/Basic.lean#L99) |
| Exact asymptotic cost | $2\sqrt{10}$ | [K23.asymptotic_price](NetworkArithmeticTensorGeometry/K23.lean#L47) |
| Routing cost | $8$ | [K23.routingCost](NetworkArithmeticTensorGeometry/K23/Basic.lean#L129) |

The [finite-block lower bound](NetworkArithmeticTensorGeometry/K23/RealDivisible.lean#L37) also holds for arbitrary real local linear maps when every coordinate error is an even integer. Whether the same asymptotic cost persists under a fixed positive relative Frobenius tolerance below one remains open.

## Revision 3

For a finite ordinary sum of $L$ real outputs with entrywise divisible total residual on unit $K_{2,3}$, [some resource](NetworkArithmeticTensorGeometry/K23/RealDivisible.lean#L124) has cost at least $2\sqrt{10}\,n-(11/\sqrt{10})\log_2 L$. The [midpoint argument](NetworkArithmeticTensorGeometry/K23/GridCost.lean#L141-L181) replaces the previous four-edge estimate. A [zero-cost expansion into 16 coordinate tensors](NetworkArithmeticTensorGeometry/K23/RealDivisible.lean#L244-L292) gives the other end of the interval $\sqrt{10}/2\le\kappa^*\le11/\sqrt{10}<4$ for the optimal coefficient. Its exact value remains open.

The paper distinguishes price-minimizing routes from length minimizers, derives the corner identity and the outward comparison on the doubled grid, and separates fixed positive tolerances from vanishing errors. [Appendix C](paper/appendix/claim-types.tex) includes the formal types, Hilbert attainment and the construction of the planar obstruction. The [six claim records](paper/claim-mappings.json) give the hypotheses and quoted passages. Dependencies are unchanged from [version 2](https://certxiv.org/abs/certxiv:2612.00137v2).

## Revision 2

Theorem 2.16(iv)(c) now states the error assumption in the simultaneous-error case. A one-edge example explains why the denominator condition alone fails. The introduction derives the four-edge loss for ordinary sums, separates curvature from book realization, and links the six claims to their Lean types. The proof library and dependencies are unchanged from [v1](https://certxiv.org/abs/certxiv:2612.00137v1).

## Check the proofs

Use Lean 4.34.1 through elan, Git, Bash and Python 3.10 or newer. Run the following commands at the repository root.

```sh
./scripts/prepare.sh
lake exe cache get
lake build
lake env leanchecker -v
```

The first build downloads pinned upstream sources. The build invokes the same preparation step automatically. For cold builds we recommend at least 32 GiB of RAM. The [reproduction guide](README-ARTIFACT.md) explains the dependency patch, memory usage and source checksums.

The [axiom audit](NetworkArithmeticTensorGeometry/Audit.lean) covers all 97 local research modules. Across the four audited libraries it checks 232,777 declarations in 7,508 modules against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. Mathlib is pinned separately. The [theorem index](artifact-map.md) identifies the precise statements checked in Lean and distinguishes them from analytic remarks and open problems.

Two independent Python scripts check finite examples using exact arithmetic. Their output is separate from the Lean proofs.

```sh
python3 scripts/verify_counterexamples.py
python3 scripts/small_cases.py
```

## Build the paper

Run `cd paper && latexmk -pdf main.tex` with a TeX installation that includes BibTeX and TikZ. Appendix B identifies the [proof snapshot](https://github.com/SofiaXu/beyond-cut-bounds/tree/097f293a3d937dbea399a4ad603526fcd6ce3eef).

## Use of AI tools

Yaqi Xu and OpenAI Codex jointly developed the code. Gemini 4 Neon wrote the original manuscript. OpenAI Codex revised the manuscript in response to the certXiv AI reviews, formalized the improved ordinary-sum bound and the bounds on the optimal coefficient in Lean, and prepared the verification records. The author also used AI tools for mathematical exploration, proof development and Lean 4 formalization. Yaqi Xu takes responsibility for the work.

## Licenses

The [paper and its source](paper/) are © 2026 Yaqi Xu and licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code and supporting documentation use the [MIT license](LICENSE). Vendored sources retain their [OpenAI](vendor/openai-math/LICENSE) and [fixed-point library](vendor/fixed-point/LICENSE) licenses.
