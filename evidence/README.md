# Evidence for Beyond Cut Bounds

These files record checks run locally on the [proof snapshot](https://github.com/SofiaXu/beyond-cut-bounds/tree/5f8ad81f8eda679815ed89c056fe3303e489ffeb) with Lean 4.34.1. The [full theorem index](../artifact-map.md) gives the proof locations. The [reproduction guide](../README-ARTIFACT.md) describes the pinned dependencies.

## Six claim mappings

[Claims.lean](Claims.lean) imports the library and asks Lean for the types and axiom dependencies of the six named declarations. The file lives outside the audited library and introduces no declarations. Lean displays some proof arguments as `⋯`. Follow the source links to inspect the original binders.

| Claim | Declaration in the NATG namespace | Local output |
| --- | --- | --- |
| spectral-cost | [Network.asymptoticCost_eq_spectralCost](../NetworkArithmeticTensorGeometry/Asymptotic.lean#L54) | [1–4](claims.txt#L1-L4) |
| four-site-routing | [Network.singleShot_exact_of_card_le_four](../NetworkArithmeticTensorGeometry/FourPoint.lean#L167) | [5–8](claims.txt#L5-L8) |
| five-site-cost | [K23.asymptotic_price](../NetworkArithmeticTensorGeometry/K23.lean#L47) | [9–10](claims.txt#L9-L10) |
| four-way-separation | [K23.strict_gap](../NetworkArithmeticTensorGeometry/K23.lean#L51) | [11–16](claims.txt#L11-L16) |
| real-divisible | [K23.real_divisible_lower](../NetworkArithmeticTensorGeometry/K23/RealDivisible.lean#L37) | [17–23](claims.txt#L17-L23) |
| ordinary-sum | [K23.real_divisible_sum_lower](../NetworkArithmeticTensorGeometry/K23/RealDivisible.lean#L124) | [24–31](claims.txt#L24-L31) |

The first two claims quantify over [finite connected networks](../NetworkArithmeticTensorGeometry/Network.lean#L19-L31) with nonnegative edge prices. The last four use the [fixed five-site instance](../NetworkArithmeticTensorGeometry/K23/Basic.lean). The last two allow arbitrary real local maps. The congruence is on the whole output, including for a sum. The conclusion of the sum theorem supplies an index, so the index type is inhabited even at block length zero.

## How to trace the argument

* [Theorem 2.16(iv)](claims.txt#L32-L59) uses either a stable approximation with vanishing relative error or the fixed-tolerance theorem. An eventual uniform bound below one supplies a fixed tolerance. The rank-one example after the theorem is an elementary calculation in the paper.
* [Geometry](claims.txt#L60-L105) includes the necessary curvature constraint, the separate plane and book existence results, the local certificate, rigidity, and the weighted theorem. The book construction is assembled in [K23.lean](../NetworkArithmeticTensorGeometry/K23.lean#L20-L35).
* [Lifting and price selection](claims.txt#L106-L179) records the integral witness, hypotheses on formal products and the order of the quantifiers in the paired price theorem. The [upstream planar obstruction](../NetworkArithmeticTensorGeometry/Arithmetic/Robust.lean) is supplied to the [mesh estimate](../NetworkArithmeticTensorGeometry/K23/GridStretch.lean#L83).
* [Grid constraints and limits](claims.txt#L180-L293) specify the diagonal bounds, joint equality, price selection on each mesh, and the ultrafilter used for both fields. The [cost argument](claims.txt#L294-L331) fixes a representative before grouping. The four-edge [spanning tree](../NetworkArithmeticTensorGeometry/K23/GridCost.lean#L140-L202) controls the direct-sum price scale.

## Reproduce the records

After building the library, run these commands at the repository root.

```sh
lake env lean evidence/Claims.lean
lake env lean NetworkArithmeticTensorGeometry/Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v
python3 scripts/verify_counterexamples.py
python3 scripts/small_cases.py
```

The [audit output](audit.txt) records the observed counts for four module prefixes. The audit requires nonempty coverage for each prefix and rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. The counts depend on the import graph. The [local leanchecker log](leanchecker.txt) comes from the original successful replay of the unchanged proof snapshot. Its 99 entries match the 97 research modules, the audit and the library root. The [exact counterexample enumerations](counterexamples.txt) and [other small instances](small-cases.txt) are Python computations.

## Snapshot and external verification

The [v1 replay commit](https://github.com/SofiaXu/beyond-cut-bounds/commit/518a4a539db02d33193ee831f18039868aa4c533) added a README and the paper to the proof snapshot. The following command exits successfully with an empty diff.

```sh
git diff --exit-code 5f8ad81f8eda679815ed89c056fe3303e489ffeb 518a4a539db02d33193ee831f18039868aa4c533 -- . ':!paper' ':!README.md'
```

The [certXiv v1 container job](https://certxiv.org/api/v1/jobs/job-a85f85781751) earned TCB-2 for the two scripts in [certxiv.json](../certxiv.json). The [request for TCB-0](https://certxiv.org/api/v1/jobs/job-e7d35811e1d0) is a separate job. The [journal record](https://certxiv.org/abs/certxiv:2612.00137v1) determines the awarded tier and the evidence status of each individual claim. The local checks establish which declarations Lean accepted and which axioms they use. Comparing their meaning to the paper still requires reading both statements.
