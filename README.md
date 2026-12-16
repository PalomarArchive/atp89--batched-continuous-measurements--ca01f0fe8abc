# Sharp bounds for adaptive continuous measurements with limited feedback rounds

Amos Poznanski · 16 December 2026 · Research preprint · Apache-2.0

[Read the paper](Batches.pdf) · [LaTeX source](Batches.tex) · [Lean proofs](Solution.lean) · [Adversarial review and prior work](Review.md)

## Result

Suppose a policy on a compact metric space asks for a batch of continuous real measurements at each round. The next batch may depend arbitrarily on earlier replies. The smallest universal number of fixed continuous real coordinates sufficient to match its infimal worst-case reconstruction error for a continuous metric target is

$$D=\prod_{i=1}^r (d_i+1)-1.$$

For example, three successive scalar measurements give a sharp index of seven. Reading two values together before asking for the third gives five. A single batch of three gives three. These numbers concern the worst case over tasks. The decoder is arbitrary. No finite precision or run time bound is imposed.

Gromov's Urysohn width bound already has the product count. The point here is a fixed real encoder of that size preserving arbitrary open objectives. The paper derives a comparison for compact linear operators on Banach spaces. It leaves the unrestricted comparison in [Ullrich's Remark 9](https://arxiv.org/abs/2610.33781) unresolved.

## What Lean checks

The target statements are in Challenge.lean and the complete proofs in Solution.lean. Both define the model independently of any library of adaptive algorithms. For a schedule, `Wins` means that each history admits a continuous query and for every reply a winning continuation exists. At a leaf all surviving inputs must lie in one acceptable set. `Fixed` asks for a single continuous encoder whose fibers meet the same criterion. The model includes empty fibers and permits arbitrary selection of queries by history.

| Result | Scope |
| --- | --- |
| Batch.slots_eq | The recursive label count equals the product of the augmented batch sizes. |
| Batch.compact_comparison | A successful policy for an open family on a compact subset of a metric space yields a fixed continuous encoder of the stated size. |
| Batch.recovery | At every strict error tolerance a fixed encoder with a decoder achieves pointwise error below that tolerance. |
| Batch.tournament | Positive continuous certificates for the labels yield a winning policy using the prescribed batches. |
| Batch.sharp | On the Euclidean unit sphere in dimension D some radius below one suffices adaptively. No smaller fixed index attains pointwise error below one. |

For sharpness the formal proof uses the coordinate vectors and their negative sum. Compactness gives a uniform positive margin and then a cover by D+1 open balls with common radius below one. The paper gives a quantitative regular-simplex construction. Passage to error infima, the simplex constant, the genus formulation, the reduction for compact linear operators and the allocation of rounds are paper arguments.

## Reproduce

Use the pinned Lean and Mathlib versions. The following commands run from the project root.

```sh
lake exe cache get Mathlib.Topology.TietzeExtension Mathlib.Topology.ShrinkingLemma Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Analysis.SpecialFunctions.Log.Basic $(awk '/^public import Mathlib/ {print $3}' BasicResults/*.lean)
lake build Solution Challenge
python3 stress.py
pdflatex Batches.tex
pdflatex Batches.tex
```

The five deliberate proof holes in Challenge.lean are the separate comparison targets required by Comparator. There are no proof holes in the solution. See [the local axiom audit](Axioms.txt) and compare the exact-arithmetic tests with [stress.json](stress.json). A Palomar preflight is a separate check. This repository does not imply registration or external peer review.

## Authorship and provenance

The maintainer directed the research and authorized release. OpenAI ChatGPT and Codex provided substantial assistance, including the proof development, formalization, tests and manuscript. The earlier Nested Evo-QFON experiments motivated the question. No experimental output is needed as a premise. The three files in BasicResults are unmodified Apache-2.0 sources from [Mario Ullrich's Lean-ContMeasurements](https://github.com/mario-ullrich/Lean-ContMeasurements/tree/d56282b3a994a2564cb509203e277fba822cfd89). See [formalization.yaml](formalization.yaml).
