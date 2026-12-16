# Review of the batch comparison

This is an AI-assisted adversarial review for the preprint of 16 December 2026. There is no independent human review or claim of priority.

## What survives scrutiny

* Every accepted transcript gives a compact fiber on a compact domain. Hold the full history fixed before intersecting the closed level sets. No joint continuity in the history is used.
* For an infinite open family the bad-value set is an intersection of compact images inside the same compact range. Openness cannot be dropped. For instance, take the identity on the interval and a family consisting solely of the singleton zero. The acceptable realized first reply zero is not stable under perturbations.
* On a grid of open cubes, each reply coordinate forbids at most one translate. Distinct shifts modulo the side length are essential. With only d translated grids one can arrange one wall for each coordinate at a single point. This example tests the grid proof. Borsuk–Ulam supplies the lower bound against all encoders.
* Closed shrinking occurs in the compact first image. Continuation blocks are glued only where the corresponding grid index is locally constant. The preimage of a shrunken set is closed in the ambient space, so real Tietze extension applies. Arbitrary target-valued extensions are never needed.
* Decoding from balls of radius a gives pointwise error below a and worst error at most a. Infima handle any lack of an optimal policy or center. A closed error bound on each fiber need not persist on a neighborhood.
* Coincident opposite inputs force error at least one, independent of how the decoder is selected. The upper construction on the sphere has a strict gap for every finite dimension. This example proves a worst-case index, not an arbitrary-precision result in that dimension.
* The compact-operator reduction uses a nonlinear convex averaging map. It imposes no finite-rank linear approximation property on the Banach spaces. A noncompact example such as the identity of an infinite-dimensional Hilbert space defeats the finite-net argument and is not a counterexample to the conjectured inequality.
* Feedback timing is specified in advance. Branch-dependent batch sizes, finite precision, noisy decisions and Lipschitz encoders are outside the claim.

## Priority and overlap

The literature search included adaptive continuous measurements, Banach-space recovery, entropy numbers, parallel batches, genus, parametrized embeddings and Urysohn widths of fibers. The product count is classical for Urysohn width. See [Gromov, Section H](https://www.numdam.org/item/AST_1988__163-164__93_0.pdf) and [Balitskiy and Berdnikov, Theorems 2.1 and 2.2](https://arxiv.org/pdf/2009.04558). A map to a complex and an estimate on fiber diameters need further arguments to give a fixed Euclidean encoder of the same dimension preserving arbitrary open objectives.

[Ullrich, Theorem 1 and Remark 9](https://arxiv.org/pdf/2610.33781) provides the scalar obstruction and asks for a comparison in all Banach spaces. The scalar tournament is in [the earlier note](https://github.com/atp89/antipodal-threshold) and is related to [Krieg et al., Theorem 3](https://arxiv.org/abs/2510.23213). The case to evaluate for originality is the fixed real-coordinate comparison for specified batches on compact spaces with no error factor and its compact-operator corollary. I found no identical statement in the sources checked. Relevant work in other terminology or recent manuscripts may have been missed.

## Reproduction

Run `python3 stress.py` and compare the output with `stress.json`. These checks use exact integers and fractions. The comparison tournament permits all possible choices in a tie. Grid points lie on walls including negative coordinates. The tests do not establish any continuous theorem.
