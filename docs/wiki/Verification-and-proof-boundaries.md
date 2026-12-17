# Verification and proof boundaries

The short release is deliberately restricted to the printed qualitative
proofs and the dyadic obstruction, plus the general-purpose API and mathlib adapters. The archived quantitative and weighted
results remain available separately and cannot silently stand in for the
printed proof.

The independent statement checks expand the main Hales–Jewett and
equipartition conclusions and the partite lemma, including exact counts.
The normal verification command checks source hygiene, import reachability,
pinned dependency revisions, a warning-free Lake build, client examples, named and project-wide
transitive axioms, fresh root kernel replay and component replay.
The kernel replay is performed by Lean itself, not an independent kernel.

Review marks certify the indicated mathematical statements and proof
stages, not the correctness of every sentence in the typeset paper. The
class-map representation is explained separately. The cited ordinary
Hales–Jewett theorem in mathlib is used in the proof of Fact 1 only.
The archived primitive-recursive bounds use a previous proof of the
partite reduction. The later application to naturally ordered dyadic
measure algebras is not checked here.

See [validation](https://github.com/janhubicka/lean-equipartitions/blob/main/validation/README.md). These checks do not themselves publish an arXiv submission.
