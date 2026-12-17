# Equipartitions — Lean companion

Formalisation of *The homogeneous dual Ramsey theorem via Hales–Jewett with
prescribed variable density* by Jan Hubička, Matěj Konečný, Miodrag Sokić and
Stevo Todorčević.

The checked Lean development follows the short manuscript, including the
prescribed-density Hales–Jewett theorem, the ordinary finite dual Ramsey
theorem, the full-block partite lemma, the homogeneous dual Ramsey theorem and
the dyadic divisibility obstruction. The Lean proof of the partite lemma uses
the printed residue-and-padding argument, not the earlier fusion proof.

The [checked revision](https://github.com/janhubicka/lean-equipartitions/commit/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78)
was built with Lean 4.35.0-rc3 and pinned mathlib; the
[validation reports](https://github.com/janhubicka/lean-equipartitions/tree/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/validation)
record expanded statements, axiom checks and kernel replay.

The formalisation was carried out with extensive assistance from OpenAI's ChatGPT.
The software is licensed under [Apache-2.0](https://github.com/janhubicka/lean-equipartitions/blob/main/LICENSE),
like lean-BANANA. See the separate disclosure and proof boundaries below.

## Contents

- [Formalised statements](Formalised-statements.md)
- [Proof architecture](Proof-architecture.md)
- [Mathematical representations](Mathematical-representations.md)
- [Verification and proof boundaries](Verification-and-proof-boundaries.md)
- [Using the library](Using-the-library.md)
- [AI disclosure and licence](AI-disclosure-and-licence.md)
- [Publishing](Publishing.md)

The archived weighted and quantitative extensions are not required for this
release. The precise quantitative recursion of the present paper and the
measure-algebra consequence by citation are not formalised.
