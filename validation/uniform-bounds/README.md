# Local validation — uniform prescribed-density bounds

15 December 2026; Lean 4.35.0-rc3. All nine dependency source trees match
the pinned revisions. Lake uses local path overrides to these same archives;
the committed lockfile is unchanged.

## Scope

The ranked certificates extend the tagged witness argument. Rank bounds
both expression cost and every cardinality parameter. Every finite sum of
joins, extension, product and orbit transfer has an explicitly bounded rank.
The positive-density induction has an explicit per-letter increment and
a uniform recursion on the symmetric-group size. The certificate evaluator
is bounded by iteration of the same monotone numerical function, which
uses the binary product bound and elementary arithmetic. The density
denominator is bounded by the actual witness length for one colour.

Theorems `primrec_uniformActionBudget` and `prescribedDensity_uniform_bounded`
use one explicit primitive-recursive numerical function, uniformly in the
group and alphabet cardinalities, density denominator, colour count and
prefix length. The complete prescribed-density conclusion holds at a
length bounded by that function. The action and orbit count are not
independent arguments.

The theorem `layer_uniformActionBudget` verifies two recursion layers
over elementary arithmetic for exactly this function, sufficient for
G^5 using the hierarchy closure facts cited in the paper. ArithmeticLayer
is a syntactic arithmetic certificate, not a formal definition of the
standard Grzegorczyk hierarchy. The latter comparison has not itself
been formalized. The quantitative Shelah/Graham–Rothschild bound and the
G^6 partition estimates remain outside the checked scope.

## Checks

All production sources are reachable and pass hygiene checking; the
full Lake build and expanded statement/axiom checks passed. The pinned
dependency trees were verified independently. The kernel replay uses
Lean's own kernel. See the accompanying logs.

The separate transitive axiom inventory passed for 781 accessible
declarations (142 names were unavailable for direct enumeration).
The only reported axioms are `propext`, `Classical.choice` and
`Quot.sound`. A fresh kernel replay of the entire Equipartitions
import closure passed. The checked production sources are identical
to commit 7b0a538c58789890b913e8d9dfeb6d5203c1f221.
