# Using the library

The verified revision is [`6b7ee93d5bb0028be0886b3318e1ea9322ab3a78`](https://github.com/janhubicka/lean-equipartitions/commit/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78).
Install Elan and use the pinned toolchain and dependency revisions.

```sh
git clone https://github.com/janhubicka/lean-equipartitions.git
cd lean-equipartitions
git checkout 6b7ee93d5bb0028be0886b3318e1ea9322ab3a78
lake exe cache get
lake build
bash scripts/verify_local.sh
```

Import the whole manuscript-facing development with:

```lean
import Equipartitions
```

For individual results, see [Formalised statements](Formalised-statements.md)
and [Proof architecture](Proof-architecture.md). The verification script
checks the import graph, source hygiene, dependency pins, the Lake build,
expanded theorem statements, transitive axiom dependencies and kernel replay.

See the [validation reports](https://github.com/janhubicka/lean-equipartitions/tree/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/validation) for the checked original
run and its local source-archive setup. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.
