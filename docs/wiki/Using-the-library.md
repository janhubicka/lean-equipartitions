# Using the library

See the [current source and validation records](https://github.com/janhubicka/lean-equipartitions/tree/main).
Install Elan and use the pinned toolchain and dependency revisions.

```sh
git clone https://github.com/janhubicka/lean-equipartitions.git
cd lean-equipartitions
git checkout main  # for reproducibility, use the commit linked by the manuscript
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

See the [validation reports](https://github.com/janhubicka/lean-equipartitions/tree/main/validation) for the checked original
run and its local source-archive setup. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.


## Import only what you need

```lean
import Equipartitions.Dual                     -- ordinary finite dual Ramsey
import Equipartitions.HalesJewett.PrescribedDensity  -- generalized Hales–Jewett
import Equipartitions.Partitions.Mathlib        -- bridge to mathlib partitions
```

These imports are alternatives; they are not all necessary for each application.
For the main homogeneous theorem import `Equipartitions.Homogeneous`.
The ordinary dual Ramsey theorem does not depend on the generalized theorem,
and `Equipartitions.Partitions.Rigid` and `Equipartitions.Partitions.Uniform`
are independent reusable foundations.

- `prescribedDensity_finite_colors` permits any nonempty finite color type.
- `Rigid.ker_le_iff` identifies the kernel order with rigid factorization.
- `classMapPartition` uses mathlib's `Finpartition.ofSetoid` on `Setoid.ker`.
  Under divisibility, `uniform_iff_isEquipartition` connects exact
  uniformity to mathlib's `Finpartition.IsEquipartition`.
- `VariableWord.toLine` and `VariableWord.toSubspace` transfer ordinary
  parameter words to mathlib; the inverse conversions and evaluation
  identities are checked.

The [downstream example package](https://github.com/janhubicka/lean-equipartitions/tree/main/examples/downstream)
shows how to depend on this project under the Lake package name
`lean-equipartitions`. Use the manuscript's pinned commit for publication
reproducibility rather than a moving branch.
