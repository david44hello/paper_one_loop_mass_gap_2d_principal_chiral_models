# Comparator files

`Challenge.lean` holds the 34 statements of `lean/PCMMassGap/Paper/Statements.lean` with open proofs. `comparator.json` lists them, together with the three axioms that a proof may use: `propext`, `Classical.choice` and `Quot.sound`. The definitions are the ones in `lean/PCMMassGap/Defs/`.

To run the comparison, put these into one folder:

- from `lean/`: `PCMMassGap/`, `PCMMassGap.lean`, `lean-toolchain` and `lake-manifest.json`;
- from `comparator/`: `Challenge.lean`, `comparator.json` and `lakefile.toml`.

Then run in that folder:

```bash
lake exe cache get
lake build PCMMassGap Challenge
export PATH="$(dirname "$(lake env which lean)"):$PATH"
lake comparator
lake comparator --paranoid
```

The third line lets `lake comparator` find the checkers that come with Lean. Both modes should end with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
