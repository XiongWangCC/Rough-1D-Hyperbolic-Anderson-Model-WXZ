# Notice

Copyright 2026 Le Chen. Licensed under the Apache License, Version 2.0
(see `LICENSE`).

- **Source.** All Lean files in this repository were written for this
  project. None are copied from other projects.
- **Research authorship.** The mathematics is from the paper by Le Chen
  cited in `README.md`. Results of other authors used by the paper are
  credited there, not here.
- **Dependencies.** Lean 4 and Mathlib (Apache-2.0), with Mathlib's
  transitive dependencies as pinned in `lake-manifest.json`, each under its
  own license.
- **Tools.** AI coding assistants helped write the code and documentation.
  Lean's kernel checked the proofs. The author is responsible for the
  statements and their correspondence to the paper.

## WXZ adaptation

The source revision is `06bda0f397275b8592f0190a398fd0b2f12c7cdc` of Le Chen's
[stratonovich-ham-second-moment-lean](https://github.com/chenle02/stratonovich-ham-second-moment-lean/tree/06bda0f397275b8592f0190a398fd0b2f12c7cdc).
WXZ selected the material listed below, placed it in the `ChenH1` namespace
and narrowed the Mathlib imports for the pinned Lean 4.35 environment.

- The Euclidean-space abbreviation comes from `StratonovichHAMSecondMoment/HomogHypothesis.lean`, line 31.
- The test-function and weak-gradient definitions come from `StratonovichHAMSecondMoment/WeakSobolev.lean`, lines 64–72.
- The gradient, its continuity, and the mollifier radii come from `StratonovichHAMSecondMoment/VariationalFloor.lean`, lines 103–111 and 568–572.
- The density proof comes from `StratonovichHAMSecondMoment/H1Density.lean`, lines 82–585.
