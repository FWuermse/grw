# grw

This library implements generalised rewriting based on the Coq approach and the paper "A New Look at Generalized Rewriting in TypeTheory" by Matthieu Sozeau.

The [test suite](GrwTest/README.md) is organized into `Basic`, `RocqParity`,
and `Advanced`. Run `lake build GrwTest` for all tests, or build a category
such as `lake build GrwTest.Advanced`. Collected upstream and constraint-only
cases may use `sorry`.

## Roadmap

- [x] Constraint generation
    - [x] compare collected constraints with Rocq up to equivalent representations
    - [x] compare algorithm and constraints of the coq and the paper version
- [x] Proof search
    - [x] recreate eauto efficiently to handle multiple related goals
    - [x] support adding theorems dynamically
    - [x] support adding tactics dynamically
- [ ] solve real-world grw problems
    - [ ] idris port
