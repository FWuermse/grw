<!--
  Copyright (c) 2026 Florian Würmseer. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Florian Würmseer
-->

Proof-skeleton changes relative to [Sozeau’s Rew algorithm](https://jfr.unibo.it/article/download/1574/1077).

- Return identity without building proofs for untouched subterms.
- Pass the desired relation downward to reduce coercions.
- Build one respectful signature for an application sequence.
- Curry leading unchanged arguments into the function.
- Use ProperProxy for remaining unchanged arguments.
- Lift function-head proofs pointwise.
- Compose nested function-head rewrites using transitivity.
- Retain all relation, morphism, coercion, and lemma holes.
- Freshen lemma parameters per occurrence.
- Keep existing goal metavariables rigid during matching.
- Visit original occurrences and partial heads.
- Combine head/argument proofs directly instead of transitive reprocessing.
- Use actual result carriers and independent lifting universes.
- Lift shared dependent indices with closed forall_relation families.
- Reconstruct binders and close their dependent obligations.
- Traverse metadata, lets, and instantiated function heads.
- Handle primitive matches through equality and certified Boolean normalization.
