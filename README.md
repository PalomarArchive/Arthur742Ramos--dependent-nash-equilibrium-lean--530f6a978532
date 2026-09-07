# Dependent finite mixed Nash equilibria in Lean

This repository formalizes finite mixed Nash equilibrium when player `p` has
its own finite action type `Move p`. The representation is genuinely
dependent: no dummy actions or common ambient action type are required in the
core theorem.

The checked library provides:

- dependent pure and mixed profiles, finite expected payoffs, and the mixed
  Nash predicate;
- support-payoff equalization and Dirac transport;
- the normalized excess map and fixed-point reduction;
- closedness, compactness, convexity, nonemptiness, and continuity of the
  finite mixed-profile space;
- a reindexing bridge from arbitrary finite dependent types to a product of
  finite simplices, followed by mixed-equilibrium existence;
- an ambient-game/restricted-action correspondence using legal-action
  subtypes; and
- unequal-cardinality, singleton, empty-player, and restricted-action
  examples.

The fixed-point layer under `Gametheory/` is retained from the MIT-licensed
Scarf/Brouwer Lean development at the exact commit recorded in
`THIRD_PARTY_NOTICES.md`. The dependent mixed-game bridge is the contribution
of this repository. The project makes no novelty or priority claim.

## Build

The pinned toolchain is Lean 4.33.0 with Mathlib v4.33.0:

```text
lake build
```

The Palomar-facing checks are:

```text
bash scripts/verify-palomar.sh
PALOMAR_ALLOW_UNSANDBOXED_LOCAL=1 bash scripts/verify-comparator.sh
```

The second command is an explicit unsandboxed macOS replay. Hosted CI must
use real Landrun on Linux. `Challenge.lean` is a deliberately small,
proof-hole-containing statement surface; `Solution.lean` and the library are
proof-hole-free.

## Main entry points

- [`DependentNash/Basic.lean`](DependentNash/Basic.lean): dependent games,
  profiles, payoffs, and Dirac profiles.
- [`DependentNash/Mixed.lean`](DependentNash/Mixed.lean): excess map, support,
  and Dirac lemmas.
- [`DependentNash/Topology.lean`](DependentNash/Topology.lean): finite mixed
  profile geometry.
- [`DependentNash/Existence.lean`](DependentNash/Existence.lean): arbitrary
  finite-type mixed-equilibrium existence.
- [`DependentNash/Restricted.lean`](DependentNash/Restricted.lean): legal
  action subtype correspondence.
- [`DependentNash/Examples.lean`](DependentNash/Examples.lean): checked
  edge cases and examples.

The mathematical background is Nash's finite equilibrium theorem and the
Scarf/Brouwer fixed-point route. See `formalization.yaml` for the source and
attribution record.
