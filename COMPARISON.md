# Scope and correspondence

The accepted Isabelle/AFP Nash-equilibrium entry and this repository are
related formalizations, not a source translation. The Isabelle development
uses its own game and mixed-strategy interfaces. This Lean repository chooses
a native dependent representation:

| Aspect | This repository |
| --- | --- |
| player actions | `Move : Player → Type` |
| profiles | dependent functions `(p : Player) → Move p` |
| probabilities | one finite distribution per dependent action type |
| equilibrium existence | product of player-specific simplices, reindexed to `Fin` |
| restricted actions | subtypes of player-indexed ambient legal sets |

The correspondence in `DependentNash/Restricted.lean` shows that a common
ambient finite action type with legal finite sets `legal p` can be represented
without padding by `RestrictedMove legal p := {a // a ∈ legal p}`. For Dirac
profiles, the dependent equilibrium comparison is exactly the ambient payoff
comparison after forgetting the subtype proof.

The product-simplex Brouwer theorem is included with third-party attribution;
the repository-specific work is the dependent mixed-game definitions,
continuity/topology layer, reindexing bridge, and restricted-action interface.
