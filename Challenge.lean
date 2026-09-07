import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Palomar statement surface

Nash's finite-game theorem holds when each player has a separate finite,
nonempty action type: there is a profile of independent probability
distributions at which no unilateral deviation improves expected payoff.
The second theorem states that every action used with positive probability
at equilibrium has the same expected payoff as the player's mixed strategy.

The action types may have different cardinalities, and the player type may
be empty. Payoffs are arbitrary real numbers. The definitions below use
ordinary finite sums and products; they do not encode an equilibrium witness.
The pure-deviation formulation also excludes profitable mixed deviations,
because a mixed deviation's payoff is a convex combination of pure-deviation
payoffs.

This is a dependent-action formalization of a classical result, with no
novelty claim. Its reusable interface is intended for formal game theory
with player-specific strategy spaces. The proof uses the attributed
Scarf/Brouwer development and a product-of-simplices bridge; see the README,
formalization.yaml, and THIRD_PARTY_NOTICES.md for provenance. This statement
module imports only Mathlib and is independent of that proof development.
-/

namespace DependentNash

universe u v

open scoped BigOperators

/-- A pure profile chooses one action from each player's own action type. -/
abbrev Profile (Player : Type u) (Move : Player → Type v) :=
  (p : Player) → Move p

/-- Real weights on each player's actions; validity is imposed by `IsMixedProfile`. -/
abbrev MixedProfile (Player : Type u) (Move : Player → Type v) :=
  (p : Player) → Move p → ℝ

/-- A finite normal-form game with player-specific actions and real payoffs. -/
structure MixedGame (Player : Type u) (Move : Player → Type v)
    [Fintype Player] [DecidableEq Player]
    [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)] where
  /-- The payoff to player `p` at a complete pure profile. -/
  payoff : (p : Player) → Profile Player Move → ℝ

variable {Player : Type u} {Move : Player → Type v}
variable [Fintype Player] [DecidableEq Player]
variable [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)]

/-- Each player's weights are nonnegative and sum to one.
Players randomize independently when these distributions are used in payoffs. -/
def IsMixedProfile (m : MixedProfile Player Move) : Prop :=
  (∀ p a, 0 ≤ m p a) ∧ ∀ p, ∑ a : Move p, m p a = 1

/-- The probability of the opponents' actions in `s`, under independent play
from a valid mixed profile. Player `p`'s weight is omitted. -/
def opponentWeight (m : MixedProfile Player Move) (p : Player)
    (s : Profile Player Move) : ℝ :=
  ∏ q ∈ Finset.univ.erase p, m q (s q)

/-- Expected payoff when `p` fixes action `a` and opponents follow `m`.
Summing over profiles with `s p = a` counts each opponents' profile once. -/
def pureDeviationPayoff (G : MixedGame Player Move)
    (m : MixedProfile Player Move) (p : Player) (a : Move p) : ℝ :=
  ∑ s : Profile Player Move,
    if s p = a then opponentWeight m p s * G.payoff p s else 0

/-- Expected payoff to `p` when all players independently follow `m`,
computed by averaging pure-deviation payoffs over `p`'s distribution. -/
def mixedPayoff (G : MixedGame Player Move)
    (m : MixedProfile Player Move) (p : Player) : ℝ :=
  ∑ a : Move p, m p a * pureDeviationPayoff G m p a

/-- A valid mixed profile at which no player gains by switching to any pure
action. Linearity of expected payoff also rules out profitable mixed deviations. -/
def IsMixedNash (G : MixedGame Player Move)
    (m : MixedProfile Player Move) : Prop :=
  IsMixedProfile m ∧ ∀ p a, pureDeviationPayoff G m p a ≤ mixedPayoff G m p

namespace Palomar

/-- Every finite game with a nonempty action type for each player and arbitrary
real payoffs has a mixed Nash equilibrium. The player type may be empty. -/
theorem exists_mixedNash [∀ p, Nonempty (Move p)] (G : MixedGame Player Move) :
    ∃ m : MixedProfile Player Move, IsMixedNash G m := by
  sorry

/-- Positive-probability moves all receive the equilibrium payoff. -/
theorem mixedNash_support_payoff_eq
    {G : MixedGame Player Move} {m : MixedProfile Player Move}
    (h : IsMixedNash G m) {p : Player} {a : Move p} (ha : 0 < m p a) :
    pureDeviationPayoff G m p a = mixedPayoff G m p := by
  sorry

end Palomar

end DependentNash
