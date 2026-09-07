import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Dependent finite games and mixed strategies

This file defines finite games in which player `p` has its own finite action
type `Move p`.  The mixed profile and payoff definitions use dependent finite
sums, so no dummy actions or common ambient action type are introduced.
-/

namespace DependentNash

universe u v

open scoped BigOperators

abbrev Profile (Player : Type u) (Move : Player → Type v) :=
  (p : Player) → Move p

abbrev MixedProfile (Player : Type u) (Move : Player → Type v) :=
  (p : Player) → Move p → ℝ

structure Game (Player : Type u) (Move : Player → Type v)
    [Fintype Player] [DecidableEq Player]
    [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)] where
  /-- The real-valued payoff at a pure dependent profile. -/
  payoff : (p : Player) → Profile Player Move → ℝ

structure MixedGame (Player : Type u) (Move : Player → Type v)
    [Fintype Player] [DecidableEq Player]
    [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)] where
  /-- The real-valued payoff at a pure dependent profile. -/
  payoff : (p : Player) → Profile Player Move → ℝ

variable {Player : Type u} {Move : Player → Type v}
variable [Fintype Player] [DecidableEq Player]
variable [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)]

/-- Change only player `p`'s action in a dependent profile. -/
def deviation (s : Profile Player Move) (p : Player) (a : Move p) :
    Profile Player Move :=
  Function.update s p a

@[simp] theorem deviation_same (s : Profile Player Move) (p : Player)
    (a : Move p) : deviation s p a p = a := by
  simp [deviation]

theorem deviation_other {s : Profile Player Move} {p q : Player} {a : Move p}
    (h : q ≠ p) : deviation s p a q = s q := by
  simp [deviation, h]

/-- A mixed profile is a probability distribution on each player's actions. -/
def IsMixedProfile (m : MixedProfile Player Move) : Prop :=
  (∀ p a, 0 ≤ m p a) ∧ ∀ p, ∑ a : Move p, m p a = 1

/-- The product of the opponents' probabilities at a dependent pure profile. -/
def opponentWeight (m : MixedProfile Player Move) (p : Player)
    (s : Profile Player Move) : ℝ :=
  ∏ q ∈ Finset.univ.erase p, m q (s q)

/-- Expected payoff from fixing player `p` to action `a`. -/
def pureDeviationPayoff (G : MixedGame Player Move)
    (m : MixedProfile Player Move) (p : Player) (a : Move p) : ℝ :=
  ∑ s : Profile Player Move,
    if s p = a then opponentWeight m p s * G.payoff p s else 0

/-- Expected payoff of player `p`'s mixed strategy against the opponents. -/
def mixedPayoff (G : MixedGame Player Move)
    (m : MixedProfile Player Move) (p : Player) : ℝ :=
  ∑ a : Move p, m p a * pureDeviationPayoff G m p a

/-- The finite mixed Nash condition for player-specific action types. -/
def IsMixedNash (G : MixedGame Player Move)
    (m : MixedProfile Player Move) : Prop :=
  IsMixedProfile m ∧ ∀ p a, pureDeviationPayoff G m p a ≤ mixedPayoff G m p

/-- A pure profile embeds as a point mass for every player. -/
def diracMixedProfile (s : Profile Player Move) : MixedProfile Player Move :=
  fun p a => if a = s p then 1 else 0

@[simp] theorem diracMixedProfile_apply (s : Profile Player Move)
    (p : Player) (a : Move p) :
    diracMixedProfile s p a = (if a = s p then 1 else 0) :=
  rfl

@[simp] theorem diracMixedProfile_isMixedProfile (s : Profile Player Move) :
    IsMixedProfile (diracMixedProfile s) := by
  classical
  constructor
  · intro p a
    by_cases h : a = s p <;> simp [diracMixedProfile, h]
  · intro p
    simp [diracMixedProfile]

end DependentNash
