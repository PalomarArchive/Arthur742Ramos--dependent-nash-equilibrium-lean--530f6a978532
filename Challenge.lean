import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Palomar statement surface

This small module contains only the dependent mixed-game statements.  It is
kept independent of the implementation library so that a Comparator run can
audit the mathematical surface and the proof separately.
-/

namespace DependentNash

universe u v

open scoped BigOperators

abbrev Profile (Player : Type u) (Move : Player → Type v) :=
  (p : Player) → Move p

abbrev MixedProfile (Player : Type u) (Move : Player → Type v) :=
  (p : Player) → Move p → ℝ

structure MixedGame (Player : Type u) (Move : Player → Type v)
    [Fintype Player] [DecidableEq Player]
    [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)] where
  payoff : (p : Player) → Profile Player Move → ℝ

variable {Player : Type u} {Move : Player → Type v}
variable [Fintype Player] [DecidableEq Player]
variable [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)]

def IsMixedProfile (m : MixedProfile Player Move) : Prop :=
  (∀ p a, 0 ≤ m p a) ∧ ∀ p, ∑ a : Move p, m p a = 1

def opponentWeight (m : MixedProfile Player Move) (p : Player)
    (s : Profile Player Move) : ℝ :=
  ∏ q ∈ Finset.univ.erase p, m q (s q)

def pureDeviationPayoff (G : MixedGame Player Move)
    (m : MixedProfile Player Move) (p : Player) (a : Move p) : ℝ :=
  ∑ s : Profile Player Move,
    if s p = a then opponentWeight m p s * G.payoff p s else 0

def mixedPayoff (G : MixedGame Player Move)
    (m : MixedProfile Player Move) (p : Player) : ℝ :=
  ∑ a : Move p, m p a * pureDeviationPayoff G m p a

def IsMixedNash (G : MixedGame Player Move)
    (m : MixedProfile Player Move) : Prop :=
  IsMixedProfile m ∧ ∀ p a, pureDeviationPayoff G m p a ≤ mixedPayoff G m p

namespace Palomar

/-- Every finite dependent-action real-payoff game has a mixed equilibrium. -/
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
