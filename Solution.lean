import DependentNash.Existence

/-!
# Palomar proof surface

The theorem names and types mirror `Challenge.lean`; the proofs are delegated
to the checked dependent-action library.
-/

namespace DependentNash.Palomar

universe u v

open scoped BigOperators

variable {Player : Type u} {Move : Player → Type v}
variable [Fintype Player] [DecidableEq Player]
variable [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)]

theorem exists_mixedNash [∀ p, Nonempty (Move p)] (G : MixedGame Player Move) :
    ∃ m : MixedProfile Player Move, IsMixedNash G m := by
  exact DependentNash.exists_mixedNash G

theorem mixedNash_support_payoff_eq
    {G : MixedGame Player Move} {m : MixedProfile Player Move}
    (h : IsMixedNash G m) {p : Player} {a : Move p} (ha : 0 < m p a) :
    pureDeviationPayoff G m p a = mixedPayoff G m p := by
  exact DependentNash.mixedNash_support_payoff_eq h ha

end DependentNash.Palomar
