import DependentNash.Existence

/-!
# Restricted actions as dependent finite types

An ambient finite action type together with a nonempty finite legal set for
each player is represented by the dependent type of legal-action subtypes.
The construction makes the correspondence with the dependent development
explicit, without padding a player's action set with dummy moves.
-/

namespace DependentNash

universe u v

abbrev AmbientProfile (Player : Type u) (Action : Type v) := Player → Action

structure AmbientMixedGame (Player : Type u) (Action : Type v)
    [Fintype Player] [DecidableEq Player]
    [Fintype Action] [DecidableEq Action] where
  payoff : Player → AmbientProfile Player Action → ℝ

/-- The legal-action type induced by a player-indexed finite action set. -/
abbrev RestrictedMove (legal : Player → Finset Action) (p : Player) :=
  {a : Action // a ∈ legal p}

/-- Forget the legal-action proof and view a restricted profile ambiently. -/
def ambientProfile {Player : Type u} {Action : Type v}
    {legal : Player → Finset Action}
    (s : Profile Player (fun p => RestrictedMove legal p)) : AmbientProfile Player Action :=
  fun p => (s p).1

/-- Restrict an ambient game to the legal subtype for each player. -/
def restrictMixedGame {Player : Type u} {Action : Type v}
    [Fintype Player] [DecidableEq Player] [Fintype Action] [DecidableEq Action]
    (G : AmbientMixedGame Player Action) (legal : Player → Finset Action) :
    MixedGame Player (fun p => RestrictedMove legal p) :=
  { payoff := fun p s => G.payoff p (ambientProfile s) }

@[simp] theorem restrictMixedGame_payoff
    {Player : Type u} {Action : Type v}
    [Fintype Player] [DecidableEq Player] [Fintype Action] [DecidableEq Action]
    (G : AmbientMixedGame Player Action) (legal : Player → Finset Action)
    (p : Player) (s : Profile Player (fun p => RestrictedMove legal p)) :
    (restrictMixedGame G legal).payoff p s = G.payoff p (ambientProfile s) :=
  rfl

@[simp] theorem ambientProfile_deviation
    {Player : Type u} {Action : Type v}
    [Fintype Player] [DecidableEq Player] [Fintype Action] [DecidableEq Action]
    (legal : Player → Finset Action)
    (s : Profile Player (fun p => RestrictedMove legal p))
    (p : Player) (a : RestrictedMove legal p) :
    ambientProfile (deviation s p a) = Function.update (ambientProfile s) p a.1 := by
  funext q
  by_cases h : q = p
  · subst q
    simp [ambientProfile, deviation]
  · simp [ambientProfile, deviation, h]

/-- The dependent existence theorem applies directly to every nonempty
player-specific restriction of an ambient finite game. -/
theorem exists_mixedNash_restricted
    {Player : Type u} {Action : Type v}
    [Fintype Player] [DecidableEq Player] [Fintype Action] [DecidableEq Action]
    (G : AmbientMixedGame Player Action) (legal : Player → Finset Action)
    [∀ p, Nonempty (RestrictedMove legal p)] :
    ∃ m : MixedProfile Player (fun p => RestrictedMove legal p),
      IsMixedNash (restrictMixedGame G legal) m := by
  exact exists_mixedNash (restrictMixedGame G legal)

/-- Pure deviations in an ambient game and in its dependent restriction have
the same payoff comparison after forgetting the subtype proofs. -/
theorem restricted_dirac_mixed_nash_iff
    {Player : Type u} {Action : Type v}
    [Fintype Player] [DecidableEq Player] [Fintype Action] [DecidableEq Action]
    (G : AmbientMixedGame Player Action) (legal : Player → Finset Action)
    (s : Profile Player (fun p => RestrictedMove legal p)) :
    IsMixedNash (restrictMixedGame G legal) (diracMixedProfile s) ↔
      ∀ p (a : RestrictedMove legal p),
        G.payoff p (Function.update (ambientProfile s) p (a : Action)) ≤
        G.payoff p (ambientProfile s) := by
  constructor
  · intro h p a
    have hpa := h.2 p a
    rw [pureDeviationPayoff_diracMixedProfile,
      mixedPayoff_diracMixedProfile] at hpa
    change G.payoff p (ambientProfile (deviation s p a)) ≤
      G.payoff p (ambientProfile s) at hpa
    rw [ambientProfile_deviation] at hpa
    exact hpa
  · intro h
    apply diracMixedNash_of_pure_deviations
    intro p a
    change G.payoff p (ambientProfile (deviation s p a)) ≤
      G.payoff p (ambientProfile s)
    rw [ambientProfile_deviation]
    exact h p a

end DependentNash
