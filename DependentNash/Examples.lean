import DependentNash.Restricted

/-!
# Small dependent-action examples

These examples exercise the existence theorem at genuinely different action
cardinalities and show the restricted-action construction on an ambient game.
-/

namespace DependentNash.Examples

open DependentNash

/-! Two players with two and three actions respectively. -/

def unequalMove (p : Fin 2) : Type := if p = 0 then Fin 2 else Fin 3

instance unequalMoveFintype (p : Fin 2) : Fintype (unequalMove p) := by
  dsimp [unequalMove]
  split <;> infer_instance

instance unequalMoveDecidableEq (p : Fin 2) : DecidableEq (unequalMove p) := by
  dsimp [unequalMove]
  split <;> infer_instance

instance unequalMoveNonempty (p : Fin 2) : Nonempty (unequalMove p) := by
  dsimp [unequalMove]
  split <;> infer_instance

def unequalZeroGame : MixedGame (Fin 2) unequalMove where
  payoff := fun _ _ => 0

theorem unequal_action_types_have_mixed_nash :
    ∃ m : MixedProfile (Fin 2) unequalMove, IsMixedNash unequalZeroGame m := by
  exact exists_mixedNash unequalZeroGame

/-! A one-player, one-action game is included as a minimal nonempty case. -/

def singletonGame : MixedGame (Fin 1) (fun _ => Fin 1) where
  payoff := fun _ _ => 0

theorem singleton_game_has_mixed_nash :
    ∃ m : MixedProfile (Fin 1) (fun _ => Fin 1), IsMixedNash singletonGame m := by
  exact exists_mixedNash singletonGame

/-! The empty-player case is discharged by the vacuous branch of existence. -/

def emptyPlayerGame : MixedGame Empty (fun _ => Fin 1) where
  payoff := fun p _ => Empty.elim p

theorem empty_player_game_has_mixed_nash :
    ∃ m : MixedProfile Empty (fun _ => Fin 1), IsMixedNash emptyPlayerGame m := by
  exact exists_mixedNash emptyPlayerGame

/-! An ambient three-action game with a two-action restriction for player 0. -/

def legal : Fin 2 → Finset (Fin 3) := fun p =>
  if p = 0 then {0, 1} else {0, 1, 2}

instance legalMoveNonempty (p : Fin 2) :
    Nonempty (RestrictedMove legal p) := by
  classical
  by_cases h : p = 0
  · subst p
    exact ⟨⟨0, by simp [legal]⟩⟩
  · exact ⟨⟨0, by simp [legal, h]⟩⟩

def restrictedZeroAmbient : AmbientMixedGame (Fin 2) (Fin 3) where
  payoff := fun _ _ => 0

theorem restricted_action_example_has_mixed_nash :
    ∃ m : MixedProfile (Fin 2) (fun p => RestrictedMove legal p),
      IsMixedNash (restrictMixedGame restrictedZeroAmbient legal) m := by
  exact exists_mixedNash_restricted restrictedZeroAmbient legal

theorem restricted_action_dirac_correspondence
    (s : Profile (Fin 2) (fun p => RestrictedMove legal p)) :
    IsMixedNash (restrictMixedGame restrictedZeroAmbient legal)
        (diracMixedProfile s) ↔
      ∀ p (a : RestrictedMove legal p),
        restrictedZeroAmbient.payoff p
            (Function.update (ambientProfile s) p (a : Fin 3)) ≤
          restrictedZeroAmbient.payoff p (ambientProfile s) := by
  exact restricted_dirac_mixed_nash_iff restrictedZeroAmbient legal s

end DependentNash.Examples
