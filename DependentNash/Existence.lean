import Gametheory.Brouwer_product
import DependentNash.Topology

/-!
# Mixed Nash existence

This module supplies the fixed-point step for the finite mixed-game layer.
The foundational fixed-point theorem is the simplex-product Brouwer theorem
from `Gametheory.Brouwer_product`; the bridge below reindexes arbitrary
finite player and move types to finite ordinals and applies the normalized
excess map from `NashEquilibrium.Mixed`.
-/

namespace DependentNash

universe u v

open scoped BigOperators

variable {Player : Type u} {Move : Player → Type v}
variable [Fintype Player] [DecidableEq Player]
variable [∀ p, Fintype (Move p)] [∀ p, DecidableEq (Move p)]

theorem exists_nashMap_fixedPoint [∀ p, Nonempty (Move p)] (G : MixedGame Player Move) :
    ∃ m, m ∈ mixedProfiles (Player := Player) (Move := Move) ∧ nashMap G m = m := by
  classical
  cases isEmpty_or_nonempty Player with
  | inl h_empty =>
      let m : MixedProfile Player Move :=
        fun p => @isEmptyElim Player h_empty (fun q => Move q → ℝ) p
      refine ⟨m, ?_⟩
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro p
          exact @isEmptyElim Player h_empty (fun p => ∀ a : Move p, 0 ≤ m p a) p
        · intro p
          exact @isEmptyElim Player h_empty (fun p => ∑ a : Move p, m p a = 1) p
      · funext p
        exact @isEmptyElim Player h_empty
          (fun p => nashMap G m p = m p) p
  | inr h_nonempty =>
      let n : ℕ := Fintype.card Player
      have hn : 0 < n := Fintype.card_pos_iff.mpr h_nonempty
      letI : Inhabited (Fin n) := ⟨⟨0, hn⟩⟩
      let eP : Player ≃ Fin n := Fintype.equivFin Player
      let card : Fin n → ℕ+ := fun i =>
        ⟨Fintype.card (Move (eP.symm i)), Fintype.card_pos_iff.mpr inferInstance⟩
      let eM (i : Fin n) : Move (eP.symm i) ≃ Fin (card i) :=
        Fintype.equivFin (Move (eP.symm i))
      let eMPlayer : (p : Player) → Move p ≃ Fin (card (eP p)) := fun p =>
        let h := eP.symm_apply_apply p
        { toFun := fun a => (eM (eP p)) (cast (congrArg Move h.symm) a)
          invFun := fun j => cast (congrArg Move h) ((eM (eP p)).symm j)
          left_inv := by intro a; simp [h]
          right_inv := by intro j; simp [h] }
      let Product := (i : Fin n) → stdSimplex ℝ (Fin (card i))

      let fromProduct : Product → MixedProfile Player Move :=
        fun x p a => (x (eP p)).1 (eMPlayer p a)

      have fromProduct_isMixedProfile (x : Product) :
          IsMixedProfile (fromProduct x) := by
        constructor
        · intro p a
          exact (x (eP p)).2.1 (eMPlayer p a)
        · intro p
          change ∑ a : Move p, (x (eP p)).1 (eMPlayer p a) = 1
          calc
            ∑ a : Move p, (x (eP p)).1 (eMPlayer p a) =
                ∑ j : Fin (card (eP p)), (x (eP p)).1 j := by
                  exact Equiv.sum_comp (eMPlayer p)
                    (fun j : Fin (card (eP p)) => (x (eP p)).1 j)
            _ = 1 := by
              exact (x (eP p)).2.2

      let toProduct :
          ∀ (m : MixedProfile Player Move), IsMixedProfile m → Product :=
        fun m hm i =>
          ⟨fun j => m (eP.symm i) ((eM i).symm j), by
            constructor
            · intro j
              exact hm.1 (eP.symm i) ((eM i).symm j)
            · have hsum :
                  (∑ j : Fin (card i),
                    m (eP.symm i) ((eM i).symm j)) =
                    ∑ a : Move (eP.symm i), m (eP.symm i) a := by
                exact Equiv.sum_comp (eM i).symm
                  (fun a : Move (eP.symm i) => m (eP.symm i) a)
              change (∑ j : Fin (card i),
                m (eP.symm i) ((eM i).symm j)) = 1
              rw [hsum, hm.2]⟩

      have hfrom_cont : Continuous fromProduct := by
        apply continuous_pi
        intro p
        apply continuous_pi
        intro a
        change Continuous (fun x : Product => (x (eP p)).1 (eMPlayer p a))
        exact (continuous_apply (eMPlayer p a)).comp
          (continuous_subtype_val.comp (continuous_apply (eP p)))

      let F : Product → Product := fun x =>
        toProduct (nashMap G (fromProduct x))
          (nashMap_isMixedProfile G (fromProduct_isMixedProfile x))

      have hF_cont : Continuous F := by
        apply continuous_pi
        intro i
        apply Continuous.subtype_mk
        · apply continuous_pi
          intro j
          have hnm : Continuous (nashMap G ∘ fromProduct) :=
            (continuous_nashMap G).comp hfrom_cont
          change Continuous (fun x : Product =>
            nashMap G (fromProduct x) (eP.symm i) ((eM i).symm j))
          exact (continuous_apply ((eM i).symm j)).comp
            ((continuous_apply (eP.symm i)).comp hnm)

      obtain ⟨x, hx⟩ := Brouwer_Product card F hF_cont
      let m : MixedProfile Player Move := fromProduct x
      have hm : IsMixedProfile m := fromProduct_isMixedProfile x
      have hfpIndex (i : Fin n) :
          nashMap G m (eP.symm i) = m (eP.symm i) := by
        funext a
        have hcoord :=
          congrArg (fun z : stdSimplex ℝ (Fin (card i)) => z.1 (eM i a))
            (congrFun hx i)
        dsimp [F, toProduct] at hcoord
        rw [← nashMap_apply] at hcoord
        have hmove : HEq (eMPlayer (eP.symm i) a) (eM i a) := by
          have hi : eP (eP.symm i) = i := eP.apply_symm_apply i
          have hj : eP.symm (eP (eP.symm i)) = eP.symm i :=
            eP.symm_apply_apply (eP.symm i)
          have hraw : HEq
              ((eM (eP (eP.symm i))) (cast (congrArg Move hj.symm) a))
              ((eM i) a) := by
            apply dcongr_heq (cast_heq (congrArg Move hj.symm) a)
            · intro _ _ _
              exact congrArg (fun j : Fin n => Fin (card j)) hi
            · intro _ _
              exact congr_arg_heq (fun j => (eM j).toFun) hi
          simpa [eMPlayer] using hraw
        convert hcoord using 1 <;> simp [m, fromProduct, eMPlayer]
        all_goals
          have hi : eP (eP.symm i) = i := eP.apply_symm_apply i
          have hxfun : HEq
              ((x (eP (eP.symm i))).1) ((x i).1) :=
            congr_arg_heq (fun j => (x j).1) hi
          exact congr_heq hxfun hmove
      have hfp : nashMap G m = m := by
        funext p
        have hp : eP.symm (eP p) = p := eP.symm_apply_apply p
        simpa using hp ▸ hfpIndex (eP p)
      exact ⟨m, hm, hfp⟩

theorem exists_mixedNash [∀ p, Nonempty (Move p)] (G : MixedGame Player Move) :
    ∃ m : MixedProfile Player Move, IsMixedNash G m := by
  obtain ⟨m, hm, hfp⟩ := exists_nashMap_fixedPoint G
  exact ⟨m, mixedNash_of_nashMap_fixedPoint G hm hfp⟩

end DependentNash
