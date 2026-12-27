/-
The actual free-half list on any nested trial is exactly the interior half list up to order.
-/
import FH.P84A_Tile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskF

theorem interleave {α β : Type} (Z : List α) (f g : α → List β) :
    (Z.flatMap (fun q => f q ++ g q)).Perm (Z.flatMap f ++ Z.flatMap g) := by
  induction Z with
  | nil => exact List.Perm.refl _
  | cons a Z ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.append_assoc,
      List.append_assoc]
    refine List.Perm.append_left _ ((ih.append_left _).trans ?_)
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem expanded_tiles (d J : ℕ) (L : List Ev) :
    (expanded d J L).Perm (L.flatMap (tile d J)) := by
  induction L with
  | nil => simp [expanded]
  | cons y L ih =>
    rw [List.flatMap_cons]
    have e := interleave (cps 2) (fun o => [moveEv d J o y]) (fun o => L.map (moveEv d J o))
    have w (D : List Offset) : (D.flatMap (fun o => [moveEv d J o y])) =
        D.map (fun o => moveEv d J o y) := by
      induction D <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
        List.map_cons,List.singleton_append]
    rw [w] at e
    exact e.trans (ih.append_left _)

theorem MixT.tile_perm (m : MixT d J V L I ℓ) :
    (expanded d J ℓ).Perm (expanded d J L ++ (I.map (reduceEv d J)).flatMap (tile d J)) := by
  refine (expanded_tiles d J ℓ).trans ((m.perm.flatMap_right _).trans ?_)
  rw [List.flatMap_append]
  exact (expanded_tiles _ _ _).symm.append_right _

theorem restore_part (p : Place d J V) (h : ∀ y ∈ I, inP V y.1 y.2) :
    part V ((I.map (reduceEv d J)).flatMap (tile d J)) = I := by
  induction I with
  | nil => rfl
  | cons y I ih =>
    have k := tile_restores p (h y List.mem_cons_self)
    have e := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))
    unfold part at *
    rw [List.map_cons,List.flatMap_cons,List.filter_append,k,e,List.singleton_append]

theorem MixT.recover (m : MixT d J V L I ℓ) (p : Place d J V) (b : External d J V K L) :
    (part V (expanded d J ℓ)).Perm I := by
  have z : part V (expanded d J L) = [] :=
    List.filter_eq_nil_iff.mpr (fun y hy e => b.none_inside p y hy (of_decide_eq_true e))
  refine (m.tile_perm.filter _).trans ?_
  unfold part at z
  rw [List.filter_append,z,List.nil_append]
  exact List.Perm.of_eq (restore_part p m.kept)

theorem MixT.nested (m : MixT d J V L I ℓ) (p : Place d J V) (b : External d J V K L)
    (s : Nest V R) :
    (halvesT d J R ℓ).Perm (hv R I) := by
  rw [halvesT,← s.half]
  exact (m.recover p b).flatMap_right _

#print axioms interleave
#print axioms expanded_tiles
#print axioms MixT.tile_perm
#print axioms restore_part
#print axioms MixT.recover
#print axioms MixT.nested
end FH.P84A
