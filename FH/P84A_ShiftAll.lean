/-
Period covariance of the actual half-action lists and the nested trial read equivalence.
-/
import FH.P84A_Active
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
variable {i i' j : PA.KT d} {B : FHG.Graph} {N : List Timed}
open FH.RiskH.Translate hiding sites
open FHG.Anchor (Inner)
variable {o r : Offset} {y : Ev}

attribute [local irreducible] FHG.cps

theorem tiles_shift (hd : 0 < d) (h : Inner d J R) (q : Inner d J (shiftT d J o R))
    (e : legal d ℓ) (f : ∀ y ∈ ℓ, 0 ≤ y.1 ∧ y.1 < J) :
    (hv (shiftT d J o R) (ℓ.flatMap (tile d J))).Perm
      ((hv R (ℓ.flatMap (tile d J))).map (move (spaceT d o) (clockT J o))) := by
  induction ℓ with
  | nil => exact List.Perm.refl _
  | cons a ℓ ih =>
    rw [List.flatMap_cons,hv_app,hv_app,List.map_append]
    exact (tile_shift hd h q (e _ List.mem_cons_self) (f _ List.mem_cons_self)).append
      (ih (fun _ hy => e _ (List.mem_cons_of_mem a hy))
        (fun _ hy => f _ (List.mem_cons_of_mem a hy)))

theorem halves_shift (hd : 0 < d) (h : Inner d J R) (q : Inner d J (shiftT d J o R))
    (e : legal d ℓ) (f : ∀ y ∈ ℓ, 0 ≤ y.1 ∧ y.1 < J) :
    (halvesT d J (shiftT d J o R) ℓ).Perm
      ((halvesT d J R ℓ).map (move (spaceT d o) (clockT J o))) := by
  have w := expanded_tiles d J ℓ
  exact (w.flatMap_right _).trans
    ((tiles_shift hd h q e f).trans ((w.symm.flatMap_right _).map _))

theorem MixT.shifted (m : MixT d J V L I ℓ) (p : Place d J V) (b : External d J V K L)
    (e : legal d ℓ) (f : Generic J V B ℓ) (h : Inner d J R) (q : Nest V (shiftT d J o R)) :
    (hv (shiftT d J o R) I).Perm
      ((halvesT d J R ℓ).map (move (spaceT d o) (clockT J o))) :=
  (m.nested p b q).symm.trans (halves_shift p.pos h (p.nested q) e fun y hy =>
    ⟨(f.range y hy).1.le,(f.range y hy).2⟩)

def ReadsOutside (d J : ℕ) (V R : Box) :=
  ∀ x ∈ R.sites, ∀ t, R.t0 ≤ t → t ≤ R.t1 → remote d J V x t

namespace TemplateT.Seen
variable {z : TemplateT d J V G L j} (s : z.Seen T i N)
  (h : LocalCut d J V rk G A H K)
include s h

theorem shifted_faces (e : So' Timed.t N) (w : Inner d J R) (q : Nest V (shiftT d J o R)) :
    same R (spaceT d o) (wordAt (perW i) (liftH d J (perW i) T).acts R.t0)
      (wordAt z.start N (shiftT d J o R).t0) ∧
    same R (spaceT d o) (wordAt (perW i) (liftH d J (perW i) T).acts R.t1)
      (wordAt z.start N (shiftT d J o R).t1) := by
  refine ⟨s.shifted_word h e w q ⟨le_rfl,(ends R).le⟩,?_⟩
  rw [shiftT,shift_hi]
  exact s.shifted_word h e w q ⟨(ends R).le,le_rfl⟩

theorem remote_trial (w : Inner d J R) (q : ReadsOutside d J V R) (ht : R.t0 ≤ t ∧ t ≤ R.t1) :
    ∀ x ∈ R.sites, wordAt (perW i) (liftH d J (perW i) T).acts t x =
      wordAt z.reference.w z.reference.acts t x := by
  intro x hx
  exact s.outside_word h (inner_win w hx) (inner_covered h.place.hJ w hx ht)
    (q x hx t ht.1 ht.2)

end TemplateT.Seen


#print axioms tiles_shift
#print axioms halves_shift
#print axioms MixT.shifted
#print axioms TemplateT.Seen.shifted_faces
#print axioms TemplateT.Seen.remote_trial
end FH.P84A
