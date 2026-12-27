/-
Covariance of each free half, including its foot, under arbitrary spatial and temporal translations.
-/
import FH.P84A_ShiftBox
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskH.Translate hiding sites
open FHG.Anchor (Inner)
variable {o r : Offset} {y : Ev}

def slideFree (a : Site) : FreeEvent → FreeEvent
  | .move x b i j i' j' => .move (x+a) b i j i' j'
  | .pin x i i' => .pin (x+a) i i'

def slideEv (a : Site) (k : ℤ) (y : Ev) : Ev := (y.1+k,slideFree a y.2)

theorem slide_site (d : ℕ) (o r : Offset) (x : Site) :
    displaced d (r+o) x = displaced d r x + spaceT d o := by
  ext <;> simp only [displaced,spaceT,Prod.fst_add,Prod.snd_add] <;> ring

theorem slide_add (d J : ℕ) (o r : Offset) (y : Ev) :
    moveEv d J (r+o) y = slideEv (spaceT d o) (clockT J o) (moveEv d J r y) := by
  obtain ⟨t,f⟩ := y
  apply Prod.ext
  · simp only [moveEv,slideEv,clockT,Prod.snd_add,Int.cast_add,Int.cast_mul,
      Int.cast_natCast]
    ring
  · cases f <;> simp only [moveEv,slideEv,slideFree,moveFree,slide_site]

theorem slide_nbr (a x : Site) (b : Bool) : nbr (x+a) b = nbr x b + a := by
  cases b <;> simp [nbr,Prod.ext_iff] <;> ring

theorem slide_foot (a : Site) (k : ℤ) (f : Face) (x : Site) (t : ℝ) :
    faceFoot f (x+a) (t+k) = tag a k f (faceFoot f x t) := by
  cases f <;> simp [tag,faceFoot]

theorem slide_hv1 (a : Site) (k : ℤ) (R : Box) (y : Ev) :
    hv1 (shift a k R) (slideEv a k y) = (hv1 R y).map (move a k) := by
  obtain ⟨t,f⟩ := y
  cases f with
  | pin => rfl
  | move x b i j i' j' =>
    simp only [hv1,slideEv,slideFree,shift_hi,show (shift a k R).t0 = R.t0+k from rfl,
      add_lt_add_iff_right,site,slide_nbr,slide_foot]
    split_ifs <;> rfl

theorem move_hv1 (d J : ℕ) (o r : Offset) (R : Box) (y : Ev) :
    hv1 (shiftT d J o R) (moveEv d J (r+o) y) =
      (hv1 R (moveEv d J r y)).map (move (spaceT d o) (clockT J o)) := by
  rw [shiftT,slide_add,slide_hv1]

def hits (d J : ℕ) (R : Box) (y : Ev) (r : Offset) : Prop :=
  hv1 R (moveEv d J r y) ≠ []

theorem move_hits :
    hits d J (shiftT d J o R) y (r+o) ↔ hits d J R y r := by
  simp only [hits,ne_eq,move_hv1,List.map_eq_nil_iff]


#print axioms slide_add
#print axioms slide_foot
#print axioms slide_hv1
#print axioms move_hv1
#print axioms move_hits
end FH.P84A
