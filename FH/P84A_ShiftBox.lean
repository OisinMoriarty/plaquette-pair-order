/-
Translations by all integral periods, and the margin needed for reading both trial faces.
-/
import FH.P84A_Blind
import FH.P84A_Observed
import FH.An_Inner
import FH.Trials_Letters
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

def spaceT (d : ℕ) (o : Offset) : Site := (o.1*d,o.2.1*d)
def clockT (J : ℕ) (o : Offset) : ℤ := o.2.2 * J
def shiftT (d J : ℕ) (o : Offset) := shift (spaceT d o) (clockT J o)

theorem shift_hi (a : Site) (j : ℤ) (R : Box) :
    (shift a j R).t1 = R.t1 + j := by
  simp only [shift,Box.t1]; ring

theorem inner_data (h : Inner d J R) (hx : x ∈ R.sites) (ht : R.t0 < t ∧ t < R.t1) :
    (- (d:ℤ) ≤ x.1 ∧ x.1 < 2*d) ∧
    (- (d:ℤ) ≤ x.2 ∧ x.2 < 2*d) ∧
    (- (J:ℝ) ≤ t ∧ t < 2*J) :=
  h (.phys x t .e .e 0 none) ⟨hx,ht⟩

theorem inner_win (h : Inner d J R) (hx : x ∈ R.sites) : winS d x := by
  obtain ⟨u,a,b⟩ := exists_between (ends R)
  have s := inner_data h hx ⟨a,b⟩
  unfold winS
  omega

theorem inner_covered (hJ : 0 < J) (h : Inner d J R) (hx : x ∈ R.sites)
    (ht : R.t0 ≤ t ∧ t ≤ R.t1) : covered J t := by
  have a : -(J:ℝ) ≤ R.t0 := by
    by_contra! z
    obtain ⟨u,v,w⟩ := exists_between (lt_min z (ends R))
    exact (not_lt.mpr (inner_data h hx ⟨v,(lt_min_iff.mp w).2⟩).2.2.1) (lt_min_iff.mp w).1
  have b : R.t1 ≤ 2*(J:ℝ) := by
    by_contra! z
    obtain ⟨u,v,w⟩ := exists_between (max_lt (ends R) z)
    exact (not_lt.mpr (max_lt_iff.mp v).2.le) (inner_data h hx ⟨(max_lt_iff.mp v).1,w⟩).2.2.2
  have q : (0:ℝ) < J := by exact_mod_cast hJ
  constructor <;> linarith

theorem Place.nested (p : Place d J V) (q : Nest V R) : Inner d J R := by
  intro w hw
  obtain ⟨a,b,c,e⟩ := p.sites _ (q.hold hw.1).1
  exact ⟨⟨a,b⟩,⟨c,e⟩,p.lo.trans (q.t0.trans hw.2.1).le,
    (hw.2.2.trans q.t1).trans p.hi⟩

theorem red_space (d : ℕ) (o : Offset) (x : Site) :
    redT d (x+spaceT d o) = redT d x := red_displaced d x o

theorem reduce_clock (hJ : 0 < J) (o : Offset) (t : ℝ) :
    reduceTime J (t+clockT J o) = reduceTime J t := by
  simp only [clockT,Int.cast_mul,Int.cast_natCast,reduceTime_add hJ]

theorem Indexed.periodic (u : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T)
    (hx : winS d x) (ht : covered J t)
    (hy : winS d (x+spaceT d o)) (hv : covered J (t+clockT J o)) :
    wordAt (perW i) (liftH d J (perW i) T).acts (t+clockT J o) (x+spaceT d o) =
      wordAt (perW i) (liftH d J (perW i) T).acts t x := by
  rw [g.word_lift p.pos p.hJ u.closed hy hv,g.word_lift p.pos p.hJ u.closed hx ht,
    red_space,reduce_clock p.hJ]

namespace TemplateT.Seen
variable {z : TemplateT d J V G L j} (s : z.Seen T i N)
  (h : LocalCut d J V rk G A H K)
include s h

theorem shifted_word (e : So' Timed.t N) (w : Inner d J R) (q : Nest V (shiftT d J o R))
    (ht : R.t0 ≤ t ∧ t ≤ R.t1) :
    same R (spaceT d o) (wordAt (perW i) (liftH d J (perW i) T).acts t)
      (wordAt z.start N (t+clockT J o)) := by
  intro x hx
  have a : x+spaceT d o ∈ (shiftT d J o R).sites := (site _).mpr hx
  have b : V.t0 < t+clockT J o ∧ t+clockT J o < V.t1 := by
    have r := q.t1
    rw [shiftT,shift_hi] at r
    exact ⟨lt_of_lt_of_le q.t0 (add_le_add_right ht.1 _),
      lt_of_le_of_lt (add_le_add_right ht.2 _) r⟩
  have v := (q.hold a).1
  exact (s.inner_word h e v b).symm.trans
    (s.indexed.periodic h.place s.regular (inner_win w hx)
      (inner_covered h.place.hJ w hx ht) (inner_win (h.place.nested q) a)
      (h.place.covered ⟨b.1.le,b.2.le⟩))

end TemplateT.Seen

#print axioms inner_data
#print axioms inner_win
#print axioms inner_covered
#print axioms Place.nested
#print axioms Indexed.periodic
#print axioms TemplateT.Seen.shifted_word
end FH.P84A
