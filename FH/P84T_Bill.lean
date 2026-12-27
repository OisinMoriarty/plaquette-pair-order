/-
Both torus fillings of a cut, before and after, against one exterior energy.
-/
import FH.P84T_Points
noncomputable section
namespace P84T
open FH FHG FH.HX.Cu FH.BR Classical
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
open FH.RiskF
open FH.P84A
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}
  {fee : ℝ} {X : Finset Cell} {L I ℓ : List Ev} {i j : PA.KT d} {K : List Timed}
  {Φ : FHG.MPot} {ε : ℝ}

def shellT (A : Fold d J G) (W : Window G) (Q : Box) := bdC Q ∪ capShell A W Q
def chargesT (A : Fold d J G) (W : Window G) (Q : Box) :=
  (bdC Q).card + (FHG.capsOf actual Q (Cut.localG A W)).length

theorem shellT_card : ((shellT A W Q).card : ℝ) ≤ chargesT A W Q := by
  exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left (capShell_card A W Q) _)

/-- the common exterior energy -/
def outerPhi (Φ : FHG.MPot) (z : TemplateT d J Q G L j) : ℝ :=
  refT Φ d J Q z.reference (liftM d J G.marks)

theorem strict_window (q : Centered d J Q) (r : Str Q X) (hx : X.Nonempty) : Exposed d J X :=
  q.exposed (by rw [q.unit r.inside hx]; norm_num)

variable {z : TemplateT d J Q G L j}

theorem bill_before (P : Soft ε Φ) (loose : Loose Φ) (hd : Even d)
    (q : Centered d J Q) (E : P84T.Exit A W Q fee)
    (h : LocalCut d J Q actual G (Cut.localG A W) E.toCut.after.graph K)
    (s : z.Seen (base G ℓ) i (events z.bare Q (FH.T.tG (Cut.localG A W)) I)) :
    |PhiT Φ d J (perW i) (base G ℓ) G.marks -
      FHG.PhiOnM Φ Q .open_ (Cut.localG A W).marks
        ⟨z.start,events z.bare Q (FH.T.tG (Cut.localG A W)) I⟩ - outerPhi Φ z| ≤
      3*chargesT A W Q := by
  refine (torus_fee P loose hd q s.regular (based A) s.indexed.closed
    (S:=shellT A W Q) Finset.subset_union_left ⟨?_,?_,?_,?_⟩).trans
    (mul_le_mul_of_nonneg_left shellT_card (by norm_num))
  · exact fun X r => s.inner_agree h (chron_so _) r
  · exact fun X o => s.outside_agree h fun y hy =>
      ⟨(o y hy).2.1,fun t ht => ⟨((o y hy).2.2 t ht).1,o.remote q.toPlace hy ht⟩⟩
  · intro X r _ x t m
    have w := strict_window q r ⟨_,m⟩ _ m
    have v := r _ m
    have f : t ∈ cellTime ⌊t⌋ := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
    exact local_marks E.toCut E.hd E.hj w.1 (w.time f) ⟨v.1,v.2 t f⟩
  · exact fun X _ _ => marks_refl _ _

theorem bill_after (P : Soft ε Φ) (loose : Loose Φ) (hd : Even d)
    (q : Centered d J Q) (E : P84T.Exit A W Q fee)
    (h : LocalCut d J Q actual G (Cut.localG A W) E.toCut.after.graph K)
    (s : z.Seen (base E.toCut.after.graph ℓ) i
      (events (z.wall actual (Cut.localG A W)) Q FH.Graph.empty I)) :
    |PhiT Φ d J (perW i) (base E.toCut.after.graph ℓ) E.toCut.after.graph.marks -
      FHG.PhiOnM Φ Q .open_ [] ⟨z.start,
        events (z.wall actual (Cut.localG A W)) Q FH.Graph.empty I⟩ - outerPhi Φ z| ≤
      3*chargesT A W Q := by
  refine (torus_fee P loose hd q s.regular (based E.recut) s.indexed.closed
    (S:=shellT A W Q) Finset.subset_union_left ⟨?_,?_,?_,?_⟩).trans
    (mul_le_mul_of_nonneg_left shellT_card (by norm_num))
  · exact fun X r => s.inner_agree h (chron_so _) r
  · exact fun X o => s.outside_agree h fun y hy =>
      ⟨(o y hy).2.1,fun t ht => ⟨((o y hy).2.2 t ht).1,o.remote q.toPlace hy ht⟩⟩
  · intro X r a x t m
    have w := strict_window q r ⟨_,m⟩ _ m
    have v := r _ m
    have f : t ∈ cellTime ⌊t⌋ := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
    refine iff_of_false (fun k => a _ m (Finset.mem_union_right _ ?_)) (by simp)
    exact inner_marks E w.1 (w.time f) ⟨v.1,v.2 t f⟩ k
  · intro X o _ x t m
    have f : t ∈ cellTime ⌊t⌋ := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
    have v := (o _ m).2.2 t f
    exact outer_marks E (o _ m).2.1 v.1 v.2

#print axioms bill_before
#print axioms bill_after
end P84T
