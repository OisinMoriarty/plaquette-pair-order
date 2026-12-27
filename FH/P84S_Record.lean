/-
The wall correspondence for the sampled cubes and actual pmC records.
This discharges the admission component of Motion.Cubes.
-/
import FH.P84S_Focus
open FH.PA FH.PB FH.R6 Classical
noncomputable section
namespace FH.P84S
variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {p p' : Input n} {x : Pl n} {S : Finset (RC n n)}

def cutWords (Q : Box) (ω : Hs n) (x : Pl n) := (vl ω x Q.t0,vm ω x Q.t1)

theorem ext_cuts (i : Interior n Q) (p : Input n) (hx : inS Q x) :
    ((ext Q p).1 x,(ext Q p).2.1 x) = cutWords Q p.1.1 x := by
  simp only [ext,extC,cutWords,hx,if_true,i.cut0,i.cut1]

namespace Motion.CR
variable (c : m.CR n Q Q')
include c

theorem endpoints_lo (e : m.t.rev = false) :
    Q'.t0 = m.t.real Q.t0 ∧ Q'.t1 = m.t.real Q.t1 := by
  rw [c.box]; exact m.endpoints_same Q e
theorem endpoints_hi (e : m.t.rev = true) :
    Q'.t0 = m.t.real Q.t1 ∧ Q'.t1 = m.t.real Q.t0 := by
  rw [c.box]; exact m.endpoints_swap Q e

theorem cut_words {ω ω' : Hs n} (k : m.Match S ω ω')
    (hs : cls' Q ⊆ S) (hx : inS Q x) :
    cutWords Q' ω' (m.pl x) = m.pair (cutWords Q ω x) := by
  have h := c.interior.bounds.1.le
  have a := c.patch hs k hx (t:=Q.t0) ⟨le_rfl,h⟩
  have b := c.patch hs k hx (t:=Q.t1) ⟨h,le_rfl⟩
  cases et : m.t.rev
  · obtain ⟨u,v⟩ := c.endpoints_lo et
    simp only [cutWords,u,v,pair,et,Bool.false_eq_true,if_false,(a.same et).2,(b.same et).1]
  · obtain ⟨u,v⟩ := c.endpoints_hi et
    simp only [cutWords,u,v,pair,et,if_true,(b.exchange et).2,(a.exchange et).1]

theorem wall_words (k : m.Match S p.1.1 p'.1.1) (hs : cls' Q ⊆ S) (z : Site) :
    ((rcB Q' (ext Q' p')).wlo (m.site z),(rcB Q' (ext Q' p')).whi (m.site z)) =
    m.pair ((rcB Q (ext Q p)).wlo z,(rcB Q (ext Q p)).whi z) := by
  simp only [rcB,recT,c.site_mem,← m.pl_tp]
  by_cases hz : z ∈ Q.sites
  · have hx : inS Q (tp n z) := (inS_iff Q _).mpr ⟨z,hz,rfl⟩
    simp only [hz,if_true]
    rw [ext_cuts c.interior _ hx,ext_cuts c.interior' _ ((c.base _).mpr hx)]
    exact c.cut_words k hs hx
  · simp [hz,pair]

theorem record (k : m.Match S p.1.1 p'.1.1) (hs : cls' Q ⊆ S) :
    m.Walls (rcB Q (ext Q p)) (rcB Q' (ext Q' p')) :=
  ⟨c.wall_words k hs,wall_halves _ _,c.acts_perm k hs⟩

theorem admission {P : Params} (k : m.HR (cls' Q) p p') :
    admitted P Q p ↔ admitted P Q' p' := by
  have e := c.record (p:=p) (p':=p') k.hist (Finset.Subset.refl _)
  have w := e.admitted_iff (Q:=Q) (P:=P) (H:=FHG.Hof 0)
  rw [← c.box] at w
  exact w

end Motion.CR
end FH.P84S
#print axioms FH.P84S.Motion.CR.cut_words
#print axioms FH.P84S.Motion.CR.record
#print axioms FH.P84S.Motion.CR.admission
