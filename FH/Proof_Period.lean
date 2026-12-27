/-
Split local lifted trajectories into their maximal pieces between period seams.
-/
import FH.Proof_Clock
import FH.Proof_Segment
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

open FH.R4 (En chain TV Srt)
variable {ω : Hs d} {z : Pl d} {l : List En} {u v s t k : ℝ} {q : En}

def shift (Q : Box) (J : ℕ) : ℝ := Q.t0 - md J Q.t0
def cut (Q : Box) (J : ℕ) : ℝ := J + shift Q J
def before (s : ℝ) (l : List En) := l.filter fun a => decide (a.1 ≤ s)
def after (s : ℝ) (l : List En) := l.filter fun a => decide (s < a.1)
abbrev Period (Q : Box) (J : ℕ) (ω : Hs d) (z : Pl d) (l : List En) :=
  Tracks ω z (inT Q J) (liftClock Q J) l

theorem split (h : Srt l) (s : ℝ) : l = before s l ++ after s l :=
  FH.HX.Cu.split_at (α:=En) Prod.fst (h.imp fun h => h.le) s

omit [NeZero J] in
theorem seg_part (hc : Can J ω) (hl : Period Q J ω z l)
    (p : ℝ → Bool)
    (hp : ∀ t : ℝ, 0 < t → t < J → (inT Q J t ∧ p (liftClock Q J t) ↔ u < t ∧ t < v))
    (he : ∀ t : ℝ, 0 < t → t < J → u < t → t < v → liftClock Q J t = t+k) :
    Seg ω z u v k (l.filter fun q => p q.1) := by
  refine ⟨hl.sort.filter _,fun q hq => ?_,fun i hi ha => ?_⟩
  · obtain ⟨hm,hp'⟩ := List.mem_filter.mp hq
    obtain ⟨i,hi,ha,hq,hb,hd⟩ := hl.forward q hm
    rw [hq] at hp'
    have a := hc.tm i
    have b := (hp _ a.1 a.2).mp ⟨hi,hp'⟩
    exact ⟨i,b,ha,hq.trans (he _ a.1 a.2 b.1 b.2),hb,hd⟩
  · have a := hc.tm i
    have b := (hp _ a.1 a.2).mpr hi
    obtain ⟨q,hq,heq⟩ := hl.back i b.1 ha
    exact ⟨q,List.mem_filter.mpr ⟨hq,heq.symm ▸ b.2⟩,heq.trans (he _ a.1 a.2 hi.1 hi.2)⟩

omit [NeZero J] in
theorem first_clock (h : md J Q.t0 < t) : liftClock Q J t = t + shift Q J := by
  simp [liftClock,shift,FH.DT.rr,h]
omit [NeZero J] in
theorem second_clock (h : t ≤ md J Q.t0) : liftClock Q J t = t + cut Q J := by
  simp only [liftClock,cut,shift,FH.DT.rr,if_neg h.not_gt,add_assoc]

theorem straight_iff (hlen : Q.len < J) (hn : ¬ inT Q J 0) (h0 : 0 < t) (h1 : t < J) :
    inT Q J t ↔ md J Q.t0 < t ∧ t < mdR J Q.t1 := by
  rw [inT_iff Q hlen h0 h1,if_neg hn]
theorem across_iff (hlen : Q.len < J) (hs : inT Q J 0) (h0 : 0 < t) (h1 : t < J) :
    inT Q J t ↔ md J Q.t0 < t ∨ t < mdR J Q.t1 := by
  rw [inT_iff Q hlen h0 h1,if_pos hs]
theorem straight_lt (hlen : Q.len < J) (hn : ¬ inT Q J 0) : md J Q.t0 < mdR J Q.t1 := by
  rcases arc Q hlen with ⟨h,_⟩|⟨_,h⟩
  · linarith [Q.hlen]
  · exact False.elim (hn h)
theorem across_lt (hlen : Q.len < J) (hs : inT Q J 0) : mdR J Q.t1 < md J Q.t0 := by
  rcases arc Q hlen with ⟨_,h⟩|⟨h,_⟩
  · exact False.elim (h hs)
  · linarith

theorem seg_straight (hc : Can J ω) (hl : Period Q J ω z l)
    (hlen : Q.len < J) (hn : ¬ inT Q J 0) :
    Seg ω z (md J Q.t0) (mdR J Q.t1) (shift Q J) l := by
  have h := seg_part (u:=md J Q.t0) (v:=mdR J Q.t1) (k:=shift Q J) hc hl (fun _ => true)
    (fun _ h0 h1 => by simpa using straight_iff hlen hn h0 h1)
    (fun _ _ _ h _ => first_clock h)
  simpa using h

theorem seg_across (hc : Can J ω) (hl : Period Q J ω z l)
    (hlen : Q.len < J) (hs : inT Q J 0) :
    Seg ω z (md J Q.t0) J (shift Q J) (before (cut Q J) l) ∧
    Seg ω z 0 (mdR J Q.t1) (cut Q J) (after (cut Q J) l) := by
  have ha := across_lt hlen hs
  constructor
  · apply seg_part hc hl (fun u => decide (u ≤ cut Q J))
    · intro t h0 h1
      rw [across_iff hlen hs h0 h1,decide_eq_true_eq]
      by_cases h : md J Q.t0 < t
      · rw [first_clock h]
        exact iff_of_true ⟨.inl h,add_le_add_right h1.le _⟩ ⟨h,h1⟩
      · rw [second_clock (le_of_not_gt h)]
        simp [h,h0.not_ge]
    · exact fun _ _ _ h _ => first_clock h
  · apply seg_part hc hl (fun u => decide (cut Q J < u))
    · intro t h0 h1
      rw [across_iff hlen hs h0 h1,decide_eq_true_eq]
      by_cases h : md J Q.t0 < t
      · rw [first_clock h]
        simp [cut,h,h1.not_gt,(ha.trans h).not_gt]
      · rw [second_clock (le_of_not_gt h)]
        simp [h,h0]
    · exact fun _ _ _ _ h => second_clock (h.trans ha).le

omit [NeZero J] in
theorem vm_end (hc : Can J ω) (z : Pl d) : vm ω z J = vl ω z J := by
  by_cases hs : ∃ i, ω.2 i < J ∧ At ω z i
  · obtain ⟨i,p1,p2,p3⟩ := last_ex (· < (J:ℝ)) hs
    rw [vm_last p1 p2 p3,vl_last p1.le p2 fun j _ hj => p3 j (hc.tm j).2 hj]
  · push_neg at hs
    rw [vm_none hs,vl_none fun j _ => hs j (hc.tm j).2]
omit [NeZero J] in
theorem vl_start (hc : Can J ω) (z : Pl d) : vl ω z 0 = ω.1.2.1 z :=
  vl_none fun j hj => absurd (hc.tm j).1 (not_lt.2 hj)

theorem ok_straight (hc : Can J ω) (hlen : Q.len < J) (hn : ¬ inT Q J 0) :
    Checked ω z (inT Q J) ↔ SegOk ω z (md J Q.t0) (mdR J Q.t1) := by
  unfold SegOk Checked
  exact forall_congr' fun i => by rw [straight_iff hlen hn (hc.tm i).1 (hc.tm i).2]
theorem ok_across (hc : Can J ω) (hlen : Q.len < J) (hs : inT Q J 0) :
    Checked ω z (inT Q J) ↔ SegOk ω z (md J Q.t0) J ∧ SegOk ω z 0 (mdR J Q.t1) := by
  have eq i := across_iff hlen hs (hc.tm i).1 (hc.tm i).2
  constructor
  · exact fun h => ⟨fun i hi => h i ((eq i).mpr (.inl hi.1)),
      fun i hi => h i ((eq i).mpr (.inr hi.2))⟩
  · rintro ⟨h₁,h₂⟩ i hi
    exact ((eq i).mp hi).elim (fun h => h₁ i ⟨h,(hc.tm i).2⟩) (fun h => h₂ i ⟨(hc.tm i).1,h⟩)

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.seg_straight
#print axioms FH.RiskH.Bridge.seg_across
