/-
The word of the merged history: the old word outside the box and up to its
lower face and from its upper face on, the interior word in between.
-/
import FH.Clip_Fit
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RiskH.Clip
open Classical
open FH.HX.Cu
variable {Q : Box} {lam : Record} {h : History} {l : List Timed}
  {x : Site} {t : ℝ} {v : Word}

/-- the inner list replaces the actions of h in the box -/
def paste (Q : Box) (h : History) (l : List Timed) : History :=
  ⟨h.w,chron ((outer Q h).acts ++ l)⟩

theorem paste_mem {b : Timed} : b ∈ (paste Q h l).acts ↔
    (∃ a ∈ h.acts, strip Q a = b) ∨ b ∈ l := by
  refine (FH.R4.chron_perm _).mem_iff.trans (List.mem_append.trans (or_congr_left ?_))
  exact List.mem_map

variable (f : Fit Q lam h) (u : InBox Q l) (hv : run (chron l) lam.wlo = some v)
  (hend : ∀ x ∈ Q.sites, v x = lam.whi x)
include f u hv hend

theorem paste_read : ch ((alx x (paste Q h l).acts).filter fun q => decide (q.1 ≤ t)) (h.w x) =
    some (wordAt (paste Q h l).w (paste Q h l).acts t x) := by
  obtain ⟨w,hw⟩ := f.legal
  exact word_ch (chron_so _) (restore f hw u hv hend) t x

theorem old_read : ch ((alx x h.acts).filter fun q => decide (q.1 ≤ t)) (h.w x) =
    some (wordAt h.w h.acts t x) := by
  obtain ⟨w,hw⟩ := f.legal
  exact word_ch f.sorted hw t x

theorem word_off (hx : x ∉ Q.sites) :
    wordAt (paste Q h l).w (paste Q h l).acts t x = wordAt h.w h.acts t x := by
  have a := paste_read f u hv hend (x:=x) (t:=t)
  have b := old_read f u hv hend (x:=x) (t:=t)
  rw [show alx x (paste Q h l).acts = alx x h.acts from off u f.sorted hx] at a
  exact Option.some.inj (a.symm.trans b)

theorem word_low (hx : x ∈ Q.sites) (ht : t ≤ Q.t0) :
    wordAt (paste Q h l).w (paste Q h l).acts t x = wordAt h.w h.acts t x := by
  have a := paste_read f u hv hend (x:=x) (t:=t)
  have b := old_read f u hv hend (x:=x) (t:=t)
  have hh : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  rw [show alx x (paste Q h l).acts = _ from inside u f.sorted hx,List.filter_append,List.filter_append] at a
  have e1 : (early Q (alx x h.acts)).filter (fun q => decide (q.1 ≤ t)) =
      (alx x h.acts).filter fun q => decide (q.1 ≤ t) := by
    unfold early
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases q : p.1 ≤ t
    · simp [q,q.trans ht]
    · simp [q]
  have e2 : (alx x (chron l)).filter (fun q => decide (q.1 ≤ t)) = [] :=
    List.filter_eq_nil_iff.2 fun p hp q =>
      (local_in u x p hp).1.not_ge ((of_decide_eq_true q).trans ht)
  have e3 : (late Q (alx x h.acts)).filter (fun q => decide (q.1 ≤ t)) = [] :=
    List.filter_eq_nil_iff.2 fun p hp q =>
      (hh.trans (of_decide_eq_true (List.mem_filter.1 hp).2)).not_ge ((of_decide_eq_true q).trans ht)
  rw [e1,e2,e3,List.append_nil,List.append_nil] at a
  exact Option.some.inj (a.symm.trans b)

theorem start (hx : x ∈ Q.sites) : ch (early Q (alx x h.acts)) (h.w x) = some (lam.wlo x) := by
  rw [← f.lo x hx]
  exact old_read f u hv hend (x:=x) (t:=Q.t0)

theorem word_mid (hx : x ∈ Q.sites) (h0 : Q.t0 ≤ t) (h1 : t ≤ Q.t1) :
    wordAt (paste Q h l).w (paste Q h l).acts t x = wordAt lam.wlo (chron l) t x := by
  have a := paste_read f u hv hend (x:=x) (t:=t)
  rw [show alx x (paste Q h l).acts = _ from inside u f.sorted hx,List.filter_append,List.filter_append] at a
  have e1 : (early Q (alx x h.acts)).filter (fun q => decide (q.1 ≤ t)) = early Q (alx x h.acts) :=
    List.filter_eq_self.2 fun p hp => decide_eq_true
      ((of_decide_eq_true (List.mem_filter.1 hp).2 : p.1 ≤ Q.t0).trans h0)
  have e3 : (late Q (alx x h.acts)).filter (fun q => decide (q.1 ≤ t)) = [] :=
    List.filter_eq_nil_iff.2 fun p hp q =>
      (of_decide_eq_true (List.mem_filter.1 hp).2 : Q.t1 < p.1).not_ge ((of_decide_eq_true q).trans h1)
  rw [e1,e3,List.append_nil,ch_append,start f u hv hend hx,Option.bind_some,
    word_ch (chron_so l) hv t x] at a
  exact (Option.some.inj a).symm

theorem word_high (hx : x ∈ Q.sites) (h1 : Q.t1 ≤ t) :
    wordAt (paste Q h l).w (paste Q h l).acts t x = wordAt h.w h.acts t x := by
  have a := paste_read f u hv hend (x:=x) (t:=t)
  have b := old_read f u hv hend (x:=x) (t:=t)
  have c := old_read f u hv hend (x:=x) (t:=Q.t1)
  have hh : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  rw [f.hi x hx] at c
  rw [show alx x (paste Q h l).acts = _ from inside u f.sorted hx,List.filter_append,List.filter_append] at a
  have e1 : (early Q (alx x h.acts)).filter (fun q => decide (q.1 ≤ t)) = early Q (alx x h.acts) :=
    List.filter_eq_self.2 fun p hp => decide_eq_true
      ((of_decide_eq_true (List.mem_filter.1 hp).2 : p.1 ≤ Q.t0).trans (hh.le.trans h1))
  have e2 : (alx x (chron l)).filter (fun q => decide (q.1 ≤ t)) = alx x (chron l) :=
    List.filter_eq_self.2 fun p hp => decide_eq_true ((local_in u x p hp).2.le.trans h1)
  have mid : ch (alx x (chron l)) (lam.wlo x) = some (lam.whi x) :=
    ((run_ch _ _ _).mp hv x).trans (congrArg some (hend x hx))
  rw [e1,e2,ch_append,ch_append,start f u hv hend hx,Option.bind_some,mid,Option.bind_some] at a
  rw [split_at Prod.fst ((alx_sorted f.sorted x).filter _) Q.t1,ch_append] at b
  have e4 : ((alx x h.acts).filter fun q => decide (q.1 ≤ t)).filter (fun q => decide (q.1 ≤ Q.t1)) =
      (alx x h.acts).filter fun q => decide (q.1 ≤ Q.t1) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases q : p.1 ≤ Q.t1
    · simp [q,q.trans h1]
    · simp [q]
  have e5 : ((alx x h.acts).filter fun q => decide (q.1 ≤ t)).filter (fun q => decide (Q.t1 < q.1)) =
      (late Q (alx x h.acts)).filter fun q => decide (q.1 ≤ t) := by
    unfold late
    rw [List.filter_filter,List.filter_filter]
    exact List.filter_congr fun p _ => Bool.and_comm _ _
  rw [e4,e5,c,Option.bind_some] at b
  exact Option.some.inj (a.symm.trans b)

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.word_high
#print axioms FH.RiskH.Clip.word_mid
#print axioms FH.RiskH.Clip.word_low
#print axioms FH.RiskH.Clip.word_off
