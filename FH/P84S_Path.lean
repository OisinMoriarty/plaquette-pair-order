/-
Reversal and exact cuts of a RevSafe history. No restriction on the
number of units in one event. The postcondition keeps a site-specific
hypothesis when an event touches one site more than once.
-/
import FH.P84S_Outer
import FH.R4_Refl5
noncomputable section
namespace FH.P84S

variable {h : History}

theorem strict_chron (hs : RevSafe h) :
    (chron h.acts).Pairwise fun a b => a.t < b.t :=
  ((Fin.chron_sorted h.acts).and ((Fin.chron_perm _).symm.pairwise hs.ne
    fun p => p.symm)).imp fun ⟨a,b⟩ => lt_of_le_of_ne a b

theorem back_chron (hs : RevSafe h) :
    chron h.grev.acts = ((chron h.acts).map R3.tflip).reverse := by
  apply R3.chron_eq
  · exact (List.reverse_perm _).trans ((Fin.chron_perm _).map R3.tflip)
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact (strict_chron hs).imp fun h => neg_lt_neg h

theorem run_grev (hs : RevSafe h) :
    run (chron h.grev.acts) h.grev.w = some h.w := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs.run
  have eq : h.grev.w = v := by simp [History.grev,hv]
  rw [back_chron hs,eq]
  exact R3.run_flip _ _ _ hv

theorem safe_grev (hs : RevSafe h) : RevSafe h.grev := by
  refine ⟨by rw [run_grev hs]; rfl, ?_, ?_⟩
  · exact List.pairwise_map.mpr (hs.ne.imp fun hn h => hn (neg_injective h))
  · intro a ha j e
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    change -b.t = j at e
    exact hs.int _ hb (-j) (by push_cast; linarith)

@[simp] lemma unflip (u : Unit1) : u.gtr.gtr = u := rfl
theorem grev_grev (hs : RevSafe h) : h.grev.grev = h := by
  have e : h.grev.grev.w = h.w := by
    change (run (chron h.grev.acts) h.grev.w).getD _ = _
    rw [run_grev hs]; rfl
  have e' : h.grev.grev.acts = h.acts := by
    simp [History.grev,List.map_map,Function.comp_def,List.map_reverse]
  exact congrArg₂ History.mk e e'

@[simp] theorem grefl_grefl (b : Bool) (h : History) : (h.grefl b).grefl b = h := by
  cases b <;> simp [History.grefl, FHG.reflSite, Function.comp_def]

theorem Dir.back_safe {r : Dir} (hs : r.safe h) : r.safe (r.hist h) := by
  cases r with
  | time => exact safe_grev hs
  | axis b => trivial

theorem Dir.back_hist {r : Dir} (hs : r.safe h) : r.hist (r.hist h) = h := by
  cases r with
  | time => exact grev_grev hs
  | axis b => exact grefl_grefl b h

theorem safe_shift (hs : RevSafe h) (x : Site) (j : ℤ) : RevSafe (h.shift x j) := by
  refine ⟨?_,?_,?_⟩
  · change (run (chron (h.acts.map (PB.tsh x j))) (fun p => h.w (p.1-x.1,p.2-x.2))).isSome = _
    rw [PB.chron_shift,PB.run_shift,Option.isSome_map]
    exact hs.run
  · change (h.acts.map (PB.tsh x j)).Pairwise _
    rw [List.pairwise_map]
    exact hs.ne.imp fun h e => h (add_right_cancel e)
  · intro a ha k e
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    change b.t + j = k at e
    exact hs.int _ hb (k-j) (by push_cast; linarith)

/-- Off the event at the specified site, the words agree exactly. -/
theorem word_grev (hs : RevSafe h) {x : Site} {s : ℝ}
    (hx : ∀ a ∈ h.acts, a.t = s → ∀ u ∈ a.us, u.x ≠ x) :
    wordAt h.grev.w h.grev.acts (-s) x = wordAt h.w h.acts s x :=
  R3.wordAt_trev hs hx

theorem word_grefl (b : Bool) (h : History) (s : ℝ) (x : Site) :
    wordAt (h.grefl b).w (h.grefl b).acts s (FHG.reflSite b x) = wordAt h.w h.acts s x := by
  simpa only [R4.hm_rf,Int.cast_zero,add_zero] using R3.wordAt_map (R4.rf b) 0 h s x

namespace Cut

def pre (h : History) (t : ℝ) : List Timed :=
  (chron h.acts).filter fun a => decide (a.t ≤ t)

lemma split (l : List Timed) (hl : l.Pairwise fun a b => a.t < b.t) (t : ℝ) :
    l = (l.filter fun a => decide (a.t ≤ t)) ++ (l.filter fun a => !decide (a.t ≤ t)) := by
  let p : Timed → Bool := fun a => decide (a.t ≤ t)
  have hp := List.filter_append_perm p l
  refine (R3.chron_eq (List.Perm.refl _) hl).symm.trans ?_
  apply R3.chron_eq hp
  exact List.pairwise_append.mpr ⟨hl.sublist List.filter_sublist,
    hl.sublist List.filter_sublist, fun a ha b hb =>
      (of_decide_eq_true (List.mem_filter.mp ha).2 : a.t ≤ t).trans_lt
        (by simpa [p] using (List.mem_filter.mp hb).2)⟩

theorem through (hs : RevSafe h) (t : ℝ) :
    run (pre h t) h.w = some (wordAt h.w h.acts t) := by
  have e : chron (h.acts.filter fun a => decide (a.t ≤ t)) = pre h t :=
    R3.chron_eq ((Fin.chron_perm _).filter _) ((strict_chron hs).sublist List.filter_sublist)
  unfold wordAt
  rw [e]
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs.run
  rw [split _ (strict_chron hs) t, Fin.run_append] at hv
  obtain ⟨w,hw,_⟩ := Option.bind_eq_some_iff.mp hv
  unfold pre; rw [hw]; rfl

theorem const (hs : RevSafe h) {x : Site} {s t : ℝ} (hst : s ≤ t)
    (hx : ∀ a ∈ h.acts, s < a.t → a.t ≤ t → ∀ u ∈ a.us, u.x ≠ x) :
    wordAt h.w h.acts t x = wordAt h.w h.acts s x := by
  have h1 := through hs t
  have h2 := through hs s
  have hp : (pre h t).Pairwise fun a b => a.t < b.t :=
    (strict_chron hs).sublist List.filter_sublist
  have e : (pre h t).filter (fun a => decide (a.t ≤ s)) = pre h s := by
    unfold pre
    rw [List.filter_filter]
    refine List.filter_congr fun a _ => ?_
    by_cases h : a.t ≤ s
    · simp [h,h.trans hst]
    · simp [h]
  rw [split _ hp s, e, Fin.run_append, h2, Option.bind_some] at h1
  refine R3.run_off _ _ _ (fun a ha => ?_) h1
  obtain ⟨ha,hb⟩ := List.mem_filter.mp ha
  obtain ⟨hc,hd⟩ := List.mem_filter.mp ha
  exact hx _ ((Fin.chron_perm _).subset hc) (by simpa using hb) (of_decide_eq_true hd)

lemma unit_post {x : Site} {v : Letter} :
    ∀ (l : List Unit1) (w w' : Word), runUnits l w = some w' →
    (∃ u ∈ l, u.x = x) → (∀ u ∈ l, u.x = x → u.a' = v) → w' x = v
  | [], _, _, _, ⟨_,h,_⟩, _ => absurd h List.not_mem_nil
  | u :: l,w,w',hr,hm,hv => by
    rw [runUnits] at hr
    obtain ⟨b,hb,hb'⟩ := Option.bind_eq_some_iff.mp hr
    by_cases ht : ∃ u ∈ l, u.x = x
    · exact unit_post l b w' hb' ht (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    · have ho : ∀ u ∈ l, u.x ≠ x := fun u hu e => ht ⟨u,hu,e⟩
      have e : u.x = x := by
        obtain ⟨q,hq,ex⟩ := hm
        rcases List.mem_cons.mp hq with rfl | he
        · exact ex
        · exact (ho q he ex).elim
      rw [R3.runUnits_off _ _ _ ho hb']
      unfold Unit1.app at hb
      split_ifs at hb
      cases hb
      rw [← e, Function.update_self]
      exact hv u List.mem_cons_self e

theorem post (hs : RevSafe h) {x : Site} {t : ℝ} {v : Letter}
    (ha : ∃ a ∈ h.acts, a.t = t ∧ ∃ u ∈ a.us, u.x = x)
    (hv : ∀ a ∈ h.acts, a.t = t → ∀ u ∈ a.us, u.x = x → u.a' = v) :
    wordAt h.w h.acts t x = v := by
  obtain ⟨a,ha,rfl,hu⟩ := ha
  have hpre : a ∈ pre h a.t := List.mem_filter.mpr
    ⟨(Fin.chron_perm _).mem_iff.mpr ha,decide_eq_true le_rfl⟩
  obtain ⟨l,r,e⟩ := List.append_of_mem hpre
  have hp : (pre h a.t).Pairwise fun a b => a.t < b.t :=
    (strict_chron hs).sublist List.filter_sublist
  have hle : ∀ b ∈ pre h a.t, b.t ≤ a.t :=
    fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2
  have eq : r = [] := by
    rw [e] at hp hle
    have lt := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1
    exact List.eq_nil_iff_forall_not_mem.mpr fun b hb =>
      not_lt.mpr (hle b (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hb)))) (lt b hb)
  have hr := through hs a.t
  rw [e,eq,Fin.run_append] at hr
  obtain ⟨w,_,hw⟩ := Option.bind_eq_some_iff.mp hr
  rw [run] at hw
  obtain ⟨b,hb,hb'⟩ := Option.bind_eq_some_iff.mp hw
  have e' : b = wordAt h.w h.acts a.t := Option.some.inj hb'
  rw [←e']
  exact unit_post _ _ _ hb hu (hv _ ha rfl)
end Cut
end FH.P84S
#print axioms FH.P84S.run_grev
#print axioms FH.P84S.safe_grev
#print axioms FH.P84S.grev_grev
#print axioms FH.P84S.Dir.back_hist
#print axioms FH.P84S.safe_shift
#print axioms FH.P84S.word_grev
#print axioms FH.P84S.word_grefl
#print axioms FH.P84S.Cut.through
#print axioms FH.P84S.Cut.const
#print axioms FH.P84S.Cut.post
