/-
Interior labels under a motion. No cube of the comparison meets the
seam, so its label words are trivial. Time reversal also reverses the
order of the labels. The glued lists correspond event by event at
every point where the two exterior histories do.
-/
import FH.P84S_Record
open FH.PA FH.PB FH.R6 MeasureTheory Classical
noncomputable section
namespace FH.P84S
variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {p p' : Input n} {S : Finset (RC n n)} {G G' : Finset (MkB n n)}

namespace Motion
def turnFin (m : Motion) (k : ℕ) (i : Fin k) : Fin k := if m.t.rev then i.rev else i
@[simp] theorem turnFin_twice (k : ℕ) (i : Fin k) : m.turnFin k (m.turnFin k i) = i := by
  unfold turnFin; split <;> simp

def turnEquiv (m : Motion) (k : ℕ) : Equiv.Perm (Fin k) :=
  ⟨m.turnFin k,m.turnFin k,fun _ => turnFin_twice _ _,fun _ => turnFin_twice _ _⟩

def turnClock (m : Motion) {k : ℕ} (t : Fin k → ℝ) (i : Fin k) : ℝ :=
  m.t.real (t (m.turnFin k i))
@[simp] theorem turnClock_twice {k : ℕ} (t : Fin k → ℝ) :
    m.turnClock (m.turnClock t) = t := by
  funext i; simp [turnClock]

theorem turnClock_mono {k : ℕ} {t : Fin k → ℝ} (h : StrictMono t) :
    StrictMono (m.turnClock t) := by
  intro i j hij
  unfold turnClock turnFin
  cases e : m.t with
  | keep => simpa [Sign.rev,Sign.real] using h hij
  | turn c =>
    simp only [Sign.rev,if_true,Sign.real]
    exact sub_lt_sub_left (h (Fin.rev_lt_rev.mpr hij)) _

structure Gluing (m : Motion) (Q Q' : Box) (S : Finset (RC n n)) (p p' : Input n)
    (G G' : Finset (MkB n n)) : Prop where
  c : m.CR n Q Q'
  hs : cls' Q ⊆ S
  k : m.HR S p p'
  g : m.Marks G G'
  d : ∀ z ∈ G, 0 < dep Q z.cell

theorem Gluing.symm (h : m.Gluing Q Q' S p p' G G') :
    m.Gluing Q' Q (S.image m.rc) p' p G' G := by
  refine ⟨h.c.symm,?_,h.k.symm,h.g.symm,?_⟩
  · rw [h.c.cc]; exact Finset.image_subset_image h.hs
  · rw [h.c.box]; exact m.marks_deep Q h.g h.d

namespace CR
variable (c : m.CR n Q Q')
include c

def label (l : Lin Q n n) : Lin Q' n n :=
  ⟨⟨l.1.1,fun _ => .e,fun i => m.ev (l.1.2.2 (m.turnFin _ i))⟩,fun _ _ => rfl,by
    intro i u hu
    have h := l.2.2 (m.turnFin _ i) (m.unit u) (by
      simpa only [ac,ev_ev] using (m.mem_uo (a:=Sum.inl (m.ev (l.1.2.2 (m.turnFin _ i)))) (u:=u)).mpr hu)
    have e := (c.base (m.unit u).1).mpr h
    simpa only [unit,pl_pl] using e⟩

theorem label_twice (l : Lin Q n n) : c.symm.label (c.label l) = l := by
  apply Subtype.ext
  obtain ⟨⟨k,w,f⟩,hw,hf⟩ := l
  have e : w = fun _ => .e := funext fun x => hw x fun h => c.interior.no_seam h.2
  subst w
  simp [label]

def labels : Lin Q n n ≃ Lin Q' n n :=
  ⟨c.label,c.symm.label,c.label_twice,c.symm.label_twice⟩

theorem clocks {k : ℕ} {t : Fin k → ℝ} (ht : t ∈ Ti Q n k) : m.turnClock t ∈ Ti Q' n k := by
  have b : ∀ i, t i ∈ Set.Ioo Q.t0 Q.t1 := fun i =>
    (c.interior.clock (ht.1.1 i).1.le (ht.1.1 i).2.le).mp (ht.2 i)
  have b' : ∀ i, m.turnClock t i ∈ Set.Ioo Q'.t0 Q'.t1 := fun i => (c.slots _).mpr (b _)
  have g : ∀ i, 0 < m.turnClock t i ∧ m.turnClock t i < n := fun i =>
    c.interior'.local_time (Set.Ioo_subset_Icc_self (b' i))
  exact ⟨⟨g,turnClock_mono ht.1.2⟩,fun i => (c.interior'.clock (g i).1.le (g i).2.le).mpr (b' i)⟩

theorem inner_perm (l : Lin Q n n) (t : Fin l.1.1 → ℝ) (g : m.Marks G G') :
    (Il G' (c.label l) (m.turnClock t)).Perm ((Il G l t).map m.actP) := by
  unfold Il
  rw [List.map_append]
  refine List.Perm.append ?_ g.perm.symm
  change (List.ofFn ((fun i => m.actP (t i,Sum.inl (l.1.2.2 i))) ∘ m.turnEquiv l.1.1)).Perm _
  refine (Equiv.Perm.ofFn_comp_perm _ _).trans ?_
  rw [List.map_ofFn]
  exact List.Perm.refl _

theorem inner_mem (l : Lin Q n n) (t : Fin l.1.1 → ℝ) (g : m.Marks G G') (r : ℝ × Ac n) :
    m.actP r ∈ Il G' (c.label l) (m.turnClock t) ↔ r ∈ Il G l t := by
  rw [(c.inner_perm l t g).mem_iff]
  exact ⟨fun h => by obtain ⟨u,hu,e⟩ := List.mem_map.mp h; exact m.actP_inj e ▸ hu,
    fun h => List.mem_map_of_mem h⟩
end CR

abbrev Gluing.host (_h : m.Gluing Q Q' S p p' G G') (l : Lin Q n n) (t : Fin l.1.1 → ℝ) : Hs n :=
  glu Q G (ext Q p) l t
abbrev Gluing.image (h : m.Gluing Q Q' S p p' G G') (l : Lin Q n n) (t : Fin l.1.1 → ℝ) : Hs n :=
  glu Q' G' (ext Q' p') (h.c.label l) (m.turnClock t)

namespace Gluing
variable (h : m.Gluing Q Q' S p p' G G') {l : Lin Q n n} {t : Fin l.1.1 → ℝ}
include h

theorem inner (ht : t ∈ Ti Q n l.1.1) {r : ℝ × Ac n} (hr : r ∈ Il G l t) : inA Q n r :=
  Il_in h.d l ht.2 hr

theorem inner_slot (ht : t ∈ Ti Q n l.1.1) {r : ℝ × Ac n} (hr : r ∈ Il G l t)
    (b : 0 < r.1 ∧ r.1 < n) : r.1 ∈ Set.Ioo Q.t0 Q.t1 :=
  (h.c.interior.clock b.1.le b.2.le).mp (h.inner ht hr).1

theorem events {x : Pl n} {s : ℝ} (e : m.Patch x s p.1.1 p'.1.1) {a : Ac n}
    (ha : (tu a x).isSome = true) :
    (s,a) ∈ acs (h.host l t) ↔ m.actP (s,a) ∈ acs (h.image l t) := by
  unfold host image
  rw [mem_glu,mem_glu,ext_membership,ext_membership,e.events a ha,h.c.act,h.c.inner_mem l t h.g]

theorem can (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t)) : Can n (h.image l t) := by
  let γ : HB n n := ⟨_,hc⟩
  have R' := Rok_ext Q' p'.1 p'.2
  let e' : HB n n := ⟨(ext Q' p').2.2.1,R'.can⟩
  have ht' := h.c.clocks ht
  have back : ∀ r ∈ Il G' (h.c.label l) (m.turnClock t), m.actP r ∈ Il G l t := by
    intro r hr
    rw [← h.c.inner_mem l t h.g,m.actP_actP]; exact hr
  have inG : ∀ r ∈ Il G l t, r ∈ acs γ.1 := fun r hr => mem_glu.mpr (.inr hr)
  have slot' : ∀ r ∈ Il G' (h.c.label l) (m.turnClock t), r.1 ∈ Set.Ioo Q'.t0 Q'.t1 := by
    intro r hr
    have hb := back r hr
    have a := h.inner_slot ht hb (act_time (ω:=γ) (t:=(m.actP r).1) (a:=(m.actP r).2) (inG _ hb))
    have b := (h.c.slots _).mpr a
    simpa only [actP,Sign.real_real] using b
  have cross : ∀ a ∈ acs (ext Q' p').2.2.1, ∀ b ∈ Il G' (h.c.label l) (m.turnClock t),
      a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := by
    intro a ha b hb hab u hu v hv huv
    have ia := h.symm.inner ht' hb
    have ra : relevant Q' a := ⟨hab ▸ slot' b hb,u,hu,huv ▸ ia.2 v hv⟩
    have fa : a ∈ focus Q' p' := List.mem_filter.mpr ⟨ha,decide_eq_true ra⟩
    have fb := h.symm.c.focus_map h.symm.k.hist h.symm.hs fa
    have ga : m.actP a ∈ acs γ.1 := mem_glu.mpr (.inl (List.mem_filter.mp fb).1)
    have gb := inG _ (back b hb)
    have eq : m.ac a.2 = m.ac b.2 := by
      refine same_act (ω:=γ) (s:=m.t.real a.1) (u:=m.unit u) (v:=m.unit v) ga ?_
        (m.mem_uo.mpr hu) (m.mem_uo.mpr hv) (congrArg m.pl huv)
      rw [hab]; exact gb
    have eab : a = b := Prod.ext hab (by simpa only [ac_ac] using congrArg m.ac eq)
    exact R'.out a ha (eab ▸ ia)
  unfold image glu
  rw [List.append_assoc]
  change Can n (mkH _ (FH.PB.skt (acs (ext Q' p').2.2.1 ++ Il G' (h.c.label l) (m.turnClock t))))
  have ndI : (Il G' (h.c.label l) (m.turnClock t)).Nodup := by
    rw [(h.c.inner_perm l t h.g).nodup_iff]
    refine List.Nodup.map m.actP_inj ?_
    have := (acs_glu Q G (ext Q p) l t).nodup_iff.1 (acs_nodup hc)
    rw [List.append_assoc] at this; exact (List.nodup_append.1 this).2.1
  refine can_mk ?_ (fun a ha => ?_) (fun a ha => ?_) fun a ha b hb hab => ?_
  · exact List.nodup_append.2 ⟨acs_nodup R'.can,ndI,fun a ha b hb e =>
      R'.out a ha (e ▸ h.symm.inner ht' hb)⟩
  · rcases List.mem_append.1 ha with q | q
    · exact act_time (ω:=e') (t:=a.1) (a:=a.2) q
    · exact h.c.interior'.local_time (Set.Ioo_subset_Icc_self (slot' a q))
  · rcases List.mem_append.1 ha with q | q
    · exact act_good (ω:=e') (t:=a.1) (a:=a.2) q
    · have := m.ac_gd (act_good (ω:=γ) (t:=(m.actP a).1) (a:=(m.actP a).2) (inG _ (back a q)))
      simpa only [actP,ac_ac] using this
  · intro e u hu v hv huv
    rcases List.mem_append.1 ha with q | q <;> rcases List.mem_append.1 hb with r | r
    · exact hab (Prod.ext e (same_act (ω:=e') (s:=a.1) (a:=a.2) (b:=b.2) q (by rw [e]; exact r) hu hv huv))
    · exact cross a q b r e u hu v hv huv
    · exact cross b r a q e.symm v hv u hu huv.symm
    · have gb := inG _ (back b r)
      have eq := same_act (ω:=γ) (s:=m.t.real a.1) (a:=m.ac a.2) (b:=m.ac b.2)
        (inG _ (back a q)) (by rw [e]; exact gb) (m.mem_uo.mpr hu) (m.mem_uo.mpr hv)
        (congrArg m.pl huv)
      exact hab (Prod.ext e (by simpa only [ac_ac] using congrArg m.ac eq))
end Gluing
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.CR.inner_perm
#print axioms FH.P84S.Motion.Gluing.events
#print axioms FH.P84S.Motion.Gluing.can
