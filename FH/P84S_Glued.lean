/-
Words of the two glued histories. Inside the base the word is read from
the lower cut, or, after a time reversal, from the upper cut by the
consistency of the original path. Outside it is the prescribed word.
-/
import FH.P84S_Label
open FH.PA FH.PB FH.R6 MeasureTheory Classical Filter Topology
noncomputable section
namespace FH.P84S
variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {p p' : Input n} {S : Finset (RC n n)} {G G' : Finset (MkB n n)}
    {l : Lin Q n n} {t : Fin l.1.1 → ℝ} {x : Pl n} {s : ℝ}

abbrev KinOf (Q : Box) (p : Input n) (ω : Hs n) := Kin Q n (ext Q p).1 (ext Q p).2.1 ω

/-- Exterior data never change under gluing. -/
theorem ext_same (i : Interior n Q) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (ht : t ∈ Ti Q n l.1.1) :
    (∀ a, ¬inA Q n a → (a ∈ acs p.1.1 ↔ a ∈ acs (glu Q G (ext Q p) l t))) ∧
    ∀ x, p.1.1.1.2.1 x = (glu Q G (ext Q p) l t).1.2.1 x := by
  constructor
  · intro a ha
    rw [mem_glu,ext_membership]
    exact ⟨fun u => .inl ⟨u,ha⟩,fun u => u.elim And.left fun v => (ha (Il_in hG l ht.2 v)).elim⟩
  · intro x
    have e : ¬seam Q n x := fun q => i.no_seam q.2
    exact ((if_neg e).trans (if_neg e) : (glu Q G (ext Q p) l t).1.2.1 x = _).symm

theorem glued_lower (i : Interior n Q) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (ht : t ∈ Ti Q n l.1.1) (hc : Can n (glu Q G (ext Q p) l t)) (x : Pl n) :
    vl p.1.1 x Q.t0 = vl (glu Q G (ext Q p) l t) x Q.t0 := by
  obtain ⟨e,w⟩ := ext_same (p:=p) i hG ht
  refine (seg_z p.1.2 hc i.t.1.le (fun s h₁ h₂ a _ => e _ fun q => ?_) (w x)).1
  have := (i.clock h₁.le (h₂.trans (i.bounds.1.trans i.t.2).le)).mp q.1
  exact h₂.not_gt this.1

theorem glued_same (i : Interior n Q) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (ht : t ∈ Ti Q n l.1.1) (hK : KinOf Q p (glu Q G (ext Q p) l t)) :
    SameE Q n p.1.1 (glu Q G (ext Q p) l t) := by
  obtain ⟨e,w⟩ := ext_same (p:=p) i hG ht
  refine ⟨e,fun x _ => w x,fun x hx => ?_⟩
  rw [(hK.2.1 x hx).2]
  exact (if_pos hx).symm

theorem glued_outside (i : Interior n Q) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (ht : t ∈ Ti Q n l.1.1) (hc : Can n (glu Q G (ext Q p) l t))
    (hK : KinOf Q p (glu Q G (ext Q p) l t)) (h0 : 0 ≤ s)
    (ho : ¬inS Q x ∨ s ≤ Q.t0 ∨ Q.t1 ≤ s) :
    ends (glu Q G (ext Q p) l t) x s = ends p.1.1 x s := by
  have h := ext_vl i.bounds.2 p.1.2 hc (glued_same i hG ht hK) (x:=x) h0 (by
    unfold Exp
    rwa [if_neg i.no_seam,i.cut0,i.cut1])
  exact Prod.ext h.2.symm h.1.symm

lemma event_at {ω : HB n n} {a : Ac n} (h : (s,a) ∈ acs ω.1) (ha : (tu a x).isSome = true) :
    ∃ i, ω.1.2 i = s ∧ ω.1.1.2.2 i = a ∧ At ω.1 x i := by
  obtain ⟨i,hi⟩ := mem_acs'.mp h
  obtain ⟨e,f⟩ := Prod.mk.inj hi
  exact ⟨i,e,f,by unfold R6.At; rwa [f]⟩

lemma first_ex {ω : Hs n} (q : ℝ → Prop) (h : ∃ i, q (ω.2 i) ∧ At ω x i) :
    ∃ i, q (ω.2 i) ∧ At ω x i ∧ ∀ j, q (ω.2 j) → At ω x j → ω.2 i ≤ ω.2 j := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => q (ω.2 i) ∧ At ω x i)
    ω.2 ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hj := (Finset.mem_filter.mp hj).2
  exact ⟨j,hj.1,hj.2,fun k h₁ h₂ => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂⟩)⟩

namespace Motion.Gluing
variable (h : m.Gluing Q Q' S p p' G G')
include h

theorem patch (hx : inS Q x) (hs : s ∈ Set.Icc Q.t0 Q.t1) : m.Patch x s p.1.1 p'.1.1 :=
  h.c.patch h.hs h.k.hist hx hs

/-- The interior path, away from all event times. -/
theorem word (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) (hx : inS Q x) (hs : s ∈ Set.Ioo Q.t0 Q.t1)
    (hn : s ∉ (acs (h.host l t)).map Prod.fst) :
    vl (h.image l t) (m.pl x) (m.t.real s) = vl (h.host l t) x s := by
  let γ : HB n n := ⟨_,hc⟩
  let γ' : HB n n := ⟨_,h.can ht hc⟩
  change vl γ'.1 _ _ = vl γ.1 _ _
  have hd : 2 ≤ n := by have := h.c.large; omega
  have ht' := h.c.clocks ht
  have I := h.c.interior
  have I' := h.c.interior'
  have ns : ∀ i, γ.1.2 i ≠ s := fun i e => hn (List.mem_map.mpr ⟨_,mem_acs'.mpr ⟨i,rfl⟩,e⟩)
  have ev : ∀ r ∈ Set.Icc Q.t0 Q.t1, ∀ a, (tu a x).isSome = true →
      ((r,a) ∈ acs γ.1 ↔ m.actP (r,a) ∈ acs γ'.1) := fun r hr a ha => h.events (h.patch hx hr) ha
  -- an event of the image inside the slot comes from the host
  have back : ∀ j, γ'.1.2 j ∈ Set.Icc Q'.t0 Q'.t1 → At γ'.1 (m.pl x) j →
      ∃ i, γ.1.2 i = m.t.real (γ'.1.2 j) ∧ At γ.1 x i := by
    intro j hj ha
    have hr : m.t.real (γ'.1.2 j) ∈ Set.Icc Q.t0 Q.t1 := by
      rw [← h.c.cuts,Sign.real_real]; exact hj
    have ha' : (tu (m.ac (γ'.1.1.2.2 j)) x).isSome = true := by
      rw [← m.at_ac,m.ac_ac]; exact ha
    have he := (ev _ hr _ ha').mpr (by
      simpa only [actP,Sign.real_real,ac_ac] using mem_acs'.mpr ⟨j,rfl⟩)
    obtain ⟨i,e,_,g⟩ := event_at (ω:=γ) he ha'
    exact ⟨i,e,g⟩
  have low : vl γ.1 x Q.t0 = vl p.1.1 x Q.t0 := (glued_lower I h.d ht hc x).symm
  have low' : vl γ'.1 (m.pl x) Q'.t0 = vl p'.1.1 (m.pl x) Q'.t0 :=
    (glued_lower I' h.symm.d ht' γ'.2 (m.pl x)).symm
  have hs' : m.t.real s ∈ Set.Ioo Q'.t0 Q'.t1 := (h.c.slots s).mpr hs
  cases et : m.t with
  | keep =>
    have er : m.t.rev = false := by rw [et]; rfl
    have e0 := h.c.endpoints_lo er
    rw [et] at back hs' e0
    simp only [Sign.real] at back hs' e0 ⊢
    by_cases he : ∃ i, (Q.t0 < γ.1.2 i ∧ γ.1.2 i ≤ s) ∧ At γ.1 x i
    · obtain ⟨i,hi,ha,hl⟩ := last_ex (fun r => Q.t0 < r ∧ r ≤ s) he
      have hi' : γ.1.2 i ∈ Set.Icc Q.t0 Q.t1 := ⟨hi.1.le,hi.2.trans hs.2.le⟩
      have hm := (ev _ hi' _ ha).mp (mem_acs'.mpr ⟨i,rfl⟩)
      have lt := act_letter hd (ω:=γ') hm (m.mem_uo.mpr (at_mem ha))
      simp only [et,Sign.real,unit,pair,Sign.rev,Bool.false_eq_true,if_false] at lt
      rw [← vl_const (ω:=γ') hi.2,lt]
      · exact (vl_last hi.2 ha fun j hj h' => by
          by_cases q : Q.t0 < γ.1.2 j
          · exact hl j ⟨q,hj⟩ h'
          · exact (can_mono hc ((not_lt.mp q).trans_lt hi.1)).le).symm
      · intro j h₁ h₂ h₃
        obtain ⟨k,hk,hk'⟩ := back j ⟨by rw [e0.1]; exact (hi.1.trans h₁).le,h₂.trans hs'.2.le⟩ h₃
        rw [← hk] at h₁ h₂
        exact h₁.not_ge (can_le hc (hl k ⟨hi.1.trans h₁,h₂⟩ hk'))
    · push_neg at he
      rw [← vl_const (ω:=γ) hs.1.le fun i a b => he i ⟨a,b⟩,low,← vl_const (ω:=γ') hs'.1.le,low']
      · have P := ((h.patch hx ⟨le_rfl,I.bounds.1.le⟩).same er).2
        rw [et] at P
        rw [e0.1]; exact P
      · intro j h₁ h₂ h₃
        obtain ⟨k,hk,hk'⟩ := back j ⟨h₁.le,h₂.trans hs'.2.le⟩ h₃
        rw [← hk] at h₁ h₂
        exact he k ⟨by rwa [e0.1] at h₁,h₂⟩ hk'
  | turn c =>
    have er : m.t.rev = true := by rw [et]; rfl
    have e0 := h.c.endpoints_hi er
    rw [et] at back hs' e0
    simp only [Sign.real] at back hs' e0 ⊢
    by_cases he : ∃ i, (s < γ.1.2 i ∧ γ.1.2 i < Q.t1) ∧ At γ.1 x i
    · obtain ⟨i,hi,ha,hl⟩ := first_ex (fun r => s < r ∧ r < Q.t1) he
      have hi' : γ.1.2 i ∈ Set.Icc Q.t0 Q.t1 := ⟨(hs.1.trans hi.1).le,hi.2.le⟩
      have hm := (ev _ hi' _ ha).mp (mem_acs'.mpr ⟨i,rfl⟩)
      have lt := act_letter hd (ω:=γ') hm (m.mem_uo.mpr (at_mem ha))
      simp only [et,Sign.real,unit,pair,Sign.rev,if_true] at lt
      rw [← vl_const (ω:=γ') (s:=c-γ.1.2 i) (t:=c-s) (by linarith [hi.1]),lt]
      · have tm := I.local_time hi'
        have hin : inT Q n (γ.1.2 i) := (I.clock tm.1.le tm.2.le).mpr ⟨hs.1.trans hi.1,hi.2⟩
        obtain ⟨w,hw⟩ := Option.isSome_iff_exists.1 ha
        have hv := hK.1 i x w hw ⟨hx,hin⟩
        have : inL γ.1 x i = w.1 := by unfold inL; rw [show tu (γ.1.1.2.2 i) x = some w from hw]; rfl
        rw [this,← hv]
        exact vm_eq_vl hi.1 fun j a b g => b.not_ge (hl j ⟨a,b.trans hi.2⟩ g)
      · intro j h₁ h₂ h₃
        obtain ⟨k,hk,hk'⟩ := back j ⟨by linarith [hi.2,e0.1],h₂.trans hs'.2.le⟩ h₃
        have ne := ns k
        have g₁ : γ.1.2 k < γ.1.2 i := by rw [hk]; linarith
        have g₂ : s < γ.1.2 k := lt_of_le_of_ne (by rw [hk]; linarith) ne.symm
        exact g₁.not_ge (hl k ⟨g₂,g₁.trans hi.2⟩ hk')
    · push_neg at he
      rw [← vl_const (ω:=γ') hs'.1.le,low']
      · have P := ((h.patch hx ⟨I.bounds.1.le,le_rfl⟩).exchange er).2
        rw [et] at P
        rw [e0.1]
        refine P.trans ?_
        have K := (hK.2.1 x hx).2
        rw [I.cut1] at K
        have w1 : (ext Q p).2.1 x = vm p.1.1 x Q.t1 := (if_pos hx).trans (by rw [I.cut1])
        rw [← w1,← K]
        exact vm_eq_vl hs.2 fun i a b => he i ⟨a,b⟩
      · intro j h₁ h₂ h₃
        obtain ⟨k,hk,hk'⟩ := back j ⟨h₁.le,h₂.trans hs'.2.le⟩ h₃
        have g₂ : s < γ.1.2 k := lt_of_le_of_ne (by rw [hk]; linarith) (ns k).symm
        exact he k ⟨g₂,by rw [hk]; linarith [e0.1]⟩ hk'

/-- Both one-sided letters in the open slot. -/
theorem inside_ends (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) (hx : inS Q x) (hs : s ∈ Set.Ioo Q.t0 Q.t1) :
    ends (h.image l t) (m.pl x) (m.t.real s) = m.pair (ends (h.host l t) x s) := by
  refine m.ends_of_near (ω:=⟨_,hc⟩) (ω':=⟨_,h.can ht hc⟩) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs,avoid_times s 0 ((acs (h.host l t)).map Prod.fst)]
    with u hu hv hne
  exact h.word ht hc hK hx hu (by simpa using hv hne)

theorem lower_cut (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hx : inS Q x) : vl (h.image l t) (m.pl x) Q'.t0 = (ext Q' p').1 (m.pl x) := by
  have hx' := (h.c.base x).mpr hx
  rw [show (ext Q' p').1 (m.pl x) = vl p'.1.1 (m.pl x) (md n Q'.t0) from if_pos hx',
    h.c.interior'.cut0]
  exact (glued_lower h.c.interior' h.symm.d (h.c.clocks ht) (h.can ht hc) _).symm

theorem upper_cut (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) (hx : inS Q x) :
    vm (h.image l t) (m.pl x) Q'.t1 = (ext Q' p').2.1 (m.pl x) := by
  have I := h.c.interior
  have hx' := (h.c.base x).mpr hx
  rw [show (ext Q' p').2.1 (m.pl x) = vm p'.1.1 (m.pl x) (mdR n Q'.t1) from if_pos hx',
    h.c.interior'.cut1]
  have near := FH.CY.before_left (h.image l t) (m.pl x) Q'.t1
  have fin := avoid_times Q'.t1 0 ((acs (h.host l t)).map fun a => m.t.real a.1)
  have slot := Ioo_mem_nhdsLT h.c.interior'.bounds.1
  have go : ∀ᶠ u in 𝓝[<] Q'.t1,
      vm (h.image l t) (m.pl x) Q'.t1 = vl (h.host l t) x (m.t.real u) := by
    filter_upwards [near,fin.filter_mono nhdsWithin_le_nhds,slot,eventually_mem_nhdsWithin]
      with u a b hu hlt
    have hr : m.t.real u ∈ Set.Ioo Q.t0 Q.t1 := by
      rw [← h.c.slots,Sign.real_real]; exact hu
    have hw := h.word ht hc hK hx hr (fun hm => by
      obtain ⟨r,hr,e⟩ := List.mem_map.mp hm
      refine b (ne_of_lt hlt) (List.mem_map.mpr ⟨r,hr,?_⟩)
      rw [e,Sign.real_real,sub_zero])
    rw [Sign.real_real] at hw
    exact a.symm.trans hw
  cases et : m.t with
  | keep =>
    have er : m.t.rev = false := by rw [et]; rfl
    have e0 := h.c.endpoints_lo er
    rw [et] at go e0
    simp only [Sign.real] at go e0
    have B := FH.CY.before_left (h.host l t) x Q'.t1
    obtain ⟨u,a,b⟩ := (go.and B).exists
    have P := ((h.patch hx ⟨I.bounds.1.le,le_rfl⟩).same er).1
    rw [et] at P
    simp only [Sign.real] at P
    have K := (hK.2.1 x hx).2
    rw [show (ext Q p).2.1 x = vm p.1.1 x (mdR n Q.t1) from if_pos hx,I.cut1] at K
    rw [a,b,e0.2,P,K]
  | turn c =>
    have er : m.t.rev = true := by rw [et]; rfl
    have e0 := h.c.endpoints_hi er
    rw [et] at go e0
    have T := (turn_left c Q'.t1).eventually (after_right ⟨_,hc⟩ x ((Sign.turn c).real Q'.t1))
    obtain ⟨u,a,b⟩ := (go.and T).exists
    have P := ((h.patch hx ⟨le_rfl,I.bounds.1.le⟩).exchange er).1
    rw [et] at P
    rw [a,b,e0.2,P,Sign.real_real]
    exact (glued_lower I h.d ht hc x).symm

theorem kin (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) : KinOf Q' p' (h.image l t) := by
  let γ : HB n n := ⟨_,hc⟩
  have hd : 2 ≤ n := by have := h.c.large; omega
  refine ⟨?_,?_,fun x hx => (h.c.interior'.no_seam hx.2).elim⟩
  · intro i y w hw hin
    obtain ⟨x,rfl⟩ : ∃ x, m.pl x = y := ⟨_,m.pl_pl y⟩
    have tm := (h.can ht hc).tm i
    have hs' := (h.c.interior'.clock tm.1.le tm.2.le).mp hin.2
    let s := m.t.real ((h.image l t).2 i)
    have es : m.t.real s = (h.image l t).2 i := Sign.real_real _ _
    have hs : s ∈ Set.Ioo Q.t0 Q.t1 := by rw [← h.c.slots,es]; exact hs'
    have hx := (h.c.base x).mp hin.1
    let a := m.ac ((h.image l t).1.2.2 i)
    have ha : (tu a x).isSome = true := by
      rw [← m.at_ac,m.ac_ac,hw]; rfl
    have hm : (s,a) ∈ acs γ.1 := (h.events (h.patch hx (Set.Ioo_subset_Icc_self hs)) ha).mpr (by
      simp only [actP,es,a,ac_ac]; exact mem_acs'.mpr ⟨i,rfl⟩)
    have hu : m.unit (m.pl x,w) ∈ uo a := m.mem_uo.mpr (tu_mem hw)
    have ex : (m.unit (m.pl x,w)).1 = x := m.pl_pl x
    obtain ⟨j,e,f,g⟩ := event_at (ω:=γ) hm ha
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.1 ha
    have sg := uo_single hd (act_good (ω:=γ) hm) (tu_mem hv) hu ex.symm
    have ins := hK.1 j x v (by rw [show (h.host l t).1.2.2 j = a from f]; exact hv)
      ⟨hx,by
        rw [show (h.host l t).2 j = s from e]
        have b := h.c.interior.local_time (Set.Ioo_subset_Icc_self hs)
        exact (h.c.interior.clock b.1.le b.2.le).mpr hs⟩
    rw [show (h.host l t).2 j = s from e] at ins
    have outs := act_letter hd (ω:=γ) hm (tu_mem hv)
    have E := h.inside_ends ht hc hK hx hs
    rw [es] at E
    have E1 := congrArg Prod.fst E
    have ev : ends (h.host l t) x s = v := Prod.ext ins outs
    rw [ev] at E1
    have : v = m.pair w := congrArg Prod.snd sg
    rw [this,pair_pair] at E1
    exact E1
  · intro y hy
    obtain ⟨x,rfl⟩ : ∃ x, m.pl x = y := ⟨_,m.pl_pl y⟩
    have hx := (h.c.base x).mp hy
    rw [h.c.interior'.cut0,h.c.interior'.cut1]
    exact ⟨h.lower_cut ht hc hx,h.upper_cut ht hc hK hx⟩

theorem related (ht : t ∈ Ti Q n l.1.1) (hc : Can n (h.host l t))
    (hK : KinOf Q p (h.host l t)) :
    m.HR S (⟨_,hc⟩,G) (⟨_,h.can ht hc⟩,G') := by
  refine ⟨?_,h.g.restrict S,Installed.glued _ _ _ _ _,Installed.glued _ _ _ _ _⟩
  intro x s h0 h1 g0 g1 hx
  have P := h.k.hist x s h0 h1 g0 g1 hx
  refine ⟨?_,fun a ha => h.events P ha⟩
  by_cases hi : inS Q x ∧ s ∈ Set.Ioo Q.t0 Q.t1
  · exact h.inside_ends ht hc hK hi.1 hi.2
  · have o : ¬inS Q x ∨ s ≤ Q.t0 ∨ Q.t1 ≤ s := by
      by_contra q
      push_neg at q
      exact hi ⟨q.1,q.2.1,q.2.2⟩
    have o' : ¬inS Q' (m.pl x) ∨ m.t.real s ≤ Q'.t0 ∨ Q'.t1 ≤ m.t.real s := by
      by_contra q
      push_neg at q
      exact hi ⟨(h.c.base x).mp q.1,(h.c.slots s).mp ⟨q.2.1,q.2.2⟩⟩
    exact (glued_outside h.c.interior' h.symm.d (h.c.clocks ht) (h.can ht hc)
      (h.kin ht hc hK) g0.le o').trans (P.words.trans (congrArg m.pair
        (glued_outside h.c.interior h.d ht hc hK h0.le o).symm))
end Motion.Gluing
end FH.P84S
#print axioms FH.P84S.Motion.Gluing.word
#print axioms FH.P84S.Motion.Gluing.kin
#print axioms FH.P84S.Motion.Gluing.related
