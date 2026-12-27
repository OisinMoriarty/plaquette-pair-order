/-
Derived locality for the unmodified torus kernels. Prescribed units may
be encoded differently, inserted or omitted, provided that the letters
and all free actions agree. Adapts FH.R6_Loc with a crossing test.
-/
import FH.R6_LocR
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Weak
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]


def ag (X : Finset (RC d J)) (ω ω' : HB d J) : Prop :=
  (∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x,t) ∈ X →
    vl ω.1 x t = vl ω'.1 x t ∧
    ∀ a : Ac d, isMk a = false → (∃ u ∈ uo a, u.1 = x) →
      ((t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs ω'.1)) ∧
  ∀ x : Pl d, cellR (x,(0:ℝ)) ∈ X → ω.1.1.2.1 x = ω'.1.1.2.1 x

omit [NeZero J] in
theorem crossing {Q : Box} {ω : HB d J} {a : ℝ × Ac d}
    (ha : a ∈ acs ω.1) (hout : ¬ inA Q J a) (ht : inT Q J a.1)
    (u) (hu : u ∈ uo a.2) (hi : inS Q u.1) : isMk a.2 = false := by
  have hg : gd a.2 := by
    obtain ⟨i,rfl⟩ := mem_acs'.1 ha
    exact ω.2.gd i
  obtain ⟨t,b⟩ := a
  cases b with
  | inl e => rfl
  | inr p =>
    obtain ⟨x,a,a',s,rfl⟩ := hg
    simp [uo] at hu
    apply False.elim
    apply hout
    refine ⟨ht,fun v hv => ?_⟩
    simp [uo] at hv
    exact (hv.trans hu.symm).symm ▸ hi

section two
variable {Q : Box} {X : Finset (RC d J)}
lemma ag.symm' {ω ω' : HB d J} (H : ag X ω ω') : ag X ω' ω := ⟨fun x t h0 h1 hc => ⟨(H.1 x t h0 h1 hc).1.symm, fun a f ha => ((H.1 x t h0 h1 hc).2 a f ha).symm⟩, fun x hc => (H.2 x hc).symm⟩
/-- the words at `t_-` and `t_+` -/
lemma words (hl : Q.len < J) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') {x : Pl d} (hx : inS Q x) : vl ω.1 x (md J Q.t0) = vl ω'.1 x (md J Q.t0) ∧ vm ω.1 x (mdR J Q.t1) = vm ω'.1 x (mdR J Q.t1) := by
  classical
  have m0 := md_pos (J := J) Q.t0
  constructor
  · have c := hX (cell_cl m0.1 m0.2 hx (t0_cl Q))
    rcases m0.1.eq_or_lt with q | q
    · have z : ∀ ω : HB d J, vl ω.1 x (md J Q.t0) = ω.1.1.2.1 x := fun ω => vl_none fun j hj => absurd (ω.2.tm j).1 (not_lt.2 (by rw [← q] at hj; exact hj))
      rw [z, z]; rw [← q] at c; exact H.2 x c
    · exact (H.1 x _ q m0.2 c).1
  · have a := us_spec (J := J) Q hl ω.1; have b := us_spec (J := J) Q hl ω'.1
    let s := max (us Q J ω.1) (us Q J ω'.1)
    have hs : (0 < s ∧ s < J) ∧ s < mdR J Q.t1 ∧ inT Q J s := by
      rcases max_choice (us Q J ω.1) (us Q J ω'.1) with q | q
      · simp only [s, q]; exact ⟨a.1, a.2.1, a.2.2.1⟩
      · simp only [s, q]; exact ⟨b.1, b.2.1, b.2.2.1⟩
    rw [vm_eq_vl hs.2.1 fun i p q => absurd ((a.2.2.2 i q).trans_le (le_max_left _ _)) (not_lt.2 p.le), vm_eq_vl hs.2.1 fun i p q => absurd ((b.2.2.2 i q).trans_le (le_max_right _ _)) (not_lt.2 p.le)]
    exact (H.1 x s hs.1.1 hs.1.2 (hX (FH.R5.cell_in hs.1.1 hs.1.2 hx hs.2.2))).1
variable {G : Finset (MkB d J)}
theorem glu_can (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)) : Can J (glu Q G (extC Q ω'.1 G₂) c t) := by
  have R := Rok_ext Q ω G₁; have R' := Rok_ext Q ω' G₂
  have dg : ∀ a ∈ acs (glu Q G (extC Q ω.1 G₁) c t), ∀ b ∈ acs (glu Q G (extC Q ω.1 G₁) c t), a ≠ b → a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab => by
    obtain ⟨i, rfl⟩ := mem_acs'.1 ha; obtain ⟨j, rfl⟩ := mem_acs'.1 hb
    exact hc.dj i j fun q => hab (by rw [q])
  have dg' : ∀ a ∈ acs (extC Q ω'.1 G₂).2.2.1, ∀ b ∈ acs (extC Q ω'.1 G₂).2.2.1, a ≠ b → a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab => by
    obtain ⟨i, rfl⟩ := mem_acs'.1 ha; obtain ⟨j, rfl⟩ := mem_acs'.1 hb
    exact R'.can.dj i j fun q => hab (by rw [q])
  have ii : ∀ a ∈ Il G c t, inA Q J a := fun a => Il_in hG c ht
  have ndI : (Il G c t).Nodup := by
    have n1 : (acs (glu Q G (extC Q ω.1 G₁) c t)).Nodup := (srt_pw hc).imp fun q r => (ne_of_lt q) (congrArg key r)
    have := (acs_glu Q G (extC Q ω.1 G₁) c t).nodup_iff.1 n1
    rw [List.append_assoc] at this; exact (List.nodup_append.1 this).2.1
  have cr : ∀ a ∈ acs (extC Q ω'.1 G₂).2.2.1, ∀ b ∈ Il G c t, a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab u hu v hv huv => by
    have ha' := (ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) (a := a) rfl).1 ha
    have bi := ii b hb
    obtain ⟨i, hi⟩ := mem_acs'.1 ha'.1
    have tm := ω'.2.tm i
    rw [show ω'.1.2 i = a.1 from congrArg Prod.fst hi] at tm
    have inX : cellR (v.1, a.1) ∈ X := hX (FH.R5.cell_in tm.1 tm.2 (bi.2 v hv) (by rw [hab]; exact bi.1))
    have f := crossing (ω:=ω') ha'.1 ha'.2 (show inT Q J a.1 by rw [hab]; exact bi.1) u hu (by rw [huv]; exact bi.2 v hv)
    have a1 : a ∈ acs ω.1 := ((H.1 v.1 a.1 tm.1 tm.2 inX).2 a.2 f ⟨u, hu, huv⟩).2 ha'.1
    have a2 := (ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) (a := a) rfl).2 ⟨a1, ha'.2⟩
    exact dg a (mem_glu.2 (.inl a2)) b (mem_glu.2 (.inr hb)) (fun q => ha'.2 (by rw [q]; exact bi)) hab u hu v hv huv
  unfold glu; rw [List.append_assoc]
  refine can_mk ?_ (fun a ha => ?_) (fun a ha => ?_) fun a ha b hb hab => ?_
  · exact List.nodup_append.2 ⟨(srt_pw R'.can).imp fun q r => (ne_of_lt q) (congrArg key r), ndI, fun a ha b hb q => R'.out a ha (by rw [q]; exact ii b hb)⟩
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := mem_acs'.1 h; exact R'.can.tm i
    · obtain ⟨i, rfl⟩ := mem_acs'.1 (mem_glu.2 (.inr h) : a ∈ acs (glu Q G (extC Q ω.1 G₁) c t)); exact hc.tm i
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := mem_acs'.1 h; exact R'.can.gd i
    · obtain ⟨i, rfl⟩ := mem_acs'.1 (mem_glu.2 (.inr h) : a ∈ acs (glu Q G (extC Q ω.1 G₁) c t)); exact hc.gd i
  · rcases List.mem_append.1 ha with h | h <;> rcases List.mem_append.1 hb with h' | h'
    · exact dg' a h b h' hab
    · exact cr a h b h'
    · exact fun q u hu v hv r => cr b h' a h q.symm v hv u hu r.symm
    · exact dg a (mem_glu.2 (.inr h)) b (mem_glu.2 (.inr h')) hab
/-- actions at points of `X` -/
theorem glu_act {ω ω' : HB d J} (H : ag X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} {x : Pl d} {s : ℝ} (h0 : 0 < s) (h1 : s < J) (hX : cellR (x, s) ∈ X) {a : Ac d} (f : isMk a = false) (ha : ∃ u ∈ uo a, u.1 = x) :
    (s, a) ∈ acs (glu Q G (extC Q ω.1 G₁) c t) ↔ (s, a) ∈ acs (glu Q G (extC Q ω'.1 G₂) c t) := by
  rw [mem_glu, mem_glu, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl, (H.1 x s h0 h1 hX).2 a f ha]
/-- **the glued histories**: same constraints, same letters in the cube, agreement on `X` -/
theorem glu_loc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)) (hK : Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)) :
    ∃ hc' : Can J (glu Q G (extC Q ω'.1 G₂) c t), Kin Q J (extC Q ω'.1 G₂).1 (extC Q ω'.1 G₂).2.1 (glu Q G (extC Q ω'.1 G₂) c t) ∧ ag X ⟨_, hc⟩ ⟨_, hc'⟩ ∧
      ∀ x s, inS Q x → inT Q J s → 0 < s → s < J → vl (glu Q G (extC Q ω.1 G₁) c t) x s = vl (glu Q G (extC Q ω'.1 G₂) c t) x s := by
  classical
  have hc' := glu_can hG hX H (G₂ := G₂) c ht hc
  set γ := glu Q G (extC Q ω.1 G₁) c t with hγ
  set γ' := glu Q G (extC Q ω'.1 G₂) c t with hγ'
  have ii : ∀ a ∈ Il G c t, inA Q J a := fun a => Il_in hG c ht
  -- exterior actions
  have ea : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) a, ¬ inA Q J a → (a ∈ acs ω.1 ↔ a ∈ acs (glu Q G (extC Q ω.1 G₁) c t)) := fun ω G₁ a ha => by
    rw [mem_glu, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl]
    exact ⟨fun m => .inl ⟨m, ha⟩, fun m => m.elim (·.1) fun m => absurd (ii a m) ha⟩
  have ew : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) x, ¬ seam Q J x → ω.1.1.2.1 x = (glu Q G (extC Q ω.1 G₁) c t).1.2.1 x := fun ω G₁ x hx =>
    ((if_neg hx).trans (if_neg hx) : (glu Q G (extC Q ω.1 G₁) c t).1.2.1 x = ω.1.1.2.1 x).symm
  -- actions at interior points
  have ia : ∀ x s, inS Q x → inT Q J s → 0 < s → s < J → ∀ a : Ac d, (tu a x).isSome = true → ((s, a) ∈ acs γ ↔ (s, a) ∈ acs γ') := fun x s hx hs h0 h1 a ha =>
    by
      by_cases f : isMk a = false
      · exact glu_act H c h0 h1 (hX (FH.R5.cell_in h0 h1 hx hs)) f (tu_uo ha)
      obtain ⟨u,hu,e⟩ := tu_uo ha
      have miss (ν : HB d J) (D : Finset (MkB d J)) :
          (s,a) ∉ acs (extC Q ν.1 D).2.2.1 := by
        intro hm
        obtain ⟨ha₀,ha₁⟩ := (ext_acs (J:=J) (Q:=Q) (e:=extC Q ν.1 D) rfl).1 hm
        exact f (crossing (ω:=ν) ha₀ ha₁ hs u hu (e.symm ▸ hx))
      rw [mem_glu,mem_glu,or_iff_right (miss ω G₁),or_iff_right (miss ω' G₂)]
  have rng : ∀ {s : ℝ} {a : Ac d}, (0 < s ∧ s < J → ((s, a) ∈ acs γ ↔ (s, a) ∈ acs γ')) → ((s, a) ∈ acs γ ↔ (s, a) ∈ acs γ') := fun {s a} q => by
    by_cases h : 0 < s ∧ s < J
    · exact q h
    · exact ⟨fun m => by obtain ⟨i, hi⟩ := mem_acs'.1 m; have tm := hc.tm i; rw [show γ.2 i = s from congrArg Prod.fst hi] at tm; exact absurd tm h,
        fun m => by obtain ⟨i, hi⟩ := mem_acs'.1 m; have tm := hc'.tm i; rw [show γ'.2 i = s from congrArg Prod.fst hi] at tm; exact absurd tm h⟩
  have W := fun x (hx : inS Q x) => words hl hX H hx
  have w0 : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) x, inS Q x → (extC Q ω.1 G₁).1 x = vl ω.1 x (md J Q.t0) ∧ (extC Q ω.1 G₁).2.1 x = vm ω.1 x (mdR J Q.t1) := fun ω G₁ x hx => ⟨if_pos hx, if_pos hx⟩
  have m0 := md_pos (J := J) Q.t0; have m1 := mdR_pos (J := J) Q.t1
  -- main step: letters at `t_-`, at interior points, at `t_+`
  have main : ∀ x, inS Q x → vl γ x (md J Q.t0) = vl γ' x (md J Q.t0) ∧ vm γ x (mdR J Q.t1) = vm γ' x (mdR J Q.t1) ∧ (∀ s, inT Q J s → 0 < s → s < J → vl γ x s = vl γ' x s ∧ vm γ x s = vm γ' x s) ∧ (seam Q J x → vl γ x J = vl γ' x J) := fun x hx => by
    rcases arc (J := J) Q hl with ⟨h, h'⟩ | ⟨h, h'⟩
    · have ns : ¬ seam Q J x := fun q => h' q.2
      have T0 : vl γ x (md J Q.t0) = vl γ' x (md J Q.t0) := by
        have k : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)), vl ω.1 x (md J Q.t0) = vl (glu Q G (extC Q ω.1 G₁) c t) x (md J Q.t0) := fun ω G₁ hc => by
          refine (seg_z ω.2 hc m0.1 (fun s p q a ha => ea ω G₁ _ fun r => ?_) (ew ω G₁ x ns)).1
          have := (inT_iff Q hl p (q.trans_lt m0.2)).1 r.1
          rw [if_neg h'] at this; exact absurd this.1 (not_lt.2 q)
        rw [← k ω G₁ hc, ← k ω' G₂ hc']; exact (W x hx).1
      have I : ∀ s, md J Q.t0 < s → s ≤ mdR J Q.t1 → vm γ x s = vm γ' x s ∧ (s < mdR J Q.t1 → vl γ x s = vl γ' x s) := fun s h1 h2 => by
        have act : ∀ r, md J Q.t0 < r → r < mdR J Q.t1 → ∀ a : Ac d, (tu a x).isSome = true → ((r, a) ∈ acs γ ↔ (r, a) ∈ acs γ') := fun r p q a ha =>
          rng fun tm => ia x r hx ((inT_iff Q hl tm.1 tm.2).2 (by rw [if_neg h']; exact ⟨p, q⟩)) tm.1 tm.2 a ha
        refine ⟨?_, fun h3 => (seg_op hc hc' h1 (fun r p q a ha => act r p (q.trans_lt h3) a ha) T0).1⟩
        obtain ⟨b', q1, q2, q3, q4⟩ := gap γ.2 γ'.2 h1
        refine seg_vm hc hc' q2 (fun r p q a ha => act r (q1.trans_le p) (q.trans_le h2) a ha) ?_
        rw [vm_eq_vl q1 fun i p q => absurd (q3 i p) (not_le.2 q), vm_eq_vl q1 fun i p q => absurd (q4 i p) (not_le.2 q), T0]
      refine ⟨T0, (I _ (by have := Q.hlen; linarith) le_rfl).1, fun s hs p q => ?_, fun q => absurd q ns⟩
      have := (inT_iff Q hl p q).1 hs
      rw [if_neg h'] at this; exact ⟨(I s this.1 this.2.le).2 this.2, (I s this.1 this.2.le).1⟩
    · have sm : seam Q J x := ⟨hx, h'⟩
      have wd : γ.1.2.1 x = γ'.1.2.1 x := (if_pos sm).trans (if_pos sm).symm
      have act : ∀ r, (md J Q.t0 < r ∨ r < mdR J Q.t1) → ∀ a : Ac d, (tu a x).isSome = true → ((r, a) ∈ acs γ ↔ (r, a) ∈ acs γ') := fun r p a ha =>
        rng fun tm => ia x r hx ((inT_iff Q hl tm.1 tm.2).2 (by rw [if_pos h']; exact p)) tm.1 tm.2 a ha
      have T1 : vm γ x (mdR J Q.t1) = vm γ' x (mdR J Q.t1) := by
        obtain ⟨b', q1, q2, q3, q4⟩ := gap γ.2 γ'.2 m1.1
        refine seg_vm hc hc' q2 (fun r p q a ha => act r (.inr q) a ha) ?_
        have z : ∀ {ω : Hs d}, Can J ω → vl ω x 0 = ω.1.2.1 x := fun hc => vl_none fun j hj => absurd (hc.tm j).1 (not_lt.2 hj)
        rw [vm_eq_vl q1 fun i p q => absurd (q3 i p) (not_le.2 q), vm_eq_vl q1 fun i p q => absurd (q4 i p) (not_le.2 q), z hc, z hc', wd]
      have T1' : vm γ' x (mdR J Q.t1) = vm ω'.1 x (mdR J Q.t1) := by rw [← T1, (hK.2.1 x hx).2, (w0 ω G₁ x hx).2, (W x hx).2]
      have T0 : vl γ x (md J Q.t0) = vl γ' x (md J Q.t0) := by
        have k : vl ω'.1 x (md J Q.t0) = vl γ' x (md J Q.t0) := by
          have := Q.hlen
          refine seg_vl ω'.2 hc' (by linarith) (fun s p q a ha => ea ω' G₂ _ fun r => ?_) T1'.symm
          have := (inT_iff Q hl (m1.1.trans_le p) (q.trans_lt m0.2)).1 r.1
          rw [if_pos h'] at this
          rcases this with u | u
          · exact absurd u (not_lt.2 q)
          · exact absurd u (not_lt.2 p)
        rw [← k, (hK.2.1 x hx).1, (w0 ω G₁ x hx).1, (W x hx).1]
      refine ⟨T0, T1, fun s hs p q => ?_, fun _ => (seg_op hc hc' m0.2 (fun r p q a ha => act r (.inl p) a ha) T0).1⟩
      have := (inT_iff Q hl p q).1 hs
      rw [if_pos h'] at this
      rcases this with u | u
      · exact seg_op hc hc' u (fun r p q a ha => act r (.inl p) a ha) T0
      · exact seg_z hc hc' p.le (fun r p q a ha => act r (.inr (q.trans_lt u)) a ha) wd
  have K' : Kin Q J (extC Q ω'.1 G₂).1 (extC Q ω'.1 G₂).2.1 γ' := by
    refine ⟨fun i x p hp hR => ?_, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · have tm := hc'.tm i
      have ha : (tu (γ'.1.2.2 i) x).isSome = true := by rw [hp]; rfl
      obtain ⟨j, hj⟩ := mem_acs'.1 ((ia x _ hR.1 hR.2 tm.1 tm.2 _ ha).2 (mem_acs'.2 ⟨i, rfl⟩))
      have e1 : γ.2 j = γ'.2 i := congrArg Prod.fst hj
      have e2 : γ.1.2.2 j = γ'.1.2.2 i := congrArg Prod.snd hj
      have := hK.1 j x p (by rw [e2]; exact hp) (by rw [e1]; exact hR)
      rw [e1] at this
      rw [← ((main x hR.1).2.2.1 _ hR.2 tm.1 tm.2).2, this]
    · rw [← (main x hx).1, (hK.2.1 x hx).1, (w0 ω G₁ x hx).1, (w0 ω' G₂ x hx).1, (W x hx).1]
    · rw [← (main x hx).2.1, (hK.2.1 x hx).2, (w0 ω G₁ x hx).2, (w0 ω' G₂ x hx).2, (W x hx).2]
    · rw [← (main x hx.1).2.2.2 hx, hK.2.2 x hx]
      exact (if_pos hx).trans (if_pos hx).symm
  have S : SameE Q J ω.1 γ := ⟨ea ω G₁, ew ω G₁, fun x hx => by rw [(hK.2.1 x hx).2, (w0 ω G₁ x hx).2]⟩
  have S' : SameE Q J ω'.1 γ' := ⟨ea ω' G₂, ew ω' G₂, fun x hx => by rw [(K'.2.1 x hx).2, (w0 ω' G₂ x hx).2]⟩
  refine ⟨hc', K', ⟨fun x s h0 h1 hx => ⟨?_, fun a f ha => glu_act H c h0 h1 hx f ha⟩, fun x hx => ?_⟩, fun x s hx hs h0 h1 => ((main x hx).2.2.1 s hs h0 h1).1⟩
  · show vl γ x s = vl γ' x s
    by_cases q : inS Q x ∧ inT Q J s
    · exact ((main x q.1).2.2.1 s q.2 h0 h1).1
    · have E := (Exp_iff Q hl x h0 h1).1 q
      rw [← (ext_vl hl ω.2 hc S h0.le E).1, ← (ext_vl hl ω'.2 hc' S' h0.le E).1]
      exact (H.1 x s h0 h1 hx).1
  · show γ.1.2.1 x = γ'.1.2.1 x
    by_cases q : seam Q J x
    · exact (if_pos q).trans (if_pos q).symm
    · rw [← ew ω G₁ x q, ← ew ω' G₂ x q]; exact H.2 x hx
variable (P : Params) (g : ℝ)
theorem Kf_loc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    {F : Hs d → ℝ≥0∞} (hF : ∀ ω ω' : HB d J, ag X ω ω' → F ω.1 = F ω'.1) :
    Kf P g Q F (extC Q ω.1 G₁) (glu Q G (extC Q ω.1 G₁) c t) = Kf P g Q F (extC Q ω'.1 G₂) (glu Q G (extC Q ω'.1 G₂) c t) := by
  classical
  unfold Kf
  by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t) ∧ Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)
  · obtain ⟨hc', K', A, V⟩ := glu_loc hl hG hX H (G₂ := G₂) c ht h.1 h.2
    rw [if_pos h, if_pos ⟨hc', K'⟩, hF ⟨_, h.1⟩ ⟨_, hc'⟩ A, Din_loc P g h.1 hc' (fun a ha => ?_) V]
    rw [mem_glu, mem_glu]
    exact or_congr ⟨fun m => absurd ha ((Rok_ext Q ω G₁).out a m), fun m => absurd ha ((Rok_ext Q ω' G₂).out a m)⟩ Iff.rfl
  · rw [if_neg h, if_neg fun h' => h ?_]
    obtain ⟨hc', K', -, -⟩ := glu_loc hl hG hX (ag.symm' H) (G₂ := G₁) c ht h'.1 h'.2
    exact ⟨hc', K'⟩
/-- **locality of the kernels** -/
theorem klocC (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) {F : HB d J → ℂ} (mF : Measurable F) (hF : ∀ ω ω', ag X ω ω' → F ω = F ω') :
    ∫ ω, F ω ∂kerC P g Q G (extC Q ω.1 G₁) = ∫ ω, F ω ∂kerC P g Q G (extC Q ω'.1 G₂) := by
  classical
  have e : (kerC P g Q G (extC Q ω.1 G₁)).map F = (kerC P g Q G (extC Q ω'.1 G₂)).map F := by
    ext B hB
    rw [Measure.map_apply mF hB, Measure.map_apply mF hB, ← lintegral_indicator_one (mF hB), ← lintegral_indicator_one (mF hB)]
    let I : HB d J → ℝ≥0∞ := (F ⁻¹' B).indicator 1
    have mI : Measurable I := measurable_one.indicator (mF hB)
    let I' : Hs d → ℝ≥0∞ := Function.extend Subtype.val I 0
    have mI' : Measurable I' := FH.PD.val_emb.measurable_extend mI measurable_const
    have eI : ∀ ω : HB d J, I' ω.1 = I ω := fun ω => Subtype.val_injective.extend_apply I 0 ω
    have hI : ∀ ω ω' : HB d J, ag X ω ω' → I' ω.1 = I' ω'.1 := fun ω ω' h => by
      rw [eI, eI]; simp only [I, Set.indicator_apply, Set.mem_preimage, hF ω ω' h, Pi.one_apply]
    show ∫⁻ ω, I ω ∂_ = ∫⁻ ω, I ω ∂_
    simp only [← eI]
    rw [ker_lint P g Q G _ mI', ker_lint P g Q G _ mI', if_pos (Rok_ext Q ω G₁), if_pos (Rok_ext Q ω' G₂)]
    exact tsum_congr fun c => setLIntegral_congr_fun (Ti_meas Q _) fun t ht => Kf_loc P g hl hG hX H G₁ G₂ c ht.2 hI
  have i : ∀ ν : Measure (HB d J), ∫ ω, F ω ∂ν = ∫ z, z ∂ν.map F := fun ν => (integral_map mF.aemeasurable aestronglyMeasurable_id).symm
  rw [i, i, e]
end two
end FH.RiskH.Weak
#print axioms FH.RiskH.Weak.klocC
