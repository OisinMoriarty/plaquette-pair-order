/-
Changing the exterior at fixed moves and selected endpoint letters.
The interior positions and all current observations agree, and the same
comparison holds on all selected clocks after gluing.
-/
import FH.Lens_Core
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

omit [NeZero J] in
theorem crossing {Q : Box} {ω : HB d J} {a : ℝ × Ac d}
    (ha : a ∈ acs ω.1) (hout : ¬ inA Q J a) (ht : inT Q J a.1)
    (u) (hu : u ∈ uo a.2) (hi : inS Q u.1) : isMv a.2 = true := by
  have hg : gd a.2 := by
    obtain ⟨i,rfl⟩ := mem_acs'.1 ha
    exact ω.2.gd i
  obtain ⟨t,b⟩ := a
  cases b with
  | inl e =>
    obtain ⟨e,he⟩ := e
    cases e
    · rfl
    · apply False.elim
      apply hout
      refine ⟨ht,fun v hv => ?_⟩
      simp [uo,FreeEvent.units] at hu hv
      exact (hv.trans hu.symm).symm ▸ hi
  | inr p =>
    obtain ⟨x,a,a',s,rfl⟩ := hg
    simp [uo] at hu
    apply False.elim
    apply hout
    refine ⟨ht,fun v hv => ?_⟩
    simp [uo] at hv
    exact (hv.trans hu.symm).symm ▸ hi

theorem glu_can (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : Compare X T ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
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
    have a1 : a ∈ acs ω.1 := (H.act v.1 a.1 tm.1 tm.2 inX a.2 f ⟨u, hu, huv⟩).2 ha'.1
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
theorem glu_act {ω ω' : HB d J} (H : Compare X T ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} {x : Pl d} {s : ℝ} (h0 : 0 < s) (h1 : s < J) (hX : cellR (x, s) ∈ X) {a : Ac d} (f : isMv a = true) (ha : ∃ u ∈ uo a, u.1 = x) :
    (s, a) ∈ acs (glu Q G (extC Q ω.1 G₁) c t) ↔ (s, a) ∈ acs (glu Q G (extC Q ω'.1 G₂) c t) := by
  rw [mem_glu, mem_glu, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl, H.act x s h0 h1 hX a f ha]
/-- **the glued histories**: same constraints, same letters in the cube, agreement on `X` -/
theorem glu_loc (hl : Q.len < J) (hQ : Clear J Q T) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : Compare X T ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)) (hK : Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)) :
    ∃ hc' : Can J (glu Q G (extC Q ω'.1 G₂) c t), Kin Q J (extC Q ω'.1 G₂).1 (extC Q ω'.1 G₂).2.1 (glu Q G (extC Q ω'.1 G₂) c t) ∧ Both Q X T ⟨_, hc⟩ ⟨_, hc'⟩ ∧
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
      by_cases f : isMv a = true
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
  have W := fun x (hx : inS Q x) => words hX hQ H hx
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
  refine ⟨hc', K', ⟨⟨?_,ia,fun x s hx hs => (main x hx).2.2.1 s hs⟩,
    ⟨fun x s h0 h1 hx a f ha => glu_act H c h0 h1 hx f ha,?_⟩⟩,
    fun x s hx hs h0 h1 => ((main x hx).2.2.1 s hs h0 h1).1⟩
  · intro x h
    exact (if_pos h).trans (if_pos h).symm
  · intro x s h0 h1 hx ht'
    by_cases q : inS Q x ∧ inT Q J s
    · exact (main x q.1).2.2.1 s q.2 h0 h1
    · have E := (Exp_iff Q hl x h0 h1).1 q
      have e := ext_vl hl ω.2 hc S h0.le E
      have e' := ext_vl hl ω'.2 hc' S' h0.le E
      have u := H.wd x s h0 h1 hx ht'
      exact ⟨e.1.symm.trans (u.1.trans e'.1),e.2.symm.trans (u.2.trans e'.2)⟩

end FH.RiskH.Lens
#print axioms FH.RiskH.Lens.glu_loc
