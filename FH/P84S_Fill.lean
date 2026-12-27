/-
A witness criterion for a successful RevSafe history on a window.
At an invisible site we may insert a singleton specifying its current
letter. This is used only to construct a canonical display, which does
not impose a run or periodicity condition outside the window.
-/
import FH.P84S_Display
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S
variable {d J : ℕ} [NeZero d] {X : Finset Cell} {h : History}
    {s : ℝ} {a b : Ac d} {u : Pl d × Letter × Letter}

/-- Realize any finite, well-formed and compatible set of torus actions. -/
theorem realize [NeZero J] (α : Pl d → Letter) (B : ℝ → Ac d → Prop)
    (hf : {p : ℝ × Ac d | B p.1 p.2}.Finite)
    (ht : ∀ t a, B t a → 0 < t ∧ t < J)
    (hg : ∀ t a, B t a → gd a)
    (hd : ∀ t a b, B t a → B t b → ∀ u ∈ uo a, ∀ v ∈ uo b, u.1 = v.1 → a = b) :
    ∃ ω : HB d J, ω.1.1.2.1 = α ∧ ∀ t a, (t,a) ∈ acs ω.1 ↔ B t a := by
  classical
  let L := hf.toFinset.toList
  have mem : ∀ p, p ∈ L ↔ B p.1 p.2 := by
    intro p
    simpa only [L, Finset.mem_toList, Set.Finite.mem_toFinset] using
      (show p ∈ {p : ℝ × Ac d | B p.1 p.2} ↔ B p.1 p.2 from Iff.rfl)
  have hc : Can J (mkH α (skt L)) := by
    refine can_mk (Finset.nodup_toList _) (fun p hp => ht _ _ ((mem p).mp hp))
      (fun p hp => hg _ _ ((mem p).mp hp)) ?_
    rintro ⟨t,a⟩ ha ⟨s,b⟩ hb hab hts u hu v hv e
    change t = s at hts
    subst s
    exact hab (Prod.ext rfl (hd t a b ((mem _).mp ha) ((mem _).mp hb) u hu v hv e))
  refine ⟨⟨_,hc⟩,rfl,fun t a => ?_⟩
  change (t,a) ∈ acs (mkH α (skt L)) ↔ B t a
  rw [acs_mkH', (skt_pm L).mem_iff, mem]

lemma at_iff {a : Ac d} {x : Pl d} :
    (tu a x).isSome = true ↔ ∃ u ∈ uo a, u.1 = x := by
  simp only [tu, Option.isSome_map, List.find?_isSome, decide_eq_true_iff]

lemma at_exists {ω : Hs d} {x : Pl d}
    (hs : (s,a) ∈ acs ω) (hu : u ∈ uo a) (e : u.1 = x) :
    ∃ i, ω.2 i = s ∧ At ω x i := by
  obtain ⟨i,hi⟩ := mem_acs'.mp hs
  obtain ⟨t,h⟩ := Prod.mk.inj hi
  exact ⟨i,t,at_iff.mpr ⟨u,h.symm ▸ hu,e⟩⟩

/-- The entry seen at a site has the actual terminal letter of that
instant, even when the timed action is a list of units. -/
theorem display_post (hy : Indoor d J X) (hd : Displayable d X h) (hs : RevSafe h)
    (ha : Occ X h s a) (hu : u ∈ uo a) :
    wordAt h.w h.acts s (lift u.1) = u.2.2 := by
  have hx := hy.occ_site ha hu
  have seen₀ := occ_seen ha hu
  refine Cut.post hs ?_ ?_
  · obtain ⟨q,hq,et,v,hv,hz,rfl⟩ := seen₀
    exact ⟨q,hq,et,v,hv,(hy.lift hz).symm⟩
  · intro q hq et v hv ex
    have e : tp d v.x = u.1 := by rw [ex,tp_lift]
    have sv : seen d X h s (tp d v.x,v.a,v.a') :=
      ⟨q,hq,et,v,hv,ex.symm ▸ hx,rfl⟩
    exact congrArg (fun w => w.2.2) (hd.single sv seen₀ e)

namespace Fill

def tag (h : History) (t : ℝ) (x : Pl d) : Ac d := uac x (wordAt h.w h.acts t (lift x))

def events (J : ℕ) (X : Finset Cell) (h : History) (t : ℝ) (a : Ac d) : Prop :=
  Occ X h t a ∨ (0 < t ∧ t < J ∧ t ∈ h.acts.map Timed.t ∧
    ∃ x : Pl d, (lift x,⌊t⌋) ∉ X ∧ a = tag h t x)

lemma finite (J : ℕ) (hd : Displayable d X h) :
    {p : ℝ × Ac d | events J X h p.1 p.2}.Finite := by
  have e := ((List.finite_toSet (h.acts.map Timed.t)).prod
    (Set.finite_univ (α:=Pl d))).image (fun p => (p.1,tag h p.1 p.2))
  refine (hd.finite.union e).subset ?_
  rintro ⟨t,a⟩ (ha | ⟨_,_,ht,x,_,ha⟩)
  · exact .inl ha
  · exact .inr ⟨(t,x),⟨ht,Set.mem_univ _⟩,Prod.ext rfl ha.symm⟩

lemma tag_site {x : Pl d} (hu : u ∈ uo (tag h s x)) : u.1 = x :=
  congrArg Prod.fst (List.mem_singleton.mp hu)

theorem exists_rep [NeZero J] (hy : Indoor d J X) (hd : Displayable d X h) :
    ∃ ω : HB d J, ω.1.1.2.1 = (fun x => wordAt h.w h.acts 0 (lift x)) ∧
      ∀ t a, (t,a) ∈ acs ω.1 ↔ events J X h t a := by
  apply realize _ _ (finite J hd)
  · rintro t a (ha | ⟨h0,h1,_⟩)
    · exact hy.occ_time ha
    · exact ⟨h0,h1⟩
  · rintro t a (ha | ⟨_,_,_,x,_,rfl⟩)
    · exact occ_good ha
    · exact ⟨x,_,_,0,rfl⟩
  · rintro t a b ha hb u hu v hv e
    rcases ha with ha | ⟨_,_,_,x,hx,rfl⟩ <;> rcases hb with hb | ⟨_,_,_,y,hy',rfl⟩
    · exact (hd.unique t a b ha hb u hu v hv e).1
    · exact (hy' (by rw [← tag_site hv,← e]; exact hy.occ_site ha hu)).elim
    · exact (hx (by rw [← tag_site hu,e]; exact hy.occ_site hb hv)).elim
    · rw [← tag_site hu,e,tag_site hv]

variable {ω : HB d J} (hω : ∀ t a, (t,a) ∈ acs ω.1 ↔ events J X h t a)
include hω

theorem covers {q : Timed} (hq : q ∈ h.acts) (t0 : 0 < q.t) (t1 : q.t < J)
    {x : Pl d} {v : Unit1} (hv : v ∈ q.us) (e : v.x = lift x) :
    ∃ i, ω.1.2 i = q.t ∧ At ω.1 x i := by
  by_cases b : (lift x,⌊q.t⌋) ∈ X
  · have sv : seen d X h q.t (tp d v.x,v.a,v.a') := ⟨q,hq,rfl,v,hv,e.symm ▸ b,rfl⟩
    obtain ⟨a,ha,hu⟩ := seen_occ sv
    exact at_exists ((hω _ _).mpr (.inl ha)) hu (by rw [show (tp d v.x,v.a,v.a').1 = _ from rfl,
      e,tp_lift])
  · have ha : events J X h q.t (tag h q.t x) :=
      .inr ⟨t0,t1,List.mem_map_of_mem hq,x,b,rfl⟩
    exact at_exists ((hω _ _).mpr ha) List.mem_cons_self rfl

theorem quiet (hs : RevSafe h) {x : Pl d} {t : ℝ} (st : s ≤ t) (s0 : 0 ≤ s) (t1 : t < J)
    (hf : ∀ i, s < ω.1.2 i → ω.1.2 i ≤ t → ¬At ω.1 x i) :
    wordAt h.w h.acts t (lift x) = wordAt h.w h.acts s (lift x) := by
  refine Cut.const hs st fun q hq a b v hv e => ?_
  obtain ⟨i,hi,ht⟩ := covers hω hq (s0.trans_lt a) (b.trans_lt t1) hv e
  exact hf i (by rwa [hi]) (by rwa [hi]) ht

theorem word [NeZero J] (hy : Indoor d J X) (hd : Displayable d X h) (hs : RevSafe h)
    (hi : ω.1.1.2.1 = (fun x => wordAt h.w h.acts 0 (lift x)))
    (x : Pl d) (s0 : 0 ≤ s) (s1 : s < J) :
    vl ω.1 x s = wordAt h.w h.acts s (lift x) := by
  by_cases he : ∃ i, ω.1.2 i ≤ s ∧ At ω.1 x i
  · obtain ⟨i,ht,ha,hl⟩ := last_ex (· ≤ s) he
    have q := quiet hω hs (x:=x) ht (ω.2.tm i).1.le s1 (fun j hj hj' hj'' =>
      not_lt.mpr (hl j hj' hj'') (can_mono ω.2 hj))
    rw [q,vl_last ht ha hl]
    have ev := (hω _ _).mp (mem_acs'.mpr ⟨i,rfl⟩)
    rcases ev with hb | ⟨_,_,_,z,_,e⟩
    · exact (display_post hy hd hs hb (at_mem ha)).symm
    · have hm := at_mem ha
      rw [e] at hm
      have eq := List.mem_singleton.mp hm
      obtain ⟨ex,ey⟩ := Prod.mk.inj eq
      subst z
      exact congrArg Prod.snd ey
  · push_neg at he
    rw [vl_none he, hi]
    exact (quiet hω hs s0 le_rfl s1 (fun i _ h => he i h)).symm
end Fill

theorem Displayable.witness [NeZero J] (hy : Indoor d J X) (hd : Displayable d X h) (hs : RevSafe h) :
    ∃ ω : HB d J, Shw X h ω := by
  obtain ⟨ω,hi,hw⟩ := Fill.exists_rep hy hd
  refine ⟨ω,fun z hz t ht => ⟨?_,?_⟩⟩
  · obtain ⟨h0,h1⟩ := hy.time hz ht
    rw [Fill.word hw hy hd hs hi _ h0.le h1,hy.lift hz]
  · rintro a ⟨v,hv,e⟩
    rw [hw]
    refine ⟨?_,Or.inl⟩
    rintro (ha|⟨_,_,_,x,hx,rfl⟩)
    · exact ha
    · have ex := Fill.tag_site hv
      have ef : ⌊t⌋ = z.2 := Int.floor_eq_iff.mpr ⟨ht.1,ht.2⟩
      exact (hx (by rw [← ex,e,hy.lift hz,ef]; exact hz)).elim

theorem witness_iff [NeZero J] (hd : 2 ≤ d) (hy : Indoor d J X) (hs : RevSafe h) :
    (∃ ω : HB d J, Shw X h ω) ↔ Displayable d X h :=
  ⟨fun ⟨_,hw⟩ => displayable hd hw,fun hx => hx.witness hy hs⟩

end FH.P84S
#print axioms FH.P84S.realize
#print axioms FH.P84S.display_post
#print axioms FH.P84S.Fill.word
#print axioms FH.P84S.Displayable.witness
#print axioms FH.P84S.witness_iff
