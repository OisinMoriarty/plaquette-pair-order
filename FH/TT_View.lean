/-
TT: what a planar history shows of a torus history in a set of cells, modulo both periods. From such a
view follow the weak matching (Look) and the existence of a history that shows it (Shw).
-/
import FH.TT_Nudge
import FH.TT_Box
import FH.Clip_NeedShift
import FH.P84S_Fill
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FHG (redT)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-! ### an event is determined by its units -/
theorem box_eq {n x y : ℤ} (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) (h : x % n = y % n) : x = y := by
  rwa [Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hy.1 hy.2] at h
theorem small_mod {n x k : ℤ} (h : (x+k) % n = x % n) (h0 : -n < k) (h1 : k < n) : k = 0 := by
  have : n ∣ k := by
    have := Int.ModEq.dvd (show x ≡ x+k [ZMOD n] from h.symm)
    rwa [add_sub_cancel_left] at this
  exact Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨h0,h1⟩)
theorem nbr_c (x : Site) (b : Bool) : nbr x b = (x.1+(if b then 1 else 0),x.2+(if b then 0 else 1)) := by
  cases b <;> simp [nbr]
theorem red_c {p q : Site} (h : tp d p = tp d q) : p.1 % d = q.1 % d ∧ p.2 % d = q.2 % d := by
  have := P84S.tp_eq_red.1 h
  exact ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩
theorem box_c {x : Site} (h : x ∈ (FHG.tbox d 1).sites) : (0 ≤ x.1 ∧ x.1 < d) ∧ 0 ≤ x.2 ∧ x.2 < d := by
  simp only [FHG.tbox,Box.sites,Finset.mem_product,Finset.mem_Ico,zero_add] at h
  exact h
theorem site_eq {x y : Site} (hx : x ∈ (FHG.tbox d 1).sites) (hy : y ∈ (FHG.tbox d 1).sites) (h : tp d x = tp d y) : x = y := by
  have a := box_c hx; have b := box_c hy; have c := red_c h
  exact Prod.ext (box_eq a.1 b.1 c.1) (box_eq a.2 b.2 c.2)

theorem evt_inj (hd : 3 ≤ d) {e e' : EvT d} (h : ∀ v ∈ uo (.inl e : Ac d), v ∈ uo (.inl e' : Ac d))
    (hp : e.1.isPin = e'.1.isPin) : e = e' := by
  obtain ⟨e,he⟩ := e
  obtain ⟨e',he'⟩ := e'
  have o := evo_mem.1 he
  have o' := evo_mem.1 he'
  apply Subtype.ext
  dsimp only at hp ⊢
  have dz : (3:ℤ) ≤ d := by exact_mod_cast hd
  cases e with
  | pin x a a' =>
    cases e' with
    | move => simp [FreeEvent.isPin] at hp
    | pin y c c' =>
      have k := h (tp d x,a,a') (by simp [uo,FreeEvent.units])
      simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_singleton,Prod.mk.injEq] at k
      obtain ⟨k,rfl,rfl⟩ := k
      rw [site_eq o.1 o'.1 k]
  | move x b p q p' q' =>
    cases e' with
    | pin => simp [FreeEvent.isPin] at hp
    | move y c r s r' s' =>
      have k := h (tp d x,p,p') (by simp [uo,FreeEvent.units])
      have l := h (tp d (nbr x b),q,q') (by simp [uo,FreeEvent.units])
      simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k l
      rcases k with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩ <;> rcases l with ⟨l,rfl,rfl⟩|⟨l,rfl,rfl⟩
      · exfalso
        have m := red_c (l.trans k.symm)
        rw [nbr_c] at m
        cases b
        · have := small_mod m.2 (by simp; omega) (by simp; omega); simp at this
        · have := small_mod m.1 (by simp; omega) (by simp; omega); simp at this
      · obtain rfl := site_eq o.1 o'.1 k
        have m := red_c l
        rw [nbr_c,nbr_c] at m
        have : b = c := by
          cases b <;> cases c <;> first | rfl | (exfalso; simp only [Bool.false_eq_true,if_true,if_false,add_zero] at m)
          · have := small_mod m.1.symm (by omega) (by omega); omega
          · have := small_mod m.1 (by omega) (by omega); omega
        rw [this]
      · exfalso
        have m := red_c k
        have n := red_c l
        rw [nbr_c] at m n
        have g1 : (y.1+(if c then 1 else 0)+(if b then 1 else 0)) % (d:ℤ) = y.1 % d := by
          rw [← n.1]; dsimp only; rw [Int.add_emod,← m.1,← Int.add_emod]
        have g2 : (y.2+(if c then 0 else 1)+(if b then 0 else 1)) % (d:ℤ) = y.2 % d := by
          rw [← n.2]; dsimp only; rw [Int.add_emod,← m.2,← Int.add_emod]
        rw [add_assoc] at g1 g2
        have a1 := small_mod g1 (by split <;> split <;> omega) (by split <;> split <;> omega)
        have a2 := small_mod g2 (by split <;> split <;> omega) (by split <;> split <;> omega)
        cases b <;> cases c <;> simp at a1 a2
      · exfalso
        have m := red_c (k.trans l.symm)
        rw [nbr_c] at m
        cases b
        · have := small_mod m.2.symm (by simp; omega) (by simp; omega); simp at this
        · have := small_mod m.1.symm (by simp; omega) (by simp; omega); simp at this

/-! ### views -/
def vis (d : ℕ) [NeZero d] (X : Finset Cell) (t : ℝ) (p : Pl d) : Prop := ∃ x, (x,⌊t⌋) ∈ X ∧ tp d x = p

structure Vw (X : Finset Cell) (h : History) (ω : HB d J) : Prop where
  word : ∀ z ∈ X, ∀ t ∈ cellTime z.2, vl ω.1 (tp d z.1) (md J t) = wordAt h.w h.acts t z.1
  see : ∀ t v, seen d X h t v ↔ ∃ e : EvT d, (md J t,.inl e) ∈ acs ω.1 ∧ v ∈ uo (.inl e : Ac d) ∧ vis d X t v.1
  pin : ∀ t, seenP X h t ↔ ∃ e : EvT d, (md J t,.inl e) ∈ acs ω.1 ∧ e.1.isPin = true ∧ ∃ u ∈ uo (.inl e : Ac d), vis d X t u.1
  one : ∀ t, (∃ p : Pl d, vis d X t p) → ∀ e e' : EvT d, (md J t,.inl e) ∈ acs ω.1 → (md J t,.inl e') ∈ acs ω.1 → e = e'
  free : ∀ t a, (md J t,a) ∈ acs ω.1 → (∃ u ∈ uo a, vis d X t u.1) → ∃ e, a = .inl e

variable {X : Finset Cell} {h : History} {ω : HB d J}

theorem two {e : EvT d} {p q r : Pl d × Letter × Letter} (hp : p ∈ uo (.inl e : Ac d)) (hq : q ∈ uo (.inl e : Ac d))
    (hr : r ∈ uo (.inl e : Ac d)) (pq : p ≠ q) : r = p ∨ r = q := by
  obtain ⟨e,he⟩ := e
  cases e with
  | pin x a a' =>
    simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) pq
  | move x b a c a' c' =>
    simp only [uo,FreeEvent.units,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp hq hr
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> tauto

/-- the free event of a view: exactly the events of the torus whose units all are in the window -/
theorem Vw.ev_iff (hd : 3 ≤ d) (V : Vw X h ω) (t : ℝ) (e : EvT d) :
    isEv X h t e ↔ (md J t,.inl e) ∈ acs ω.1 ∧ ∀ u ∈ uo (.inl e : Ac d), vis d X t u.1 := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := P84S.uo_nonempty (a:=(.inl e : Ac d)) trivial
    obtain ⟨e',m,v',x⟩ := (V.see t v).1 ((a v).1 hv)
    have key : ∀ u ∈ uo (.inl e : Ac d), u ∈ uo (.inl e' : Ac d) ∧ vis d X t u.1 := by
      intro u hu
      obtain ⟨f,m',u',y⟩ := (V.see t u).1 ((a u).1 hu)
      rw [V.one t ⟨_,x⟩ e' f m m']
      exact ⟨u',y⟩
    have p : e.1.isPin = e'.1.isPin := by
      rw [Bool.eq_iff_iff]
      refine Iff.trans b ((V.pin t).trans ⟨?_,fun q => ⟨e',m,q,v,v',x⟩⟩)
      rintro ⟨f,m',q,_⟩
      rwa [V.one t ⟨_,x⟩ e' f m m']
    have := evt_inj hd (fun u hu => (key u hu).1) p
    subst this
    exact ⟨m,fun u hu => (key u hu).2⟩
  · rintro ⟨m,s⟩
    obtain ⟨v,hv⟩ := P84S.uo_nonempty (a:=(.inl e : Ac d)) trivial
    have x := s v hv
    refine ⟨fun u => ⟨fun hu => (V.see t u).2 ⟨e,m,hu,s u hu⟩,fun hu => ?_⟩,?_⟩
    · obtain ⟨f,m',u',_⟩ := (V.see t u).1 hu
      rwa [V.one t ⟨_,x⟩ e f m m']
    · refine Iff.trans ⟨fun q => ⟨e,m,q,v,hv,x⟩,?_⟩ (V.pin t).symm
      rintro ⟨f,m',q,_⟩
      change e.1.isPin = true
      rwa [V.one t ⟨_,x⟩ e f m m']

theorem Vw.look (hd : 3 ≤ d) (V : Vw X h ω) : RiskH.Clip.LookAt X h ω := by
  intro z hz t ht
  refine ⟨V.word z hz t ht,fun e _ s => ?_⟩
  rw [V.ev_iff hd]
  exact ⟨fun m => ⟨m,s⟩,fun m => m.1⟩

/-! ### a history that shows the view -/
theorem words_same {ω ν : HB d J} (hd : 2 ≤ d) (init : ν.1.1.2.1 = ω.1.1.2.1)
    (h : ∀ t u, (∃ a, (t,a) ∈ acs ν.1 ∧ u ∈ uo a) ↔ ∃ a, (t,a) ∈ acs ω.1 ∧ u ∈ uo a) (x : Pl d) (s : ℝ) :
    vl ν.1 x s = vl ω.1 x s := by
  have go : ∀ {ω ν : HB d J}, (∀ t u, (∃ a, (t,a) ∈ acs ν.1 ∧ u ∈ uo a) → ∃ a, (t,a) ∈ acs ω.1 ∧ u ∈ uo a) →
      ∀ i, At ν.1 x i → ∃ j, ω.1.2 j = ν.1.2 i ∧ At ω.1 x j ∧ outL ω.1 x j = outL ν.1 x i := by
    intro ω ν h i hi
    have m := at_mem hi
    obtain ⟨a,ha,hu⟩ := h (ν.1.2 i) _ ⟨_,mem_acs'.2 ⟨i,rfl⟩,m⟩
    obtain ⟨j,hj⟩ := mem_acs'.1 ha
    have e1 : ω.1.2 j = ν.1.2 i := congrArg Prod.fst hj
    have e2 : ω.1.1.2.2 j = a := congrArg Prod.snd hj
    rw [← e2] at hu
    have at' : At ω.1 x j := P84S.at_iff.2 ⟨_,hu,rfl⟩
    refine ⟨j,e1,at',?_⟩
    have := P84S.uo_single hd (ω.2.gd j) (at_mem at') hu rfl
    exact congrArg (fun p => p.2.2) this
  have f := go fun t u => (h t u).1
  have g := go fun t u => (h t u).2
  by_cases q : ∃ i, ν.1.2 i ≤ s ∧ At ν.1 x i
  · obtain ⟨i,a,b,c⟩ := last_ex (· ≤ s) q
    obtain ⟨j,e,b',o⟩ := f i b
    rw [vl_last a b c,vl_last (e.le.trans a) b' ?_,o]
    intro k p r
    obtain ⟨i',e',r',_⟩ := g k r
    have l := c i' (e'.le.trans p) r'
    by_contra n
    have n := not_le.1 n
    have t1 : ω.1.2 j ≤ ω.1.2 k := by
      by_contra w; exact absurd (can_mono ω.2 (not_le.1 w)) (not_lt.2 n.le)
    rcases t1.eq_or_lt with w|w
    · exact n.ne (at_uniq ω.2 w b' r)
    · exact absurd (can_mono ν.2 (show ν.1.2 i < ν.1.2 i' by rw [← e,e']; exact w)) (not_lt.2 l)
  · push_neg at q
    rw [vl_none q,vl_none fun j p r => ?_,init]
    obtain ⟨i,e,r',_⟩ := g j r
    exact q i (e.le.trans p) r'

theorem Vw.witness (hd : 3 ≤ d) (V : Vw X h ω) (hy : P84S.Indoor d J X) : ∃ ν : HB d J, Shw X h ν := by
  classical
  let cut : ℝ → Ac d → Prop := fun t a => (∃ u ∈ uo a, vis d X t u.1) ∧ ∃ u ∈ uo a, ¬ vis d X t u.1
  let un : Pl d × Letter × Letter → Ac d := fun u => .inr ([u],some 0,decide ((0:ℤ) ≠ 0))
  let B : ℝ → Ac d → Prop := fun t a => ((t,a) ∈ acs ω.1 ∧ ¬ cut t a) ∨
    ∃ a₀, (t,a₀) ∈ acs ω.1 ∧ cut t a₀ ∧ ∃ u ∈ uo a₀, a = un u
  have d2 : 2 ≤ d := by omega
  have gda' : ∀ {t a}, (t,a) ∈ acs ω.1 → gd a := fun m => gda ω.2 m
  have base : ∀ t a, B t a → ∃ a₀, (t,a₀) ∈ acs ω.1 ∧ (∀ u ∈ uo a, u ∈ uo a₀) ∧ (a = a₀ ∨ ∃ u ∈ uo a₀, a = un u) := by
    rintro t a (⟨m,_⟩|⟨a₀,m,_,u,hu,rfl⟩)
    · exact ⟨a,m,fun _ h => h,.inl rfl⟩
    · exact ⟨a₀,m,fun v hv => by rw [List.mem_singleton.1 hv]; exact hu,.inr ⟨u,hu,rfl⟩⟩
  have fin : {p : ℝ × Ac d | B p.1 p.2}.Finite := by
    have f1 := List.finite_toSet (acs ω.1)
    have f2 := List.finite_toSet ((acs ω.1).flatMap fun p => (uo p.2).map fun u => (p.1,un u))
    refine (f1.union f2).subset ?_
    rintro ⟨t,a⟩ (⟨m,_⟩|⟨a₀,m,_,u,hu,e⟩)
    · exact .inl m
    · exact .inr (List.mem_flatMap.2 ⟨_,m,List.mem_map.2 ⟨u,hu,Prod.ext rfl e.symm⟩⟩)
  obtain ⟨ν,hi,hν⟩ := P84S.realize (J:=J) ω.1.1.2.1 B fin
    (fun t a b => by obtain ⟨a₀,m,_⟩ := base t a b; exact tm ω.2 m)
    (fun t a b => by
      obtain ⟨a₀,m,_,rfl|⟨u,_,rfl⟩⟩ := base t a b
      · exact gda' m
      · exact ⟨u.1,u.2.1,u.2.2,0,rfl⟩)
    (by
      intro t a b ha hb u hu v hv e
      have same : ∀ {a₀ b₀ : Ac d}, (t,a₀) ∈ acs ω.1 → (t,b₀) ∈ acs ω.1 → u ∈ uo a₀ → v ∈ uo b₀ → a₀ = b₀ ∧ u = v := by
        intro a₀ b₀ m n p q
        have k := P84S.same_act m n p q e
        subst k
        exact ⟨rfl,P84S.uo_single d2 (gda' m) p q e⟩
      rcases ha with ⟨m,k⟩|⟨a₀,m,k,x,hx,rfl⟩ <;> rcases hb with ⟨n,l⟩|⟨b₀,n,l,y,hy,rfl⟩
      · exact (same m n hu hv).1
      · have hv := List.mem_singleton.1 hv; subst hv
        exact absurd ((same m n hu hy).1 ▸ l) k
      · have hu := List.mem_singleton.1 hu; subst hu
        exact absurd ((same m n hx hv).1 ▸ k) l
      · have hv := List.mem_singleton.1 hv; have hu := List.mem_singleton.1 hu
        subst hv; subst hu
        rw [(same m n hx hy).2])
  have wd := words_same (ω:=ω) (ν:=ν) d2 hi (by
    intro t u
    simp only [hν]
    constructor
    · rintro ⟨a,b,hu⟩
      obtain ⟨a₀,m,s,_⟩ := base t a b
      exact ⟨a₀,m,s u hu⟩
    · rintro ⟨a,m,hu⟩
      by_cases k : cut t a
      · exact ⟨un u,.inr ⟨a,m,k,u,hu,rfl⟩,List.mem_singleton.2 rfl⟩
      · exact ⟨a,.inl ⟨m,k⟩,hu⟩)
  refine ⟨ν,fun z hz t ht => ?_⟩
  obtain ⟨t0,t1⟩ := hy.time hz ht
  have mt : md J t = t := md_uniq (k:=0) t0.le t1 (by simp)
  have fl : ⌊t⌋ = z.2 := Int.floor_eq_iff.mpr ⟨ht.1,ht.2⟩
  have zv : vis d X t (tp d z.1) := ⟨z.1,by rw [fl]; exact hz,rfl⟩
  refine ⟨by rw [wd,← V.word z hz t ht,mt],fun a ⟨u,hu,ez⟩ => ?_⟩
  have uv : vis d X t u.1 := ez ▸ zv
  have E := V.ev_iff hd t
  rw [mt] at E
  have F := V.free t
  rw [mt] at F
  have S := V.see t
  rw [mt] at S
  rw [hν]
  cases a with
  | inl e =>
    change B t (.inl e) ↔ isEv X h t e
    rw [E]
    constructor
    · rintro (⟨m,k⟩|⟨a₀,_,_,v,_,q⟩)
      · refine ⟨m,fun v hv => ?_⟩
        by_contra n
        exact k ⟨⟨u,hu,uv⟩,v,hv,n⟩
      · cases q
    · rintro ⟨m,s⟩
      exact .inl ⟨m,fun ⟨_,v,hv,n⟩ => n (s v hv)⟩
  | inr p =>
    change B t (.inr p) ↔ (¬ ∃ e : EvT d, isEv X h t e) ∧ ∃ v, seen d X h t v ∧ p = ([v],some 0,decide ((0:ℤ) ≠ 0))
    constructor
    · rintro (⟨m,k⟩|⟨a₀,m,k,v,hv,q⟩)
      · obtain ⟨e,q⟩ := F _ m ⟨u,hu,uv⟩; cases q
      · have q := Sum.inr.inj q
        subst q
        have hu := List.mem_singleton.1 hu
        subst hu
        obtain ⟨e,rfl⟩ := F _ m k.1
        refine ⟨?_,u,(S u).2 ⟨e,m,hv,uv⟩,rfl⟩
        rintro ⟨f,hf⟩
        obtain ⟨m',s⟩ := (E f).1 hf
        have o := V.one t ⟨_,uv⟩ e f (by rw [mt]; exact m) (by rw [mt]; exact m')
        subst o
        obtain ⟨_,w,hw,n⟩ := k
        exact n (s w hw)
    · rintro ⟨n,v,hv,rfl⟩
      obtain ⟨e,m,v',x⟩ := (S v).1 hv
      refine .inr ⟨_,m,⟨⟨v,v',x⟩,?_⟩,v,v',rfl⟩
      by_contra k
      push_neg at k
      exact n ⟨e,(E e).2 ⟨m,k⟩⟩
end FH.TT
#print axioms FH.TT.Vw.look
#print axioms FH.TT.Vw.witness
