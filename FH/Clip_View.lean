/-
What a planar history shows of a torus history in a set of cells, when the
torus history also contains neutral prescribed one-site units. TT.Vw excludes
these; a regular exterior has them. Two actions seen in the set at the same
time must be the same action, so prescribed units never imitate a free event.
From such a view follow LookAt and a witness for the standard translate.
-/
import FH.TT_Stage
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RiskH.Clip
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.TT
variable {d J : ℕ} [NeZero d] [NeZero J]

/-- some unit of the action lies in X at time t -/
def Seen (X : Finset Cell) (t : ℝ) (a : Ac d) : Prop := ∃ u ∈ uo a, vis d X t u.1

structure Vs (X : Finset Cell) (h : History) (ω : HB d J) : Prop where
  word : ∀ z ∈ X, ∀ t ∈ cellTime z.2, vl ω.1 (tp d z.1) (md J t) = wordAt h.w h.acts t z.1
  see : ∀ t v, seen d X h t v ↔ ∃ a, (md J t,a) ∈ acs ω.1 ∧ v ∈ uo a ∧ vis d X t v.1
  pin : ∀ t, seenP X h t ↔ ∃ a, (md J t,a) ∈ acs ω.1 ∧ isPn a = true ∧ Seen X t a
  one : ∀ t a a', (md J t,a) ∈ acs ω.1 → (md J t,a') ∈ acs ω.1 → Seen X t a → Seen X t a' → a = a'
  neutral : ∀ t p, (md J t,.inr p) ∈ acs ω.1 → Seen X t (.inr p : Ac d) →
    ∃ v, p = ([v],some 0,decide ((0:ℤ) ≠ 0))

variable {X : Finset Cell} {h : History} {ω : HB d J}

theorem Vs.ev_iff (hd : 3 ≤ d) (V : Vs X h ω) (t : ℝ) (e : EvT d) :
    isEv X h t e ↔ (md J t,.inl e) ∈ acs ω.1 ∧ ∀ u ∈ uo (.inl e : Ac d), vis d X t u.1 := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := P84S.uo_nonempty (a:=(.inl e : Ac d)) trivial
    obtain ⟨c,m,v',x⟩ := (V.see t v).1 ((a v).1 hv)
    have key : ∀ u ∈ uo (.inl e : Ac d), u ∈ uo c ∧ vis d X t u.1 := by
      intro u hu
      obtain ⟨f,m',u',y⟩ := (V.see t u).1 ((a u).1 hu)
      rw [V.one t c f m m' ⟨v,v',x⟩ ⟨u,u',y⟩]
      exact ⟨u',y⟩
    have p : isPn (.inl e : Ac d) = isPn c := by
      rw [Bool.eq_iff_iff]
      refine Iff.trans b ((V.pin t).trans ⟨?_,fun q => ⟨c,m,q,v,v',x⟩⟩)
      rintro ⟨f,m',q,s⟩
      rwa [V.one t c f m m' ⟨v,v',x⟩ s]
    cases c with
    | inl e' =>
      obtain rfl := evt_inj hd (fun u hu => (key u hu).1) p
      exact ⟨m,fun u hu => (key u hu).2⟩
    | inr c =>
      exfalso
      obtain ⟨v₀,rfl⟩ := V.neutral t c m ⟨v,v',x⟩
      have np : e.1.isPin = false := p
      obtain ⟨e,he⟩ := e
      cases e with
      | pin => simp [FreeEvent.isPin] at np
      | move y c α β α' β' =>
        have k := (key (tp d y,α,α') (by simp [uo,FreeEvent.units])).1
        have l := (key (tp d (nbr y c),β,β') (by simp [uo,FreeEvent.units])).1
        have k := List.mem_singleton.1 k
        have l := List.mem_singleton.1 l
        have r := red_c (congrArg Prod.fst (l.trans k.symm))
        rw [nbr_c] at r
        have dz : (3:ℤ) ≤ d := by exact_mod_cast hd
        cases c
        · have := small_mod r.2 (by simp; omega) (by simp; omega); simp at this
        · have := small_mod r.1 (by simp; omega) (by simp; omega); simp at this
  · rintro ⟨m,s⟩
    obtain ⟨v,hv⟩ := P84S.uo_nonempty (a:=(.inl e : Ac d)) trivial
    have x := s v hv
    refine ⟨fun u => ⟨fun hu => (V.see t u).2 ⟨_,m,hu,s u hu⟩,fun hu => ?_⟩,?_⟩
    · obtain ⟨f,m',u',y⟩ := (V.see t u).1 hu
      rwa [V.one t (.inl e) f m m' ⟨v,hv,x⟩ ⟨u,u',y⟩]
    · refine Iff.trans ⟨fun q => ⟨_,m,q,v,hv,x⟩,?_⟩ (V.pin t).symm
      rintro ⟨f,m',q,y⟩
      rwa [V.one t (.inl e) f m m' ⟨v,hv,x⟩ y]

theorem Vs.look (hd : 3 ≤ d) (V : Vs X h ω) : LookAt X h ω := by
  intro z hz t ht
  refine ⟨V.word z hz t ht,fun e _ s => ?_⟩
  rw [V.ev_iff hd]
  exact ⟨fun m => ⟨m,s⟩,fun m => m.1⟩

theorem Vs.witness (hd : 3 ≤ d) (V : Vs X h ω) (hy : P84S.Indoor d J X) :
    ∃ ν : HB d J, Shw X h ν := by
  classical
  let cut : ℝ → Ac d → Prop := fun t a => Seen X t a ∧ ∃ u ∈ uo a, ¬ vis d X t u.1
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
  have F := V.neutral t
  have S := V.see t
  have O := V.one t
  rw [mt] at E F S O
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
      · obtain ⟨v,rfl⟩ := F _ m ⟨u,hu,uv⟩
        obtain rfl := List.mem_singleton.1 hu
        refine ⟨?_,u,(S u).2 ⟨_,m,hu,uv⟩,rfl⟩
        rintro ⟨f,hf⟩
        obtain ⟨m',s⟩ := (E f).1 hf
        obtain ⟨w,hw⟩ := P84S.uo_nonempty (a:=(.inl f : Ac d)) trivial
        cases O _ _ m m' ⟨u,hu,uv⟩ ⟨w,hw,s w hw⟩
      · have q := Sum.inr.inj q
        subst q
        obtain rfl := List.mem_singleton.1 hu
        refine ⟨?_,u,(S u).2 ⟨a₀,m,hv,uv⟩,rfl⟩
        rintro ⟨f,hf⟩
        obtain ⟨m',s⟩ := (E f).1 hf
        obtain ⟨w,hw⟩ := P84S.uo_nonempty (a:=(.inl f : Ac d)) trivial
        have o := O _ _ m m' ⟨u,hv,uv⟩ ⟨w,hw,s w hw⟩
        subst o
        obtain ⟨_,w,hw,n⟩ := k
        exact n (s w hw)
    · rintro ⟨n,v,hv,rfl⟩
      obtain ⟨a,m,v',x⟩ := (S v).1 hv
      by_cases k : cut t a
      · exact .inr ⟨_,m,k,v,v',rfl⟩
      · cases a with
        | inl e =>
          exact (n ⟨e,(E e).2 ⟨m,fun w hw => by
            by_contra q
            exact k ⟨⟨v,v',x⟩,w,hw,q⟩⟩⟩).elim
        | inr p =>
          obtain ⟨w,rfl⟩ := F _ m ⟨v,v',x⟩
          obtain rfl := List.mem_singleton.1 v'
          exact .inl ⟨m,k⟩

variable {ω' : HB d J} {a : Site} {j : ℤ}

theorem Vs.carry (C : Carry X a j ω ω') (V : Vs X h ω) :
    Vs (shiftCells a j X) (h.shift a j) ω' := by
  have sp : ∀ t : ℝ, t = (t-j)+j := fun t => (sub_add_cancel _ _).symm
  have one_surj : ∀ v : Pl d × Letter × Letter, ∃ u, TT.one a u = v :=
    fun v => ⟨((mv a).symm v.1,v.2),Prod.ext ((mv a).apply_symm_apply _) rfl⟩
  have ac_surj : ∀ f : Ac d, ∃ e, ac a e = f := fun f => ⟨ac (-a) f,ac_back' a f⟩
  have look : ∀ (t : ℝ) (c : Ac d), Seen (shiftCells a j X) (t+j) (ac a c) ↔ Seen X t c := by
    intro t c
    constructor
    · rintro ⟨v,hv,x⟩
      obtain ⟨u,rfl⟩ := one_surj v
      exact ⟨u,mem_uo.1 hv,(vis_shift (a:=a) (j:=j) t u.1).1 x⟩
    · rintro ⟨u,hu,x⟩
      exact ⟨TT.one a u,mem_uo.2 hu,(vis_shift (a:=a) (j:=j) t u.1).2 x⟩
  have col : ∀ {t : ℝ} {c : Ac d}, Seen X t c → ∃ x, (x,⌊t⌋) ∈ X := fun ⟨_,_,x,hx,_⟩ => ⟨x,hx⟩
  constructor
  · intro z hz t ht
    obtain ⟨y,s,hy,hs,e1,rfl⟩ := cell_shift hz ht
    rw [e1,← mv_tp,C.vl s ⟨y,hy⟩,word_shift]
    exact V.word _ hy s hs
  · intro t v
    obtain ⟨u,rfl⟩ := one_surj v
    rw [sp t]
    generalize t-(j:ℝ) = s
    rw [seen_shift,V.see]
    constructor
    · rintro ⟨e,m,hu,y,hy,q⟩
      exact ⟨ac a e,(C.act s ⟨y,hy⟩ e).1 m,mem_uo.2 hu,(vis_shift (a:=a) (j:=j) s u.1).2 ⟨y,hy,q⟩⟩
    · rintro ⟨f,m,hu,x⟩
      obtain ⟨e,rfl⟩ := ac_surj f
      obtain ⟨y,hy,q⟩ := (vis_shift (a:=a) (j:=j) s u.1).1 x
      exact ⟨e,(C.act s ⟨y,hy⟩ e).2 m,mem_uo.1 hu,y,hy,q⟩
  · intro t
    rw [sp t]
    generalize t-(j:ℝ) = s
    rw [seenP_shift,V.pin]
    constructor
    · rintro ⟨e,m,p,x⟩
      exact ⟨ac a e,(C.act s (col x) e).1 m,(pn_ac a e).trans p,(look s e).2 x⟩
    · rintro ⟨f,m,p,x⟩
      obtain ⟨e,rfl⟩ := ac_surj f
      have x := (look s e).1 x
      exact ⟨e,(C.act s (col x) e).2 m,(pn_ac a e).symm.trans p,x⟩
  · intro t f f' m m' x x'
    obtain ⟨e,rfl⟩ := ac_surj f
    obtain ⟨e',rfl⟩ := ac_surj f'
    rw [sp t] at m m' x x'
    generalize t-(j:ℝ) = s at m m' x x'
    have x := (look s e).1 x
    have x' := (look s e').1 x'
    rw [V.one s e e' ((C.act s (col x) e).2 m) ((C.act s (col x') e').2 m') x x']
  · intro t p m x
    obtain ⟨e,he⟩ := ac_surj (.inr p)
    rw [← he] at m x
    rw [sp t] at m x
    generalize t-(j:ℝ) = s at m x
    have x := (look s e).1 x
    cases e with
    | inl e => cases he
    | inr q =>
      obtain ⟨v,rfl⟩ := V.neutral s q ((C.act s (col x) _).2 m) x
      exact ⟨TT.one a v,(Sum.inr.inj he).symm⟩

/-- the witness at the standard place -/
theorem Vs.standard (hd : 3 ≤ d) (hJ : 4 ≤ J) (hf : fits d J X) (V : Vs X h ω)
    (cl : PA.cls J ω.1) :
    ∃ ν : HB d J, Shw (shiftCells (sA d X) (sT J X) X) (h.shift (sA d X) (sT J X)) ν := by
  obtain ⟨_,ω',_,Q,_⟩ := move (TT.inside hJ hf) ω cl (sA d X)
  exact (V.carry Q).witness hd (P84S.indoor hJ hf)

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.Vs.look
#print axioms FH.RiskH.Clip.Vs.standard
