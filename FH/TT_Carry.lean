/-
TT: from a history at the actual place to its translate at the standard place. An action exactly at the
cut of the clock is first moved slightly (TT_Nudge); the support does not reach that time cell.
-/
import FH.TT_View
import FH.TT_Prim
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.RiskH.Edge (ag inner)
open FH.RiskH.Clip (LookAt)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-- the cut that realizes the integer time translation by j -/
def cutOf (J : ℕ) [NeZero J] (j : ℤ) : Fin (J+1) := ⟨(PA.tj J (-j)).val,by have := (PA.tj J (-j)).2; omega⟩
theorem cutOf_lt (j : ℤ) : (cutOf J j).val < J := (PA.tj J (-j)).2
theorem cutOf_eq (j : ℤ) : ∃ k : ℤ, ((cutOf J j).val:ℤ) = -j + J*k := tj_val' J (-j)
theorem cut_tj (j i : ℤ) : advance (cutOf J j) (PA.tj J i) = PA.tj J (i+j) := by
  obtain ⟨k,h⟩ := cutOf_eq (J:=J) j
  rw [adv_tj]
  exact tj_congr ⟨-k,by rw [h]; ring⟩
theorem cut_md (j : ℤ) (t : ℝ) : turn (cutOf J j) (md J t) = md J (t+j) := by
  obtain ⟨k,h⟩ := cutOf_eq (J:=J) j
  obtain ⟨l,g⟩ := floor_turn (cutOf J j) (md J t)
  obtain ⟨m,e⟩ := md_ex (J:=J) t
  have p := turn_mem (cutOf J j) (md_pos (J:=J) t)
  refine (md_uniq p.1 p.2 (k:=m-k+l) ?_).symm
  have h' : (((cutOf J j).val:ℤ):ℝ) = ((-j+J*k:ℤ):ℝ) := by rw [h]
  rw [g,e]; push_cast at h' ⊢; linear_combination -h'

/-- the histories correspond at the times of X -/
structure Carry (X : Finset Cell) (a : Site) (j : ℤ) (ω ω' : HB d J) : Prop where
  act : ∀ t : ℝ, (∃ x, (x,⌊t⌋) ∈ X) → ∀ e : Ac d, (md J t,e) ∈ acs ω.1 ↔ (md J (t+j),ac a e) ∈ acs ω'.1
  vl : ∀ t : ℝ, (∃ x, (x,⌊t⌋) ∈ X) → ∀ x : Pl d, PA.vl ω'.1 (mv a x) (md J (t+j)) = PA.vl ω.1 x (md J t)

variable {X : Finset Cell} {h : History} {ω ω' : HB d J} {a : Site} {j : ℤ}

theorem in_shift (x : Site) (i : ℤ) : (x+a,i+j) ∈ shiftCells a j X ↔ (x,i) ∈ X := by
  unfold shiftCells
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z,hz,e⟩
    have e1 := congrArg (fun q : Cell => q.1.1) e; have e2 := congrArg (fun q : Cell => q.1.2) e
    have e3 := congrArg Prod.snd e
    simp only [Prod.fst_add,Prod.snd_add] at e1 e2 e3
    have : z = (x,i) := Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (by dsimp; omega)
    exact this ▸ hz
  · intro m; exact ⟨_,m,rfl⟩
theorem in_shift' (z : Cell) : z ∈ shiftCells a j X ↔ (z.1-a,z.2-j) ∈ X := by
  have := in_shift (X:=X) (a:=a) (j:=j) (z.1-a) (z.2-j)
  rwa [sub_add_cancel,sub_add_cancel] at this
theorem fl_shift (t : ℝ) : ⌊t+j⌋ = ⌊t⌋+j := Int.floor_add_intCast t j
theorem vis_shift (t : ℝ) (p : Pl d) : vis d (shiftCells a j X) (t+j) (mv a p) ↔ vis d X t p := by
  unfold vis
  rw [fl_shift]
  constructor
  · rintro ⟨x,hx,e⟩
    have hx' : (x-a+a,⌊t⌋+j) ∈ shiftCells a j X := by rwa [sub_add_cancel]
    refine ⟨x-a,(in_shift _ _).1 hx',(mv a).injective ?_⟩
    rw [mv_tp,sub_add_cancel,e]
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x+a,(in_shift _ _).2 hx,(mv_tp a x).symm⟩

theorem seen_shift (t : ℝ) (v : Pl d × Letter × Letter) :
    seen d (shiftCells a j X) (h.shift a j) (t+j) (one a v) ↔ seen d X h t v := by
  unfold seen
  constructor
  · rintro ⟨b,hb,ht,u,hu,hx,e⟩
    obtain ⟨b₀,hb₀,rfl⟩ := List.mem_map.1 hb
    obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.1 hu
    have ht : b₀.t = t := add_right_cancel ht
    rw [fl_shift] at hx
    refine ⟨b₀,hb₀,ht,u₀,hu₀,(in_shift (a:=a) (j:=j) _ _).1 hx,one_inj a ?_⟩
    refine e.trans ?_
    exact Prod.ext (mv_tp a u₀.x).symm rfl
  · rintro ⟨b,hb,rfl,u,hu,hx,rfl⟩
    refine ⟨_,List.mem_map_of_mem hb,rfl,_,List.mem_map_of_mem hu,?_,?_⟩
    · rw [fl_shift]; exact (in_shift (a:=a) (j:=j) u.x _).2 hx
    · exact Prod.ext (mv_tp a u.x) rfl
theorem seenP_shift (t : ℝ) : seenP (shiftCells a j X) (h.shift a j) (t+j) ↔ seenP X h t := by
  unfold seenP
  constructor
  · rintro ⟨b,hb,ht,p,u,hu,hx⟩
    obtain ⟨b₀,hb₀,rfl⟩ := List.mem_map.1 hb
    obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.1 hu
    rw [fl_shift] at hx
    exact ⟨b₀,hb₀,add_right_cancel ht,p,u₀,hu₀,(in_shift (a:=a) (j:=j) _ _).1 hx⟩
  · rintro ⟨b,hb,rfl,p,u,hu,hx⟩
    refine ⟨_,List.mem_map_of_mem hb,rfl,p,_,List.mem_map_of_mem hu,?_⟩
    rw [fl_shift]; exact (in_shift (a:=a) (j:=j) u.x _).2 hx
theorem isEv_shift (t : ℝ) (e : EvT d) :
    isEv (shiftCells a j X) (h.shift a j) (t+j) (ev a e) ↔ isEv X h t e := by
  have U : ∀ v, one a v ∈ uo (.inl (ev a e) : Ac d) ↔ v ∈ uo (.inl e : Ac d) := by
    intro v
    change one a v ∈ uo (ac a (.inl e)) ↔ _
    rw [uo_ac]
    exact ⟨fun m => by obtain ⟨u,hu,q⟩ := List.mem_map.1 m; exact one_inj a q ▸ hu,List.mem_map_of_mem⟩
  have P : isPn (.inl (ev a e) : Ac d) = isPn (.inl e : Ac d) := pn_ac a (.inl e)
  unfold isEv
  refine and_congr ?_ (by rw [P,seenP_shift])
  constructor
  · intro q v; rw [← U,q,seen_shift]
  · intro q v
    obtain ⟨u,rfl⟩ : ∃ u, one a u = v := ⟨((mv a).symm v.1,v.2),Prod.ext ((mv a).apply_symm_apply _) rfl⟩
    rw [U,q,seen_shift]
theorem word_shift (t : ℝ) (x : Site) :
    wordAt (h.shift a j).w (h.shift a j).acts (t+j) (x+a) = wordAt h.w h.acts t x := wordAt_shift a j h t x
theorem cell_shift {z : Cell} (hz : z ∈ shiftCells a j X) {t : ℝ} (ht : t ∈ cellTime z.2) :
    ∃ y s, (y,⌊s⌋) ∈ X ∧ s ∈ cellTime ⌊s⌋ ∧ z.1 = y+a ∧ t = s+j := by
  refine ⟨z.1-a,t-j,?_,⟨Int.floor_le _,Int.lt_floor_add_one _⟩,(sub_add_cancel _ _).symm,(sub_add_cancel _ _).symm⟩
  have : ⌊t-(j:ℝ)⌋ = z.2-j := by
    rw [Int.floor_sub_intCast,Int.floor_eq_iff.mpr ⟨ht.1,ht.2⟩]
  rw [this]; exact (in_shift' z).1 hz

theorem Carry.look (C : Carry X a j ω ω') (L : LookAt X h ω) : LookAt (shiftCells a j X) (h.shift a j) ω' := by
  intro z hz t ht
  obtain ⟨y,s,hy,hs,e1,rfl⟩ := cell_shift hz ht
  have hx : ∃ x, (x,⌊s⌋) ∈ X := ⟨y,hy⟩
  obtain ⟨L1,L2⟩ := L _ hy s hs
  rw [e1,← mv_tp,C.vl s hx,word_shift]
  refine ⟨L1,fun f hf hw => ?_⟩
  obtain ⟨e,rfl⟩ : ∃ e, ev a e = f := ⟨ev (-a) f,by have := ev_back (-a) f; rwa [neg_neg] at this⟩
  have U : ∀ u ∈ uo (.inl e : Ac d), one a u ∈ uo (.inl (ev a e) : Ac d) := fun u hu => by
    change _ ∈ uo (ac a (.inl e)); rw [uo_ac]; exact List.mem_map_of_mem hu
  have := L2 e ?_ ?_
  · rw [isEv_shift,← this,C.act s hx]; rfl
  · obtain ⟨u,hu,q⟩ := hf
    change u ∈ uo (ac a (.inl e)) at hu
    rw [uo_ac] at hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hu
    exact ⟨v,hv,(mv a).injective q⟩
  · intro u hu
    exact (vis_shift (a:=a) (j:=j) s u.1).1 (hw _ (U u hu))

theorem Carry.view (C : Carry X a j ω ω') (V : Vw X h ω) : Vw (shiftCells a j X) (h.shift a j) ω' := by
  have sp : ∀ t : ℝ, t = (t-j)+j := fun t => (sub_add_cancel _ _).symm
  have col : ∀ {t p}, vis d (shiftCells a j X) t p → ∃ x, (x,⌊t-(j:ℝ)⌋) ∈ X := by
    rintro t p ⟨x,hx,_⟩
    rw [Int.floor_sub_intCast]; exact ⟨_,(in_shift' _).1 hx⟩
  have one_surj : ∀ v : Pl d × Letter × Letter, ∃ u, one a u = v :=
    fun v => ⟨((mv a).symm v.1,v.2),Prod.ext ((mv a).apply_symm_apply _) rfl⟩
  have ev_surj : ∀ f : EvT d, ∃ e, ev a e = f := fun f => ⟨ev (-a) f,by have := ev_back (-a) f; rwa [neg_neg] at this⟩
  have mem : ∀ (e : Ac d) u, one a u ∈ uo (ac a e) ↔ u ∈ uo e := by
    intro e u
    rw [uo_ac]
    exact ⟨fun m => by obtain ⟨v,hv,q⟩ := List.mem_map.1 m; exact one_inj a q ▸ hv,List.mem_map_of_mem⟩
  have memv : ∀ (e : EvT d) u, one a u ∈ uo (.inl (ev a e) : Ac d) ↔ u ∈ uo (.inl e : Ac d) := fun e u => mem (.inl e) u
  have act : ∀ t : ℝ, (∃ x, (x,⌊t⌋) ∈ X) → ∀ e : EvT d, (md J t,.inl e) ∈ acs ω.1 ↔ (md J (t+j),.inl (ev a e)) ∈ acs ω'.1 :=
    fun t x e => C.act t x (.inl e)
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
    · rintro ⟨e,m,hu,x⟩
      obtain ⟨y,hy,_⟩ := x
      exact ⟨ev a e,(act s ⟨y,hy⟩ e).1 m,(memv e u).2 hu,(vis_shift (a:=a) (j:=j) s u.1).2 ⟨y,hy,by assumption⟩⟩
    · rintro ⟨f,m,hu,x⟩
      obtain ⟨e,rfl⟩ := ev_surj f
      have x := (vis_shift (a:=a) (j:=j) s u.1).1 x
      obtain ⟨y,hy,q⟩ := x
      exact ⟨e,(act s ⟨y,hy⟩ e).2 m,(memv e u).1 hu,y,hy,q⟩
  · intro t
    rw [sp t]
    generalize t-(j:ℝ) = s
    rw [seenP_shift,V.pin]
    constructor
    · rintro ⟨e,m,p,u,hu,y,hy,q⟩
      exact ⟨ev a e,(act s ⟨y,hy⟩ e).1 m,(pn_ac a (.inl e)).trans p,_,(memv e u).2 hu,
        (vis_shift (a:=a) (j:=j) s u.1).2 ⟨y,hy,q⟩⟩
    · rintro ⟨f,m,p,v,hv,x⟩
      obtain ⟨e,rfl⟩ := ev_surj f
      obtain ⟨u,rfl⟩ := one_surj v
      obtain ⟨y,hy,q⟩ := (vis_shift (a:=a) (j:=j) s u.1).1 x
      exact ⟨e,(act s ⟨y,hy⟩ e).2 m,(pn_ac a (.inl e)).symm.trans p,u,(memv e u).1 hv,y,hy,q⟩
  · rintro t ⟨p,hp⟩ f f' m m'
    obtain ⟨p,rfl⟩ := (mv a).surjective p
    obtain ⟨e,rfl⟩ := ev_surj f
    obtain ⟨e',rfl⟩ := ev_surj f'
    rw [sp t] at m m' hp
    generalize t-(j:ℝ) = s at m m' hp
    have hp := (vis_shift (a:=a) (j:=j) s p).1 hp
    obtain ⟨y,hy,q⟩ := hp
    rw [V.one s ⟨p,y,hy,q⟩ e e' ((act s ⟨y,hy⟩ e).2 m) ((act s ⟨y,hy⟩ e').2 m')]
  · rintro t f m ⟨v,hv,x⟩
    obtain ⟨e,rfl⟩ : ∃ e, ac a e = f := ⟨ac (-a) f,ac_back' a f⟩
    obtain ⟨u,rfl⟩ := one_surj v
    rw [sp t] at m x
    generalize t-(j:ℝ) = s at m x
    have x := (vis_shift (a:=a) (j:=j) s u.1).1 x
    obtain ⟨y,hy,q⟩ := x
    obtain ⟨e',rfl⟩ := V.free s e ((C.act s ⟨y,hy⟩ e).2 m) ⟨u,(mem e u).1 hv,y,hy,q⟩
    exact ⟨ev a e',rfl⟩

/-! ### nudge and translate -/
/-- X translated in time stays strictly inside one period -/
def Inside (J : ℕ) (j : ℤ) (X : Finset Cell) : Prop := ∀ z ∈ X, 0 < z.2+j ∧ z.2+j < J

theorem off_cut (hI : Inside J j X) {t : ℝ} (hx : ∃ x, (x,⌊t⌋) ∈ X) :
    ¬ (((cutOf J j).val:ℝ) ≤ md J t ∧ md J t < (cutOf J j).val+1) := by
  rintro ⟨h0,h1⟩
  obtain ⟨x,hx⟩ := hx
  obtain ⟨a0,a1⟩ := hI _ hx
  have f : ⌊md J t⌋ = (cutOf J j).val := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  obtain ⟨m,e⟩ := md_ex (J:=J) t
  have e' : md J t = t + ((J*m:ℤ):ℝ) := by rw [e]; push_cast; ring
  rw [e',Int.floor_add_intCast] at f
  obtain ⟨k,g⟩ := cutOf_eq (J:=J) j
  dsimp only at a0 a1
  have : ⌊t⌋ + j = J*(k-m) := by rw [mul_sub]; omega
  rw [this] at a0 a1
  have jp : (0:ℤ) < J := by exact_mod_cast NeZero.pos J
  have p : 0 < k-m := by
    by_contra q
    have := mul_nonpos_of_nonneg_of_nonpos jp.le (not_lt.1 q)
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ k-m by omega) jp.le
  omega

theorem move (hI : Inside J j X) (ω : HB d J) (cl : cls J ω.1) (a : Site) : ∃ ω₁ ω' : HB d J,
    Rot a (cutOf J j) ω₁.1 ω'.1 ∧ Carry X a j ω ω' ∧
    ∀ S : Finset (RC d J), hul S ⊆ projection d J X → ag S ω ω₁ := by
  obtain ⟨ω₁,can,code,no,same⟩ := nudge ω.2 (cutOf J j).val (cutOf_lt j)
  have reg : Reg (cutOf J j) ω₁ := by
    refine ⟨fun x => ?_,no⟩
    have q : ((cutOf J j).val:ℝ)+1 ≤ J := by exact_mod_cast cutOf_lt (J:=J) j
    rw [(same J fun k => absurd k.2 (not_lt.2 q)).2 x,code]
    exact cl.2 x
  have R := rot_rot (w:=a) can reg
  refine ⟨⟨ω₁,can⟩,⟨_,R.can'⟩,R,⟨?_,?_⟩,?_⟩
  · intro t hx e
    have p := md_pos (J:=J) t
    rw [← (same _ (off_cut hI hx)).1 e]
    have := R.act (md J t,e) p.1 p.2
    rw [this]
    change (turn _ (md J t),ac a e) ∈ _ ↔ _
    rw [cut_md]
  · intro t hx x
    have p := md_pos (J:=J) t
    have := R.vl x (md J t) p.1 p.2
    rw [cut_md] at this
    rw [← (same _ (off_cut hI hx)).2 x]
    exact this
  · intro S hS
    have key : ∀ {x : Pl d} {t : ℝ}, 0 ≤ t → t < J → (cellR (x,t) : RC d J) ∈ S →
        ¬ (((cutOf J j).val:ℝ) ≤ t ∧ t < (cutOf J j).val+1) := by
      intro x t h0 h1 hc
      obtain ⟨z,hz,e⟩ := Finset.mem_image.1 (hS (RiskH.Inset.hul_cell hc))
      have e2 : PA.tj J z.2 = PA.tj J ⌊t⌋ := congrArg Prod.snd e
      obtain ⟨k,hk⟩ : ∃ k : ℤ, ⌊t⌋ = z.2 + J*k := by
        obtain ⟨p,hp⟩ := tj_val' J z.2; obtain ⟨q,hq⟩ := tj_val' J ⌊t⌋
        rw [e2] at hp
        exact ⟨p-q,by rw [mul_sub]; omega⟩
      have m : md J (t-J*k) = t := md_uniq (k:=k) h0 h1 (by ring)
      have f : ⌊t-(J:ℝ)*k⌋ = z.2 := by
        have : t-(J:ℝ)*k = t - ((J*k:ℤ):ℝ) := by push_cast; ring
        rw [this,Int.floor_sub_intCast,hk]; ring
      have := off_cut hI (t:=t-J*k) ⟨z.1,by rw [f]; exact hz⟩
      rwa [m] at this
    refine ⟨fun x t h0 h1 hc => ?_,fun x _ => by rw [show (ω₁.1.2.1 x) = _ from by rw [code]]⟩
    have s := same t (key h0.le h1 hc)
    exact ⟨(s.2 x).symm,fun e _ _ _ => (s.1 e).symm⟩
end FH.TT
#print axioms FH.TT.Carry.look
#print axioms FH.TT.Carry.view
#print axioms FH.TT.move
