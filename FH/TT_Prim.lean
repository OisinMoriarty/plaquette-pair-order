/-
TT: **the actual primitive labels are translation covariant**, in any position on the torus. The signs
of the matrix elements cancel round the period (FH.CY_ZTurn, FH.CY_HJet: `Orbit.sw_eq`).
-/
import FH.TT_Loc
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.CN FH.C
open FH.CT (Role Token role token See)
open FH.CT.Gate (node_mem mid_mem)
open FH.CT.Tags (hasV hasW V W station endPt level seen)
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {w : Site} {c : Fin (J+1)}
  {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params} {κ g : ℝ}
  {a : Board d} {θ ν : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

/-! ### supports -/
def nodeE (a : Board d) (c : Fin (J+1)) : Pl d × Fin J ≃ Pl d × Fin J := a.nodes c
theorem im_mem (ha : a.site = mv w) (z : Pl d × Fin J) : (base w c z : Sl d × Fin J) ∈ a.image c Z ↔ (z : Sl d × Fin J) ∈ Z := by
  have e : (base w c z : Sl d × Fin J) = a.nodes c z := by
    change (mv w z.1,advance c z.2) = (a.site z.1,advance c z.2); rw [ha]; rfl
  rw [e,Board.image,Finset.mem_map_equiv]
  exact iff_of_eq (congrArg (· ∈ Z) ((a.nodes c).symm_apply_apply (z : Sl d × Fin J)))
theorem sz_rc (ha : a.site = mv w) (z : RC d J) : rc w c z ∈ SZr d J (a.image c Z) ↔ z ∈ SZr d J Z := by
  obtain ⟨z,k⟩ := z
  rw [rc_apply]
  cases k with
  | none =>
    refine (node_mem (Z:=a.image c Z)).trans ((im_mem ha z).trans (node_mem (Z:=Z)).symm)
  | some i =>
    refine (mid_mem (Z:=a.image c Z)).trans (Iff.trans ?_ (mid_mem (Z:=Z)).symm)
    refine or_congr (im_mem ha z) ?_
    have := im_mem (Z:=Z) (c:=c) ha (nxt z i)
    rwa [← nxt_base] at this
theorem sz_im (ha : a.site = mv w) : SZr d J (a.image c Z) = (SZr d J Z).image (rc w c) := by
  ext y
  obtain ⟨z,rfl⟩ := (rc w c).surjective y
  rw [sz_rc ha,Finset.mem_image]
  exact ⟨fun h => ⟨z,h,rfl⟩,fun ⟨u,h,e⟩ => (rc w c).injective e ▸ h⟩

theorem conn_im (ha : a.site = mv w) (g : A.Hist.CConn (cadj (nbS d) J true) Z) :
    A.Hist.CConn (cadj (nbS d) J true) (a.image c Z) := by
  have e : ∀ z : Sl d × Fin J, a.nodes c z = (base w c z : Pl d × Fin J) := fun z => by
    change (a.site z.1,advance c z.2) = (mv w z.1,advance c z.2); rw [ha]; rfl
  refine ⟨g.1.map,fun x hx y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  clear hx hy
  have m := g.2 u hu v hv
  clear hu hv
  induction m with
  | refl => exact .refl
  | @tail p q _ h ih =>
    obtain ⟨hb,hc,he⟩ := h
    refine ih.tail ⟨Finset.mem_map_of_mem _ hb,Finset.mem_map_of_mem _ hc,?_⟩
    rw [PB.cadj_iff] at he ⊢
    change ∃ i, nxt (a.nodes c p : Pl d × Fin J) i = a.nodes c q ∨ nxt (a.nodes c q : Pl d × Fin J) i = a.nodes c p
    rw [e,e]
    simp only [nxt_base]
    obtain ⟨i,k|k⟩ := he
    · exact ⟨i,.inl (congrArg (base w c) k)⟩
    · exact ⟨i,.inr (congrArg (base w c) k)⟩

/-! ### marks -/
theorem lvl_turn (χ : Bool) (t : ℝ) (m : ℤ) : PA.tj J (lvl χ (turn c t) + m) = advance c (PA.tj J (lvl χ t + m)) := by
  obtain ⟨k,h⟩ := floor_turn c t
  rw [h,CT.Gate.lvl_slide,adv_tj]
  exact tj_congr ⟨k,by ring⟩
theorem st_turn (χ : Bool) (x : Pl d) (t : ℝ) :
    (station (mv w x) (lvl χ (turn c t)) : RC d J) = rc w c (station x (lvl χ t)) :=
  Prod.ext (Prod.ext rfl (by have := lvl_turn (c:=c) χ t (-1); exact this)) rfl

theorem lev_turn (χ : Bool) (j : Fin J) : level (advance c j) χ = turn c (level j χ) := by
  have k : ∀ i : Fin J, ((advance c i).val:ℝ) = turn c (i.val:ℝ) := by
    intro i
    have := partition_at c
    rw [advance_val]; unfold turn
    by_cases h : i.val < c.val
    · rw [if_pos h,if_pos (by exact_mod_cast h)]; push_cast; rfl
    · rw [if_neg h,if_neg (by exact_mod_cast h),Nat.cast_sub (not_lt.1 h)]
  unfold level
  cases χ
  · simp only [Bool.false_eq_true,if_false]
    have e : ∀ i : Fin J, (i.val+1)%J = (PA.tj J (i.val+1)).val := by
      intro i
      change _ = (((i.val:ℤ)+1)%J).toNat
      have : ((i.val:ℤ)+1)%J = (((i.val+1)%J : ℕ):ℤ) := by push_cast; rfl
      rw [this,Int.toNat_natCast]
    rw [e,e,← k,adv_tj]
    obtain ⟨l,h⟩ := adv_val c j
    refine congrArg (fun i : Fin J => (i.val:ℝ)) (tj_congr ⟨l,by rw [h]; ring⟩)
  · simp only [if_true]; exact k j

theorem wire_turn {x : Pl d} {j : Fin J} {z : Token d J} (h : W x j z) : W (mv w x) (advance c j) (tok w c z) := by
  obtain ⟨l,e⟩ := adv_val c j
  have s : ∀ m : ℤ, (station (mv w x) ((advance c j).val+m) : RC d J) = rc w c (station x (j.val+m)) := by
    intro m
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change PA.tj J (((advance c j).val:ℤ)+m-1) = advance c (PA.tj J ((j.val:ℤ)+m-1))
    rw [adv_tj]
    exact tj_congr ⟨l,by rw [e]; ring⟩
  have s0 := s 0
  rw [add_zero,add_zero] at s0
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .inl (Prod.ext s0 rfl)
  · exact .inr (.inl (Prod.ext (s 1) rfl))
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl (Prod.ext s0 rfl))))
  · exact .inr (.inr (.inr (.inr (Prod.ext (s 1) rfl))))

theorem vert_turn (ha : a.site = mv w) (hD : D.Good) (v : (Ysy b ε hor d).V) (χ : Bool) {x : Pl d} {t : ℝ} {p q : Letter} {s : ℤ}
    {z : Token d J} (h : V ((Ysy b ε hor d).X v.1) x (lvl χ t) t p q s z) :
    V ((Ysy b ε hor d).X (a.route.letM v.1)) (mv w x) (lvl χ (turn c t)) (turn c t) p q s (tok w c z) := by
  have hit : ∀ y : Pl d, (mv w y : Sl d) ∈ (Ysy b ε hor d).X (a.route.letM v.1) ↔ (y : Sl d) ∈ (Ysy b ε hor d).X v.1 := by
    intro y
    have := a.hits (b:=b) (ε:=ε) (hor:=hor) hD v y
    rwa [ha] at this
  rcases h with rfl|rfl|rfl|rfl|⟨p,hm,rfl⟩
  · exact .inl (Prod.ext (cellR_rot w c x t) rfl)
  · exact .inr (.inl (Prod.ext (st_turn χ x t) rfl))
  · exact .inr (.inr (.inl (Prod.ext (cellR_rot w c x t) rfl)))
  · exact .inr (.inr (.inr (.inl (Prod.ext (st_turn χ x t) rfl))))
  · refine .inr (.inr (.inr (.inr ⟨p,?_,?_⟩)))
    · have e := nxt_base w c ((x,PA.tj J (lvl χ t)) : Pl d × Fin J) p.1.castSucc
      have f := lvl_turn (c:=c) χ t 0
      rw [add_zero,add_zero] at f
      rw [f]
      rw [base_apply] at e
      dsimp only at e
      rw [e]
      exact (hit _).2 hm
    · refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
      have := lvl_turn (c:=c) χ t (-(if p.2 then 1 else 0))
      rw [← sub_eq_add_neg,← sub_eq_add_neg] at this
      exact this

theorem orb_sends (ha : a.site = mv w) (hD : D.Good) (h : Orbit a c θ ν) (χ : Bool) :
    Sends w c (mkB b ε hor d J (θ,χ)) (mkB b ε hor d J (ν,χ)) := by
  intro z hz
  have m : See (mkB b ε hor d J (θ,χ)) (token z) := ⟨_,hz,rfl⟩
  refine (seen h.periodic.1).2 (((seen h.hu.1).1 m).imp ?_ ?_)
  · rintro ⟨i,x,hx,hv⟩
    obtain ⟨q,hq⟩ := h.matching hD
    obtain ⟨ht,vm⟩ := hq i
    have hx' : (mv w x : Sl d) ∈ (Ysy b ε hor d).X (ν.1.2.1 (q i)).1 := by
      rw [vm.letter]
      have := a.hits (b:=b) (ε:=ε) (hor:=hor) hD (θ.1.2.1 i) x
      rw [ha] at this
      exact this.2 hx
    refine ⟨q i,mv w x,hx',?_⟩
    have r : ∀ f : Sl d → b.Λ, relocate a.site f (mv w x) = f x := fun f => by
      rw [← ha]; exact relocate_at a.site f x
    rw [vm.letter,vm.before,vm.after,ht]
    erw [r,r]
    have e : (a.route.letM (θ.1.2.1 i).1).src = (θ.1.2.1 i).1.src := a.route.src _
    rw [e]
    exact vert_turn ha hD _ χ hv
  · rintro ⟨⟨x,j⟩,q,hv⟩
    refine ⟨(mv w x,advance c j),?_,wire_turn hv⟩
    have hl : 0 ≤ level j χ ∧ level j χ < J := by
      unfold level
      cases χ
      · simp only [Bool.false_eq_true,if_false]
        exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.mod_lt _ (NeZero.pos J)⟩
      · simp only [if_true]
        exact ⟨Nat.cast_nonneg _,by exact_mod_cast j.2⟩
    have := h.value hD hl x
    rw [ha] at this
    change stt ν (level (advance c j) χ) (mv w x) ≠ none
    rw [lev_turn]
    exact fun n => q (this.symm.trans n)

theorem orb_no (h : Orbit a c θ ν) (χ : Bool) : ∀ u ∈ unB (mkB b ε hor d J (θ,χ)), ∀ n : ℕ, u.1 ≠ n := by
  intro u hu n
  obtain ⟨z,hz,e⟩ := mem_unB.1 hu
  cases z with
  | ps x j => cases e
  | ed y n b => cases e
  | un x t l m s =>
    have e := Option.some.inj e
    subst e
    have s := (seen (b:=b) (ε:=ε) (hor:=hor) h.hu.1).1 (⟨_,hz,rfl⟩ : See (mkB b ε hor d J (θ,χ)) (token (.un x t l m s)))
    have key : ∃ i, θ.2 i = t.1 := by
      rcases s with ⟨i,_,_,k|k|k|k|⟨_,_,k⟩⟩|⟨_,_,k|k|k|k|k⟩ <;> have r := congrArg Prod.snd k <;>
        simp only [token,role,Role.un.injEq,reduceCtorEq] at r
      exact ⟨i,r.1⟩
    obtain ⟨i,k⟩ := key
    change t.1 ≠ n
    rw [← k]
    exact (h.hu.2 i).neq n

theorem sends_cut {G G' : Finset (MkB d J)} (h : Sends w c G G') {X X' : Finset (RC d J)}
    (e : ∀ z, rc w c z ∈ X' ↔ z ∈ X) :
    Sends w c (G.filter fun z => z.cell ∈ X) (G'.filter fun z => z.cell ∈ X') := by
  intro z hz
  obtain ⟨hz,m⟩ := Finset.mem_filter.1 hz
  obtain ⟨z',hz',k⟩ := h z hz
  refine ⟨z',Finset.mem_filter.2 ⟨hz',?_⟩,k⟩
  rw [show z'.cell = rc w c z.cell from congrArg Prod.fst k]
  exact (e _).2 m

set_option maxHeartbeats 1000000 in
theorem orb_marks (ha : a.site = mv w) (hD : D.Good) (h : Orbit a c θ ν) (χ : Bool) :
    MR w c ((mkB b ε hor d J (orient (θ,χ))).filter fun z => z.cell ∈ SZr d J Z)
      ((mkB b ε hor d J (orient (ν,χ))).filter fun z => z.cell ∈ SZr d J (a.image c Z)) := by
  have h' := h.rev hD
  have ha' : a.rev.site = mv (-w) := by
    change a.site.symm = _; rw [ha]; exact Equiv.ext fun x => mv_symm w x
  have e₁ : orient (θ,χ) = (θ,χ) := orient_fixed _ h'.noTicks
  have e₂ : orient (ν,χ) = (ν,χ) := orient_fixed _ h.noTicks
  rw [e₁,e₂]
  have sub : ∀ {G : Finset (MkB d J)} {X : Finset (RC d J)} {u}, u ∈ unB (G.filter fun z => z.cell ∈ X) → u ∈ unB G := by
    intro G X u hu
    obtain ⟨z,hz,e⟩ := mem_unB.1 hu
    exact mem_unB.2 ⟨z,(Finset.mem_filter.1 hz).1,e⟩
  have s₁ := orb_sends ha hD h χ
  have s₂ := orb_sends ha' hD h' χ
  have n₁ := orb_no h χ
  have n₂ := orb_no h' χ
  generalize mkB b ε hor d J (θ,χ) = G at *
  generalize mkB b ε hor d J (ν,χ) = G' at *
  have z₁ : ∀ z, rc w c z ∈ SZr d J (a.image c Z) ↔ z ∈ SZr d J Z := sz_rc ha
  have z₂ : ∀ z, rc (-w) (other c) z ∈ SZr d J Z ↔ z ∈ SZr d J (a.image c Z) := by
    intro z
    have := sz_rc (c:=other c) (Z:=a.image c Z) ha' z
    rwa [Board.image_back] at this
  exact ⟨sends_cut s₁ z₁,sends_cut s₂ z₂,fun u hu => n₁ u (sub hu) _,fun u hu => n₂ u (sub hu) _⟩

/-! ### the veto -/
theorem near_zero (θ : (Ysy b ε hor d).Ω) (hs : θ.2 ∈ Simp θ.1.1 J) {ω : Hs d} (hc : Can J ω) (x : Pl d) :
    ∃ t : ℝ, 0 < t ∧ t < J ∧ stt θ t (x : Sl d) = stt θ 0 x ∧ vl ω x t = vl ω x 0 := by
  have jp : (0:ℝ) < J := dpos
  obtain ⟨s,h0,h1,h2,h3⟩ := R6.gap θ.2 ω.2 jp
  have f : ∀ i, ¬ θ.2 i ≤ s/2 := fun i => by linarith [h2 i (hs.1 i).1]
  have k : ∀ i, ¬ ω.2 i ≤ s/2 := fun i => by linarith [h3 i (hc.tm i).1]
  refine ⟨s/2,by linarith,by linarith,?_,?_⟩
  · have e : Nt θ.2 (s/2) = Nt θ.2 0 := by
      unfold Nt
      refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
      exact iff_of_false (f i) (not_le.2 (hs.1 i).1)
    unfold stt; rw [e]
  · rw [vl_none fun j hj => absurd hj (k j),vl_none fun j hj => absurd hj (not_le.2 (hc.tm j).1)]

theorem veto_go (ha : a.site = mv w) (hD : D.Good) (h : Orbit a c θ ν) {ω ω' : Hs d} (r : Rot w c ω ω')
    (v : veto b ε hor d J ω θ) : veto b ε hor d J ω' ν := by
  have val : ∀ {t : ℝ}, 0 ≤ t ∧ t < J → ∀ x : Pl d, stt ν (turn c t) (mv w x : Sl d) = stt θ t x := by
    intro t ht x
    have := h.value hD ht x
    rwa [ha] at this
  constructor
  · intro i y m s
    obtain ⟨x,rfl⟩ := (mv w).surjective y
    have mem : (ω'.2 i,ω'.1.2.2 i) ∈ acs ω' := mem_acs'.2 ⟨i,rfl⟩
    have ti := r.can'.tm i
    have back := (r.symm.act _ ti.1.le ti.2).1 mem
    obtain ⟨k,hk⟩ := mem_acs'.1 back
    have e : tk w c (ω.2 k,ω.1.2.2 k) = (ω'.2 i,ω'.1.2.2 i) := by rw [hk]; exact tk_back' ti
    have e1 : turn c (ω.2 k) = ω'.2 i := congrArg Prod.fst e
    have e2 : ac w (ω.1.2.2 k) = ω'.1.2.2 i := congrArg Prod.snd e
    have tk' := r.can.tm k
    rw [← e1,val ⟨tk'.1.le,tk'.2⟩]
    rw [← e2,mk_ac] at m
    refine v.1 k x m (P84S.at_iff.2 ?_)
    obtain ⟨u,hu,eu⟩ := P84S.at_iff.1 s
    rw [← e2,uo_ac] at hu
    obtain ⟨u',hu',rfl⟩ := List.mem_map.1 hu
    exact ⟨u',hu',(mv w).injective eu⟩
  · intro y t' h0 h1 hs
    obtain ⟨x,rfl⟩ := (mv w).surjective y
    have ht := turn_mem (other c) (t:=t') ⟨h0.le,h1⟩
    have e : turn c (turn (other c) t') = t' := by
      have := turn_back (other c) (t:=t') ⟨h0.le,h1⟩
      rwa [other_other] at this
    rw [← e] at hs ⊢
    rw [val ht] at hs
    rw [r.vl _ _ ht.1 ht.2]
    rcases ht.1.eq_or_lt with q|q
    · rw [← q] at hs ⊢
      obtain ⟨t,a0,a1,a2,a3⟩ := near_zero θ h.hu.1 r.can x
      rw [← a3]; exact v.2 x t a0 a1 (by rw [a2]; exact hs)
    · exact v.2 x _ q ht.2 hs

theorem veto_iff (ha : a.site = mv w) (hD : D.Good) (h : Orbit a c θ ν) {ω ω' : Hs d} (r : Rot w c ω ω') :
    veto b ε hor d J ω θ ↔ veto b ε hor d J ω' ν := by
  have ha' : a.rev.site = mv (-w) := by
    change a.site.symm = _; rw [ha]; exact Equiv.ext fun x => mv_symm w x
  exact ⟨veto_go ha hD h r,veto_go ha' hD (h.rev hD) r.symm⟩

/-! ### the labels -/
local notation "𝐅" => F0B b ε P hor d J κ g

def Lab (w : Site) (c : Fin (J+1)) (X : Finset (RC d J)) (Z Z' : (𝐅).ι) : Prop :=
  SZr d J Z.val ⊆ X ∧ Z'.val = (board (d:=d) w).image c Z.val

theorem make (hD : D.Good) (ha : a.site = mv w) (Z : (𝐅).ι) : ∃ Z' : (𝐅).ι, Z'.val = a.image c Z.val := by
  have e := a.activity (b:=b) (ε:=ε) (hor:=hor) hD c Z.val P κ
  have m := Z.2.2.2
  rw [← e] at m
  exact ⟨⟨a.image c Z.val,Z.2.1.map,conn_im ha Z.2.2.1,m⟩,rfl⟩

theorem lab_fam (hD : D.Good) {R₁ R₂ : ℝ} (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J) (a₀ : ℝ × ℝ × ℝ) {ρ : ℝ}
    (h₁ : 4*(ρ+1/2) < d) (h₂ : 4*(ρ+1/2) < J) :
    FR (iso w c P hor (g:=g) h₃ h a₀ h₁ h₂) (famC (𝐅)) (famC (𝐅))
      (Lab (b:=b) (ε:=ε) (hor:=hor) (P:=P) (κ:=κ) (g:=g) w c (Bl a₀ ρ)) := by
  have hb : (board (d:=d) w).site = mv w := rfl
  have hb' : (board (d:=d) w).rev.site = mv (-w) := Equiv.ext fun x => mv_symm w x
  constructor
  · constructor
    · intro Z u
      obtain ⟨Z',e⟩ := make (c:=c) (g:=g) hD hb Z
      exact ⟨Z',u,e⟩
    · intro Z' u
      obtain ⟨Z,e⟩ := make (c:=other c) (g:=g) hD hb' Z'
      have back : (board (d:=d) w).image c Z.val = Z'.val := by
        rw [e]
        have := (board (d:=d) w).rev.image_back (other c) Z'.val
        rwa [other_other] at this
      refine ⟨Z,?_,back.symm⟩
      intro z hz
      have m := (sz_rc (c:=c) (Z:=Z.val) hb z).2 hz
      rw [back] at m
      have m' : rc w c z ∈ (Finset.image (β:=RC d J) (rc w c) (Bl (d:=d) (J:=J) a₀ ρ)) := u m
      obtain ⟨y,hy,q⟩ := Finset.mem_image.1 m'
      exact (rc w c).injective q ▸ hy
    · intro Z U V p q
      exact Subtype.ext (p.2.trans q.2.symm)
    · intro Z U V p q
      apply Subtype.ext
      rw [← (board (d:=d) w).image_back c Z.val,← (board (d:=d) w).image_back c U.val,← p.2,← q.2]
  · rintro ⟨Z,m⟩ ⟨Z',m'⟩ v
    have hA : Z' = (board (d:=d) w).image c Z := v.2
    subst Z'
    refine ⟨v.1,?_,?_,(Finset.card_map _).symm,F0B_inside b ε P hor d J κ g _,?_⟩
    · exact (sz_im hb).trans (congrArg (fun i => @Finset.image _ _ i (rc w c) _) (Subsingleton.elim _ _))
    · obtain ⟨x,mx⟩ := m.1
      exact ⟨(x,none),node_mem.2 mx⟩
    · refine ⟨PrimitiveMatch (board (d:=d) w) c Z,Equiv.refl Empty,
        (board (d:=d) w).primitive hD c m.2.2.1 m.2.2.2,fun k => Empty.elim k,?_⟩
      rintro ⟨θ,χ⟩ ⟨ν,χ'⟩ ⟨⟨o,hz⟩,e⟩
      dsimp only at o hz e
      subst χ'
      refine ⟨orb_marks hb hD o χ,fun s s' _ p p' u y => ?_⟩
      change (if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z p.1.1 θ y else 0) =
        if cfg b ε hor d J ((board (d:=d) w).image c Z) ν then f0 b ε P hor d J κ ((board (d:=d) w).image c Z) p'.1.1 ν y else 0
      rw [if_pos (show cfg b ε hor d J Z θ from ⟨o.hw,o.hu.1,by rw [hz]⟩),if_pos (o.cfg hD hz)]
      unfold f0
      rw [(board (d:=d) w).activity hD,o.tilt_eq hD,o.sw_eq hD,o.jet_eq hD,propext (veto_iff hb hD o u.1)]
end FH.TT
#print axioms FH.TT.orb_marks
#print axioms FH.TT.lab_fam
