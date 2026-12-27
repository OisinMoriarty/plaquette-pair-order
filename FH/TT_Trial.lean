/-
TT: the lift of an actual history (prescribed units of a graph and free events) shows that history in
every small support that contains no mark, wherever it lies, modulo both periods.
-/
import FH.TT_View
import FH.CY_HTurn
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.RiskH.Prim (hit)
open FH.PD (hc)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-- cells inside the window of the cover -/
def InC (d J : ℕ) (X : Finset Cell) : Prop := ∀ z ∈ X, FHG.winS d z.1 ∧ -(J:ℤ) ≤ z.2 ∧ z.2+1 ≤ 2*J

theorem open_in {X : Finset Cell} (h : OpenCell d J X) : InC d J X := by
  obtain ⟨hl,z₀,h₀,hx⟩ := FH.R4.kap_mem h
  rw [lt_min_iff] at hl
  obtain ⟨⟨⟨a1,a2⟩,a3,a4⟩,a5,a6⟩ := (FH.R4.mem_tc z₀).mp h₀
  intro z hz
  obtain ⟨c1,c2,c3⟩ := FH.CN.crd hz hx
  rw [abs_le] at c1 c2 c3
  have p1 : (4*cdiam X:ℤ) < d := by exact_mod_cast hl.1
  have p2 : (4*cdiam X:ℤ) < J := by exact_mod_cast hl.2
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> omega

open Classical in
/-- no copy of a prescribed unit in a mark-free support -/
theorem no_pres {G : FHG.Graph} (hG : FHG.GraphOkT d J G) {X : Finset Cell}
    (hX : Disjoint (hit (FHG.liftM d J G.marks)) X) {q : Timed} (hq : q ∈ prescribed G)
    {o : ℤ × ℤ × ℤ} (ho : -2 ≤ o.2.2 ∧ o.2.2 ≤ 2) {u : Unit1} (hu : u ∈ (FH.P84A.copied d J o q).us)
    (hz : (u.x,⌊q.t+o.2.2*J⌋) ∈ X) : False := by
  obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp hq
  change (G.node v).timed? = some q at hv
  obtain ⟨hu,hwin⟩ := List.mem_filter.mp hu
  obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
  have hwin := of_decide_eq_true hwin
  have hphys : (G.node v).isPhys = true := by
    cases h : G.node v <;> simp_all [FHG.Node.timed?,FHG.Node.isPhys]
  have hsite : u₀.x = (G.node v).site ∧ q.t = (G.node v).time := by
    cases h : G.node v with
    | station x j => rw [h] at hv; simp [FHG.Node.timed?] at hv
    | phys x t a b s c =>
      rw [h] at hv
      obtain rfl := Option.some.inj hv
      simp at hu₀
      exact ⟨by rw [hu₀]; rfl,rfl⟩
  have hm : ((G.node v).site,(G.node v).time) ∈ G.marks := by
    obtain ⟨f,hf⟩ := hG.inc v hphys
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,List.mem_finRange _,?_⟩)
    rcases hf with rfl | rfl <;> simp
  have hJ0 : 0 < J := NeZero.pos J
  have hd := (FH.R4.mem_tc (d:=d) (J:=J) ((G.node v).site,0)).mp (by
    simp only [FHG.tcells,Finset.mem_product]
    exact ⟨(hG.dom v).1,by simp [hJ0]⟩)
  simp only at hd
  have hd0 : 0 < d := NeZero.pos d
  have ho1 : -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2.1 ∧ o.2.1 ≤ 2 := by
    have hw : FHG.winS d (FHG.shU d o u₀).x := hwin
    rw [show (FHG.shU d o u₀).x = (u₀.x.1+o.1*d,u₀.x.2+o.2.1*d) from rfl,hsite.1] at hw
    obtain ⟨a1,a2,a3,a4⟩ := hw
    have d0 : (0:ℤ) < d := by exact_mod_cast hd0
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [hd.1.1.1,hd.1.1.2,hd.1.2.1,hd.1.2.2]
  have hh : ((FHG.shU d o u₀).x,q.t+o.2.2*J) ∈ FHG.liftM d J G.marks := by
    refine List.mem_flatMap.mpr ⟨o,(FH.R4.mem_cps (by norm_num)).mpr
      ⟨⟨ho1.1,ho1.2.1⟩,⟨ho1.2.2.1,ho1.2.2.2⟩,ho⟩,?_⟩
    exact List.mem_map.mpr ⟨_,hm,by rw [← hsite.1,← hsite.2]; rfl⟩
  exact Finset.disjoint_left.mp hX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hh,rfl⟩)) hz

theorem trial_view {G : Finset (MkB d J)} {Γ : FHG.Graph} (hΓ : FHG.GraphOkT d J Γ) (hG : Fits G Γ)
    (hd : 2 ≤ d) {w : PA.KT d} {n : ℕ} {ev : Fin n → EvT d} {ts : Fin n → ℝ} (hs : ts ∈ Simp n J)
    (k : Can J (hc (unB G) w ev ts)) (cl : cls J (hc (unB G) w ev ts)) {X : Finset Cell} (hX : InC d J X)
    (hM : Disjoint (hit (FHG.liftM d J Γ.marks)) X) :
    Vw X (trial d J w Γ ts ev).lift (⟨_,k⟩ : HB d J) := by
  classical
  have d0 : 0 < d := by omega
  have jp : (0:ℝ) < J := dpos
  -- actions of the torus history
  have act : ∀ {t a}, (t,a) ∈ acs (hc (unB G) w ev ts) ↔ (∃ i, ts i = t ∧ a = .inl (ev i)) ∨ (t,a) ∈ unB G := by
    intro t a
    unfold hc
    rw [acs_mkH',(skt_pm _).mem_iff,List.mem_append,List.mem_ofFn]
    refine or_congr_left (exists_congr fun i => ?_)
    rw [Prod.mk.injEq]
    exact and_congr_right fun _ => eq_comm
  have ev' : ∀ {t} {e : EvT d}, (t,.inl e) ∈ acs (hc (unB G) w ev ts) ↔ ∃ i, ts i = t ∧ ev i = e := by
    intro t e
    rw [act]
    constructor
    · rintro (⟨i,p,q⟩|m)
      · exact ⟨i,p,(Sum.inl.inj q).symm⟩
      · obtain ⟨z,_,q⟩ := mem_unB.1 m
        cases z <;> simp [MkB.act] at q
    · rintro ⟨i,p,rfl⟩; exact .inl ⟨i,p,rfl⟩
  have tmod : ∀ (i : Fin n) (l : ℤ), md J (ts i+l*J) = ts i := fun i l =>
    md_uniq (k:=-l) (hs.1 i).1.le (hs.1 i).2 (by push_cast; ring)
  have lifted : ∀ {b : Timed}, b ∈ (trial d J w Γ ts ev).lift.acts ↔
      ∃ o ∈ FHG.cps 3, (-2 ≤ o.2.2 ∧ o.2.2 ≤ 2) ∧ ∃ p ∈ (trial d J w Γ ts ev).base, FH.P84A.copied d J o p = b := by
    intro b
    exact ((FH.R4.chron_perm _).mem_iff).trans FH.P84A.mem_copies
  -- an action seen in the support is a copy of a free event
  have back : ∀ {b : Timed} {u : Unit1}, b ∈ (trial d J w Γ ts ev).lift.acts → u ∈ b.us → (u.x,⌊b.t⌋) ∈ X →
      ∃ i, (md J b.t,.inl (ev i)) ∈ acs (hc (unB G) w ev ts) ∧ (tp d u.x,u.a,u.a') ∈ uo (.inl (ev i) : Ac d) ∧
        b.pin = (ev i).1.isPin := by
    intro b u hb hu hx
    obtain ⟨o,_,ho,q,hq,rfl⟩ := lifted.1 hb
    rcases List.mem_append.mp hq with hq|hq
    · exact (no_pres hΓ hM hq ho hu hx).elim
    · obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hq
      refine ⟨i,?_,?_,rfl⟩
      · rw [ev']; exact ⟨i,(tmod i o.2.2).symm,rfl⟩
      · obtain ⟨hu,_⟩ := List.mem_filter.mp hu
        obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
        refine List.mem_map.2 ⟨u₀,hu₀,?_⟩
        refine Prod.ext ?_ rfl
        refine P84S.tp_eq_red.2 ?_
        simp only [FHG.redT,FHG.shU]
        rw [Int.add_mul_emod_self_right,Int.add_mul_emod_self_right]
  -- a free event visible in the support has a copy there
  have forth : ∀ {t} {e : EvT d} {v : Pl d × Letter × Letter} {x : Site}, (md J t,.inl e) ∈ acs (hc (unB G) w ev ts) →
      v ∈ uo (.inl e : Ac d) → (x,⌊t⌋) ∈ X → tp d x = v.1 →
      ∃ b ∈ (trial d J w Γ ts ev).lift.acts, b.t = t ∧ b.pin = e.1.isPin ∧ ∃ u ∈ b.us, u.x = x ∧ v = (tp d u.x,u.a,u.a') := by
    intro t e v x m hv hx ex
    obtain ⟨i,ti,rfl⟩ := ev'.1 m
    obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.1 hv
    dsimp only at ex
    obtain ⟨hw,h0,h1⟩ := hX _ hx
    obtain ⟨r,hr⟩ := md_ex (J:=J) t
    have fl := Int.floor_le t; have fu := Int.lt_floor_add_one t
    have b0 : (-(J:ℝ)) ≤ ⌊t⌋ := by exact_mod_cast h0
    have b1 : ((⌊t⌋:ℤ):ℝ)+1 ≤ 2*J := by exact_mod_cast h1
    have mp := md_pos (J:=J) t
    have hr' : t = ts i + ((-r:ℤ):ℝ)*J := by rw [ti,hr]; push_cast; ring
    have rb : -3 ≤ -r ∧ -r ≤ 3 ∧ -2 ≤ -r ∧ -r ≤ 2 := by
      have a1 : (-3:ℝ) < ((-r:ℤ):ℝ) := by
        by_contra q
        have q := mul_le_mul_of_nonneg_right (not_lt.1 q) jp.le
        have := (hs.1 i).2; linarith
      have a2 : ((-r:ℤ):ℝ) < 3 := by
        by_contra q
        have q := mul_le_mul_of_nonneg_right (not_lt.1 q) jp.le
        have := (hs.1 i).1; linarith
      have a1 : (-3:ℤ) < -r := by exact_mod_cast a1
      have a2 : -r < (3:ℤ) := by exact_mod_cast a2
      omega
    obtain ⟨o,ho,ok,ox⟩ := FH.P84A.lift_unit (B:=3) (x:=x) (k:=-r) (by norm_num) d0
      (FH.R4.ok_rng (evo_mem.1 (ev i).2) hu₀) (by norm_num; exact hw) (P84S.tp_eq_red.1 ex.symm) ⟨rb.1,rb.2.1⟩
    refine ⟨_,lifted.2 ⟨o,ho,by omega,⟨ts i,(ev i).1.units,(ev i).1.isPin⟩,
      List.mem_append_right _ (List.mem_ofFn.2 ⟨i,rfl⟩),rfl⟩,?_,rfl,FHG.shU d o u₀,?_,ox,?_⟩
    · change ts i + o.2.2*J = t; rw [ok]; exact hr'.symm
    · exact List.mem_filter.2 ⟨List.mem_map_of_mem hu₀,decide_eq_true (by rw [ox]; exact hw)⟩
    · refine Prod.ext ?_ rfl
      change tp d u₀.x = tp d (FHG.shU d o u₀).x
      rw [ox]; exact ex.symm
  constructor
  · intro z hz t ht
    obtain ⟨hw,h0,h1⟩ := hX z hz
    have b0 : (-(J:ℝ)) ≤ z.2 := by exact_mod_cast h0
    have b1 : (z.2:ℝ)+1 ≤ 2*J := by exact_mod_cast h1
    exact (trial_word hΓ hG.1 hd k cl hw ⟨b0.trans ht.1,ht.2.le.trans b1⟩).symm
  · intro t v
    constructor
    · rintro ⟨b,hb,rfl,u,hu,hx,rfl⟩
      obtain ⟨i,m,q,_⟩ := back hb hu hx
      exact ⟨ev i,m,q,u.x,hx,rfl⟩
    · rintro ⟨e,m,hv,x,hx,ex⟩
      obtain ⟨b,hb,ht,_,u,hu,ux,q⟩ := forth m hv hx ex
      exact ⟨b,hb,ht,u,hu,by rw [ux]; exact hx,q⟩
  · intro t
    constructor
    · rintro ⟨b,hb,rfl,p,u,hu,hx⟩
      obtain ⟨i,m,q,r⟩ := back hb hu hx
      exact ⟨ev i,m,r.symm.trans p,_,q,u.x,hx,rfl⟩
    · rintro ⟨e,m,p,v,hv,x,hx,ex⟩
      obtain ⟨b,hb,ht,r,u,hu,ux,_⟩ := forth m hv hx ex
      exact ⟨b,hb,ht,r.trans p,u,hu,by rw [ux]; exact hx⟩
  · intro t _ e e' m m'
    obtain ⟨i,p,rfl⟩ := ev'.1 m
    obtain ⟨j,q,rfl⟩ := ev'.1 m'
    rw [hs.2.injective (p.trans q.symm)]
  · rintro t a m ⟨u,hu,x,hx,ex⟩
    rcases act.1 m with ⟨i,_,q⟩|m
    · exact ⟨_,q⟩
    · exfalso
      have m1 : toTimed (md J t,a) ∈ prescribed Γ := hG.1.mem_iff.2 (List.mem_map_of_mem m)
      obtain ⟨z,_,q⟩ := mem_unB.1 m
      cases z with
      | ps y j => cases q
      | ed y j b => cases q
      | un y s l l' σ =>
        have q := Option.some.inj q
        obtain ⟨q1,q2⟩ := Prod.mk.inj q
        subst q2
        have hu := List.mem_singleton.1 hu
        subst hu
        dsimp only at ex
        subst ex
        -- the copy of this unit at the place x
        obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp m1
        obtain ⟨hw,h0,h1⟩ := hX _ hx
        obtain ⟨r,hr⟩ := md_ex (J:=J) t
        have fl := Int.floor_le t; have fu := Int.lt_floor_add_one t
        have b0 : (-(J:ℝ)) ≤ ⌊t⌋ := by exact_mod_cast h0
        have b1 : ((⌊t⌋:ℤ):ℝ)+1 ≤ 2*J := by exact_mod_cast h1
        have mp := md_pos (J:=J) t
        have rb : -2 ≤ -r ∧ -r ≤ 2 := by
          have a1 : (-3:ℝ) < ((-r:ℤ):ℝ) := by
            by_contra q
            have q := mul_le_mul_of_nonneg_right (not_lt.1 q) jp.le
            push_cast at q; linarith
          have a2 : ((-r:ℤ):ℝ) < 3 := by
            by_contra q
            have q := mul_le_mul_of_nonneg_right (not_lt.1 q) jp.le
            push_cast at q; linarith
          have a1 : (-3:ℤ) < -r := by exact_mod_cast a1
          have a2 : -r < (3:ℤ) := by exact_mod_cast a2
          omega
        have un : ∃ u₀ ∈ (toTimed (md J t,(.inr ([(tp d x,l,l')],some σ,decide (σ ≠ 0)) : Ac d))).us, tp d u₀.x = tp d x := by
          exact ⟨⟨P84S.lift (tp d x),l,l'⟩,
            List.mem_map.2 ⟨(tp d x,l,l'),List.mem_singleton.2 rfl,rfl⟩,P84S.tp_lift _⟩
        obtain ⟨u₀,hu₀,e₀⟩ := un
        have bx := box_c (pres_bx hΓ m1 hu₀)
        obtain ⟨o,ho,ok,ox⟩ := FH.P84A.lift_unit (B:=3) (x:=x) (k:=-r) (by norm_num) d0
          ⟨⟨bx.1.1,bx.1.2.le⟩,bx.2.1,bx.2.2.le⟩ (by norm_num; exact hw) (P84S.tp_eq_red.1 e₀) (by omega)
        refine no_pres hΓ hM m1 (o:=o) (by omega) (u:=FHG.shU d o u₀)
          (List.mem_filter.2 ⟨List.mem_map_of_mem hu₀,decide_eq_true (by rw [ox]; exact hw)⟩) ?_
        rw [ox,ok]
        have : md J t + ((-r:ℤ):ℝ)*J = t := by rw [hr]; push_cast; ring
        change (x,⌊md J t + ((-r:ℤ):ℝ)*J⌋) ∈ X
        rw [this]; exact hx
end FH.TT
#print axioms FH.TT.trial_view
