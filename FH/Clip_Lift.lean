/-
The planar lift of a regular torus history, and what it shows in every set of
cells inside the window of the cover (all actions, prescribed units included).
-/
import FH.Clip_View
import FH.TT_Final
import FH.Clip_Frame
import FH.Sync_Regular
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RiskH.Clip
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.TT
variable {d J : ℕ} [NeZero d] [NeZero J]

def tape (ω : Hs d) : List Timed := (acs ω).map toTimed

/-- the periodic lift around the standard place -/
def liftW (J : ℕ) [NeZero J] (ω : Hs d) : History := FHG.liftH d J (FHG.perW ω.1.2.1) (tape ω)

theorem toTimed_unit {a : ℝ × Ac d} {u : Unit1} :
    u ∈ (toTimed a).us ↔ ∃ v ∈ uo a.2, (⟨FH.RiskH.Charts.base v.1,v.2.1,v.2.2⟩ : Unit1) = u := List.mem_map

theorem toTimed_pin {a : ℝ × Ac d} (h : gd a.2)
    (n : ∀ p, a.2 = .inr p → p.2.2 = false) : (toTimed a).pin = isPn a.2 := by
  rcases a with ⟨t,e|p⟩
  · rcases e with ⟨_|_,_⟩ <;> rfl
  · have := n p rfl
    change p.2.2 = (!p.2.1.isSome && p.2.2)
    rw [this,Bool.and_false]

theorem tape_red (ω : Hs d) : reduced d (tape ω) = tape ω := by
  unfold reduced tape
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  have : ∀ v ∈ (toTimed a).us, reduceUnit d v = v := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := toTimed_unit.1 hv
    exact congrArg (fun x => (⟨x,u.2.1,u.2.2⟩ : Unit1)) (base_red u.1)
  change (⟨_,(toTimed a).us.map (reduceUnit d),_⟩ : Timed) = toTimed a
  rw [List.map_congr_left this,List.map_id']

theorem tape_reads (ω : Hs d) : Reads ω (reduced d (tape ω)) := by
  rw [tape_red]; exact List.Perm.refl _

theorem tape_bound (ω : Hs d) : Bounded d (tape ω) := by
  intro a ha u hu
  obtain ⟨b,_,rfl⟩ := List.mem_map.1 ha
  obtain ⟨v,_,rfl⟩ := toTimed_unit.1 hu
  have h := box_c (dom_mem v.1)
  exact ⟨⟨h.1.1,h.1.2.le⟩,h.2.1,h.2.2.le⟩

/-- the hypotheses on the torus history that the view needs -/
structure Plain (ω : Hs d) : Prop where
  one : ∀ t u v, (t,u) ∈ acs ω → (t,v) ∈ acs ω → u = v
  neutral : ∀ t p, (t,.inr p) ∈ acs ω → ∃ v, p = ([v],some 0,decide ((0:ℤ) ≠ 0))

theorem _root_.FH.RiskH.Sync.Regular.plain {Q : Box} {w : HB d J}
    (h : FH.RiskH.Sync.Regular Q w) : Plain w.1 :=
  ⟨h.one,fun t p m => by obtain ⟨x,i,j,e⟩ := h.neutral t p m; exact ⟨_,e⟩⟩

theorem lift_view (hd : 2 ≤ d) (ω : HB d J) (cl : cls J ω.1) (pl : Plain ω.1)
    {X : Finset Cell} (hX : InC d J X) : Vs X (liftW J ω.1) ω := by
  classical
  have d0 : 0 < d := by omega
  have jp : (0:ℝ) < J := dpos
  have lifted : ∀ {b : Timed}, b ∈ (liftW J ω.1).acts ↔
      ∃ o ∈ FHG.cps 3, (-2 ≤ o.2.2 ∧ o.2.2 ≤ 2) ∧ ∃ p ∈ tape ω.1, FH.P84A.copied d J o p = b := by
    intro b
    exact ((FH.R4.chron_perm _).mem_iff).trans FH.P84A.mem_copies
  have back : ∀ {b : Timed} {u : Unit1}, b ∈ (liftW J ω.1).acts → u ∈ b.us →
      ∃ a, (md J b.t,a) ∈ acs ω.1 ∧ (tp d u.x,u.a,u.a') ∈ uo a ∧ b.pin = isPn a := by
    intro b u hb hu
    obtain ⟨o,_,ho,q,hq,rfl⟩ := lifted.1 hb
    obtain ⟨⟨s,a⟩,m,rfl⟩ := List.mem_map.1 hq
    have ts := tm ω.2 m
    refine ⟨a,?_,?_,?_⟩
    · have : md J (s+o.2.2*J) = s := md_uniq (k:=-o.2.2) ts.1.le ts.2 (by push_cast; ring)
      change (md J (s+o.2.2*J),a) ∈ _
      rwa [this]
    · obtain ⟨hu,_⟩ := List.mem_filter.mp hu
      obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
      obtain ⟨v,hv,rfl⟩ := toTimed_unit.1 hu₀
      have : tp d (FHG.shU d o ⟨FH.RiskH.Charts.base v.1,v.2.1,v.2.2⟩).x = v.1 := by
        refine Eq.trans (P84S.tp_eq_red.2 ?_) (tp_val v.1)
        exact FH.P84A.shU_red d o _
      change (tp d (FHG.shU d o ⟨FH.RiskH.Charts.base v.1,v.2.1,v.2.2⟩).x,v.2.1,v.2.2) ∈ uo a
      rw [this]; exact hv
    · exact toTimed_pin (a:=(s,a)) (gda ω.2 m) (fun p e => by
        subst e
        obtain ⟨v,rfl⟩ := pl.neutral s p m; rfl)
  have forth : ∀ {t} {a : Ac d} {v : Pl d × Letter × Letter} {x : Site}, (md J t,a) ∈ acs ω.1 →
      v ∈ uo a → (x,⌊t⌋) ∈ X → tp d x = v.1 →
      ∃ b ∈ (liftW J ω.1).acts, b.t = t ∧ b.pin = isPn a ∧
        ∃ u ∈ b.us, u.x = x ∧ v = (tp d u.x,u.a,u.a') := by
    intro t a v x m hv hx ex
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
    let u₀ : Unit1 := ⟨FH.RiskH.Charts.base v.1,v.2.1,v.2.2⟩
    have hu₀ : u₀ ∈ (toTimed (md J t,a)).us := toTimed_unit.2 ⟨v,hv,rfl⟩
    have bx := box_c (dom_mem v.1)
    have e₀ : FHG.redT d u₀.x = FHG.redT d x := P84S.tp_eq_red.1 ((tp_val v.1).trans ex.symm)
    obtain ⟨o,ho,ok,ox⟩ := FH.P84A.lift_unit (B:=3) (r:=u₀) (x:=x) (k:=-r) (by norm_num) d0
      ⟨⟨bx.1.1,bx.1.2.le⟩,bx.2.1,bx.2.2.le⟩ (by norm_num; exact hw) e₀ (by omega)
    refine ⟨_,lifted.2 ⟨o,ho,by omega,_,List.mem_map_of_mem m,rfl⟩,?_,?_,FHG.shU d o u₀,?_,ox,?_⟩
    · change md J t + o.2.2*J = t
      rw [ok,hr]; push_cast; ring
    · exact toTimed_pin (a:=(md J t,a)) (gda ω.2 m) (fun p e => by
        subst e
        obtain ⟨v,rfl⟩ := pl.neutral _ p m; rfl)
    · exact List.mem_filter.2 ⟨List.mem_map_of_mem hu₀,decide_eq_true (by rw [ox]; exact hw)⟩
    · refine Prod.ext ?_ rfl
      change v.1 = tp d (FHG.shU d o u₀).x
      rw [ox]; exact ex.symm
  constructor
  · intro z hz t ht
    obtain ⟨hw,h0,h1⟩ := hX z hz
    have b0 : (-(J:ℝ)) ≤ z.2 := by exact_mod_cast h0
    have b1 : (z.2:ℝ)+1 ≤ 2*J := by exact_mod_cast h1
    exact ((tape_reads ω.1).lifted_word hd ω.2 cl (tape_bound ω.1) hw
      ⟨b0.trans ht.1,ht.2.le.trans b1⟩).symm
  · intro t v
    constructor
    · rintro ⟨b,hb,rfl,u,hu,hx,rfl⟩
      obtain ⟨a,m,q,_⟩ := back hb hu
      exact ⟨a,m,q,u.x,hx,rfl⟩
    · rintro ⟨a,m,hv,x,hx,ex⟩
      obtain ⟨b,hb,ht,_,u,hu,ux,q⟩ := forth m hv hx ex
      exact ⟨b,hb,ht,u,hu,by rw [ux]; exact hx,q⟩
  · intro t
    constructor
    · rintro ⟨b,hb,rfl,p,u,hu,hx⟩
      obtain ⟨a,m,q,r⟩ := back hb hu
      exact ⟨a,m,r.symm.trans p,_,q,u.x,hx,rfl⟩
    · rintro ⟨a,m,p,v,hv,x,hx,ex⟩
      obtain ⟨b,hb,ht,r,u,hu,ux,_⟩ := forth m hv hx ex
      exact ⟨b,hb,ht,r.trans p,u,hu,by rw [ux]; exact hx⟩
  · exact fun t a a' m m' _ _ => pl.one _ _ _ m m'
  · exact fun t p m _ => pl.neutral _ _ m

/-! ### the same around the box -/
theorem mv_period {a : Site} (h1 : (d:ℤ) ∣ a.1) (h2 : (d:ℤ) ∣ a.2) (x : Pl d) : mv a x = x := by
  have e : tp d (FH.RiskH.Charts.base x) = x := tp_val x
  rw [← e,mv_tp]
  obtain ⟨p,hp⟩ := h1
  obtain ⟨q,hq⟩ := h2
  exact tp_eq.mpr ⟨⟨p,congrArg ((FH.RiskH.Charts.base x).1 + ·) hp⟩,q,congrArg ((FH.RiskH.Charts.base x).2 + ·) hq⟩

theorem ac_period {a : Site} (h1 : (d:ℤ) ∣ a.1) (h2 : (d:ℤ) ∣ a.2) (c : Ac d) : ac a c = c := by
  have m := mv_period (d:=d) h1 h2
  have an_id : ∀ x ∈ (FHG.tbox d 1).sites, an (d:=d) a x = x := fun x hx => by
    unfold an; rw [m,CT.Tile.unp_tp hx]
  rcases c with ⟨e,he⟩|⟨l,s⟩
  · refine congrArg Sum.inl (Subtype.ext ?_)
    have h := evo_mem.1 he
    cases e
    · exact congrArg (fun x => FreeEvent.move x _ _ _ _ _) (an_id _ h.1)
    · exact congrArg (fun x => FreeEvent.pin x _ _) (an_id _ h.1)
  · refine congrArg Sum.inr (Prod.ext ?_ rfl)
    refine (List.map_congr_left fun u _ => ?_).trans (List.map_id _)
    exact Prod.ext (m u.1) rfl

theorem carry_period {X : Finset Cell} {a : Site} (h1 : (d:ℤ) ∣ a.1) (h2 : (d:ℤ) ∣ a.2)
    (j : ℤ) (ω : HB d J) : Carry X a ((J:ℤ)*j) ω ω := by
  have t' : ∀ t : ℝ, md J (t+((J*j:ℤ):ℝ)) = md J t := by
    intro t
    have p := md_pos (J:=J) t
    obtain ⟨r,hr⟩ := md_ex (J:=J) t
    exact md_uniq (k:=r-j) p.1 p.2 (by rw [hr]; push_cast; ring)
  constructor
  · intro t _ e
    rw [t',ac_period h1 h2]
  · intro t _ x
    rw [t',mv_period h1 h2]

/-- the lift of w around the box V -/
def frame (V : CbB d J) (ω : Hs d) : History := (liftW J ω).shift (space d V.1) (time J V.1)

def recentre (V : CbB d J) (X : Finset Cell) : Finset Cell :=
  shiftCells (-(space d V.1)) (-(time J V.1)) X

theorem frame_view (hd : 2 ≤ d) (V : CbB d J) (ω : HB d J) (cl : cls J ω.1) (pl : Plain ω.1)
    {X : Finset Cell} (hX : InC d J (recentre V X)) : Vs X (frame V ω.1) ω := by
  have v := (lift_view hd ω cl pl hX).carry
    (carry_period (X:=recentre V X) (a:=space d V.1) (Dvd.intro _ rfl) (Dvd.intro _ rfl) ⌊V.1.t0/J⌋ ω)
  have e : shiftCells (space d V.1) ((J:ℤ)*⌊V.1.t0/J⌋) (recentre V X) = X := by
    ext z
    unfold recentre shiftCells
    rw [Finset.image_image]
    refine Iff.trans Finset.mem_image ⟨?_,fun hz => ⟨z,hz,?_⟩⟩
    · rintro ⟨y,hy,rfl⟩
      convert hy using 1
      exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp [time])
    · exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp [time])
  rw [e] at v
  exact v

/-- supports that meet the box and are small stay in the window of its frame -/
theorem frame_in (V : CbB d J) {X : Finset Cell} (hm : V.1.meets X) (hl : 4*V.1.len ≤ J)
    (h1 : 4*cdiam X ≤ d) (h2 : 4*cdiam X ≤ J) (h3 : 4 ≤ J) : InC d J (recentre V X) := by
  obtain ⟨z,hz,hs,t,⟨ta,tb⟩,tc,td⟩ := hm
  have w := chart (V:=V) hs
  have o := offset J V.1
  have r := md_pos (J:=J) V.1.t0
  have k := cb_len V
  have e1 : (4*cdiam X:ℤ) ≤ d := by exact_mod_cast h1
  have e2 : (4*((cdiam X:ℤ):ℝ)) ≤ J := by exact_mod_cast h2
  have e3 : (4:ℝ) ≤ J := by exact_mod_cast h3
  have hL := V.2.2.2.2.2
  have hQ := V.2.1.2.1
  have d0 : 0 < (d:ℤ) := by exact_mod_cast NeZero.pos d
  have b1 := Int.emod_nonneg V.1.x1 d0.ne'
  have a1 := Int.emod_lt_of_pos V.1.x1 d0
  have b2 := Int.emod_nonneg V.1.x2 d0.ne'
  have a2 := Int.emod_lt_of_pos V.1.x2 d0
  rw [Int.emod_def] at a1 b1 a2 b2
  rw [Box.sites,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico] at hs
  unfold Box.t1 at td
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨c1,c2,c3⟩ := FH.CN.crd hx hz
  rw [abs_le] at c1 c2 c3
  have q1 : -((cdiam X:ℤ):ℝ) ≤ (x.2:ℝ)-z.2 := by exact_mod_cast c3.1
  have q2 : (x.2:ℝ)-z.2 ≤ ((cdiam X:ℤ):ℝ) := by exact_mod_cast c3.2
  refine ⟨?_,?_,?_⟩
  · unfold FHG.winS
    simp only [space,Prod.fst_neg,Prod.snd_neg]
    omega
  · have : (-(J:ℝ)) ≤ ((x.2 + -(time J V.1) : ℤ):ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((x.2 + -(time J V.1) : ℤ):ℝ)+1 ≤ 2*J := by push_cast; linarith
    exact_mod_cast this

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.frame_view
#print axioms FH.RiskH.Clip.lift_view
