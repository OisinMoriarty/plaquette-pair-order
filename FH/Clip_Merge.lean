/-
What the merged planar history (lift of the exterior outside, interior run
inside) shows of the filled torus history, in every small support that meets
the box and contains no marked cell.
-/
import FH.Clip_Word
import FH.C86B_Clock
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RiskH.Clip
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.TT
open FH.RiskH.Bridge FH.RiskH.Marked
open Filter Topology
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {V : CbB d J} {e : ExB d J} {G G₁ : Finset (MkB d J)} {P : Params} {g : ℝ}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {U : List Timed} {σ : Equiv.Perm (Fin n)} {ω₀ : HB d J} {X : Finset Cell} {t : ℝ}

theorem len_lt (V : CbB d J) : V.1.len < J := cb_len V

theorem clock_back {s : ℝ} (h : s ∈ Set.Ioo 0 (J:ℝ)) (Q : Box) : md J (liftClock Q J s) = s := by
  obtain ⟨k,hk⟩ := clock_mod (J:=J) Q s
  exact md_uniq (k:=-k) h.1.le h.2 (by rw [hk]; push_cast; ring)

theorem inT_of (ht : V.1.t0 < t ∧ t < V.1.t1) : inT V.1 J (md J t) := by
  obtain ⟨m,h⟩ := md_ex (J:=J) t
  refine (inT_ex V.1 _).2 ⟨-m,?_⟩
  have : md J t + J*((-m:ℤ):ℝ) = t := by rw [h]; push_cast; ring
  rw [this]; exact ht

theorem exp_of (V : CbB d J) (x : Pl d) (h : ¬ (inS V.1 x ∧ inT V.1 J (md J t))) :
    Exp V.1 J x (md J t) := by
  have p := md_pos (J:=J) t
  rcases p.1.eq_or_lt with q|q
  · by_cases s : inS V.1 x
    · have : ¬ inT V.1 J 0 := fun i => h ⟨s,by rw [← q]; exact i⟩
      refine .inr ?_
      rw [if_neg this,← q]
      exact .inl (md_pos _).1
    · exact .inl s
  · exact (Exp_iff V.1 (len_lt V) x q p.2).1 h

theorem word_right (w : Word) (l : List Timed) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, wordAt w l s = wordAt w l t := by
  have : ∀ᶠ s in 𝓝[≥] t, ∀ a ∈ l, a.t ≤ s ↔ a.t ≤ t := by
    refine (List.finite_toSet l).eventually_all.2 fun a _ => ?_
    rcases le_or_gt a.t t with q|q
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (q.trans hs) q
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds q)] with s hs
      exact iff_of_false (not_le.2 hs) (not_le.2 q)
  filter_upwards [this] with s hs
  unfold wordAt
  rw [List.filter_congr fun a ha => decide_eq_decide.2 (hs a ha)]

/-- the merged planar history -/
def merged (V : CbB d J) (e : ExB d J) (ω₀ : HB d J) (U : List Timed) (ev : Fin n → Ev0 V.1)
    (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : History :=
  merge (outer V.1 (frame V ω₀.1)) ⟨(rcB V.1 e).wlo,chron (rawM V e U ev ts σ)⟩

theorem units_single {a : ℝ × Ac d} (h : a ∈ unB G) : ∃ v s, a.2 = .inr ([v],some s,decide (s ≠ 0)) := by
  obtain ⟨z,_,q⟩ := mem_unB.1 h
  cases z with
  | ps => cases q
  | ed => cases q
  | un x u l l' s => cases Option.some.inj q; exact ⟨_,s,rfl⟩

theorem raw_box (hr : Rok V.1 e) (hG : Marked.Interior V.1 G) (hU : Marked.Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hc : Can J (filled V G e ev w ts)) :
    InBox V.1 (chron (rawM V e U ev ts σ)) := by
  intro a ha
  have ha := (FH.R4.chron_perm _).mem_iff.1 ha
  have site : ∀ u ∈ a.us, u.x ∈ V.1.sites := by
    intro u hu
    rcases rawM_mem.1 ha with h|h
    · exact raw_base hr h hu
    · obtain ⟨A,hA,rfl⟩ := List.mem_map.1 ((List.Perm.mem_iff hU).1 h)
      exact (unit_data hG hA hu).1
  have ne : ∃ u, u ∈ a.us := by
    rcases rawM_mem.1 ha with h|h
    · rcases raw_mem.1 h with ⟨m,_,rfl⟩|⟨i,rfl⟩
      · exact ⟨m.u,List.mem_singleton.2 rfl⟩
      · rcases ev i with ⟨_|_,_⟩ <;> exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨⟨s,A⟩,hA,rfl⟩ := List.mem_map.1 ((List.Perm.mem_iff hU).1 h)
      obtain ⟨v,r,q⟩ := units_single hA
      dsimp only at q
      subst q
      exact ⟨_,List.mem_singleton.2 rfl⟩
  obtain ⟨u,hu⟩ := ne
  obtain ⟨A,hA,hT,_,q⟩ := fromOrd hr hG hU ht w ha hu
  have := (clock_iff (len_lt V) (tm hc hA)).1 hT
  rw [← q] at this
  exact ⟨this.1,this.2,site⟩

theorem merged_mem {b : Timed} : b ∈ (merged V e ω₀ U ev ts σ).acts ↔
    (∃ a ∈ (frame V ω₀.1).acts, strip V.1 a = b) ∨ b ∈ rawM V e U ev ts σ := by
  have q := paste_mem (Q:=V.1) (h:=frame V ω₀.1) (l:=chron (rawM V e U ev ts σ)) (b:=b)
  rw [(FH.R4.chron_perm (rawM V e U ev ts σ)).mem_iff] at q
  exact q

theorem near_clock (V : CbB d J) (hm : V.1.meets X) (hl : 4*V.1.len ≤ J) (h2 : 4*cdiam X ≤ J)
    (h3 : 4 ≤ J) (t : ℝ) (x : Site) (hx : (x,⌊t⌋) ∈ X) (hi : inT V.1 J (md J t)) :
    V.1.t0 < t ∧ t < V.1.t1 :=
  near_time V hm hl h2 h3 (z:=(x,⌊t⌋)) hx (t:=t) ⟨Int.floor_le t,Int.lt_floor_add_one t⟩ hi

theorem near_place (V : CbB d J) (hm : V.1.meets X) (h1 : 4*cdiam X ≤ d) (t : ℝ) (x : Site)
    (hx : (x,⌊t⌋) ∈ X) (hi : inS V.1 (tp d x)) : x ∈ V.1.sites :=
  near_site V hm h1 (z:=(x,⌊t⌋)) hx hi

set_option maxHeartbeats 1000000 in
theorem merged_view (hd : 2 ≤ d) (h : adC P g V.1 e) (he : extC V.1 ω₀.1 G₁ = e)
    (R : FH.RiskH.Sync.Regular V.1 ω₀) (hG : Marked.Interior V.1 G) (hU : Marked.Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n))
    (hm : V.1.meets X) (hl : 4*V.1.len ≤ J) (s1 : 4*cdiam X ≤ d) (s2 : 4*cdiam X ≤ J) (s3 : 4 ≤ J)
    (hB : ∀ u ∈ U, ∀ v ∈ u.us, (v.x,⌊u.t⌋) ∉ X) :
    Vs X (merged V e ω₀ U ev ts σ) (⟨_,hc⟩ : HB d J) := by
  classical
  have VH := frame_view hd V ω₀ R.legal R.plain (frame_in V hm hl s1 s2 s3)
  have S := same_ext he hG ht hk
  have F := fit hd he R
  have IB := raw_box (σ:=σ) h.1 hG hU ht hc
  obtain ⟨v₁,hv₁,hv₂⟩ := (good h hG hU ht hf hc hk σ).1
  have idc : chron (chron (rawM V e U ev ts σ)) = chron (rawM V e U ev ts σ) :=
    FH.HX.Cu.chron_id (FH.HX.Cu.chron_so _)
  have hv₁' := hv₁
  rw [← idc] at hv₁'
  have memM : ∀ {b : Timed}, b ∈ (merged V e ω₀ U ev ts σ).acts ↔
      (∃ a ∈ (frame V ω₀.1).acts, strip V.1 a = b) ∨ b ∈ rawM V e U ev ts σ := fun {_} => merged_mem
  have nT : ∀ {t : ℝ} {x : Site}, (x,⌊t⌋) ∈ X → inT V.1 J (md J t) → V.1.t0 < t ∧ t < V.1.t1 :=
    fun {t x} hx i => near_clock V hm hl s2 s3 t x hx i
  have nS : ∀ {t : ℝ} {x : Site}, (x,⌊t⌋) ∈ X → inS V.1 (tp d x) → x ∈ V.1.sites :=
    fun {t x} hx i => near_place V hm s1 t x hx i
  -- actions of the filling outside are those of the regular history
  have out : ∀ {t : ℝ} {a : Ac d} {q}, q ∈ uo a → ¬ (inS V.1 q.1 ∧ inT V.1 J (md J t)) →
      ((md J t,a) ∈ acs (filled V G e ev w ts) ↔ (md J t,a) ∈ acs ω₀.1) := fun hq n =>
    outside he hG ht fun i => n ⟨i.2 _ hq,i.1⟩
  have nohit : ∀ {t : ℝ} {a : Ac d} {y : Site}, (md J t,a) ∈ acs ω₀.1 →
      ¬ (inS V.1 (tp d y) ∧ inT V.1 J (md J t)) → ¬ hit V.1 y t := by
    rintro t a y m n ⟨p,q,r⟩
    rcases r.lt_or_eq with r|r
    · exact n ⟨plain_in p,inT_of ⟨q,r⟩⟩
    · subst r
      exact R.faces _ (by simp [FH.RiskH.Rim.slices]) a m
  -- a prescribed unit of G is not visible
  have nomark : ∀ {t : ℝ} {a : Ac d}, (md J t,a) ∈ unB G → ¬ Seen X t a := by
    rintro t a m ⟨q,hq,x,hx,ex⟩
    have i := marks_in hG m
    have tt := nT hx i.1
    have xs := nS hx (by rw [ex]; exact i.2 _ hq)
    have mt := tm hc (filled_mem.2 (.inr m))
    refine hB (unitOf V.1 J (md J t,a)) ((List.Perm.mem_iff hU).2 (List.mem_map_of_mem m))
      ⟨representative V.1 q.1,q.2.1,q.2.2⟩ (List.mem_map_of_mem hq) ?_
    change (representative V.1 q.1,⌊liftClock V.1 J (md J t)⌋) ∈ X
    rw [clock_md (len_lt V) tt mt,← ex,rep_tp xs]
    exact hx
  -- units of the interior run
  have inn : ∀ {b : Timed} {u : Unit1}, b ∈ rawM V e U ev ts σ → u ∈ b.us →
      ∃ a, (md J b.t,a) ∈ acs (filled V G e ev w ts) ∧ (tp d u.x,u.a,u.a') ∈ uo a := by
    intro b u hb hu
    obtain ⟨A,hA,_,hq,q⟩ := fromOrd h.1 hG hU ht w hb hu
    refine ⟨A.2,?_,hq⟩
    rw [q,clock_back (tm hc hA)]
    exact hA
  have see : ∀ {t : ℝ} {v}, seen d X (merged V e ω₀ U ev ts σ) t v ↔
      ∃ a, (md J t,a) ∈ acs (filled V G e ev w ts) ∧ v ∈ uo a ∧ vis d X t v.1 := by
    intro t v
    constructor
    · rintro ⟨b,hb,rfl,u,hu,hx,rfl⟩
      rcases memM.1 hb with ⟨a₀,h₀,rfl⟩|hb
      · obtain ⟨hu,nh⟩ := mem.1 hu
        obtain ⟨a,m,q,x⟩ := (VH.see a₀.t _).1 ⟨a₀,h₀,rfl,u,hu,hx,rfl⟩
        refine ⟨a,(out q fun i => nh ?_).2 m,q,x⟩
        have := nT hx i.2
        exact ⟨nS hx i.1,this.1,this.2.le⟩
      · obtain ⟨a,m,q⟩ := inn hb hu
        exact ⟨a,m,q,u.x,hx,rfl⟩
    · rintro ⟨a,m,hq,x,hx,ex⟩
      by_cases i : inS V.1 v.1 ∧ inT V.1 J (md J t)
      · have tt := nT hx i.2
        have xs := nS hx (by rw [ex]; exact i.1)
        have cl := clock_md (len_lt V) tt (tm hc m)
        obtain ⟨b,hb,u,hu,ux,bt⟩ := fromTor (σ:=σ) (ev:=ev) (w:=w) h.1 hU xs m i.2
          (show (tp d x,v.2.1,v.2.2) ∈ uo a by rw [ex]; exact hq)
        rw [cl] at bt
        obtain ⟨a',m',q'⟩ := inn hb hu
        rw [bt] at m'
        have same := P84S.same_act (ω:=(⟨_,hc⟩ : HB d J)) m' m q' hq
          (by change tp d u.x = v.1; rw [ux,ex])
        subst same
        have := P84S.uo_single hd (gda hc m) q' hq (by change tp d u.x = v.1; rw [ux,ex])
        exact ⟨b,memM.2 (.inr hb),bt,u,hu,by rw [ux]; exact hx,this.symm⟩
      · have m₀ := (out hq i).1 m
        obtain ⟨b,hb,bt,u,hu,ux,q⟩ := (VH.see t v).2 ⟨a,m₀,hq,x,hx,ex⟩
        have nh : ¬ hit V.1 u.x t := nohit m₀ (by rw [q] at i; exact i)
        exact ⟨_,memM.2 (.inl ⟨b,hb,rfl⟩),bt,u,mem.2 ⟨hu,by rw [bt]; exact nh⟩,ux,q⟩
  have parts : ∀ {t : ℝ} {a : Ac d}, (md J t,a) ∈ acs (filled V G e ev w ts) → Seen X t a →
      (md J t,a) ∈ acs e.2.2.1 ∨ (md J t,a) ∈ adds d ev ts := by
    intro t a m s
    rcases filled_mem.1 m with q|q
    · exact q
    · exact (nomark q s).elim
  have one : ∀ {t : ℝ} {a a' : Ac d}, (md J t,a) ∈ acs (filled V G e ev w ts) →
      (md J t,a') ∈ acs (filled V G e ev w ts) → Seen X t a → Seen X t a' → a = a' := by
    intro t a a' m m' s s'
    rcases parts m s with p|p <;> rcases parts m' s' with q|q
    · exact R.one _ _ _ ((ext_acs he).1 p).1 ((ext_acs he).1 q).1
    · have := fresh_ne hf q p; exact (this rfl).elim
    · have := fresh_ne hf p q; exact (this rfl).elim
    · exact congrArg Prod.snd (adds_uniq ht.1.2.injective p q rfl)
  constructor
  · -- words
    intro z hz t htz
    change vl (filled V G e ev w ts) _ _ =
      wordAt (paste V.1 (frame V ω₀.1) (chron (rawM V e U ev ts σ))).w
        (paste V.1 (frame V ω₀.1) (chron (rawM V e U ev ts σ))).acts t z.1
    have p := md_pos (J:=J) t
    have zf : (z.1,⌊t⌋) ∈ X := by
      rw [show ⌊t⌋ = z.2 from Int.floor_eq_iff.mpr ⟨htz.1,htz.2⟩]; exact hz
    have old : ¬ (inS V.1 (tp d z.1) ∧ inT V.1 J (md J t)) →
        vl (filled V G e ev w ts) (tp d z.1) (md J t) = wordAt (frame V ω₀.1).w (frame V ω₀.1).acts t z.1 :=
      fun q => (ext_vl (len_lt V) hc ω₀.2 S p.1 (exp_of V _ q)).1.trans (VH.word z hz t htz)
    by_cases xs : z.1 ∈ V.1.sites
    · rcases le_or_gt t V.1.t0 with a|a
      · rw [word_low F IB hv₁' hv₂ xs a]
        exact old fun i => absurd (nT zf i.2).1 (not_lt.2 a)
      rcases le_or_gt V.1.t1 t with b|b
      · rw [word_high F IB hv₁' hv₂ xs b]
        exact old fun i => absurd (nT zf i.2).2 (not_lt.2 b)
      rw [word_mid F IB hv₁' hv₂ xs a.le b.le,idc]
      have W : ∀ s : ℝ, V.1.t0 < s → s < V.1.t1 → 0 < md J s →
          wordAt (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) s z.1 =
            vl (filled V G e ev w ts) (tp d z.1) (md J s) := by
        intro s s0 s1 sp
        have q := Marked.word h hG hU ht hf hc xs hk σ sp (md_pos s).2 (inT_of ⟨s0,s1⟩)
        rwa [clock_md (len_lt V) ⟨s0,s1⟩ ⟨sp,(md_pos s).2⟩] at q
      rcases p.1.eq_or_lt with q|q
      · -- the seam inside the box: from the right
        have e1 := (word_right (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) t).filter_mono
          (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
        have e2 : ∀ᶠ s in 𝓝[>] t, vl (filled V G e ev w ts) (tp d z.1) (s-t) =
            vl (filled V G e ev w ts) (tp d z.1) 0 := by
          have g : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[≥] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
            · have : Tendsto (fun s => s-t) (𝓝 t) (𝓝 (t-t)) := (continuous_id.sub continuous_const).tendsto t
              rw [sub_self] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with s hs
              exact sub_nonneg.2 (show t < s from hs).le
          exact g.eventually (FH.C86B.vl_right _ _ 0)
        have e3 : ∀ᶠ s in 𝓝[>] t, s < V.1.t1 ∧ s < t+J :=
          mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (gt_mem_nhds b)
            (gt_mem_nhds (lt_add_of_pos_right t (dpos (d:=J)))))
        obtain ⟨s,⟨e1,e2,e3,e4⟩,hs⟩ := ((e1.and (e2.and e3)).and self_mem_nhdsWithin).exists
        have hs : t < s := hs
        obtain ⟨m,hmd⟩ := md_ex (J:=J) t
        have ms : md J s = s-t := md_uniq (k:=m) (sub_nonneg.2 hs.le) (by linarith) (by linarith)
        have := W s (a.trans hs) e3 (by rw [ms]; exact sub_pos.2 hs)
        rw [ms,e2,e1] at this
        rw [← q]
        exact this.symm
      · exact (W t a b q).symm
    · rw [word_off F IB hv₁' hv₂ xs]
      exact old fun i => xs (nS zf i.1)
  · exact fun t v => see
  · -- pins
    intro t
    constructor
    · rintro ⟨b,hb,rfl,p,u,hu,hx⟩
      rcases memM.1 hb with ⟨a₀,h₀,rfl⟩|hb'
      · obtain ⟨hu,nh⟩ := mem.1 hu
        obtain ⟨a,m,pa,sa⟩ := (VH.pin a₀.t).1 ⟨a₀,h₀,rfl,p,u,hu,hx⟩
        obtain ⟨a₂,m₂,q,x⟩ := (VH.see a₀.t _).1 ⟨a₀,h₀,rfl,u,hu,hx,rfl⟩
        have := R.one _ _ _ m m₂
        subst this
        refine ⟨a,(out q fun i => nh ?_).2 m,pa,sa⟩
        have := nT hx i.2
        exact ⟨nS hx i.1,this.1,this.2.le⟩
      · rcases rawM_mem.1 hb' with r|r
        · rcases raw_mem.1 r with ⟨m,_,rfl⟩|⟨i,rfl⟩
          · cases p
          · refine ⟨.inl (redE0 d (ev i)),?_,?_,?_⟩
            · change (md J (liftClock V.1 J (ts i)),_) ∈ _
              rw [clock_back (ht.1.1 i)]
              exact filled_mem.2 (.inl (.inr (adds_mem.2 ⟨i,rfl⟩)))
            · have p : (ev i).1.isPin = true := p
              change (redE d (ev i).1).isPin = true
              generalize (ev i).1 = f at p
              cases f <;> exact p
            · refine ⟨(tp d u.x,u.a,u.a'),?_,u.x,hx,rfl⟩
              rw [red_units]
              exact List.mem_map.2 ⟨u,hu,rfl⟩
        · exact (hB _ r _ hu hx).elim
    · rintro ⟨a,m,pa,sa⟩
      obtain ⟨q,hq,x,hx,ex⟩ := id sa
      rcases parts m sa with r|r
      · have m₀ := ((ext_acs he).1 r).1
        have ni := ((ext_acs he).1 r).2
        -- a pin has one unit
        have lone : ∀ v ∈ uo a, v = q := by
          rcases a with ⟨f,hf'⟩|c
          · cases f with
            | move => cases pa
            | pin => intro v hv; exact (List.mem_singleton.1 hv).trans (List.mem_singleton.1 hq).symm
          · obtain ⟨v,c'⟩ := R.plain.neutral _ _ m₀
            subst c'; cases pa
        obtain ⟨b,hb,bt,bp,u,hu,ux⟩ := (VH.pin t).2 ⟨a,m₀,pa,sa⟩
        obtain ⟨a₂,m₂,q₂,_⟩ := (VH.see t _).1 ⟨b,hb,bt,u,hu,ux,rfl⟩
        have := R.one _ _ _ m₀ m₂
        subst this
        have uq := congrArg Prod.fst (lone _ q₂)
        have nh : ¬ hit V.1 u.x t := nohit m₀ fun i => ni ⟨i.2,fun v hv => by
          rw [lone v hv,← uq]; exact i.1⟩
        exact ⟨_,memM.2 (.inl ⟨b,hb,rfl⟩),bt,bp,u,mem.2 ⟨hu,by rw [bt]; exact nh⟩,ux⟩
      · obtain ⟨i,q₁⟩ := adds_mem.1 r
        obtain ⟨q1,q2⟩ := Prod.mk.inj q₁
        subst q2
        rw [red_units] at hq
        obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hq
        have iS : inS V.1 (tp d x) := by rw [ex]; exact plain_in (unit_mem hu)
        have iT : inT V.1 J (md J t) := q1 ▸ ht.2 i
        have tt := nT hx iT
        have xs := nS hx iS
        have cl := clock_md (len_lt V) tt (tm hc m)
        have ux : u.x = x := tp_injOn V.1 (width V).1.le (width V).2.1.le (unit_mem hu) xs ex.symm
        refine ⟨⟨liftClock V.1 J (ts i),(ev i).1.units,(ev i).1.isPin⟩,
          memM.2 (.inr (rawM_mem.2 (.inl (raw_mem.2 (.inr ⟨i,rfl⟩))))),?_,?_,u,hu,by rw [ux]; exact hx⟩
        · change liftClock V.1 J (ts i) = t
          rw [q1,cl]
        · have pa : (redE d (ev i).1).isPin = true := pa
          change (ev i).1.isPin = true
          generalize (ev i).1 = f at pa
          cases f <;> exact pa
  · exact fun t a a' m m' s s' => one m m' s s'
  · intro t p m s
    rcases parts m s with q|q
    · exact R.plain.neutral _ _ ((ext_acs he).1 q).1
    · obtain ⟨i,q⟩ := adds_mem.1 q
      cases (Prod.mk.inj q).2

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.merged_view
