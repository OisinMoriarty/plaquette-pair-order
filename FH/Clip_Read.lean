/-
The potentials of every stage, at a retained history, ignore the free
events that are only partly in the hull of their support.
Adapts FH.General_Loc and FH.Inset_Pack to the relation of FH.Clip_Edge.
-/
import FH.Clip_Edge
import FH.General_Loc
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Edge
open FH.R6 FH.RiskH.General
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
section kernels
variable {Q : Box} {X : Finset (RC d J)} {G : Finset (MkB d J)}
variable (P : Params) (g : ℝ)
theorem Kf_near (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hs : Simple (glu Q G (extC Q ω.1 G₁) c t))
    (h' : Simple (glu Q G (extC Q ω'.1 G₂) c t))
    {F : Hs d → ℝ≥0∞} (hF : ∀ ω ω' : HB d J, Simple ω.1 → Simple ω'.1 → ag X ω ω' → F ω.1 = F ω'.1) :
    Kf P g Q F (extC Q ω.1 G₁) (glu Q G (extC Q ω.1 G₁) c t) = Kf P g Q F (extC Q ω'.1 G₂) (glu Q G (extC Q ω'.1 G₂) c t) := by
  classical
  unfold Kf
  by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t) ∧ Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)
  · obtain ⟨hc', K', A, V⟩ := glu_loc hl hG hX H (G₂ := G₂) c ht h.1 h.2
    rw [if_pos h, if_pos ⟨hc', K'⟩, hF ⟨_, h.1⟩ ⟨_, hc'⟩ hs h' A, Din_loc P g h.1 hc' (fun a ha => ?_) V]
    rw [mem_glu, mem_glu]
    exact or_congr ⟨fun m => absurd ha ((Rok_ext Q ω G₁).out a m), fun m => absurd ha ((Rok_ext Q ω' G₂).out a m)⟩ Iff.rfl
  · rw [if_neg h, if_neg fun h' => h ?_]
    obtain ⟨hc', K', -, -⟩ := glu_loc hl hG hX (ag.symm' H) (G₂ := G₁) c ht h'.1 h'.2
    exact ⟨hc', K'⟩
/-- **locality of the kernels** -/
theorem kloc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) (hs : Simple ω.1) (hs' : Simple ω'.1) {F : HB d J → ℂ} (mF : Measurable F) (hF : ∀ ω ω', Simple ω.1 → Simple ω'.1 → ag X ω ω' → F ω = F ω') :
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
    have hI : ∀ ω ω' : HB d J, Simple ω.1 → Simple ω'.1 → ag X ω ω' → I' ω.1 = I' ω'.1 := fun ω ω' hw hw' h => by
      rw [eI, eI]; simp only [I, Set.indicator_apply, Set.mem_preimage, hF ω ω' hw hw' h, Pi.one_apply]
    show ∫⁻ ω, I ω ∂_ = ∫⁻ ω, I ω ∂_
    simp only [← eI]
    rw [ker_lint P g Q G _ mI', ker_lint P g Q G _ mI', if_pos (Rok_ext Q ω G₁), if_pos (Rok_ext Q ω' G₂)]
    refine tsum_congr fun c => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (Ti_meas Q _),
      ae_restrict_of_ae (Bridge.fresh_ae (extC Q ω.1 G₁) _),
      ae_restrict_of_ae (Bridge.fresh_ae (extC Q ω'.1 G₂) _)] with t ht hf hf'
    have h := (glu_iff (fun _ _ => True) G (c:=c) hf ht.1.2.injective).mpr (Apart.ext hs Q G₁)
    have h' := (glu_iff (fun _ _ => True) G (c:=c) hf' ht.1.2.injective).mpr (Apart.ext hs' Q G₂)
    exact Kf_near P g hl hG hX H G₁ G₂ c ht.2 h h' hI
  have i : ∀ ν : Measure (HB d J), ∫ ω, F ω ∂ν = ∫ z, z ∂ν.map F := fun ν => (integral_map mF.aemeasurable aestronglyMeasurable_id).symm
  rw [i, i, e]

theorem localK (hor : Bool) :
    Part.LocalK (pmC d J P hor) g (chosen d J) ag :=
  fun Q _ _ p q hp hq hX hG hs _ mF hF => kloc P g (len_lt Q) hG hX hs.1 p.2 q.2 hp hq mF hF


end kernels

def Vis (X : Finset (RC d J)) (t : ℝ) (e : EvT d) : Prop := Touch X t e ∧ inner X t (.inl e)

theorem Vis.ms (X : Finset (RC d J)) (e : EvT d) : MeasurableSet {t | Vis X t e} := by
  refine (Touch.ms X e).inter ?_
  change MeasurableSet {t | inner X t (.inl e)}
  rw [show {t | inner X t (.inl e)} = ⋃ j : ℤ, {_t : ℝ | ∀ u ∈ uo (.inl e : Ac d),
      (u.1,PA.tj J j) ∈ hul X} ∩ Set.Ico (j:ℝ) (j+1) by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_Ico,← Int.floor_eq_iff]
    constructor
    · exact fun h => ⟨_,h,rfl⟩
    · rintro ⟨j,h,rfl⟩; exact h]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter measurableSet_Ico

open Classical
open Inset (rows row chunk disjoint distinct nonempty good joint original from_unit at_unit
  chunk_false rows_m)
variable {X Y : Finset (RC d J)} {t : ℝ} {x : Pl d} {a b c : Ac d}
variable {ω η : HB d J}

def seen (X : Finset (RC d J)) (t : ℝ) : Ac d → Prop
  | .inl e => Vis X t e
  | .inr _ => True

def flags (X : Finset (RC d J)) (c : Nm d) (ts : Fin c.1 → ℝ) (i : Fin c.1) :=
  decide (seen X (ts i) (c.2.2 i))

def raw (X : Finset (RC d J)) (w : Hs d) :=
  mkH w.1.2.1 (skt (rows w.1 (flags X w.1 w.2) w.2))

theorem raw_mem (X : Finset (RC d J)) (w : Hs d) (z : ℝ × Ac d) :
    z ∈ acs (raw X w) ↔ ∃ i, w.2 i = z.1 ∧ z.2 ∈ chunk (w.1.2.2 i) (flags X w.1 w.2 i) := by
  rw [raw,acs_mkH',(skt_pm _).mem_iff,row]

theorem canon (X : Finset (RC d J)) (ω : HB d J) : Can J (raw X ω.1) := by
  refine can_mk ?_ ?_ ?_ ?_
  · refine List.nodup_flatMap.mpr ⟨fun i _ =>
      List.Nodup.map (fun a b h => congrArg Prod.snd h) (distinct _ _),
      (List.nodup_finRange _).imp fun {i j} hij => ?_⟩
    intro z h1 h2
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h1
    obtain ⟨c,hc,he⟩ := List.mem_map.mp h2
    obtain ⟨ht,rfl⟩ := Prod.mk.inj he
    obtain ⟨u,hu⟩ := nonempty (good (ω.2.gd i) hb)
    exact disjoint (ω:=ω) hij ht.symm hb hc hu hu rfl
  · intro z hz
    obtain ⟨i,hi,_⟩ := (row _ _ _ _).mp hz
    rw [←hi]
    exact ω.2.tm i
  · intro z hz
    obtain ⟨i,_,hi⟩ := (row _ _ _ _).mp hz
    exact good (ω.2.gd i) hi
  · intro z hz z' hz' ne eq u hu w hw e
    obtain ⟨i,hi,h1⟩ := (row _ _ _ _).mp hz
    obtain ⟨j,hj,h2⟩ := (row _ _ _ _).mp hz'
    by_cases h : i = j
    · subst j
      exact ne (Prod.ext eq (joint h1 h2 hu hw e))
    exact disjoint (ω:=ω) h (hi.trans (eq.trans hj.symm)) h1 h2 hu hw e

def rep (X : Finset (RC d J)) (ω : HB d J) : HB d J := ⟨raw X ω.1,canon X ω⟩

theorem to_rep (X : Finset (RC d J)) (ω : HB d J) (x : Pl d) :
    Weak.Tags ω.1 (rep X ω).1 x := by
  intro i hi
  obtain ⟨b,hb,e⟩ := from_unit (flags X ω.1.1 ω.1.2 i) hi
  have hh : (ω.1.2 i,b) ∈ acs (rep X ω).1 := (raw_mem _ _ _).mpr ⟨i,rfl,hb⟩
  obtain ⟨j,hj⟩ := mem_acs'.mp hh
  obtain ⟨ht,rfl⟩ := Prod.mk.inj hj
  refine ⟨j,?_,ht,?_⟩
  · unfold R6.At
    rw [e]
    exact hi
  · unfold outL
    rw [e]

theorem of_rep (X : Finset (RC d J)) (ω : HB d J) (x : Pl d) :
    Weak.Tags (rep X ω).1 ω.1 x := by
  intro i hi
  have hh :
    ((rep X ω).1.2 i,(rep X ω).1.1.2.2 i) ∈ acs (rep X ω).1 := mem_acs'.mpr ⟨i,rfl⟩
  obtain ⟨j,ht,hb⟩ := (raw_mem X ω.1 _).mp hh
  have e := at_unit hb hi
  refine ⟨j,?_,ht,?_⟩
  · unfold R6.At at hi
    rw [e] at hi
    exact hi
  · unfold outL
    rw [e]

theorem visible {u} (f : isMk a = false) (hi : inner X t a) (hu : u ∈ uo a)
    (hx : cellR (u.1,t) ∈ X) : (t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs (rep X ω).1 := by
  have look {b : Ac d} (h : ∃ e, b = .inl e) (w : inner X t b) {v} (hv : v ∈ uo b)
      (hc : cellR (v.1,t) ∈ X) : seen X t b := by
    obtain ⟨e,rfl⟩ := h
    exact ⟨⟨v,hv,hc⟩,w⟩
  rw [mem_acs',show (rep X ω).1 = raw X ω.1 from rfl,raw_mem]
  constructor
  · rintro ⟨i,hi'⟩
    have fr := free_of (ω:=ω) (mem_acs'.mpr ⟨i,hi'⟩) f
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi'
    exact ⟨i,rfl,by simp [flags,chunk,look fr hi hu hx]⟩
  · rintro ⟨i,hi',ha⟩
    change ω.1.2 i = t at hi'
    change a ∈ chunk _ _ at ha
    cases v : flags X ω.1.1 ω.1.2 i with
    | false =>
      rw [v] at ha
      obtain ⟨x,_,he⟩ := chunk_false.mp ha
      rw [← he] at f
      cases f
    | true =>
      have eq : a = ω.1.1.2.2 i := by simpa [v,chunk] using ha
      exact ⟨i,Prod.ext hi' eq.symm⟩

theorem letters (X : Finset (RC d J)) (ω : HB d J) (x : Pl d) (t : ℝ) :
    vl ω.1 x t = vl (rep X ω).1 x t :=
  Weak.tags_vl (to_rep X ω x) (of_rep X ω x) rfl t

theorem agree (X : Finset (RC d J)) (ω : HB d J) : ag X ω (rep X ω) := by
  refine ⟨fun x t _ _ hx => ⟨letters X ω x t,?_⟩,fun _ _ => rfl⟩
  rintro a f hi ⟨u,hu,rfl⟩
  exact visible f hi hu hx

theorem old_free {e : EvT d} (h : (t,.inl e) ∈ acs (rep X ω).1) :
    Vis X t e ∧ (t,.inl e) ∈ acs ω.1 := by
  obtain ⟨i,hi,ha⟩ := (raw_mem X ω.1 _).mp h
  change ω.1.2 i = t at hi
  change Sum.inl e ∈ chunk _ _ at ha
  cases v : flags X ω.1.1 ω.1.2 i with
  | false =>
    rw [v] at ha
    obtain ⟨x,_,he⟩ := chunk_false.mp ha
    cases he
  | true =>
    have eq : ω.1.1.2.2 i = .inl e := by simpa [v,chunk,eq_comm] using ha
    unfold flags at v
    rw [decide_eq_true_iff,hi,eq] at v
    exact ⟨v,mem_acs'.mpr ⟨i,Prod.ext hi eq⟩⟩

theorem simple (h : Apart (Vis X) ω.1) : Simple (rep X ω).1 := by
  intro t e f _ _ he hf
  obtain ⟨te,me⟩ := old_free he
  obtain ⟨tf,mf⟩ := old_free hf
  exact h t e f te tf me mf

theorem seen_m (X : Finset (RC d J)) (a : Ac d) : MeasurableSet {t | seen X t a} := by
  cases a with
  | inl e => exact Vis.ms X e
  | inr _ => exact MeasurableSet.const _

theorem flags_m (X : Finset (RC d J)) (c : Nm d) : Measurable (flags X c) := by
  refine measurable_pi_lambda _ fun i => PD.dec_m ?_
  have h : Measurable fun t : Fin c.1 → ℝ => t i := measurable_pi_apply i
  exact h (seen_m X _)

theorem raw_m (X : Finset (RC d J)) : Measurable (raw X) := by
  refine hs_meas fun c => ?_
  exact pat (flags_m X c) (F:=fun v ts => mkH c.2.1 (skt (rows c v ts)))
    fun v => (rows_m c v).skt _

theorem rep_m (X : Finset (RC d J)) : Measurable (rep X) :=
  (show Measurable fun ω : HB d J => raw X ω.1 from
    (raw_m X).comp measurable_subtype_coe).subtype_mk


theorem transfer (h : ag X ω η) (hw : Apart (Vis X) ω.1) : Apart (Vis X) η.1 := by
  have go : ∀ t (e : EvT d), Vis X t e → (t,.inl e) ∈ acs η.1 → (t,.inl e) ∈ acs ω.1 := by
    rintro t e ⟨⟨u,hu,hx⟩,hi⟩ he
    have ht := time_mem he
    exact ((h.1 u.1 t ht.1 ht.2 hx).2 _ rfl hi ⟨u,hu,rfl⟩).mpr he
  exact fun t e e' he he' m m' => hw t e e' he he' (go t e he m) (go t e' he' m')

theorem ag.trans {ζ : HB d J} (h : ag X ω η) (k : ag X η ζ) : ag X ω ζ :=
  ⟨fun x t lo hi hx => ⟨(h.1 x t lo hi hx).1.trans (k.1 x t lo hi hx).1,
    fun a f i ha => ((h.1 x t lo hi hx).2 a f i ha).trans ((k.1 x t lo hi hx).2 a f i ha)⟩,
    fun x hx => (h.2 x hx).trans (k.2 x hx)⟩

theorem ag.rfl' : ag X ω ω := ⟨fun _ _ _ _ _ => ⟨rfl,fun _ _ _ _ => Iff.rfl⟩,fun _ _ => rfl⟩

theorem localizer (P : Params) (hor : Bool) :
    Inset.Localizer (pmC d J P hor) (chosen d J) ag := by
  refine ⟨(cover d J P hor).ms,fun X => ⟨fun _ => ag.rfl',fun z => ag.symm' z,
    fun h k => ag.trans h k⟩,fun X => ?_⟩
  refine ⟨{w : HB d J | Apart (Vis X) w.1},rep X,measurable_subtype_coe (Apart.ms (Vis.ms X)),
    rep_m X,fun _ hw => Simple.apart hw,fun w hw => ⟨simple hw,agree X w⟩,
    fun w u huw hw => transfer huw hw,?_⟩
  intro Q g G w G' hw
  exact (ker_iff P g Q.1 G (extC Q.1 w.1 G') (Vis.ms X)).mono fun _ z =>
    z.mpr (Apart.ext hw Q.1 G')

open FH.R6.CN FH.RiskH.Part
variable {s : Data} {k : ℕ}

theorem raw_data (hv : s.Valid) (hp : s.Period k d J) (hor : Bool) :
    Mod6 (s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) s.g
      ag (thin s.c (s.A+1)) c5 s.q.R₀ ∧
    FH.R6.In5 (M:=s.M d J hor) (mGB d J) ag s.c (s.c.lam s.q.R₀ 0) 14
      (s.initial d J hor) := by
  obtain ⟨m,i⟩ := start (hv.base k d J hor hp)
  exact ⟨⟨m.rate,m.crude,m.geo,m.bgeo,m.balg,m.bconn,m.den,m.ms,m.loc,m.gx,m.lx,m.mx⟩,i⟩

set_option maxHeartbeats 600000 in
theorem prior (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, General.Good s j) :
    CN.Pre5 (M:=model d J s.P hor) (mGB d J) (Spn (M:=s.M d J hor) (s.initial d J hor))
      (agrees (s.M d J hor) (chosen d J) ag) (thin s.c (s.A+1)) s.q.R₀ k
      (pot (chosen d J) (s.S d J hor k).1) (fam (chosen d J) (s.S d J hor k).2) := by
  obtain ⟨md,fi⟩ := start (hv.base k d J hor hp)
  exact (cover d J s.P hor).prior hv.hA hv.ready md (localK _ _ hor)
    (spn_ok _ fun i => (fi.ok i).conn.1) fi (FH.CN.spn_lokS _ fi.flag) k
    (fun j hj => le_min (hp.lower hv hj.le).hd (hp.lower hv hj.le).hJ)
    (fun j hj => prev j hj d J hor (hp.lower hv hj.le))

set_option maxHeartbeats 600000 in
theorem all (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, General.Good s j) :
    Inset.Reads (chosen d J) ag (s.S d J hor k).1 (s.S d J hor k).2 := by
  induction k with
  | zero => exact ⟨fun a => a.elim,fun i => Inset.from_ok _ ((raw_data hv hp hor).2.ok i)⟩
  | succ k ih =>
    have h := hp.lower hv (Nat.le_succ k)
    have p : ∀ j < k, General.Good s j := fun j hj => prev j (by omega)
    have m := (raw_data hv h hor).1
    have c : Inset.Context (M:=s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) ag
        (thin s.c (s.A + 1)) c5 s.q.R₀ (chosen d J) k (s.S d J hor k).1 (s.S d J hor k).2 :=
      ⟨m,(cover _ _ _ _).mod m (localK _ _ hor),localizer _ _,prior hv h hor p,
        thin_ok hv.hc hv.hA,hv.h1,le_min h.hd h.hJ,ih h p⟩
    exact c.next

theorem Inset_weak {X : Finset (RC d J)} {ω ν : HB d J} (h : agB X ω ν) : ag X ω ν :=
  ⟨fun x t lo hi hx => ⟨(h.1 x t lo hi hx).1,fun a _ _ => (h.1 x t lo hi hx).2 a⟩,h.2⟩

/-- **the potentials ignore a free move that leaves the hull of the support** -/
theorem val (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, General.Good s j) {ω ν : HB d J} (hn : Simple ν.1)
    (i : (s.S d J hor k).1.ι) (a : ag ((s.S d J hor k).1.sup i) ω ν)
    (G : Finset (MkB d J)) (y : C.Fld) :
    (s.S d J hor k).1.val i ω G y = (s.S d J hor k).1.val i ν G y :=
  (all hv hp hor prev).1 i _ _ hn a _ _

end FH.RiskH.Edge
#print axioms FH.RiskH.Edge.localizer
#print axioms FH.RiskH.Edge.val
