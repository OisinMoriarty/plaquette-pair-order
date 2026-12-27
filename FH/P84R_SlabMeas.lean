/-
The slab tests are measurable along every tame family of action lists.
-/
import FH.P84R_SlabDef
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
open FH.T (tG pull capsOf_eq)
open FH.P84A (canonicalWord TM')
variable {Z Ω : Type} [MeasurableSpace Z] [MeasurableSpace Ω] {d ℓ : ℕ} {c : Site} {G : FHG.Graph}
  {Q : Z → Box} {l : Z → List Timed} {q : World} {δ : ℝ}

/-- `toEv` without the time -/
def moveTag (d : ℕ) (c : Site) (us : List Unit1) : Option FreeEvent :=
  match us with
  | [u,v] => some (.move (FH.DT.lf d c u.x) (decide (FHG.redT d v.x = FHG.redT d (nbr u.x true)))
      u.a v.a u.a' v.a')
  | _ => none

theorem toEv_tag (d : ℕ) (c : Site) (y : Timed) :
    toEv d c y = (moveTag d c y.us).map fun e => (y.t,e) := by
  unfold toEv moveTag
  split <;> simp_all

theorem slab_RM (hQ : QM Q) (hl : TimedFamily l) (c : Site) (G : FHG.Graph) (m : PA.KT d) :
    ∃ (k : ℕ) (S : Z → Fin k → ℝ) (L : Z → List (SA k)), Measurable S ∧
      RM S (fun z => slabRec c G m (l z) (Q z)) L := by
  have word {t : Z → ℝ} (ht : Measurable t) : Dm fun z => slabWord m (l z) (t z) := by
    obtain ⟨k,S,L,hS,e⟩ := hl.symbolic
    unfold slabWord
    simp only [e]
    exact (word_dm hS ht (canonicalWord m) (.const L)).comp fun w x => w (FHG.redT d x)
  obtain ⟨es,he⟩ := hl
  obtain ⟨k,S,e,hS,H⟩ := from_list (Z:=Z)
    (es.filterMap fun x => (moveTag d c x.2.1).map fun f => (x.1,f))
  have ev (z : Z) : listToFree (slabEv d c (l z)) = ⟨k,S z,e⟩ := by
    rw [← H,he]
    refine congrArg listToFree ?_
    unfold slabEv
    rw [List.filterMap_map,List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    rw [Function.comp_apply,toEv_tag]
    cases h : moveTag d c x.2.1 <;> simp [stamp,h]
  refine ⟨k,S,fun z => symH (Q z) (S z) e ++ (capsOf rank (Q z) (tG G)).map .inr,hS,
    word hQ.t0,word hQ.t1,
    (symH_dm hQ hS e).map2 ((caps_dm (rkK_M b₀) hQ (tG G)).comp fun l => l.map .inr)
      (· ++ ·),fun z => ?_⟩
  change FH.HX.Cu.hv (Q z) (slabEv d c (l z)) ++ FHG.capsOf (pull rank) (Q z) G = _
  have h : FH.HX.Cu.hv (Q z) (slabEv d c (l z)) = FHG.halves (Q z) (listToFree (slabEv d c (l z))) := by
    unfold listToFree
    rw [FH.HX.Cu.halves_hv]
    exact congrArg _ (List.ofFn_get _).symm
  rw [h,ev]
  simp only [List.map_append,List.map_map,capsOf_eq]
  refine congrArg₂ List.append (FH.K.halves_eq (Q z) (S z) e) ?_
  conv_lhs => rw [← List.map_id (FHG.capsOf (pull rank) (Q z) G)]
  rfl

theorem slab_admitted (hQ : QM Q) (hl : TimedFamily l) (P H) (c : Site) (G : FHG.Graph)
    (m : PA.KT d) : MeasurableSet {z | Admitted P H (Q z) (slabRec c G m (l z) (Q z))} := by
  obtain ⟨_,_,_,s,r⟩ := slab_RM hQ hl c G m
  exact adm_ms s hQ r P H

theorem TimedFamily.pull {Y : Type} [MeasurableSpace Y] (hl : TimedFamily l) {f : Y → Z}
    (hf : Measurable f) : TimedFamily fun y => l (f y) := by
  obtain ⟨es,he⟩ := hl
  refine ⟨es.map fun e => (⟨fun y => e.1.1 (f y),e.1.2.comp hf⟩,e.2),fun y => ?_⟩
  beta_reduce
  rw [he,List.map_map]
  rfl

theorem slab_prob {l : Ω → List Timed} (hl : TimedFamily l) (P H) (c : Site) (G : FHG.Graph)
    (m : PA.KT d) (F : FHG.Flag) :
    Measurable fun x => F.probR P H (slabRec c G m (l x)) := by
  haveI : Countable Phase := by
    have a : Function.Injective fun p : Phase => (p.o,p.up1,p.up2,p.rev) := by
      rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      rfl
    exact a.countable
  have h : Measurable fun x => F.padmR P H (slabRec c G m (l x)) := by
    change Measurable fun x => ∑' ph, F.law ph * sideE F.rnd F.r (1/8)
      (fun z => if Admitted P H (FHG.cand ph F.x z.1 z.2)
        (slabRec c G m (l x) (FHG.cand ph F.x z.1 z.2)) then 1 else 0)
    refine Measurable.ennreal_tsum fun ph => measurable_const.mul (sideE_meas F.rnd F.r (1/8)
      (f:=fun z : Ω × ℝ × FHG.V3 => if Admitted P H (FHG.cand ph F.x z.2.1 z.2.2)
        (slabRec c G m (l z.1) (FHG.cand ph F.x z.2.1 z.2.2)) then 1 else 0) ?_)
    exact Measurable.ite (slab_admitted (Z:=Ω × ℝ × FHG.V3) (cand_QM ph F.x)
      (hl.pull measurable_fst) P H c G m) measurable_const measurable_const
  unfold FHG.Flag.probR
  cases F.mode <;> simp only
  · exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const
  · exact (measurable_const.sub h).pow_const _
  exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const
    ((measurable_const.sub h).pow_const _)

theorem Stage.slab_meas (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ) (j : ℕ) :
    TM' (a.slabTest p δ j) := by
  intro Ω _ A hA m
  unfold slabTest
  refine measurable_const.mul ?_
  split
  swap
  · exact measurable_const
  induction a.packet p δ j with
  | nil => exact measurable_const (a:=1)
  | cons e Fl ih =>
    refine Measurable.mul ?_ ih
    obtain ⟨A',⟨κ,hκ,sym⟩,eA⟩ := hA
    choose I hI eI using sym
    let g (k : ℕ) (x : Ω) := (FH.P.evL (I k) x).map FH.P.tmd
    refine FH.P.glue hκ (fun k x => e.probR q.P ⊤
      (slabRec (p.A.1,p.A.2.1) (a.slabGraph p δ) m (g k x))) (fun k => ?_) fun x => ?_
    · refine slab_prob ?_ _ _ _ _ _ _
      refine ⟨(I k).attach.map fun i => (⟨i.1.1,hI k i.1 i.2⟩,i.1.2),fun x => ?_⟩
      unfold g FH.P.evL
      rw [List.map_map,List.map_map]
      conv_lhs => rw [← List.attach_map_subtype_val (I k),List.map_map]
      rfl
    · beta_reduce
      rw [eA,eI _ x rfl]

#print axioms slab_prob
#print axioms Stage.slab_meas
end FH.P84R
