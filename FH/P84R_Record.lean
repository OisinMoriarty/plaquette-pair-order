/-
Measurability of admission for the actual lifted list, with a fixed graph
on the cover. Keeping that graph separate also handles intermediate caps.
-/
import FH.P84R_Lists
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
open FH.T (tG pull capsOf_eq)
variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {T : Z → Fin n → ℝ}
    {Q : Z → Box} {rk : RankRule}

def recordAt (h : FHG.THist) (r : FHG.RankRule) (A : FHG.Graph) (Q : Box) : Record :=
  ⟨wordAt h.lift.w h.lift.acts Q.t0,wordAt h.lift.w h.lift.acts Q.t1,
    FHG.halves Q h.liftFl ++ FHG.capsOf r Q A⟩

theorem original_record (h : FHG.THist) (r : FHG.RankRule) :
    recordAt h r (FHG.liftG h.d h.J h.G) = h.rec' r := rfl

theorem record_RM (hr : RkM rk) (hQ : QM Q) (hT : Measurable T)
    (d J w G A) (ev : Fin n → FreeEvent) :
    ∃ (k : ℕ) (S : Z → Fin k → ℝ) (L : Z → List (SA k)), Measurable S ∧
      RM S (fun z => recordAt (hist d J w G ev (T z)) (pull rk) A (Q z)) L := by
  obtain ⟨k,S,e,hS,s⟩ := lifted_free hT d J w G ev
  refine ⟨k,S,fun z => symH (Q z) (S z) e ++ (capsOf rk (Q z) (tG A)).map .inr,hS,
    lift_word hT d J w G ev hQ.t0,lift_word hT d J w G ev hQ.t1,
    (symH_dm hQ hS e).map2 ((caps_dm hr hQ (tG A)).comp fun l => l.map .inr)
      (· ++ ·),fun z => ?_⟩
  change halves (Q z) (hist d J w G ev (T z)).liftFl ++ FHG.capsOf (pull rk) (Q z) A = _
  simp only [s,halves_eq,List.map_append,List.map_map,capsOf_eq]
  congr 1
  conv_lhs => rw [← List.map_id (FHG.capsOf (pull rk) (Q z) A)]
  rfl

theorem record_admitted (hr : RkM rk) (hQ : QM Q) (hT : Measurable T)
    (P H d J w G A) (ev : Fin n → FreeEvent) :
    MeasurableSet {z | Admitted P H (Q z)
      (recordAt (hist d J w G ev (T z)) (pull rk) A (Q z))} := by
  obtain ⟨_,_,_,s,l⟩ := record_RM hr hQ hT d J w G A ev
  exact adm_ms s hQ l P H

def gate (P : Params) (H : ℝ≥0∞) (r : FHG.RankRule) (A : FHG.Graph)
    (Q : Box) (h : FHG.THist) : ℝ≥0∞ :=
  if Admitted P H Q (recordAt h r A Q) then 1 else 0

theorem joint_gate (hr : RkM rk) (P H d J w G A) (ev : Fin n → FreeEvent) (ph x) :
    Measurable fun z : (Fin n → ℝ) × ℝ × V3 =>
      gate P H (pull rk) A (FHG.cand ph x z.2.1 z.2.2) (hist d J w G ev z.1) :=
  Measurable.ite (record_admitted hr (cand_QM ph x) measurable_fst P H d J w G A ev)
    measurable_const measurable_const

theorem take_side {f : (Fin n → ℝ) × ℝ × V3 → ℝ≥0∞} (h : Measurable f) (u : ℝ) :
    Measurable fun z : (Fin n → ℝ) × V3 => f (z.1,u,z.2) :=
  h.comp (show Measurable fun z : (Fin n → ℝ) × V3 => (z.1,u,z.2) from
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem joint_side (hr : RkM rk) (P H d J w G A) (ev : Fin n → FreeEvent) (ph x u) :
    Measurable fun z : (Fin n → ℝ) × V3 =>
      gate P H (pull rk) A (FHG.cand ph x u z.2) (hist d J w G ev z.1) :=
  take_side (joint_gate hr P H d J w G A ev ph x) u

theorem flag_mean_meas (hr : RkM rk) (P H d J w G A) (ev : Fin n → FreeEvent)
    (F : FHG.Flag) :
    Measurable fun ts =>
      F.padmR P H (recordAt (hist d J w G ev ts) (pull rk) A) := by
  haveI : Countable Phase := by
    have a : Function.Injective fun p : Phase => (p.o,p.up1,p.up2,p.rev) := by
      rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      rfl
    exact a.countable
  change Measurable fun ts => ∑' ph, F.law ph * sideE F.rnd F.r (1/8)
    (fun z => gate P H (pull rk) A (FHG.cand ph F.x z.1 z.2) (hist d J w G ev ts))
  exact Measurable.ennreal_tsum fun ph =>
    measurable_const.mul (sideE_meas _ _ _ (joint_gate hr P H d J w G A ev ph F.x))

theorem flag_meas (hr : RkM rk) (P H d J w G A) (ev : Fin n → FreeEvent)
    (F : FHG.Flag) :
    Measurable fun ts =>
      F.probR P H (recordAt (hist d J w G ev ts) (pull rk) A) := by
  have h := flag_mean_meas hr P H d J w G A ev F
  unfold FHG.Flag.probR
  cases F.mode <;> simp only
  · exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const
  · exact (measurable_const.sub h).pow_const _
  exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const
    ((measurable_const.sub h).pow_const _)

def flags (P : Params) (H : ℝ≥0∞) (r : FHG.RankRule) (A : FHG.Graph)
    (Fl : List FHG.Flag) (h : FHG.THist) : ℝ≥0∞ :=
  (Fl.map fun F => F.probR P H (recordAt h r A)).prod

theorem flags_meas (hr : RkM rk) (P H d J w G A) (ev : Fin n → FreeEvent)
    (Fl : List FHG.Flag) :
    Measurable fun ts => flags P H (pull rk) A Fl (hist d J w G ev ts) := by
  induction Fl with
  | nil => exact measurable_const (a:=1)
  | cons F Fl ih => exact (flag_meas hr P H d J w G A ev F).mul ih

theorem torus_flags_meas (P H d J w G) (ev : Fin n → FreeEvent) (Fl : List FHG.Flag) :
    Measurable fun ts => (Fl.map fun F => F.probR P H
      ((hist d J w G ev ts).rec' (pull (W.rkF (rkK b₀))))).prod :=
  flags_meas (rkK_M b₀) P H d J w G (FHG.liftG d J G) ev Fl

theorem flag_le (F : FHG.Flag) (P H) (r : Box → Record) : F.probR P H r ≤ 1 := by
  unfold FHG.Flag.probR
  have h : (1 : ℝ≥0∞) - F.padmR P H r ≤ 1 := tsub_le_self
  cases F.mode <;> simp only
  · split <;> simp
  · exact pow_le_one₀ (zero_le _) h
  split
  · exact le_rfl
  exact pow_le_one₀ (zero_le _) h

theorem flags_le (P H r A) (Fl : List FHG.Flag) (h : FHG.THist) :
    flags P H r A Fl h ≤ 1 := by
  induction Fl with
  | nil => exact le_rfl
  | cons F Fl ih => exact (mul_le_mul' (flag_le F P H _) ih).trans_eq (one_mul _)

#print axioms record_RM
#print axioms record_admitted
#print axioms joint_gate
#print axioms joint_side
#print axioms flag_meas
#print axioms flags_meas
#print axioms torus_flags_meas
#print axioms flags_le
end FH.P84R
