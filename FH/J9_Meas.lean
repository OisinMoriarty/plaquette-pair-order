/- Joint measurability of the D.17' core tests at a fixed placement.
   The same symbolic-record calculus as K_Tst applies. -/
import FH.J9_Test
import FH.K_Tst
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.K Classical
variable {Z : Type} [MeasurableSpace Z] {T : Z → Fin n → ℝ}
    {R : Z → Record} {L : Z → List (SA n)}

lemma constant (Q : Box) : QM (fun _ : Z => Q) :=
  ⟨.const _, measurable_const, measurable_const, measurable_const, measurable_const⟩

def labels (d : CoreDatum) : List (SA d.n) :=
  List.ofFn fun i => Sum.inl (i,d.inn i,d.f i,(d.inn i).x,.half)

lemma rm (d : CoreDatum) : RM id d.rcd (fun _ => labels d) := by
  refine ⟨.const _,.const _,.const _,fun t => ?_⟩
  rw [labels,List.map_ofFn]
  rfl

lemma Three (hT : Measurable T) {Q : Z → Box} (hQ : QM Q) (h : RM T R L) (Pm : Params) :
    MeasurableSet {z | (R z).clock.Nodup ∧ ∀ t ∈ (R z).clock,
      ∀ i ≤ 2 ^ lastLevel Pm.B (Q z).s,
      qAp Pm (Q z).s ≤ |t - tplane (Q z) (lastLevel Pm.B (Q z).s) i|} := by
  obtain ⟨l, hl, e⟩ := clock_eq h
  simp only [e]
  refine MeasurableSet.inter ?_ ?_
  · refine hl.set (p := fun l z => (l.map fun b => (evA (T z) b).t).Nodup) fun l => ?_
    simp only [List.Nodup, List.pairwise_map]
    exact ms_pairwise l fun a b => (measurableSet_eq_fun (evA_t hT a) (evA_t hT b)).compl
  · simp only [List.forall_mem_map]
    refine hl.set (p := fun l z => ∀ b ∈ l, ∀ i ≤ 2 ^ lastLevel Pm.B (Q z).s, qAp Pm (Q z).s ≤ |(evA (T z) b).t - tplane (Q z) (lastLevel Pm.B (Q z).s) i|) fun l => ms_forall_list l fun b => ?_
    exact ms_all_nat (p := fun n i z => qAp Pm (Q z).s ≤ |(evA (T z) b).t - tplane (Q z) n i|) (hQ.lev Pm.B) fun n i => measurableSet_le (qA_meas hQ Pm) (abs_m ((evA_t hT b).sub (tpl_meas hQ n i)))
lemma Four (hT : Measurable T) {Q : Z → Box} (hQ : QM Q) (h : RM T R L) (Pm : Params)
    {Y : Z → ℝ} (mY : Measurable Y) :
    MeasurableSet {z | ((gaps (R z).clock).map fun g => logp (qAp Pm (Q z).s / g)).sum ≤ Y z} := by
  obtain ⟨l, hl, e⟩ := clock_eq h
  simp only [e]
  refine measurableSet_le ?_ mY
  refine hl.meas (G := fun l z => ((gaps (l.map fun b => (evA (T z) b).t)).map fun g => logp (qAp Pm (Q z).s / g)).sum) fun l => ?_
  have es : ∀ z, (l.map fun b => (evA (T z) b).t).mergeSort (fun a b => decide (a ≤ b)) = (l.mergeSort fun a b => decide ((evA (T z) a).t ≤ (evA (T z) b).t)).map fun b => (evA (T z) b).t :=
    fun z => by rw [List.map_mergeSort]; intros; rfl
  unfold gaps; simp only [es]
  have ds : Dm fun z => l.mergeSort fun a b => decide ((evA (T z) a).t ≤ (evA (T z) b).t) := .sort l fun a b => by simpa using measurableSet_le (evA_t hT a) (evA_t hT b)
  refine ds.meas (G := fun l z => ((((l.map fun b => (evA (T z) b).t).zip (l.map fun b => (evA (T z) b).t).tail).map fun q => q.2 - q.1).map fun g => logp (qAp Pm (Q z).s / g)).sum) fun l => ?_
  have ez : ∀ z, (l.map fun b => (evA (T z) b).t).zip (l.map fun b => (evA (T z) b).t).tail = (l.zip l.tail).map fun p => ((evA (T z) p.1).t, (evA (T z) p.2).t) := fun z => by
    rw [← List.map_tail, List.zip_map]; rfl
  simp only [ez, List.map_map]
  exact meas_list_sum (l.zip l.tail) (f := fun p z => logp (qAp Pm (Q z).s / ((evA (T z) p.2).t - (evA (T z) p.1).t))) fun p =>
    measurable_const.max (Real.measurable_log.comp ((qA_meas hQ Pm).div ((evA_t hT _).sub (evA_t hT _))))

lemma good_iff (P : Params) (a ω : ℝ) (v : V3_D) (Qv Qc : Box) (k : ℕ) (r : Record) :
  GoodCore P a ω v Qv Qc k r ↔
  (WellFormed Qc r) ∧
  (((∑ p ∈ (coreTiles P Qv k).filter (fun p => p.2.j = lastLevel P.B p.1.s), KP p.1 r p.2 : ℕ) : ℝ)
    ≤ Qv.s ^ (2 + 3 * P.σ)) ∧
  (r.clock.Nodup ∧ ∀ t ∈ r.clock, ∀ i ≤ 2 ^ lastLevel P.B Qv.s,
    qAp P Qv.s ≤ |t - tplane Qv (lastLevel P.B Qv.s) i|) ∧
  (((gaps r.clock).map fun g => logp (qAp P Qv.s / g)).sum ≤ Qv.s ^ P.σ * (a ^ 2 * Qv.s ^ 3) / Qv.s) ∧
  (∀ p ∈ coreTiles P Qv k, Bad P P.h₀ p.1 r p.2 → p.2.width p.1 < Qv.s ^ P.ζ) ∧
  (∑ p ∈ (coreTiles P Qv k).filter (fun p => Bad P P.h₀ p.1 r p.2), p.2.width p.1 ^ 3 ≤
    Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)) ∧
  (∑ p ∈ (coreTiles P Qv k).filter (fun p => p.2.width p.1 ≤ 3 * Qv.s ^ P.ζ),
    p.2.width p.1 * max 0 (KP p.1 r p.2 - P.C₀ * Qv.s ^ (2 * P.σ) * p.2.width p.1 ^ 2) ≤
      Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)) ∧
  (∑ p ∈ coreTiles P Qv k, p.2.width p.1 ^ 3 *
    hfun (flux P p.1 r p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v) ≤ ω * (a ^ 2 * Qv.s ^ 3)) := by
  constructor
  · intro h; exact ⟨h.wf,h.t2,h.t3,h.t4,h.t6a,h.t6b,h.t7,h.trace⟩
  · rintro ⟨wf,t2,t3,t4,t6a,t6b,t7,trace⟩; exact ⟨wf,t2,t3,t4,t6a,t6b,t7,trace⟩

lemma good_ms (hT : Measurable T) (h : RM T R L)
    (P : Params) (a ω : ℝ) (v : V3_D) (Qv Qc : Box) (k : ℕ) :
    MeasurableSet {z | GoodCore P a ω v Qv Qc k (R z)} := by
  simp only [good_iff]
  refine MeasurableSet.inter (wf_ms hT (constant Qc) h) (MeasurableSet.inter ?_
    (MeasurableSet.inter (Three hT (constant Qv) h P)
      (MeasurableSet.inter (Four hT (constant Qv) h P measurable_const)
        (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))))))
  · simp only [Nat.cast_sum]
    exact measurableSet_le (Finset.measurable_sum _ fun (p : Box × Tile) _ =>
      ((KP_dm hT (constant p.1) h p.2).comp fun n => (n:ℝ)).measb) measurable_const
  · simp only [← Finset.mem_toList (s := coreTiles P Qv k)]
    exact ms_forall_list _ fun p => ms_imp (bad_ms hT (constant p.1) h P P.h₀ p.2)
      (MeasurableSet.const _)
  · simp only [Finset.sum_filter]
    have bill : Measurable fun z => ∑ p ∈ coreTiles P Qv k,
        if Bad P P.h₀ p.1 (R z) p.2 then p.2.width p.1 ^ 3 else 0 :=
      Finset.measurable_sum _ fun (p : Box × Tile) _ => Measurable.ite
        (bad_ms hT (constant p.1) h P P.h₀ p.2) measurable_const measurable_const
    exact measurableSet_le bill measurable_const
  · have bill : Measurable fun z =>
        ∑ p ∈ (coreTiles P Qv k).filter (fun p => p.2.width p.1 ≤ 3 * Qv.s ^ P.ζ),
          p.2.width p.1 * max 0 (KP p.1 (R z) p.2 - P.C₀ * Qv.s ^ (2 * P.σ) * p.2.width p.1 ^ 2) :=
      Finset.measurable_sum _ fun (p : Box × Tile) _ =>
        measurable_const.mul (measurable_const.max
          (((KP_dm hT (constant p.1) h p.2).comp fun n => (n:ℝ)).measb.sub_const _))
    exact measurableSet_le bill measurable_const
  · have bill : Measurable fun z => ∑ p ∈ coreTiles P Qv k, p.2.width p.1 ^ 3 *
        hfun (flux P p.1 (R z) p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v) :=
      Finset.measurable_sum _ fun (p : Box × Tile) _ =>
        measurable_const.mul (hf_meas (((flux_dm hT (constant p.1) h P p.2).measb.div_const _).sub_const _))
    exact measurableSet_le bill measurable_const

end FH.J9
#print axioms FH.J9.good_ms
