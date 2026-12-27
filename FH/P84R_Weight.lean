/-
The torus weight is measurable in all free timestamps. The field and
prescribed nodes remain in place. This uses the actual replicated lists.
-/
import FH.P84R_Lists
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {T : Z → Fin n → ℝ}
    {Φ : FHG.MPot}

theorem TimedFamily.run {l : Z → List Timed} (hl : TimedFamily l) (w : Word) :
    Dm fun z => FH.run (chron (l z)) w := by
  obtain ⟨k,S,L,hS,e⟩ := hl.symbolic
  simp only [e,chron_map,run_map]
  exact (sort_dm hS L).comp fun l => runS l w

theorem active_family (hT : Measurable T) (d J w G) (ev : Fin n → FreeEvent) :
    TimedFamily fun z => (hist d J w G ev (T z)).nodes ++ List.ofFn fun i =>
      ⟨T z i,FHG.tunits d (ev i),(ev i).isPin⟩ :=
  TimedFamily.init hT ((hist d J w G ev 0).nodes)
    (fun i => FHG.tunits d (ev i)) (fun i => (ev i).isPin)

theorem occupied (d J w G) (ev : Fin n → FreeEvent) :
    Measurable fun t => (hist d J w G ev t).occ := by
  have m : Measurable fun p : (Fin n → ℝ) × ℝ =>
      (count (FHG.tbox d 1).sites (wordAt w (hist d J w G ev p.1).acts p.2) : ℝ) :=
    (((active_family (T:=fun z : (Fin n → ℝ) × ℝ => z.1) measurable_fst d J w G ev).word
      w measurable_snd).comp (fun v => (count (FHG.tbox d 1).sites v : ℝ))).measb
  unfold FHG.THist.occ
  have h : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  change Measurable fun t =>
    ∫ u in (0:ℝ)..J, (count (FHG.tbox d 1).sites (wordAt w (hist d J w G ev t).acts u) : ℝ)
  simp only [intervalIntegral.integral_of_le h]
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioc 0 (J:ℝ)))).measurable

theorem potential_meas (hΦ : PMeas Φ) (d J w G) (ev : Fin n → FreeEvent)
    (m : FHG.Marks) :
    Measurable fun t => FHG.PhiT Φ d J w (hist d J w G ev t).base m := by
  unfold FHG.PhiT
  refine meas_tsum (f:=fun X t =>
    if X.Nonempty ∧ 4*cdiam X < min d J then
      ((X ∩ FHG.tcells d J).card:ℝ)/X.card *
        Φ X (hist d J w G ev t).lift (FHG.liftM d J m) else 0) (fun X => ?_)
  beta_reduce
  split_ifs
  · exact measurable_const.mul
      (((base_family measurable_id d J w G ev).translate d J).potential hΦ X w _)
  exact measurable_const

theorem weight_meas (hΦ : PMeas Φ) (P g y d J w G) (ev : Fin n → FreeEvent) :
    Measurable fun t => FHG.weightT P g y Φ (hist d J w G ev t) := by
  have adm : MeasurableSet {t | (∀ i, FHG.okT d (ev i)) ∧
      ∃ v, run (hist d J w G ev t).acts w = some v ∧
        ∀ x ∈ (FHG.tbox d 1).sites, v x = w x} :=
    ((active_family measurable_id d J w G ev).run w).pre
      {a | (∀ i,FHG.okT d (ev i)) ∧ ∃ v, a = some v ∧ ∀ x ∈ (FHG.tbox d 1).sites, v x = w x}
  have m := occupied d J w G ev
  unfold FHG.weightT
  refine Measurable.ite adm ?_ measurable_const
  refine Measurable.mul (Measurable.ennreal_ofReal
    (Measurable.mul (measurable_const (a:=∏ i, amplitude P g (ev i)))
      (Real.measurable_exp.comp (Measurable.add (Measurable.add
        (measurable_const.mul m) (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_))
        (potential_meas hΦ d J w G ev G.marks)))))
      (measurable_const (a:=FHG.skewF y ⟨n,0,ev⟩))
  change Measurable fun t => current P (FHG.tbox d J) ev (hist d J w G ev t).occ i
  fin_cases i
  · exact measurable_const
  · exact measurable_const
  exact m.sub_const _

#print axioms occupied
#print axioms potential_meas
#print axioms weight_meas
end FH.P84R
