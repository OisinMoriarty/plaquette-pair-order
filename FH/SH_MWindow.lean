/-
  Factor the inner integral on disjoint windows after fixing the crossing moves.
-/
import FH.SH_MSplit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Sh FH.HX.Cu FH.R4
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {W : Pay} {K : ℝ≥0∞} {κ : FreeEvent → ℝ≥0∞} {R : Pieces ι} {U : ι → ℝ≥0∞}

theorem nd_join {k n : ℕ} {s : Fin k → ℝ} {t : Fin n → ℝ}
    (hs : StrictMono s) (ht : StrictMono t) (h : ∀ i, t i ∉ Set.range s)
    (e : Fin k → FreeEvent) (ev : Fin n → FreeEvent) :
    ((ms s e + ms t ev).map Prod.fst).Nodup := by
  rw [Multiset.map_add]
  refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.injective,ms_nodup.2 ht.injective,?_⟩
  refine Multiset.disjoint_left.2 fun {r} h1 h2 => ?_
  unfold ms at h1 h2
  rw [Multiset.map_map] at h1 h2
  obtain ⟨i,-,hi⟩ := Multiset.mem_map.1 h1
  obtain ⟨j,-,hj⟩ := Multiset.mem_map.1 h2
  exact h j ⟨i,hi.trans hj.symm⟩

open Classical in
theorem estimate (D : Dv I B Q S)
    (hm : ∀ i L u v, Borel (R i L u v)) (hu : ∀ i ∈ I, ∀ L u v, mass (B i) (R i L u v) ≤ U i)
    (L : List Ev) (K : ℝ≥0∞) :
    J Q.t0 Q.t1 (fun M => K * (FH.HX.Sh.ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) *
        ∏ i ∈ I, summed R B L i (M.filter fun x => inP (B i) x.1 x.2))) ≤
    K * ∏ i ∈ I, (16 ^ (B i).sites.card * U i) := by
  let H := summed R B L
  have hm' (i) (c : Wd (B i).sites) : MM (FH.HX.Sh.up (assign (R i L c.1.1 c.1.2))) :=
    up_meas (assign (R i L c.1.1 c.1.2)) (hm i L c.1.1 c.1.2)
  have mh : ∀ i, MM (H i) := fun i n ev => Measurable.ennreal_tsum fun c => hm' i c n ev
  have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))
      (fun n ev => Finset.measurable_prod _ fun i _ => ((mh i).filt (inP_meas (B i))) n ev)
      (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mh I fun i hi j hj _ _ a b => D.inj hi hj a b]
  refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun i hi => ?_)
  refine (J_window (D.sub i hi).2.1 (D.sub i hi).2.2 (p := inP (B i)) (fun _ _ h => h.2) (H i)).trans ?_
  unfold H summed
  rw [J_tsum (hm' i)]
  refine le_trans ?_ (Wd_sum (B i).sites (U i))
  exact ENNReal.tsum_le_tsum fun c => hu i hi L c.1.1 c.1.2

open Classical in
theorem Split.window (D : Dv I B Q S) (h : Split Q I B S W R K κ)
    (hm : ∀ i L u v, Borel (R i L u v)) (hu : ∀ i ∈ I, ∀ L u v, mass (B i) (R i L u v) ≤ U i)
    {k : ℕ} {s : Fin k → ℝ} {e : Fin k → FreeEvent}
    (hs : s ∈ Sx Q.t0 Q.t1 k) (hS : ∀ i, s i ∉ S) (hc : ∀ i, Cr I B (s i) (e i)) :
    J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) *
      FH.HX.Sh.up (assign W) (ms s e + M)) ≤
      K * (∏ i, κ (e i)) * ∏ i ∈ I, (16 ^ (B i).sites.card * U i) := by
  refine le_trans ?_ (estimate D hm hu (lst s e) (K * ∏ i, κ (e i)))
  refine J_le (D.cnt.union (Set.finite_range s)).countable fun n t ev ht hS' => ?_
  by_cases h1 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2
  swap
  · rw [ind_f h1,zero_mul]; exact zero_le _
  have h2 : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2 := fun x hx => by
    have := h1 x hx
    unfold Cr at this
    push_neg at this
    exact this
  rw [ind_t h1,one_mul,ind_t h2,one_mul]
  refine h.ms_le (nd_join hs.1 ht.1 (fun i hi => hS' i (Or.inr hi)) e ev) ?_ hc h1
  intro y hy
  rcases Multiset.mem_add.1 hy with hy|hy
  · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2
      (fun i => ⟨(hs.2 i).1,(hs.2 i).2,hS i⟩) y hy
  · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2
      (fun i => ⟨(ht.2 i).1,(ht.2 i).2,fun h => hS' i (Or.inl h)⟩) y hy

#print axioms estimate
#print axioms Split.window
end FH.QG.SH.MF
