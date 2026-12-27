/-
  Joining independent perturbations on disjoint half-open cubes
  preserves both the weak normal trace and the integrated price bound.
-/
import FH.SH_VRoom
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {n N : ℕ} {J U : V → V} {l : FluxSys_D} {η L : ℝ}

theorem combine {ι : Type} (s : Finset ι) (X : ι → V → V)
    (hs : ∀ i, L2v Q (X i)) (hz : ∀ i, WeakZero (X i)) :
    L2v Q (fun x => ∑ i ∈ s, X i x) ∧ WeakZero (fun x => ∑ i ∈ s, X i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨L2v_cont continuous_const,fun _ _ => by simp [ip,FHE.dot]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hs i).add ih.1,fun f hf => ?_⟩
    rw [ip_comm,ip_add (L2v_cont (grad_cont' hf)) (hs i) ih.1,
      ip_comm Q (grad f),ip_comm Q (grad f),hz i f hf,ih.2 f hf,add_zero]

theorem keep_normal (hj : L2v Q J) (hn : IsNormal J l) (hu : L2v Q U) (hz : WeakZero U) :
    IsNormal (fun x => J x + U x) l := by
  intro f hf
  have a := hn f hf
  rw [FHE.work_eq] at a ⊢
  rw [ip_comm,ip_add (L2v_cont (grad_cont' hf)) hj hu,ip_comm Q (grad f),ip_comm Q (grad f),
    hz _ hf,add_zero]
  exact a

theorem unique_other {x : V} {k m : Cx n} (hx : x ∈ dyCube (block k)) (hm : m ≠ k) :
    x ∉ dyCube (block m) := fun h => hm (block_inj (K.dy_uniq rfl h hx))

theorem stage_at (s : ∀ k : Cx n, Stage (block k)) {x : V} {k : Cx n}
    (hx : x ∈ dyCube (block k)) (L : ℝ) :
    (∑ i, (s i).Z x) = (s k).Z x ∧ (∑ i, (s i).extra L x) = (s k).extra L x := by
  constructor
  · exact Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun i _ hi =>
      (s i).supp _ (unique_other hx hi))
  · exact Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun i _ hi =>
      (s i).out L (unique_other hx hi))

theorem sum_extra (s : ∀ k : Cx n, Stage (block k)) (hL : 0 ≤ L)
    (hm : (∑ k, ∑ a ∈ (s k).E, K.cs 1 a.1) ≤ η) :
    IntegrableOn (fun x => ∑ k, (s k).extra L x) Q ∧
    (∫ x in Q, ∑ k, (s k).extra L x) ≤ L * η := by
  have hi := fun k (_ : k ∈ (Finset.univ:Finset (Cx n))) => ((s k).int (block_vd _) L).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  simp_rw [fun k => ((s k).int (block_vd _) L).2,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hm hL

theorem owner {d : Cu} (hd : d ∈ lev N) (hn : n ≤ N) :
    ∃ k : Cx n, d ∈ desc (block k) N := by
  obtain ⟨e,hv⟩ := mem_lev.1 hd
  obtain ⟨p,hp,hx⟩ := desc_cover vd_q0 (Nat.zero_le n) (dy_subzero hv (corner_mem d))
  obtain ⟨hpl,-⟩ := mem_desc.1 hp
  obtain ⟨k,rfl⟩ := block_surj (mem_lev.2 hpl)
  exact ⟨k,mem_desc.2 ⟨⟨e,hv⟩,K.dy_sub (hpl.1.trans_le (hn.trans e.ge)) (corner_mem d) hx⟩⟩

#print axioms combine
#print axioms keep_normal
#print axioms sum_extra
#print axioms owner
end FH.QG.SH.VF
