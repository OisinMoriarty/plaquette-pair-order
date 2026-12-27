/-
  Macrocell selection and assembly of a globally admissible corrected field.
-/
import FH.SH_VSum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {q : V → ℝ} {c C M A B τ η : ℝ} {J Y : V → V} {l : FluxSys_D} {n N : ℕ}

theorem assemble (h : FHE.E1 q c C) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    (hj : L2v Q J) (hn : IsNormal J l) (hy : ∀ x, 4*nE (Y x) ≤ M) (hN : n ≤ N)
    (v : Cx n → V) (e : Cx n → ℝ) (he : (∑ k, e k) ≤ η)
    (hr : ∀ k, 0 ≤ e k ∧ Room c C M (e k) (block k) N)
    (D : V → ℝ) (hi : IntegrableOn D Q)
    (hd : ∀ k x, x ∈ dyCube (block k) →
      budget q A B (M/c) τ (J x) (v k) (Y x) ≤ D x) :
    Prepared l q (radius c C M) A B ((∫ x in Q, D x) + expense B c C M * η) := by
  choose s hm ho using fun k => build_stage h ha hb ht J Y hy (v k) (hr k).1 (hr k).2
  let L := expense B c C M
  have hl : 0 ≤ L := loss_nn hb _ _ _
  obtain ⟨hz,hz'⟩ := combine Finset.univ (fun k => (s k).Z)
    (fun k => (s k).sq) (fun k => (s k).weak (block_vd _))
  obtain ⟨hs,hs'⟩ := sum_extra s hl ((Finset.sum_le_sum (fun k _ => hm k)).trans he)
  refine ⟨fun x => J x + ∑ k, (s k).Z x, fun x => D x + ∑ k, (s k).extra L x,
    N, hj.add hz,keep_normal hj hn hz hz',hi.add hs,?_,?_⟩
  · rw [integral_add hi hs]
    exact add_le_add le_rfl hs'
  intro d h'
  obtain ⟨k,hk⟩ := owner h' hN
  have sub := (K.mem_desc.1 hk).2
  refine (ho k d hk).mono (fun x hx => ?_) (fun x hx => ?_)
  · exact congrArg (J x + ·) (stage_at s (sub hx) L).1
  · exact add_le_add (hd k x (sub hx)) (stage_at s (sub hx) L).2.ge

theorem Prepared.mono {R S : ℝ} (h : Prepared l q M A B R) (hr : R ≤ S) :
    Prepared l q M A B S := by
  obtain ⟨U,D,j,hU,hn,hi,hc,ho⟩ := h
  exact ⟨U,D,j,hU,hn,hi,hc.trans hr,ho⟩

#print axioms assemble
#print axioms Prepared.mono
end FH.QG.SH.VF
