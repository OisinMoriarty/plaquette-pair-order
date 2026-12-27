/-
All ordered clusters satisfy the relative comparison, uniformly in their lengths and numbers of flags.
-/
import FH.CY_Disjoint
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n}
  {V₁ : PairP D δ y U V}

variable (u : Pass D g δ B R c₀ ε W j y U V F F')
include u

set_option maxHeartbeats 1100000 in
theorem Pass.cluster (c : CIx F R W) :
    Pair D (fee B δ 16) y true (C.cluster U F R W c₀ c)
      (C.cluster V F' R W c₀ (u.fam.idx R W c)) := by
  obtain ⟨⟨n,p⟩,_,_,hdj⟩ := c
  let P := fun i => (p i).asLabel U F R W c₀
  let P' := fun i => u.right (p i)
  have l := fun i => u.paired (p i)
  choose r k h1 h2 h3 using fun i => (l i).tight (u.both _).1 (u.both _).2
  have S : (Finset.univ.biUnion fun i => tS R W (p i).lab) =
      Finset.univ.biUnion (fun i => tS R W (u.fam.part W (p i)).lab) :=
    Finset.biUnion_congr rfl fun i _ => (u.fam.part_label (p i)).1.tS
  have m : (∑ i, (P i).m) = ∑ i, (P' i).m := Finset.sum_congr rfl fun i _ => (l i).m
  have A : (n.factorial:ℝ)⁻¹ * ∏ i, (P i).A = (n.factorial:ℝ)⁻¹ * ∏ i, (P' i).A :=
    congrArg ((n.factorial:ℝ)⁻¹ * ·) (Finset.prod_congr rfl fun i _ => (l i).A)
  have A0 : 0 ≤ (n.factorial:ℝ)⁻¹ * ∏ i, (P i).A :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (l i).A0)
  refine ⟨S,m,A,A0,_,Equiv.sigmaCongrRight k,TrC.pi h1,?_,?_⟩
  · exact ⟨fun ⟨i,k⟩ => (h2 i).x k,fun ⟨i,k⟩ => (h2 i).r k,fun ⟨i,k⟩ => (h2 i).n k⟩
  intro θ θ' v
  refine ⟨?_,?_⟩
  · change (Finset.univ.biUnion fun i => (P i).marks (θ i)) =
      (Finset.univ.biUnion fun i => (P' i).marks (θ' i))
    exact Finset.biUnion_congr rfl fun i _ => (h3 i _ _ (v i)).1
  intro s s' z ω G d a
  have sub : ∀ i, (P i).S ⊆ Finset.univ.biUnion fun i => tS R W (p i).lab := fun i =>
    (u.arm (p i)).trans (Finset.subset_biUnion_of_mem (fun i => tS R W (p i).lab) (Finset.mem_univ i))
  have q := fun i => (h3 i _ _ (v i)).2 (fun k => s ⟨i,k⟩) (fun k => s' ⟨i,k⟩)
    (fun k => z ⟨i,k⟩) ω G (D.sub (sub i) d) (u.branch p hdj θ (a rfl) i)
  exact change_factorial (m:=fun i => (P i).m) (A:=fun i => (P i).A)
    (f:=fun i => (P i).f ω G (θ i) (fun k => s ⟨i,k⟩) y)
    (h:=fun i => (P' i).f ω G (θ' i) (fun k => s' ⟨i,k⟩) y)
    (fun i => (q i).1) (fun i => (q i).2.1) (fun i => (q i).2.2)

#print axioms Pass.cluster
end FH.CY
