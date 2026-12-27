/-
True branches of an ordered cluster see precisely their own markers, even in the presence of dummy branches.
-/
import FH.CY_Particle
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

theorem Pass.arm (p : Particle F W) : (p.asLabel U F R W c₀).S ⊆ tS R W p.lab := by
  rcases p with a|a
  · change (F.lab a).S ⊆ tS R W (F.lab a)
    unfold tS
    split
    next e => exact (u.eligible a e).in32
    exact Finset.Subset.refl _
  change M.B (F.lab a.val).anchor (32*R) ⊆ tS R W (F.lab a.val)
  rw [tS,if_pos a.2]

theorem Pass.narrow (p : Particle F W) (t : p.tru = true) :
    (p.asLabel U F R W c₀).S = p.lab.S ∧
      ∀ θ, ∀ z ∈ (p.asLabel U F R W c₀).marks θ, M.mcell z ∈ p.lab.S := by
  rcases p with a|a
  · exact ⟨rfl,(u.side.lab a).inside⟩
  contradiction

theorem Pass.mark (p : Particle F W) (θ : (p.asLabel U F R W c₀).Θ₀) (z : M.Mk)
    (hz : z ∈ (p.asLabel U F R W c₀).marks θ) : p.tru = true ∧ M.mcell z ∈ p.lab.S := by
  rcases p with a|a
  · exact ⟨rfl,(u.side.lab a).inside θ z hz⟩
  exact (Finset.notMem_empty z hz).elim

theorem Pass.branch (p : Fin n → Particle F W)
    (h : ∀ i j, i ≠ j → (p i).tru = true → (p j).tru = true → Disjoint (p i).lab.S (p j).lab.S)
    (θ : ∀ i, ((p i).asLabel U F R W c₀).Θ₀)
    (k : Only (M:=M) (Finset.univ.biUnion fun i => tS R W (p i).lab) G
      (Finset.univ.biUnion fun i => ((p i).asLabel U F R W c₀).marks (θ i)))
    (i : Fin n) (t : (p i).tru = true) :
    Only (M:=M) ((p i).asLabel U F R W c₀).S G (((p i).asLabel U F R W c₀).marks (θ i)) := by
  have sub := (u.arm (p i)).trans (Finset.subset_biUnion_of_mem
    (fun i => tS R W (p i).lab) (Finset.mem_univ i))
  unfold Only at k ⊢
  ext z
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨l,_,e⟩ := Finset.mem_biUnion.mp (k ▸ Finset.mem_filter.mpr ⟨a,sub b⟩)
    rcases eq_or_ne i l with rfl|r
    · exact e
    obtain ⟨v,s⟩ := u.mark (p l) (θ l) _ e
    rw [(u.narrow _ t).1] at b
    exact (Finset.disjoint_left.mp (h _ _ r t v) b s).elim
  intro e
  refine ⟨?_,by rw [(u.narrow _ t).1];exact (u.narrow _ t).2 _ _ e⟩
  have h0 : z ∈ Finset.univ.biUnion (fun i => ((p i).asLabel U F R W c₀).marks (θ i)) :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,e⟩
  rw [←k] at h0
  exact (Finset.mem_filter.mp h0).1

#print axioms Pass.branch
end FH.CY
