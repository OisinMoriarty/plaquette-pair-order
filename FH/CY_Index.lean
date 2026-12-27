/-
Matched particles induce a bijection of ordered clusters preserving every footprint and true flag.
-/
import FH.CY_DummyResidual
import FH.CY_TrueResidual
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

variable {u : Pass D g δ B R c₀ ε W j y U V F F'}
  {θ : L.Θ} {θ' : L'.Θ}

variable (f : PairF D δ y F F')

def PairF.part (W : ℕ) : Particle F W ≃ Particle F' W :=
  Equiv.sumCongr f.e (f.el W)

theorem PairF.part_label (p : Particle F W) :
    Pair D δ y true p.lab (f.part W p).lab ∧ p.tru = (f.part W p).tru := by
  rcases p with a|a
  · exact ⟨f.lab a,rfl⟩
  exact ⟨f.lab a.1,rfl⟩

def PairF.lists (W : ℕ) :
    (Σ n : ℕ, Fin n → Particle F W) ≃ (Σ n : ℕ, Fin n → Particle F' W) :=
  Equiv.sigmaCongrRight fun _ => Equiv.arrowCongr (Equiv.refl _) (f.part W)

def PairF.idx (R : ℝ) (W : ℕ) : CIx F R W ≃ CIx F' R W := by
  refine (f.lists W).subtypeEquiv ?_
  rintro ⟨n,p⟩
  have b : ∀ i, tS R W (f.part W (p i)).lab = tS R W (p i).lab :=
    fun i => (f.part_label (p i)).1.tS.symm
  have a : ∀ i, (f.part W (p i)).lab.S = (p i).lab.S :=
    fun i => (f.part_label (p i)).1.S.symm
  have c : ∀ i, (f.part W (p i)).tru = (p i).tru :=
    fun i => (f.part_label (p i)).2.symm
  dsimp only [PairF.lists,Equiv.sigmaCongrRight_apply,Equiv.arrowCongr_apply,Equiv.refl_symm,
    Function.comp_apply,Equiv.refl_apply]
  simp_rw [b,a,c]

def PairF.newIndex (R : ℝ) (W : ℕ) (j : ℕ) (c₀ ε : ℝ) (U V : Pot M) :
    (newFam U F R W j c₀ ε).ι ≃ (newFam V F' R W j c₀ ε).ι :=
  Equiv.sumCongr (f.idx R W)
    (Equiv.sumCongr (f.e.subtypeEquiv (fun a => not_congr (f.lab a).elig))
      (Equiv.prodCongr (Equiv.refl _) (f.el W)))

#print axioms PairF.newIndex
end FH.CY
