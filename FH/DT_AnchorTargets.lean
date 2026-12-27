/-
Within one color class, the chosen subpatches are disjoint as sets of site and sample-index pairs.
-/
import FH.DT_AnchorMesh
import FH.DT_Flags
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Anchor
open Classical Net Oct Exam Inspect Squares
variable {m L i j k n a b : ℕ} [NeZero m] [NeZero L] {p : Pad} {t s : ℝ}
variable {x y : ZMod m} {u v : Spot} {h : THist} {c : Hues i} {P : Params}
variable {g : flatRoots m L i c → Bool} {z z' : Grid m L} {τ : ℝ}


def target (i : ℕ) (z : Grid m L) : Finset Spot :=
  heart i z.1.1 ×ˢ (heart i z.1.2 ×ˢ {z.2.val})

theorem on_target : u ∈ target i z ↔
    u.1 ∈ heart i z.1.1 ∧ u.2.1 ∈ heart i z.1.2 ∧ u.2.2 = z.2.val := by
  simp only [target,Finset.mem_product,Finset.mem_singleton]

theorem targets_apart (r : 3 ≤ i) (h : z ∈ flatRoots m L i c)
    (k : z' ∈ flatRoots m L i c) (ne : z ≠ z') :
    Disjoint (target i z) (target i z') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  obtain ⟨a,b,d⟩ := on_target.1 hq
  obtain ⟨a',b',d'⟩ := on_target.1 hq'
  have he := ZMod.val_injective L (d.symm.trans d')
  rcases separated2 h k he ne with f|f
  · exact disjoint r f a a'
  exact disjoint r f b b'

def chosen (g : flatRoots m L i c → Bool) := Finset.univ.filter (fun z => g z = true)

def allTargets (g : flatRoots m L i c → Bool) :=
  (chosen g).biUnion fun z => target i z.1

theorem count (r : 3 ≤ i) (g : flatRoots m L i c → Bool) :
    ((allTargets g).card:ℝ) = ((size i:ℝ)^2) * tally g := by
  have p : (↑(chosen g) : Set (flatRoots m L i c)).PairwiseDisjoint
      (fun z => target i z.1) :=
    fun x _ y _ ne => targets_apart r x.2 y.2 (fun e => ne (Subtype.ext e))
  have h : ((chosen g).card:ℝ) = tally g := by
    simp [chosen,tally]
  rw [allTargets, Finset.card_biUnion p]
  simp only [target,Finset.card_product,Finset.card_singleton,card_heart,mul_one]
  rw [Finset.sum_const,smul_eq_mul,Nat.cast_mul,h,Nat.cast_mul,sq,mul_comm]

def span (p : Pad) (K : Finset ℕ) :=
  Finset.Ico p.X (p.X+p.side) ×ˢ (Finset.Ico p.Y (p.Y+p.side) ×ˢ K)

theorem inside : u ∈ span p (Finset.range L) ↔
    p.X ≤ u.1 ∧ u.1 < p.X+p.side ∧ p.Y ≤ u.2.1 ∧ u.2.1 < p.Y+p.side ∧ u.2.2 < L := by
  simp only [span,Finset.mem_product,Finset.mem_Ico,Finset.mem_range,and_assoc]

theorem volume (p : Pad) (K : Finset ℕ) : ((span p K).card:ℝ) = p.box.s^2*K.card := by
  simp [span,Nat.card_Ico,Pad.width,sq,mul_assoc]

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.count

