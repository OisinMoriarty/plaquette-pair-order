/-
The coupled stage induction. The reference family may have zero-mass
index fibres. No identification of its normalized drawing laws with
those of the source family is required.
-/
import FH.Axis_Cluster
import FH.Axis_Flags
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}


def Family.next (f : Family F H) (u : Energy U V) (m : Mass F) (n : Mass H)
    (hw : White M) (t : Fresh M g R) (W j : ℕ) (c₀ δ : ℝ) :
    Family (newFam U F R W j c₀ δ) (newFam V H R W j c₀ δ) where
  e := Function.Embedding.sumMap (f.clusters R W)
    (Function.Embedding.sumMap (f.large W)
      (Function.Embedding.prodMap (Function.Embedding.refl (Fin 3)) (f.small W)))
  pair := by
    rintro (c|a|⟨i,a⟩)
    · exact f.one m u hw c₀ c
    · exact f.pair a.1
    · dsimp only [newFam,Function.Embedding.sumMap,Function.Embedding.prodMap,
        Function.Embedding.refl,Function.Embedding.coeFn_mk,Sum.map_inr,Prod.map,id]
      split_ifs
      · exact (f.pair a.1).failed (m _) R W
      · exact (f.pair a.1).real f m u hw t (m _) W j δ
      · exact (f.pair a.1).dummy f m u hw (m _) R W j c₀ δ
  tail := by
    rintro (c|a|⟨i,a⟩) ho
    · refine f.other n V c₀ c ?_
      rintro ⟨k,rfl⟩
      exact ho ⟨.inl k,rfl⟩
    · have hn : a ∉ Set.range (f.large W) := by
        rintro ⟨k,rfl⟩
        exact ho ⟨.inr (.inl k),rfl⟩
      exact f.tail a.1 (sub_off f.e (fun k => not_congr ((f.pair k).elig W)) hn)
    · have hn : a ∉ Set.range (f.small W) := by
        rintro ⟨k,rfl⟩
        exact ho ⟨.inr (.inr (i,k)),rfl⟩
      have ha := f.tail a.1 (sub_off f.e (fun k => (f.pair k).elig W) hn)
      dsimp only [newFam]
      split_ifs
      · exact ha.failed R W
      · exact ha.real V H R W j δ
      · exact ha.dummy V H R W j c₀ δ

structure Pairing (F : Fam M g) (H : Fam (zero M) g) (c : Cst) (R₀ : ℝ) (j : ℕ) where
  mass : Mass (stage c R₀ F j).2
  mass' : Mass (stage c R₀ H j).2
  energy : Energy (stage c R₀ F j).1 (stage c R₀ H j).1
  family : Family (stage c R₀ F j).2 (stage c R₀ H j).2

def iterate (f : Family F H) (m : Mass F) (n : Mass H) (hw : White M)
    (t : ∀ R, Fresh M g R) (c : Cst) (R₀ : ℝ) : ∀ j, Pairing F H c R₀ j
  | 0 => ⟨m,n,empty M,f⟩
  | j+1 =>
    let p := iterate f m n hw t c R₀ j
    let R := c.Rj R₀ j
    let W := 2 ^ j
    let δ := c.eps R₀ j
    ⟨p.mass.next (t R) _ W j c.c₀ δ,
      p.mass'.next (t R) _ W j c.c₀ δ,
      p.energy.add (increment p.family p.mass p.energy hw R W j),
      p.family.next p.energy p.mass p.mass' hw (t R) W j c.c₀ δ⟩
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.iterate
