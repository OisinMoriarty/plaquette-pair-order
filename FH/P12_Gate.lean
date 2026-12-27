/- All observations of one short edge have the same footprint away from the paid bands. -/
import FH.P12_Border
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}

def Gate (p : Pos) (a b : ℕ) (s t : ℝ) (y w : ℝ) : Prop :=
  p.2.1 ≤ y ∧ y < p.2.1+a ∧ p.2.2+s ≤ w ∧ w < p.2.2+b+t

def Close (z : Pos) (L : ℕ) (y w : ℝ) : Prop :=
  |y-z.2.1| + 2 ≤ L ∧ |w-z.2.2| + 2 ≤ L

theorem border_case (h : |p.1-z.1| ≤ L) (ha : p.2.1 ≤ z.2.1+L)
    (hb : z.2.1-L ≤ p.2.1+a) (hc : p.2.2 ≤ z.2.2+L)
    (hd : z.2.2-L ≤ p.2.2+b)
    (hx : z.2.1-L ≤ p.2.1 ∨ p.2.1+a ≤ z.2.1+L ∨ z.2.2-L ≤ p.2.2 ∨
      p.2.2+b ≤ z.2.2+L) :
    p ∈ bands z L a b := by
  simp [bands,pad_mem,Y,Z]
  rw [abs_le] at h
  simp only [abs_le]
  omega

theorem gate_of_not_mem {y w y' w' : ℝ}
    (h : |p.1-z.1| ≤ L) (hs : 0 ≤ s) (hs' : s ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hu : Close z L y w) (hv : Close z L y' w')
    (hm : p ∉ bands z L a b) (hf : Gate p a b s t y w) :
    Gate p a b s t y' w' := by
  simp only [Close,le_sub_iff_add_le.symm,abs_le] at hu hv
  rcases hf with ⟨h₁,h₂,h₃,h₄⟩
  by_contra hbad
  apply hm
  refine border_case h ?_ ?_ ?_ ?_ ?_
  · exact_mod_cast (show (p.2.1:ℝ) ≤ z.2.1+L by linarith)
  · exact_mod_cast (show (z.2.1:ℝ)-L ≤ p.2.1+a by linarith)
  · exact_mod_cast (show (p.2.2:ℝ) ≤ z.2.2+L by linarith)
  · exact_mod_cast (show (z.2.2:ℝ)-L ≤ p.2.2+b by linarith)
  · suffices (z.2.1:ℝ)-L ≤ p.2.1 ∨ (p.2.1:ℝ)+a ≤ z.2.1+L ∨
        (z.2.2:ℝ)-L ≤ p.2.2 ∨ (p.2.2:ℝ)+b ≤ z.2.2+L by exact_mod_cast this
    by_contra! hwall
    obtain ⟨u₁,u₂,u₃,u₄⟩ := hwall
    apply hbad
    unfold Gate
    repeat' apply And.intro
    all_goals linarith

#print axioms gate_of_not_mem
end FH.QG.SH.MF.Tr.R12
