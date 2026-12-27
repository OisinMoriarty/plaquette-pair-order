/- Lattice translates near an edge of a face tile occupy four thin bands. -/
import FH.P12_Face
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

def pad (z : Pos) (L a b : ℕ) :=
  grid (z.1-L,z.2.1-L-a,z.2.2-L-b) (2*L+1) (2*L+1+a) (2*L+1+b)

def bands (z : Pos) (L a b : ℕ) :=
  pad z L 0 b ∪ pad (z-a•Y) L 0 b ∪ pad z L a 0 ∪ pad (z-b•Z) L a 0

theorem pad_mem :
    p ∈ pad z L a b ↔ |p.1-z.1| ≤ L ∧
      (p.2.1 : ℤ) ≤ z.2.1+L ∧ z.2.1-L ≤ p.2.1+a ∧
      (p.2.2 : ℤ) ≤ z.2.2+L ∧ z.2.2-L ≤ p.2.2+b := by
  rw [pad,grid_mem,abs_le];dsimp only;omega

def fee (L : ℕ) : ℝ := 4*(2*(L:ℝ)+1)^2*(2*(L:ℝ)+2)

theorem bands_card (z : Pos) (L : ℕ) (R : Patch) :
    ((bands z L R.a R.b).card:ℝ) ≤ fee L*R.r := by
  have h (s t : Finset Pos) : ((s ∪ t).card:ℝ) ≤ s.card + (t.card:ℝ) := by
    exact_mod_cast Finset.card_union_le s t
  unfold bands
  refine (h _ _).trans ?_
  refine (add_le_add (h _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (h _ _) le_rfl) le_rfl).trans ?_
  simp only [pad,grid_card,Nat.cast_mul,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  have h₀ : 0 ≤ (2*(L:ℝ)+1)^2 := sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left R.left h₀
  have h₂ := mul_le_mul_of_nonneg_left R.right h₀
  have h₃ := mul_le_mul_of_nonneg_left R.one
    (show 0 ≤ (2*(L:ℝ)+1)^3 by positivity)
  unfold fee
  linarith only [h₁,h₂,h₃]

#print axioms bands_card
end FH.QG.SH.MF.Tr.R12
