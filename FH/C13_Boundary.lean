/-
A finite strip contains every legal half-action and every cap. Its size depends only on the surface area.
-/
import FH.C13_Exterior
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

def pad (j : ℤ) := Finset.Icc (j-8) (j+8)

def block (z : Cell) := (pad z.1.1 ×ˢ pad z.1.2) ×ˢ pad z.2

def bd (Q : Box) := (bdC Q).biUnion block

theorem covered {z : Cell} (h : z ∈ bdC Q) : z ∈ bd Q := by
  exact Finset.mem_biUnion.mpr ⟨z,h,by simp [block,pad]⟩

theorem bd_size (Q : Box) : (bd Q).card ≤ 4913*(bdC Q).card := by
  have one : ∀ j, (pad j).card = 17 := fun j => by rw [pad,Int.card_Icc];omega
  refine Finset.card_biUnion_le.trans ?_
  simp only [block,Finset.card_product,one,Finset.sum_const,smul_eq_mul]
  ring_nf
  exact le_rfl

theorem bd_cost (h : Q.IsCube) (hl : 128 ≤ Q.s) : ((bd Q).card:ℝ) ≤ 240000*Q.s^2 := by
  have e : |(Q.L1:ℝ)-Q.s| ≤ 128 := h.2.2.1.trans (by norm_num [b₀])
  have a : (Q.L1:ℝ) ≤ 2*Q.s := by linarith [(abs_le.mp e).2]
  have g : 0 ≤ Q.s := by linarith
  have p : 1 ≤ Q.len := by rw [h.2.2.2];linarith
  have u := bdC_card p
  rw [FH.B.bArea,h.2.2.2,←h.2.1] at u
  have r : ((bdC Q).card:ℝ) ≤ 48*Q.s^2 := by
    nlinarith only [u,mul_le_mul a a (Nat.cast_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right a g]
  have m : ((bd Q).card:ℝ) ≤ 4913*(bdC Q).card := by exact_mod_cast bd_size Q
  linarith [sq_nonneg Q.s]

theorem near_spatial {t : ℝ} (hx : x ∈ Q.sites) (ht : Q.t0 < t ∧ t < Q.t1)
    (s : x.1 ≤ Q.x1 + 8 ∨ Q.x1 + Q.L1 - 1 ≤ x.1 + 8 ∨
      x.2 ≤ Q.x2 + 8 ∨ Q.x2 + Q.L2 - 1 ≤ x.2 + 8) :
    (x,⌊t⌋) ∈ bd Q := by
  have a := show (⌊t⌋ : ℤ) ∈ Finset.Icc ⌊Q.t0⌋ ⌊Q.t1⌋ from
    Finset.mem_Icc.mpr ⟨Int.floor_mono ht.1.le,Int.floor_mono ht.2.le⟩
  have eq : ∀ y : Site, y ∈ ring Q → x.1 ∈ pad y.1 → x.2 ∈ pad y.2 → (x,⌊t⌋) ∈ bd Q := by
    intro y hy p q
    refine Finset.mem_biUnion.mpr ⟨(y,⌊t⌋),Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hy,a⟩),?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨p,q⟩,by simp [pad]⟩
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hx
  rcases s with s|s|s|s
  · apply eq (Q.x1,x.2) <;> simp [ring,Box.sites,pad] <;> omega
  · apply eq (Q.x1 + Q.L1 - 1,x.2) <;> simp [ring,Box.sites,pad] <;> omega
  · apply eq (x.1,Q.x2) <;> simp [ring,Box.sites,pad] <;> omega
  apply eq (x.1,Q.x2 + Q.L2 - 1) <;> simp [ring,Box.sites,pad] <;> omega

#print axioms bd_cost
#print axioms near_spatial
end FH.C13
