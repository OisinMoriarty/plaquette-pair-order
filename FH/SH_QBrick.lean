/-
  Integer lattice boxes in physical coordinates. The half-open region is the union of exactly its indexed unit cells.
-/
import FH.SH_TFree
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

def brick (p : Pos) (d a b : ℕ) (hb : 0 < b) : Box :=
  ⟨p.1,p.2.1,d,a,p.2.2,b,1,⟨(0,0),false,false,false⟩,by positivity⟩

def grid (p : Pos) (d a b : ℕ) :=
  Finset.Ico p.1 (p.1+d) ×ˢ
    (Finset.Ico p.2.1 (p.2.1+a) ×ˢ Finset.Ico p.2.2 (p.2.2+b))

def slot (z : V3) : Pos := ((project z).1,(project z).2,⌊z.2.2⌋)

theorem brick_mem {p : Pos} {hb : 0 < b} {v : V3} :
    v ∈ region (brick p d a b hb) ↔ slot v ∈ grid p d a b := by
  rw [region_iff]
  simp only [brick,grid,slot,Box.sites,Box.t1,Finset.mem_product,Finset.mem_Ico,
    Int.le_floor,Int.floor_lt,Int.cast_add,Int.cast_natCast]
  tauto

theorem grid_mem {p q : Pos} :
    q ∈ grid p d a b ↔ p.1 ≤ q.1 ∧ q.1 < p.1+d ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 < p.2.1+a ∧
      p.2.2 ≤ q.2.2 ∧ q.2.2 < p.2.2+b := by
  simp only [grid,Finset.mem_product,Finset.mem_Ico];tauto

theorem grid_card (p : Pos) (d a b : ℕ) : (grid p d a b).card = d*a*b := by
  simp only [grid,Finset.card_product,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,mul_assoc]

theorem brick_small (p : Pos) (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n) :
    (brick p d a b hb).vol ≤ 8*(n:ℝ)^3 := by
  have h : d*a*b ≤ (2*n)*(2*n)*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul hd ha) hu
  simp only [brick,Box.vol]
  rw [show 8*(n:ℝ)^3 = (2*n)*(2*n)*(2*n) by ring]
  exact_mod_cast h

theorem brick_wide (p : Pos) (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n)
    (ht : 0 ≤ t) (hw : t ≤ 256*n) :
    wide (brick p d a b hb) t ^ 2 ≤ (262*(n:ℝ))^2 := by
  simp only [wide,brick]
  have h₁ : (d:ℝ) ≤ 2*n := by exact_mod_cast hd
  have h₂ : (a:ℝ) ≤ 2*n := by exact_mod_cast ha
  have h₃ : (b:ℝ) ≤ 2*n := by exact_mod_cast hu
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

#print axioms brick_mem
#print axioms brick_wide
end FH.QG.SH.MF.Tr
