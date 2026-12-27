/-
  At each dyadic step every strip has two short sides. Only the final central prism is left as a long tangential rectangle.
-/
import FH.SH_TRims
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

namespace Scale
variable (h : Scale μ S e F P n r α C M)
include h

theorem prism_bill (hu : n ≤ u) (hu' : u ≤ 2*n) (hv : n ≤ v) (hv' : v ≤ 2*n)
    (ha : a ≤ r) (hb : b ≤ r) (hw : a ≤ 2*n ∨ b ≤ 2*n) :
    Uniform μ S e (prism F P n u v a b) (5*α/n) (5*C/n + n*r^2*M) := by
  have h₁ := h.depth.trans_le hu
  have h₂ := h.depth.trans_le hv
  have t := (((h.end_x h₁ h₂ ha hb hw).add (h.side_y hu hu' h₂ a hb)).add
    (h.side_z h₁ hv hv' ha b)).sub (h.marks h₁ h₂ ha hb)
  exact t.bound (by exact le_of_eq (by ring)) (by exact le_of_eq (by ring))

theorem change_bill (ha : a ≤ r) (hb : b ≤ r) :
    Uniform μ S e (change F P n a b) (10*α/n) (10*C/n + 2*(n*r^2*M)) := by
  have hn : (n:ℝ) ≤ r := by linarith [h.width,Nat.cast_nonneg (α:=ℝ) n]
  have ht : n ≤ 2*n := by omega
  have t₁ := h.prism_bill le_rfl ht le_rfl ht hn hb (Or.inl ht)
  have t₂ := h.prism_bill ht le_rfl le_rfl ht ha hn (Or.inr ht)
  have half : (0:ℝ) ≤ 1/2 := by norm_num
  have t := ((t₁.sub (t₁.tr (a•Y))).mul half).add ((t₂.sub (t₂.tr (b•Z))).mul half)
  exact t.bound (le_of_eq (by ring)) (le_of_eq (by ring))

theorem finish_bill (ha : a ≤ r) (hb : b ≤ r) :
    Uniform μ S e (finish F P n a b) (8*α/n) (8*C/n + n*r^2*M) := by
  have t₁ := h.rim_y hb
  have t₂ := h.rim_z ha
  have ht : n ≤ 2*n := by omega
  have t := (((((t₁.tr (a•Y)).sub t₁).add ((t₂.tr (b•Z)).sub t₂)).add
    (h.side_y le_rfl ht h.depth a hb)).add (h.side_z h.depth le_rfl ht ha b)).sub
      (h.marks h.depth h.depth ha hb)
  exact t.bound (le_of_eq (by ring)) (le_of_eq (by ring))

end Scale

#print axioms Scale.change_bill
#print axioms Scale.finish_bill
end FH.QG.SH.MF.Tr
