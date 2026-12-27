/-
Swap parity in a nonzero matrix entry. This is different from fermion
parity, which is even on all four successful letters.
-/
import FH.Marks_Spn
import FH.R6_Re
import FH.PE_Ltr
open MeasureTheory FH.C FH.PA FH.HI FH.AR
open FH.PB (MkB)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

open Matrix FH.P
variable {s : FHG.Shape}
def swapBit (b : SBas D) (l : b.Λ) : ZMod 2 := if b.od l then 1 else 0

theorem successful (b : SBas D) (α : Letter) : swapBit b (b.lab α) = α.par := by
  obtain ⟨p,hp⟩ : ∃ p, b.u (b.lab α) p ≠ 0 := by
    by_contra! h
    have he := b.ortho (b.lab α) (b.lab α)
    simp [h] at he
  have hr := b.real (b.lab α) p
  have ha : (if α = .s then (b.u (b.lab α) p).re = 0
      else (b.u (b.lab α) p).im = 0) := by
    cases α <;> simp [b.he,b.hd,b.hc,b.hs]
  unfold swapBit
  cases α <;> split_ifs at ha hr ⊢ <;> first | rfl | exact (hp (Complex.ext (by simp_all) (by simp_all))).elim

theorem sign_add (a b : ZMod 2) : sg (a+b) = sg a * sg b := by
  have cc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases cc a with rfl|rfl <;> rcases cc b with rfl|rfl <;>
    simp [sg,show (1:ZMod 2)+1=0 by decide]

theorem sign_inj : Function.Injective sg := by
  intro a b he
  have cc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases cc a with rfl|rfl <;> rcases cc b with rfl|rfl <;> norm_num [sg] at *

theorem parity_sign (b : SBas D) (α : s.V → b.Λ) :
    sg (∑ x, swapBit b (α x)) = sg' b α := by
  unfold sg'
  induction (Finset.univ : Finset s.V) using Finset.induction_on with
  | empty => simp [sg]
  | insert x S hx ih =>
    rw [Finset.sum_insert hx,sign_add,ih,Finset.prod_insert hx]
    unfold swapBit
    split_ifs <;> simp [sg]

theorem nonzero_swap (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s)
    {β α : s.V → b.Λ} (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    ∑ x, swapBit b (β x) = ∑ x, swapBit b (α x) := by
  set A := l.mat D ε hor
  have h : RS A := mat_r hD ε hor l
  have c : star (sit b s A β α) = sg' b β * sg' b α * sit b s A β α := by
    rw [sit_ap,star_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have r : star (A p q) = A p q := h.re p q
    rw [star_mul',star_mul',star_star,r,star_mul',star_mul',Ks_star,Ks_star,wv_star,wv_star]
    linear_combination (-(PA.Ks s p * wv b β p * A p q * PA.Ks s q * wv b α q * sg' b α)) * sg_sq b β
  rw [sit_re b h] at c
  have he : sg' b β * sg' b α = 1 := mul_right_cancel₀ hn (c.symm.trans (one_mul _).symm)
  apply sign_inj
  rw [parity_sign,parity_sign]
  calc
    _ = sg' b β * (sg' b α * sg' b α) := by rw [sg_sq,mul_one]
    _ = _ := by rw [← mul_assoc,he,one_mul]
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.successful
#print axioms FH.RiskH.Wire.nonzero_swap

