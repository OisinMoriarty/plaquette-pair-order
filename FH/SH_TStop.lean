/-
  Telescoping down to the stopping depth, including the final rim terms exactly once.
-/
import FH.SH_TMask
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

namespace Patch
variable (H : Patch) {d : Depth}

theorem decompose (hl : Local μ S F P (2^H.m) H.a H.b)
    {fl : FreeList} (hf : μ.live fl) {p : Pos} (hp : p ∈ S) (hd : d fl p ≤ H.m) :
    H.raw F fl p = H.edge F P d fl p + H.center F d fl p := by
  let n := d fl p
  let z := fun k : ℕ => sm (2^k) H.a H.b F.nx fl p
  have sub : Finset.range (n+1) ⊆ Finset.range (H.m+1) :=
    Finset.range_mono (Nat.succ_le_succ hd)
  have ea : H.edge F P d fl p = ∑ k ∈ Finset.range (n+1), H.part F P d k fl p := by
    simp only [edge,Finset.sum_apply]
    refine (Finset.sum_subset sub ?_).symm
    intro k _ hk
    have hx : d fl p < k := by simp only [Finset.mem_range,not_lt] at hk;exact hk
    simp [part,mask,before,last,not_lt.mpr hx.le,hx.ne']
  have eb (k : ℕ) (hk : k ∈ Finset.range n) :
      H.part F P d k fl p = z k - z (k+1) := by
    have h₁ : k < d fl p := Finset.mem_range.mp hk
    have h₂ : 2^k ≤ 2^H.m := Nat.pow_le_pow_right (by decide) (h₁.le.trans hd)
    simp only [part,mask,before,last,Pi.add_apply,h₁,if_true,h₁.ne,if_false,add_zero,z,
      pow_succ', (hl.down h₂).change_eq (by positivity) hf hp]
  have ec : z n = H.part F P d n fl p + H.center F d fl p := by
    have h₂ : 2^n ≤ 2^H.m := Nat.pow_le_pow_right (by decide) hd
    simp [part,mask,before,last,center,raw,z,n,(hl.down h₂).finish_eq (by positivity) hf hp]
  have ed : z 0 = H.raw F fl p := by simp [z,sm_one,raw]
  rw [ea,Finset.sum_range_succ,Finset.sum_congr rfl eb,Finset.sum_range_sub' z,ed]
  linarith only [ec]

def Scales (μ : Mean) (S : Finset Pos) (F : Field) (P e : Sheet)
    (k : ℕ) (α C M : ℝ) (d : Depth) : Prop :=
  Scale μ S (mask (before d k) e) F P (2^k) H.r α C M ∧
  Scale μ S (mask (last d k) e) F P (2^k) H.r α C M

theorem part_bill (h : H.Scales μ S F P e k α C M d) :
    Bill μ S e (H.part F P d k) (18*α/(2:ℝ)^k)
      (18*C/(2:ℝ)^k + 3*((2:ℝ)^k*H.r^2*M)) := by
  have h₀ := h.1.fee
  have h₁ := (h.1.change_bill H.left H.right).bill.masked (by positivity)
  have h₂ := (h.2.finish_bill H.left H.right).bill.masked (by positivity)
  push_cast at h₁ h₂
  exact (h₁.add h₂).bound (le_of_eq (by ring)) (le_of_eq (by ring))

end Patch

#print axioms Patch.decompose
#print axioms Patch.part_bill
end FH.QG.SH.MF.Tr
