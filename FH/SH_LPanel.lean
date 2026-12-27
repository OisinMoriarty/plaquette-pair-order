/-
  Finite trial family of all slab starts and permitted stopping depths. The reference volume can be larger than the slab.
-/
import FH.SH_LSlab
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

variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ}

namespace Thin

def cost (R : Patch) (k : ℕ) := (2:ℝ)^k*R.r^2

theorem cost_pos (R : Patch) (k : ℕ) : 0 < cost R k := by
  have := R.pos
  unfold cost;positivity

def panel (R : Patch) (hb : 0 < R.b) (o : Fin 3) (S : Finset Pos) : Board (Pos × ℕ) where
  I := S ×ˢ R.stages
  R := fun j => slab o j.1 j.2 R.a R.b hb
  V := fun j => cost R j.2
  pos := fun _ _ => cost_pos _ _
  vol := fun j _ => by
    rw [slab_vol,cost,sq,←mul_assoc]
    have := R.pos
    gcongr
    · exact R.left
    · exact R.right

theorem lift_list {T : Finset Pos} (hb : 0 < R.b) (d : Pos → ℕ)
    (hs : T ⊆ S) (hd : ∀ p ∈ T, d p ≤ R.m)
    (hv : (T:Set Pos).PairwiseDisjoint (fun p => region (slab o p (d p) R.a R.b hb))) :
    (panel R hb o S).valid (T.image (fun p => (p,d p))) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨hs hp,Finset.mem_range.mpr (Nat.lt_succ_of_le (hd p hp))⟩
  · intro z hz y hy hzy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact hv hp hq (fun e => hzy (by rw [e]))

def vessel (H : Observer) (R : Patch) (hb : 0 < R.b) (o : Fin 3)
    (fl : FreeList) (p : Pos) (k : ℕ) := H.J o (slab o p k R.a R.b hb) fl

def gainAt (H : Observer) (R : Patch) (hb : 0 < R.b) (o : Fin 3)
    (fl : FreeList) (p : Pos) (k : ℕ) := gain (cost R k) (vessel H R hb o fl p k)

theorem paid_gain {x z : ℝ} (hx : 0 ≤ x) (hV : 0 < V) (hz : V*x ≤ 4*|z|) :
    V * hfun x ≤ 16 * gain V z := by
  have hq : x ≤ 4*(|z|/V) := by
    rw [←mul_div_assoc,le_div_iff₀ hV,mul_comm];exact hz
  have hq' := pow_le_pow_left₀ hx hq 2
  have hy := div_nonneg (abs_nonneg z) hV.le
  rw [gain,← mul_assoc,mul_comm (16:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hV.le
  rw [hfun,hfun,abs_of_nonneg hx,abs_of_nonneg hy,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
  exact min_le_min (by linarith) (by linarith)

end Thin

#print axioms Thin.lift_list
#print axioms Thin.paid_gain
end FH.QG.SH.MF.Tr
