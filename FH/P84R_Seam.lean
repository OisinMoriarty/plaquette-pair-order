/-
Explicit seam price, uniform in the strip width. A common boundary
charge covers all crossing free moves.
-/
import FH.P84R_Board
import FH.SH_MFixedCut
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical HX.Cu HX.Sh BR QG.SH.MF
variable {L ℓ : ℕ} {c : Case}

def seam (τ : ℝ) := 144+38016*τ

namespace Board
variable (v : Board L ℓ)

def cs := Csite (axes L ℓ) (axes L ℓ) (axisZ v.origin.1 ℓ) (width L ℓ)
  (axisZ v.origin.2 ℓ) (width L ℓ) v.slab

theorem moves (t : ℝ) (f : FreeEvent) (a : v.slab.t0 < t) (b : t < v.slab.t1)
    (h : t ∉ cuts v.clock ℓ) (k : f.ok v.slab.sites)
    (w : Cr (pieces L ℓ) v.piece t f) : f ∈ evs v.cs :=
  Csite_ok (Q:=v.slab) (axis_z v.room v.origin.1) (axis_z v.room v.origin.2)
    (axis_r v.pos v.room v.clock) v.isP _ _ a b h k w

theorem seam_price (h : c.P.ε₀ ≤ 1) :
    cutFee c (pieces L ℓ) v.piece v.slab v.cs 0 ≤ seam c.P.τ*(L:ℝ)^2 := by
  have x := axis_z v.room v.origin.1
  have y := axis_z v.room v.origin.2
  have z := axis_r v.pos v.room v.clock
  have b := bd_sum (Q:=v.slab) x y z v.isP (D:=(L:ℝ)) le_rfl le_rfl le_rfl
  have w := wd_sum (Q:=v.slab) x y z v.isP (D:=(L:ℝ)) le_rfl le_rfl
  have e := ev_sum (Q:=v.slab) x y z v.isP (D:=(L:ℝ)) le_rfl le_rfl le_rfl
  have a : ((axes L ℓ).card:ℝ) ≤ 3 := by exact_mod_cast axes_small L ℓ
  have q := mul_le_mul_of_nonneg_right a (sq_nonneg (L:ℝ))
  have u := mul_le_of_le_one_right
    (Nat.cast_nonneg (α:=ℝ) (∑ i ∈ pieces L ℓ,(bdC (v.piece i)).card)) h
  rw [Box.t1,add_sub_cancel_left] at e
  have e₀ : ((evs v.cs).card:ℝ)*v.slab.len ≤ 4752*(L:ℝ)^2 := e.trans (by linarith)
  have e₁ := mul_le_mul_of_nonneg_left e₀ c.P.hτ.le
  unfold cutFee margin seam
  unfold pieces at u ⊢
  linarith only [b,w,q,u,e₁]
#print axioms moves
#print axioms seam_price
end Board
end FH.P84R
