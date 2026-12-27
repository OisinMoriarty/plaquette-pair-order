/-
Both orientations of the projected and crossed exchanges carry the same local displacement.
-/
import FH.CY_THop
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.P FH.R6 Matrix
open scoped Matrix
variable {D₀ : Local} {s : FHG.Shape} {X Y : Finset s.V}
  {A B : M1 s} {U V : M2 s} {L : s.V → ℝ} {x y z : ℝ}
  {v : Fin 3 → ℝ}

def jump (v : Fin 3 → ℝ) (p : Bd s × Bool) :=
  if p.2 then axis v p.1.1.2 else -(axis v p.1.1.2)

theorem lowering (hD : D₀.Good) (a : s.V) :
    Shift (moment (s:=s) L) (-L a) (D₀.bF a) := by
  intro p q h
  unfold moment
  rw [← Finset.sum_sub_distrib]
  have k : ∀ i, (nup (q i):ℝ) = nup (p i) + if i = a then 1 else 0 := by
    intro i
    exact_mod_cast R6.bF_site hD h i
  simp_rw [k,← mul_sub,sub_add_cancel_left]
  simp

theorem bond (hD : D₀.Good) (p : Bd s × Bool) (k : Gate s L v (Xe s p.1)) :
    Shift (moment (s:=s) L) (jump v p)
      (let t := (D₀.bF (bsn p.1))ᴴ * D₀.bF (bfs p.1); if p.2 then t else tᴴ) := by
  have h := ((lowering (s:=s) (L:=L) hD (bsn p.1)).star).mul
    (lowering (s:=s) hD (bfs p.1))
  rw [neg_neg,←sub_eq_add_neg,k p.1 (by simp [Xe]) (by simp [Xe])] at h
  unfold jump
  dsimp only
  split_ifs
  · exact h
  exact h.star

theorem cross (hD : D₀.Good) (p : Bd s × Bool) (k : Gate s L v (Xe s p.1)) :
    Shift (doubled (s:=s) L) (jump v p)
      (if p.2 then Cxy D₀ (bsn p.1) (bfs p.1) else -(Cxy D₀ (bsn p.1) (bfs p.1))ᴴ) := by
  have a := lowering (s:=s) (L:=L) hD (bsn p.1)
  have b := lowering (s:=s) (L:=L) hD (bfs p.1)
  have h := (a.first.star.mul b.second).add (a.second.star.mul b.first)
  rw [neg_neg,←sub_eq_add_neg,k p.1 (by simp [Xe]) (by simp [Xe])] at h
  unfold jump
  split_ifs
  · exact h
  exact h.star.neg

theorem project (hD : D₀.Good) (X : Finset s.V) :
    Shift (doubled (s:=s) L) 0 (QQ' D₀ s X) := by
  have p := site (s:=s) (L:=L) (PX_sc hD X)
  exact Shift.one.sub (p.first.right p.second)

#print axioms project
end FH.CY
