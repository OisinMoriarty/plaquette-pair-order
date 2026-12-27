/-
Interior supports of short cuts have full torus weight, including nonintegral time walls.
-/
import FH.P84A_Halo
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskF
variable {i i' j : PA.KT d} {B : FHG.Graph} {N : List Timed}

open FH.DT FH.BR
variable {X Y E : Finset Cell} {z z' : Cell} {o : Offset} {a : Site} {r : ℤ}
  {Φ : FHG.MPot} {ε : ℝ} {M M' : FHG.Marks}

theorem centered_of_cube (p : Place d J V) (tall : d ≤ J)
    (c : V.IsCube) (hw : 1024 ≤ V.s) (w : 8*V.s ≤ (d:ℝ)) : Centered d J V := by
  obtain ⟨_,e,n,l⟩ := c
  norm_num [b₀,abs_le] at n
  have a : 4*V.L1 ≤ d := by exact_mod_cast (show 4*(V.L1:ℝ) ≤ d by linarith)
  have h : 8 ≤ d := by exact_mod_cast (show (8:ℝ) ≤ d by linarith)
  have b : 1 ≤ V.L1 := by exact_mod_cast (show (1:ℝ) ≤ V.L1 by linarith)
  refine ⟨p,h,tall,a,e ▸ a,by linarith,?_⟩
  simp only [corner,Box.sites,Finset.mem_product,Finset.mem_Ico]
  omega

theorem inside_time (h : V.inside X) (b : z ∈ X) :
    V.t0 ≤ z.2 ∧ (z.2:ℝ)+1 ≤ V.t1 := by
  have a : V.t0 ≤ z.2 := ((h z b).2 (show (z.2:ℝ) ∈ cellTime z.2 from ⟨le_rfl,by linarith⟩)).1
  refine ⟨a,?_⟩
  by_contra! e
  obtain ⟨s,hs,ht⟩ := exists_between (max_lt e (show (z.2:ℝ)<z.2+1 by linarith))
  exact (not_lt.mpr ((h _ b).2 (show s ∈ cellTime z.2 from
    ⟨(max_lt_iff.mp hs).2.le,ht⟩)).2) (max_lt_iff.mp hs).1

namespace Centered
variable (p : Centered d J V)
include p

theorem contained (h : V.inside X) : X ⊆ regionT d J V := by
  intro z b
  have v := (h _ b).1
  have a := inside_time h b
  have u : ⌊V.t0⌋ ≤ z.2 := Int.floor_le_floor a.1 |>.trans_eq (Int.floor_intCast _)
  have m : 4*(z.2-⌊V.t0⌋) ≤ (d:ℤ) := by
    have n : 4*((z.2:ℝ)-(⌊V.t0⌋:ℝ)) ≤ d := by
      unfold Box.t1 at a
      linarith [p.length,Int.lt_floor_add_one V.t0]
    exact_mod_cast n
  have x := p.first
  have y := p.second
  have t := p.tall
  have s := p.scale
  simp only [regionT,Finset.mem_product,mem_bxS,originT,Box.sites,Finset.mem_Ico] at v ⊢
  omega

theorem short_dist (h : V.inside X) (a : z ∈ X) (b : z' ∈ X) :
    4*cdist z z' < d := by
  have v := (h _ a).1
  have w := (h _ b).1
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at v w
  have m := p.first
  have n := p.second
  have g := inside_time h a
  have f := inside_time h b
  unfold Box.t1 at g f
  have s : 4*(z.2-z'.2) < (d:ℤ) := by
    exact_mod_cast (show 4*((z.2:ℝ)-z'.2) < d by linarith [p.length])
  have t : 4*(z'.2-z.2) < (d:ℤ) := by
    exact_mod_cast (show 4*((z'.2:ℝ)-z.2) < d by linarith [p.length])
  unfold cdist
  omega

theorem small (h : V.inside X) : 4*cdiam X < min d J := by
  have e : cdiam X ≤ (d-1)/4 := by
    refine Finset.sup_le fun z a => Finset.sup_le fun z' b => ?_
    have := p.short_dist h a b
    omega
  have := p.scale
  have := p.tall
  omega

theorem unit (h : V.inside X) (b : X.Nonempty) : kap d J (regionT d J V) X = 1 := by
  rw [kap,if_pos ⟨b,p.small h⟩,Finset.inter_eq_left.mpr (p.contained h)]
  exact div_self (by exact_mod_cast (Finset.card_pos.mpr b).ne')

end Centered


#print axioms centered_of_cube
#print axioms inside_time
#print axioms Centered.contained
#print axioms Centered.short_dist
#print axioms Centered.small
#print axioms Centered.unit
end FH.P84A
