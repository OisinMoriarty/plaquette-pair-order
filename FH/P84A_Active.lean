/-
Exact support of the finite copy list for each trial. Spatial endpoints may equal d across a seam.
-/
import FH.P84A_ShiftHalf
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskH.Translate hiding sites
open FHG.Anchor (Inner)
variable {o r : Offset} {y : Ev}

attribute [local irreducible] FHG.cps

def active (d J : ℕ) (R : Box) (y : Ev) :=
  (cps 2).filter (fun r => decide (hits d J R y r))

theorem hits_xy {z k : ℤ} (hd : 0 < d) (g : 0 ≤ z ∧ z ≤ d)
    (h : -(d:ℤ) ≤ z+k*d ∧ z+k*d < 2*d) : -2 ≤ k ∧ k ≤ 2 := by
  have p : (0:ℤ) < d := by omega
  constructor
  · by_contra! b
    have := mul_lt_mul_of_pos_right b p
    linarith
  · by_contra! b
    have := mul_lt_mul_of_pos_right b p
    linarith

theorem hits_unit {w : Ev} (k : Kc R w.1 w.2) :
    ∃ u ∈ w.2.units, u.x ∈ R.sites := by
  obtain ⟨_,x,b,i,j,i',j',e,h⟩ := k.cross
  rw [e]
  by_cases hx : x ∈ R.sites
  · exact ⟨⟨x,i,i'⟩,List.mem_cons_self,hx⟩
  have n : nbr x b ∈ R.sites := by by_contra z; exact h (iff_of_false hx z)
  exact ⟨⟨nbr x b,j,j'⟩,by simp [FreeEvent.units],n⟩

theorem hits_offset (hd : 0 < d) (h : Inner d J R)
    (e : okT d y.2) (f : 0 ≤ y.1 ∧ y.1 < J) (b : hits d J R y r) : r ∈ cps 2 := by
  have k : Kc R (moveEv d J r y).1 (moveEv d J r y).2 := b
  obtain ⟨u,m,n⟩ := hits_unit (w:=moveEv d J r y) k
  change u ∈ (tmE (moveEv d J r y)).us at m
  rw [move_tm] at m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  obtain ⟨a1,a2⟩ := ok_rng e ma
  obtain ⟨b1,b2,b3⟩ := inner_data h n k.cross.1
  rw [mem_cps (by norm_num)]
  refine ⟨hits_xy hd a1 b1,hits_xy hd a2 b2,?_⟩
  have := FHG.Anchor.shift_tm (k:=r.2.2) f b3
  omega

theorem mem_active (hd : 0 < d) (h : Inner d J R)
    (e : okT d y.2) (f : 0 ≤ y.1 ∧ y.1 < J) :
    r ∈ active d J R y ↔ hits d J R y r := by
  simp only [active,List.mem_filter,decide_eq_true_eq,and_iff_right_of_imp (hits_offset hd h e f)]

theorem active_perm (hd : 0 < d) (h : Inner d J R) (q : Inner d J (shiftT d J o R))
    (e : okT d y.2) (f : 0 ≤ y.1 ∧ y.1 < J) :
    (active d J (shiftT d J o R) y).Perm ((active d J R y).map (· + o)) := by
  refine (List.perm_ext_iff_of_nodup (cps2_distinct.filter _)
    ((cps2_distinct.filter _).map (fun _ _ w => add_right_cancel w))).mpr fun r => ?_
  change r ∈ active d J (shiftT d J o R) y ↔ r ∈ (active d J R y).map (· + o)
  rw [mem_active hd q e f,List.mem_map]
  constructor
  · intro z
    refine ⟨r-o,(mem_active hd h e f).mpr ((move_hits (o:=o)).mp ?_),sub_add_cancel _ _⟩
    rwa [sub_add_cancel]
  · rintro ⟨s,w,rfl⟩
    exact move_hits.mpr ((mem_active hd h e f).mp w)

theorem active_hv (d J : ℕ) (R : Box) (y : Ev) :
    hv R (tile d J y) = (active d J R y).flatMap (fun r => hv1 R (moveEv d J r y)) := by
  rw [← hv_filter,tile,List.filter_map,hv,List.flatMap_map]
  rfl

theorem tile_shift (hd : 0 < d) (h : Inner d J R) (q : Inner d J (shiftT d J o R))
    (e : okT d y.2) (f : 0 ≤ y.1 ∧ y.1 < J) :
    (hv (shiftT d J o R) (tile d J y)).Perm
      ((hv R (tile d J y)).map (move (spaceT d o) (clockT J o))) := by
  rw [active_hv,active_hv]
  refine ((active_perm hd h q e f).flatMap_right _).trans (List.Perm.of_eq ?_)
  simp only [List.flatMap_map,List.map_flatMap,move_hv1]


#print axioms hits_xy
#print axioms hits_offset
#print axioms mem_active
#print axioms active_perm
#print axioms active_hv
#print axioms tile_shift
end FH.P84A
