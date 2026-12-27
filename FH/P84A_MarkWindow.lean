/-
Finite mark windows read exactly one reduced location for each point of the five-period cover.
-/
import FH.P84A_CoreCell
import FH.R6_Pref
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

attribute [local irreducible] FHG.cps

def MarksSame (X : Finset Cell) (M M' : FHG.Marks) : Prop :=
  ∀ x t, (x,⌊t⌋) ∈ X → ((x,t) ∈ M ↔ (x,t) ∈ M')

theorem Based.marks (b : Based d J G) {q : Site × ℝ} (h : q ∈ G.marks) :
    q.1 ∈ sites d ∧ 0 ≤ q.2 ∧ q.2 < J := by
  rw [← FH.T.marks_eq] at h
  obtain ⟨v,rfl⟩ := marker_origin h
  simp only [FH.T.tG,FH.T.tN_site,FH.T.tN_time]
  exact b.dom v

theorem index_spatial (hd : 0 < d) {a : ℤ} (h : -2*(d:ℤ) ≤ a ∧ a < 3*d) :
    -2 ≤ a/(d:ℤ) ∧ a/(d:ℤ) ≤ 2 := by
  have g : (0:ℤ) < d := by omega
  exact ⟨(Int.le_ediv_iff_mul_le g).mpr h.1,Int.lt_add_one_iff.mp
    ((Int.ediv_lt_iff_lt_mul g).mpr h.2)⟩

theorem unmark (hd : 0 < d) (hJ : 0 < J) (hx : winS d x) (ht : covered J t)
    (q : (redT d x,reduceTime J t) ∈ M) : (x,t) ∈ liftM d J M := by
  let k : Offset := (x.1/(d:ℤ),x.2/(d:ℤ),⌊t/J⌋)
  have m : k ∈ cps 2 := (mem_cps (by norm_num)).mpr
    ⟨index_spatial hd ⟨hx.1,hx.2.1⟩,index_spatial hd hx.2.2,
      periods_mem.mp (floor_in_periods hJ ht)⟩
  have e (a : ℤ) : a % (d:ℤ) + a/d*d = a := by
    rw [mul_comm (_ / _)]
    exact Int.emod_add_mul_ediv _ _
  exact List.mem_flatMap.mpr ⟨k,m,List.mem_map.mpr ⟨_,q,Prod.ext
    (Prod.ext (e x.1) (e x.2)) (epoch_eq J t).symm⟩⟩

theorem Based.marked (b : Based d J G) (hJ : 0 < J) (h : (x,t) ∈ liftM d J G.marks) :
    (redT d x,reduceTime J t) ∈ G.marks := by
  obtain ⟨k,_,r⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨u,s⟩,hs,e⟩ := List.mem_map.mp r
  have f := b.marks hs
  have w : displaced d k u = x := congrArg Prod.fst e
  have v : s + k.2.2*J = t := congrArg Prod.snd e
  rw [← w,← v,red_displaced,reduceTime_add hJ,bx_red f.1,reduceTime_id f.2]
  exact hs

theorem Based.mark_iff (b : Based d J G) (hd : 0 < d) (hJ : 0 < J)
    (hx : winS d x) (ht : covered J t) :
    (x,t) ∈ liftM d J G.marks ↔ (redT d x,reduceTime J t) ∈ G.marks :=
  ⟨b.marked hJ,unmark hd hJ hx ht⟩

theorem shifted_mark :
    (x+a,t+r) ∈ R6.mkS a r M ↔ (x,t) ∈ M := by
  constructor
  · intro h
    obtain ⟨⟨u,s⟩,m,e⟩ := List.mem_map.mp h
    have q : u+a = x+a := congrArg Prod.fst e
    have p : s+r = t+r := congrArg Prod.snd e
    rwa [← add_right_cancel q,← add_right_cancel p]
  · exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem Based.same_period (b : Based d J G) (hd : 0 < d) (hJ : 0 < J)
    (x0 : Exposed d J X) (x1 : Exposed d J (shiftCells (spaceT d o) (clockT J o) X)) :
    MarksSame (shiftCells (spaceT d o) (clockT J o) X)
      (R6.mkS (spaceT d o) (clockT J o) (liftM d J G.marks)) (liftM d J G.marks) := by
  intro u s h
  let a := spaceT d o
  let k := clockT J o
  let x := u-a
  let t := s-k
  have e : x+a = u := sub_add_cancel _ _
  have f : t+(k:ℝ) = s := sub_add_cancel _ _
  have m : (x,⌊t⌋) ∈ X := by
    have g := h
    rw [← e,← f,Int.floor_add_intCast] at g
    exact R6.mem_shift.mp g
  have h0 := x0 _ m
  have h1 := x1 _ h
  have w := b.mark_iff hd hJ h1.1 (h1.time (t:=s) ⟨Int.floor_le _,Int.lt_floor_add_one _⟩)
  rw [w,← e,← f,shifted_mark,b.mark_iff hd hJ h0.1
    (h0.time (t:=t) ⟨Int.floor_le _,Int.lt_floor_add_one _⟩),red_space,reduce_clock hJ]


#print axioms Based.marks
#print axioms unmark
#print axioms Based.marked
#print axioms Based.mark_iff
#print axioms shifted_mark
#print axioms Based.same_period
end FH.P84A
