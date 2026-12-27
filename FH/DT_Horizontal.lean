/-
Horizontal TestGrid is exact on interior moves. The unit fallback cubes contain no moves, and every other hop is paid for once at the seam rate.
-/
import FH.DT_Hop
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

open FH.BR
theorem interior_level {x : Site} {o : Bool} (a : x ∈ p.box.sites)
    (b : FH.nbr x o ∈ p.box.sites) : p.j ≠ 0 := by
  intro e
  have d : p.side = 1 := by rw [Pad.side,e,pow_zero]
  rw [mem_s] at a b
  cases o <;> simp only [Pad.box,d,FH.nbr,Bool.false_eq_true,if_false,if_true,Nat.cast_one] at a b <;> omega

theorem field_move (ho : q.1.1.1 = true) (v f : ℝ) (e : FreeEvent) :
    mvE (field q f v) e = v * (Jm q.1.2.1 e:ℝ) := by
  cases e with
  | pin => simp [mvE,Jm]
  | move x o a b a' b' =>
    cases o <;> cases h : q.1.2.1 <;> simp [field,ho,h,mvE,Jm]

theorem horizontal_hit (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (ho : q.1.1.1 = true) (hp : p ∈ tree m L j t q c) (α : boxRoots m L i c → ℝ)
    {e : Ev} (mv : Mv m e.2) (he : inP p.box e.1 e.2) :
    hop q c t α e = mvE (tilt q c t α p) e.2 := by
  rcases e with ⟨u,e⟩
  change Mv _ e at mv
  obtain ⟨x,o,z1,z2,z3,z4,rfl,_⟩ := mv
  obtain ⟨sites,rng⟩ := he
  have a1 : x ∈ p.box.sites := sites ⟨x,z1,z3⟩ (by simp [FreeEvent.units])
  have a2 : FH.nbr x o ∈ p.box.sites :=
    sites ⟨FH.nbr x o,z2,z4⟩ (by simp [FreeEvent.units])
  have ne := interior_level a1 a2
  obtain ⟨fit,s⟩ := leaf_allow hp
  have v := (s.resolve_left ne).2
  have f := coeff_flat a b fit v α a2 ⟨rng.1.le,rng.2⟩
  rw [hop,tilt,if_neg ne,field_move ho]
  by_cases eq : o = q.1.2.1
  · rw [← eq] at *
    exact congrArg (· * (Jm o (.move x o z1 z2 z3 z4):ℝ)) f
  · simp [Jm,eq]

theorem hop_piece (P : Params) (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (ho : q.1.1.1 = true) (hp : p ∈ tree m L j t q c) (α : boxRoots m L i c → ℝ)
    (reg : RegT m (0,0) h) :
    ((innerList p.box h.2).map (hop q c t α)).sum = test P m h (tilt q c t α p) p.box := by
  have n : tilt q c t α p 2 = 0 := by
    unfold tilt field
    simp only [ho,if_true]
    split_ifs <;> rfl
  rw [test,Partition.tilt,n,zero_mul,add_zero]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  obtain ⟨a',b'⟩ := List.mem_filter.1 hy
  exact horizontal_hit a b ho hp α (reg.mv y a') (of_decide_eq_true b')

theorem test_horizontal (P : Params) (hm : 2 ≤ m) (a : Frame m m i 0 1)
    (b : Frame m L i t (dt m L)) (ho : q.1.1.1 = true)
    (hα : ∀ z, |α z| ≤ 1) (j : ℕ) : TestGrid P j t q c α := by
  intro h reg _
  rw [lawX_hop P t c α h ho]
  refine (hop_split (tree_div hm j t q c (L:=L)) (hop_bound a b hα q) h.2).trans ?_
  rw [Finset.sum_congr (s₂:=tree m L j t q c) rfl (fun p hp => hop_piece P a b ho hp α reg)]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (area_nn ..))

end Oct
end FH.DT
#print axioms FH.DT.Oct.test_horizontal

