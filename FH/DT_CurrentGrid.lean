/-
The three lattice currents of the actual torus history are divergence free, including the two spatial and one temporal seams.
-/
import FH.DT_Occupation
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

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

def arrival (m L : ℕ) (t : ℝ) (b : Bool) (e : TE) : Grid m L :=
  (coord m (nbr (src e) b), slot m L t e.1)
def atom (m L : ℕ) (t : ℝ) (b : Bool) (z : Grid m L) (e : TE) :=
  if arrival m L t b e = z then Jm b e.2 else 0
def stream (m L : ℕ) (t : ℝ) (h : THist) (b : Bool) (z : Grid m L) : ℝ :=
  ((h.2.map (atom m L t b z)).sum : ℤ)
def standing (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (z : Grid m L) : ℝ :=
  (h.word m (time m L t z.2.val) (origin z.1)).n-P.ν

theorem move_change (p : XY m) (k : ZMod L) (t : ℝ) (e : TE) (he : Mv m e.2) :
    atom m L t true (p,k) e - atom m L t true ((p,k)+d m L true) e +
      (atom m L t false (p,k) e - atom m L t false ((p,k)+d m L false) e) =
    if slot m L t e.1 = k then change (stamps m e) (origin p) else 0 := by
  unfold change stamps
  simp only [UV,unitsT_eq he]
  rcases e with ⟨r,e⟩
  obtain ⟨x,o,a,b,a',b',rfl,hx,hb⟩ := he
  have u := ord_cons hb
  have pos : src (r,FreeEvent.move x o a b a' b') = x := rfl
  cases o <;>
    simp only [atom,arrival,pos,d,Prod.mk_add_mk,add_zero,Prod.mk.injEq,coord_nbr,
      add_left_inj,Jm,FreeEvent.units,List.map_cons,List.map_nil,List.filter_cons,
      red_at,decide_eq_true_eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
      ite_self,sub_zero,add_zero,zero_add]
  all_goals split_ifs <;> (try simp only [List.map_cons,List.sum_cons]) <;> grind

theorem continuity (hm : 2 ≤ m) (reg : RegT m (0,0) h) (a : t ∈ Set.Ico 0 (dt m L))
    (ht : Clear m L t h) (P : Params) :
    Closed (d m L true) (d m L false) (vert m L)
      (stream m L t h true) (stream m L t h false) (standing P m L t h) := by
  unfold Closed
  ext z
  rcases z with ⟨p,k⟩
  have q := step_change hm reg a ht (origin p) k
  rw [List.map_congr_left (fun e he => (move_change p k t e (reg.mv e he)).symm),
    List.sum_map_add,sub_sum,sub_sum] at q
  have u := congrArg (Int.cast (R:=ℝ)) q
  simp only [Int.cast_add,Int.cast_sub] at u
  simp only [delta,Pi.sub_apply,shift,Pi.neg_apply,Pi.add_apply,stream,standing,vert,
    Prod.mk_add_mk,add_zero]
  linarith

end Net
end FH.DT
#print axioms FH.DT.Net.continuity

