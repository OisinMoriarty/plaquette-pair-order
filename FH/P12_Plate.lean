/- The horizontal face counts the two vertical graph-wire segments in addition to centered occupation. -/
import FH.P12_Reach
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

theorem stem_sum (ho : W.dir = 2) (V : Box) (e : Fin G.E) :
    ∑ z ∈ W.sites V, stem z (past (V.t0+W.t)) G e = current W V G e := by
  simp only [stem,wireVal,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,
    current,physical,if_pos ho,timeWire,tail,head]
  simp [mark,Finset.sum_ite_eq,ite_mul]

theorem temporal (ho : W.dir = 2) (H : Observer) (V : Box) (fl : FreeList) :
    face H W.dir (W.start V) (W.stop V) W.along W.tall fl (W.index V) =
    ((count (W.sites V) ((H.hist fl).word (V.t0+W.t)):ℝ) - H.P.ν*(W.sites V).card) +
      ∑ e ∈ active H, current W V H.G e := by
  simp only [face,Avg.Patch.along,Avg.Patch.tall,ho,if_pos,if_false,show ¬(2:Fin 3)=1 by decide,
    plate,roll_apply,turn,Avg.time_hit W V ho,level]
  have hc (i j : ℕ) : moment (W.start V) (clock (V.x1+W.x+j,V.x2+W.y+i) ⌊V.t0+W.t⌋) =
      V.t0+W.t := W.moment_eq V
  simp only [hc]
  simp only [xy,clock]
  rw [Avg.centered_count]
  let y (z : Site) := (((H.hist fl).word (V.t0+W.t) z).n:ℝ) - H.P.ν +
    ∑ e ∈ active H, stem z (past (V.t0+W.t)) H.G e
  rw [Avg.plane_sum W V y]
  unfold y
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=W.sites V) (t:=active H)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => stem_sum ho _ _)

#print axioms temporal
end FH.QG.SH.MF.Tr.R12
