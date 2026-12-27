/- The precisely signed lateral patch also registers graph displacements at midpoint times. -/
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

def leap (W : Panel) (V : Box) (i : ℕ) (G : Graph) (e : Fin G.E) :=
  let j := hop W.dir G e
  mark j.site (xy (W.spot V i)) * j.w *
    (if V.t0+W.t ≤ j.t ∧ j.t < V.t0+W.t+W.dt then 1 else 0)

theorem disp (ho : W.dir ≠ 2) (e : Fin G.E) :
    displacement G (axis W.dir) e = (G.edge e).ne * (diffN W.dir (tail G e).site (head G e).site:ℝ) := by
  have hh : W.dir = 0 ∨ W.dir = 1 := by omega
  rcases hh with hh|hh <;> simp [hh,displacement,axis,diffN,siteN,tail,head]

theorem leap_sum (ho : W.dir ≠ 2) (V : Box) (e : Fin G.E) :
    ∑ i ∈ Finset.range W.along, leap W V i G e = current W V G e := by
  classical
  simp only [leap,←Finset.sum_mul,Avg.Patch.sum_spot ho,hop,disp ho,current,physical,
    if_neg ho,lateralWire,rt,tail,head]
  split_ifs <;> simp_all

theorem segment (ho : W.dir ≠ 2) (hd : 0 ≤ W.dt) (H : Observer)
    (V : Box) (fl : FreeList) (i : ℕ) :
    bar H W.dir (W.start V) (W.stop V) W.tall fl (W.spot V i) =
      (∑ j, W.event V i (fl.2.1 j,fl.2.2 j)) + ∑ e ∈ active H, leap W V i H.G e := by
  have he : xy (W.spot V i + W.tall•Z) = xy (W.spot V i) := by simp [xy,Z]
  have hs : moment (W.start V) (W.spot V i) = V.t0+W.t := by
    rw [moment,Avg.Patch.spot_time ho]
    exact W.moment_eq V
  have ht : moment (W.stop V) (W.spot V i + W.tall•Z) = V.t0+W.t+W.dt := by
    simp only [moment,Prod.snd_add,Avg.Patch.spot_time ho]
    exact W.end_eq V ho
  unfold moment at hs ht
  simp only [bar,Pi.sub_apply,slide_apply,trigger,he,hs,ht,carry_sub]
  simp only [carry,stock,Avg.Patch.event,leap,move,
    Avg.Patch.in_time _ _ _ (le_add_of_nonneg_right hd)]

#print axioms segment
#print axioms leap_sum
end FH.QG.SH.MF.Tr.R12
