/- Both physical currents have one common real-time registration before inspecting any exclusion test. -/
import FH.P12_Side
import FH.P12_Plate
import FH.SH_KLaw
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

def center (P : Params) (W : Panel) (V : Box) (h : MHist) :=
  if W.dir = 2 then (count (W.sites V) (h.word (V.t0+W.t)):ℝ) - P.ν*(W.sites V).card else 0

def direct (W : Panel) (V : Box) (fl : FreeList) :=
  ∑ j, W.move V (fl.2.1 j,fl.2.2 j)

theorem register (hd : 0 ≤ W.dt) (H : Observer) (V : Box) (fl : FreeList) :
    face H W.dir (W.start V) (W.stop V) W.along W.tall fl (W.index V) =
      center H.P W V (H.hist fl) + direct W V fl + ∑ e ∈ active H, current W V H.G e := by
  by_cases ho : W.dir = 2
  · have he : direct W V fl = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Avg.Patch.move]
      cases fl.2.2 i with
      | pin => rfl
      | move x h => cases h <;> simp [ho]
    rw [temporal ho,center,if_pos ho,he,add_zero]
  rw [face,if_neg ho,Tr.side,roll_apply,center,if_neg ho,zero_add]
  change ∑ i ∈ Finset.range W.along,
    bar H W.dir (W.start V) (W.stop V) W.tall fl (W.spot V i) = _
  simp only [segment ho hd,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Avg.Patch.event_sum ho _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => leap_sum ho _ _

theorem registered_physical (hd : 0 ≤ W.dt) (c : Case) (w : Wit) (V : Box) (fl : FreeList) :
    face (Gauge.watch c w) W.dir (W.start V) (W.stop V) W.along W.tall fl (W.index V) =
      center c.P W V (w.h fl) + direct W V fl +
      ∑ e ∈ active (Gauge.watch c w), current W V w.G e := by
  rw [register hd]
  simp only [center,Gauge.watch,Observer.hist,Wit.h,MHist.word,MHist.pres,
    Bool.false_eq_true,if_false,Gauge.strip_pres]
  rfl

#print axioms registered_physical
end FH.QG.SH.MF.Tr.R12
