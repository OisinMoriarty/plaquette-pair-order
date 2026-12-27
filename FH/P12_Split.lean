/- The two definitions of candidate flux differ only in their treatment of graph edges. -/
import FH.P12_Half
import FH.P12_Straight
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
variable {hor : Bool} {l k l' k' : Letter} {z₀ : FreeEvent} {I : Finset Site}
open Classical

theorem record_eq (P : Params) (h : MHist) (V : Box) (T : Tile) (rk : RankRule) :
    flux P V (candRec rk h V) T =
      occupy P V T h + (((candRec rk h V).acts.map (score V T)).sum:ℤ) := by
  rw [scores,Int.cast_neg,←sub_eq_add_neg]
  cases ht : T.f <;> simp [flux,ht,occupy,candRec]

theorem plain (hw : Fits W V T) (hv : Wide V) (h : MHist)
    (ht : ∀ i, h.fl.2.1 i ≠ V.t0) (ho : ∀ i, (h.fl.2.2 i).ok I) (P : Params) (rk : RankRule) :
    flux P V (candRec rk h V) T =
      sgn T.f * (center P W V h + direct W V h.fl) + ((∑ e, seen false rk V T h.G e:ℤ):ℝ) := by
  have ha : (candRec rk h V).acts = halves V h.fl ++ capsOf rk V h.G := rfl
  rw [record_eq,occupy_eq hw,ha,List.map_append,List.sum_append,half_scores,cap_scores,
    Int.cast_add,←add_assoc,mul_add]
  congr 2
  rw [direct,Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => half_event hw hv (ht i) (ho i)

theorem geo (hw : Fits W V T) (h : MHist)
    (ho : ∀ i, (h.fl.2.2 i).ok I) (P : Params) (rk : RankRule) :
    geoFlux P h V T =
      sgn T.f * (center P W V h + direct W V h.fl) + ((∑ e, seen true rk V T h.G e:ℤ):ℝ) := by
  change occupy P V T h + ((∑ e, seen true rk V T h.G e:ℤ):ℝ) +
    ((∑ i, geoScore V T (h.fl.2.1 i) (h.fl.2.2 i):ℤ):ℝ) = _
  rw [occupy_eq hw,add_right_comm,mul_add]
  congr 2
  rw [direct,Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => geo_event hw (ho i) _

theorem split_flux (hw : Fits W V T) (hv : Wide V) (h : MHist)
    (ht : ∀ i, h.fl.2.1 i ≠ V.t0) (ho : ∀ i, (h.fl.2.2 i).ok I) (P : Params) (rk : RankRule) :
    ∃ g : Bool, FH.Fc rk P h V T =
      sgn T.f * (center P W V h + direct W V h.fl) + ((∑ e, seen g rk V T h.G e:ℤ):ℝ) := by
  rw [FH.Fc]
  split
  · exact ⟨false,plain hw hv h ht ho P rk⟩
  · exact ⟨true,geo hw h ho P rk⟩

#print axioms split_flux
end FH.QG.SH.MF.Tr.R12
