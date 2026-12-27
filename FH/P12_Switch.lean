/- The two orientations are mutually exclusive. The strict lower temporal face is the only clock exception. -/
import FH.P12_Window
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

theorem through_hi (hw : Fits W V T) (hv : Wide V) (ht : t ≠ V.t0) :
    ((V.t0 < t ∧ t < V.t1) ∧ (x ∈ V.sites ∧ nbr x hor ∉ V.sites) ∧ plus hor = T.f ∧
      hit W V (st x t)) ↔ T.f = plus hor ∧ crossing W V x hor t := by
  by_cases he : T.f = plus hor
  · have hd := direction_of_plus hw he
    by_cases hh : hit W V (st (nbr x hor) t)
    · have hx := (same_hit (x:=x) hd).mpr hh
      have hu := normal_time hw hd hx ht
      have hw' := first_last hv hor
      have hi := nbr_succ (x:=x) hd
      rw [hd] at hi
      simp only [hu,true_and,normal_site hw hd hx,normal_site hw hd hh,hi,he,hh,hx,
        crossing,normal_plus hw he,hd,and_true]
      omega
    · have hx := mt (same_hit (x:=x) hd).mp hh
      simp [crossing,hx,hh]
  · simp [he,Ne.symm he]

theorem through_lo (hw : Fits W V T) (hv : Wide V) (ht : t ≠ V.t0) :
    ((V.t0 < t ∧ t < V.t1) ∧ (x ∉ V.sites ∧ nbr x hor ∈ V.sites) ∧ minus hor = T.f ∧
      hit W V (st (nbr x hor) t)) ↔ T.f = minus hor ∧ crossing W V x hor t := by
  by_cases he : T.f = minus hor
  · have hd := direction_of_minus hw he
    by_cases hh : hit W V (st (nbr x hor) t)
    · have hx := (same_hit (x:=x) hd).mpr hh
      have hu := normal_time hw hd hx ht
      have hw' := first_last hv hor
      have hi := nbr_succ (x:=x) hd
      rw [hd] at hi
      simp only [hu,true_and,normal_site hw hd hx,normal_site hw hd hh,hi,he,hh,
        crossing,normal_minus hw he,hd,and_true]
      omega
    · simp [crossing,hh]
  · simp [he,Ne.symm he]

#print axioms through_lo
#print axioms through_hi
end FH.QG.SH.MF.Tr.R12
