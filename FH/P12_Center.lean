/- Occupation term in either convention, including the centering by the exact integer site count. -/
import FH.P12_Register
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

theorem sites_eq (hw : Fits W V T) (ho : W.dir = 2) : T.sites V = W.sites V := by
  classical
  ext x
  have hh : faceFoot T.f x 0 = ((x.1:ℝ),(x.2:ℝ)) := by
    rw [hw.dir] at ho
    cases ht : T.f <;> simp [ht,axisOf,faceFoot] at ho ⊢
  rw [Tile.sites,Finset.mem_filter,←hh,hw.foot]
  simp only [hit,ho,st,show ¬(2:Fin 3)=0 by decide,show ¬(2:Fin 3)=1 by decide,if_false]
  constructor
  · rintro ⟨-,hx,hy⟩
    exact Finset.mem_product.mpr ⟨(rx_int W V _).mp hx,(ry_int W V _).mp hy⟩
  · intro h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    have a := (rx_int W V _).mpr hx
    have b := (ry_int W V _).mpr hy
    exact ⟨(site_mem _ _).mpr ⟨hw.x_mem a,hw.y_mem b⟩,a,b⟩

def occupy (P : Params) (V : Box) (T : Tile) (h : MHist) : ℝ :=
  match T.f with
  | .thi => (NP V (h.word V.t1) T : ℝ) - P.ν * (T.sites V).card
  | .tlo => -((NP V (h.word V.t0) T : ℝ) - P.ν * (T.sites V).card)
  | _ => 0

theorem occupy_eq (hw : Fits W V T) (P : Params) (h : MHist) :
    occupy P V T h = sgn T.f * center P W V h := by
  by_cases ho : W.dir = 2
  · have he := time_plane hw ho
    rw [center,if_pos ho,←he,←sites_eq hw ho]
    rw [hw.dir] at ho
    cases ht : T.f <;> simp [ht,occupy,axisOf,facePlane,sgn,inw,NP] at ho ⊢
  rw [center,if_neg ho,mul_zero]
  rw [hw.dir] at ho
  cases ht : T.f <;> simp [ht,axisOf,occupy] at ho ⊢

#print axioms occupy_eq
end FH.QG.SH.MF.Tr.R12
