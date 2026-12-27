/- Geometric crossing equals endpoint signed crossing unless the footprint is in one of the translated bands. -/
import FH.P12_Line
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

theorem abs_inw (f : Face) : |inw f| = 1 := by cases f <;> norm_num [inw]

theorem jump_near (h : Short u v) (hj : jump V f (FH.pt u) (FH.pt v) ≠ 0) :
    |nrm f (FH.pt u)-facePlane V f| ≤ 4 := by
  have hh := (ratio_valid hj).2.2
  rw [dist,dist,←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_inw,one_mul,
    abs_mul,abs_inw,one_mul] at hh
  exact hh.trans (head_normal h f)

theorem along_mem (h : Short u v) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    along (FH.pt u) (FH.pt v) s ∈ Q3 (FH.pt u) 4 := by
  have aux {x y : ℝ} (hxy : |y-x| ≤ 4) : |x+s*(y-x)-x| ≤ 4 := by
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans hxy
  exact ⟨aux ((short_space h).1.trans (by norm_num)),aux ((short_space h).2.trans
    (by norm_num)),aux h.t⟩

open Classical in
def rough (W : Panel) (V : Box) (T : Tile) (u v : Node) :=
  if hit W V (FH.pt u) then jump V T.f (FH.pt u) (FH.pt v) else 0

theorem q3mono (h : u₁ ∈ Q3 v₁ t) (ht : t ≤ D) :
    u₁ ∈ Q3 v₁ D :=
  ⟨h.1.trans ht,h.2.1.trans ht,h.2.2.trans ht⟩

theorem geo_eq (h : Short u v) (hw : Fits W V T)
    (hd : 4 ≤ D) (hl : D+4 ≤ L)
    (hm : W.index V ∉ bands (base W.dir u) L W.along W.tall) :
    segCross V T (FH.pt u) (FH.pt v) = rough W V T u v := by
  classical
  rw [seg,rough]
  by_cases hj : jump V T.f (FH.pt u) (FH.pt v) = 0
  · simp [hj]
  obtain ⟨hs,hs',-⟩ := ratio_valid hj
  have h₀ := q3mono (along_mem h hs hs') hd
  rw [hw.geo,stable hw (jump_near h hj) hd hl hm _ h₀]

#print axioms geo_eq
end FH.QG.SH.MF.Tr.R12
