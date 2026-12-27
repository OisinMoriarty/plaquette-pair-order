/- A deterministic error supported on the four paid boundary bands for the original and registered wires. -/
import FH.P12_Chron
import FH.P12_Lateral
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

theorem time_eq (hw : Fits W V T) (ho : W.dir = 2) (h : Short u v)
    (hu : live V u) (hv : live V v) (hd : 4 ≤ D) (hl : D+4 ≤ L)
    (hm : W.index V ∉ bands (base W.dir u) L W.along W.tall) :
    sgn T.f * timeWire W V u v = (rough W V T u v:ℝ) := by
  classical
  have hh := chron hw ho hu hv
  by_cases hj : jump V T.f (FH.pt u) (FH.pt v) = 0
  · rw [hj,Int.cast_zero] at hh
    have hz : sgn T.f ≠ 0 := by cases T.f <;> norm_num [sgn,inw]
    rw [timeWire_zero (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hz))]
    simp [rough,hj]
  have he := stable hw (jump_near h hj) hd hl hm _ (head_close h hd)
  rw [temporal_iff ho,temporal_iff ho] at he
  unfold timeWire rough
  by_cases ha : u.site ∈ W.sites V
  · simp only [ha,he.mpr ha,if_true,if_pos ((temporal_iff ho V u).mpr ha),sub_add_sub_cancel]
    exact hh
  · have hn : ¬v.site ∈ W.sites V := fun h => ha (he.mp h)
    simp [temporal_iff ho,ha,hn]

def physical (W : Panel) (V : Box) (u v : Node) :=
  if W.dir = 2 then timeWire W V u v else lateralWire W V u v

theorem physical_eq (hw : Fits W V T) (h : Short u v)
    (hu : live V u) (hv : live V v) (hd : 4 ≤ D) (hl : D+4 ≤ L)
    (hm : W.index V ∉ bands (base W.dir u) L W.along W.tall) :
    sgn T.f * physical W V u v = (rough W V T u v:ℝ) := by
  unfold physical
  split
  · exact time_eq hw (by assumption) h hu hv hd hl hm
  · exact lateral_eq hw (by assumption) h hd hl hm

theorem physical_le (hw : Fits W V T) (h : Short u v) :
    |sgn T.f * physical W V u v| ≤ 2 := by
  rw [physical]
  split_ifs with ho
  · rw [abs_mul,sgn,abs_neg,abs_inw,one_mul]
    have he (s t : ℝ) : |past (V.t0+W.t) s - past (V.t0+W.t) t| ≤ 1 := by
      unfold past;split_ifs <;> norm_num
    unfold timeWire
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (b:=1) (d:=1) ?_ ?_).trans (by norm_num)
    all_goals split <;> first | exact he _ _ | norm_num
  · exact (lateral_le hw ho h).trans (by norm_num)

#print axioms physical_eq
#print axioms physical_le
end FH.QG.SH.MF.Tr.R12
