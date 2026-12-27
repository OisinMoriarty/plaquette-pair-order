/- Close projections of arbitrary physical points, at both horizontal and temporal faces. -/
import FH.P12_FrameGate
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

def base (o : Fin 3) (u : Node) := rot o (clock u.site ⌊u.time⌋)

theorem near_anchor {j k : ℤ} (hs : |s-j| ≤ 1) (ht : |t-s| ≤ 4)
    (hu : |t-k| ≤ 2) (hl : 8 ≤ L) :
    |k-j| ≤ (L:ℤ) := by
  have h₁ : |(k:ℝ)-j| ≤ 8 := by
    simp only [abs_le] at hs ht hu ⊢
    constructor <;> linarith
  have h₂ : |k-j| ≤ (8:ℤ) := by exact_mod_cast h₁
  exact h₂.trans (by exact_mod_cast hl)

theorem normal_anchor (h : Fits W V T) (u : Node)
    (hn : |nrm T.f (FH.pt u) - facePlane V T.f| ≤ 4) (hl : 8 ≤ L) :
    |(W.index V).1 - (base W.dir u).1| ≤ (L:ℤ) := by
  have hx : |nrm T.f (FH.pt u) - ((base W.dir u).1:ℝ)| ≤ 1 := by
    rw [h.dir]
    cases T.f <;> simp [base,rot,axisOf,nrm,FH.pt,clock] <;>
      rw [abs_le] <;> constructor <;> linarith [Int.fract_nonneg u.time,Int.fract_lt_one u.time]
  have hz : |facePlane V T.f - ((W.index V).1:ℝ)| ≤ 2 := by
    rw [h.norm]
    have hw : W.dir = 0 ∨ W.dir = 1 ∨ W.dir = 2 := by omega
    rcases hw with hw|hw|hw <;> simp [normal,hw,Avg.Patch.index,Avg.Patch.origin,rot]
    all_goals norm_num
    rw [abs_le];constructor <;> linarith [Int.fract_nonneg (V.t0+W.t),Int.fract_lt_one (V.t0+W.t)]
  rw [abs_sub_comm] at hn
  exact near_anchor hx hn hz hl

theorem close_proj (o : Fin 3) (hd : D+4 ≤ L) (hv : u₁ ∈ Q3 (FH.pt u) D) :
    Close (base o u) L (lateral o u₁) (lift o u₁) := by
  simp only [Q3,Set.mem_setOf_eq,FH.pt,abs_le] at hv
  fin_cases o <;> simp [Close,base,rot,lateral,lift,clock,←le_sub_iff_add_le,abs_le] <;>
    repeat' apply And.intro
  all_goals linarith [Int.floor_le u.time,Int.lt_floor_add_one u.time]

#print axioms normal_anchor
#print axioms close_proj
end FH.QG.SH.MF.Tr.R12
