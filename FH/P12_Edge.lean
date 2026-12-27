/- Per-edge comparison under both conventions. Every nonzero error is localized in the translated payment bands. -/
import FH.P12_Intersect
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

def seen (geo : Bool) (rk : RankRule) (V : Box) (T : Tile) (G : Graph) (e : Fin G.E) : ℤ :=
  if geo then (G.edge e).ne * segCross V T (FH.pt (tail G e)) (FH.pt (head G e))
  else cap rk V T G e

def current (W : Panel) (V : Box) (G : Graph) (e : Fin G.E) : ℝ :=
  (G.edge e).ne * physical W V (tail G e) (head G e)

theorem seen_zero (hw : Fits W V T) (hg : GraphOk Q G) (hp : Protected Q V)
    (hn : ¬Full Q G e) (geo : Bool) (rk : RankRule) : seen geo rk V T G e = 0 := by
  classical
  have h₁ : ¬Crossing V G e := fun h => hn (hp.cross hg h)
  have h₂ : segCross V T (FH.pt (tail G e)) (FH.pt (head G e)) = 0 := by
    by_contra he;exact hn (hp.segment hw hg he)
  simp [seen,h₂,cap,h₁]

theorem lab (hg : GraphOk Q G) (e : Fin G.E) :
    |((G.edge e).ne:ℝ)| ≤ 1 := by
  rcases hg.lab e with h|h|h <;> rw [h] <;> norm_num

theorem seen_le (hw : Fits W V T) (hg : GraphOk Q G) (geo : Bool) (rk : RankRule)
    (e : Fin G.E) : |(seen geo rk V T G e:ℝ)| ≤ 1 := by
  rw [seen]
  split
  · rw [Int.cast_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (lab hg e)).trans ?_
    rw [seg]
    split
    · exact_mod_cast jump_bound V T.f (FH.pt (tail G e)) (FH.pt (head G e))
    · norm_num
  · exact_mod_cast cap_le hw hg rk e

theorem edge_error (hw : Fits W V T) (hg : GraphOk Q G) (hV : Wide V)
    (hu : live V (tail G e)) (hv : live V (head G e))
    (hd : 4 ≤ D) (hl : D+4 ≤ L) (hc : CapReach rk V G D)
    (geo : Bool) :
    |(seen geo rk V T G e:ℝ) - sgn T.f * current W V G e| ≤
      if W.index V ∈ bands (base W.dir (tail G e)) L W.along W.tall then 4 else 0 := by
  have h := edges_short hg e
  rw [current,mul_left_comm (sgn _)]
  split_ifs with hm
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hn := (mul_le_of_le_one_left (abs_nonneg _) (lab hg e)).trans (physical_le hw h)
    linarith only [seen_le hw hg geo rk e,hn]
  rw [physical_eq hw h hu hv hd hl hm,seen]
  split
  · rw [geo_eq h hw hd hl hm,Int.cast_mul,sub_self,abs_zero]
  · rw [cap_stable hw hg hV hu hv hd hl hc hm,Int.cast_mul,sub_self,abs_zero]

#print axioms seen_zero
#print axioms edge_error
end FH.QG.SH.MF.Tr.R12
