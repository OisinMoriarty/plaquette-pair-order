import FH.H22_Normal
import FH.H22_Ideal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {T : Tile} {p : ℝ × ℝ}

theorem Thick.foot (h : Thick Q) (hx : x ∈ Q.sites) (ht : t ∈ Set.Icc Q.t0 Q.t1)
    (hd : faceDepth Q T.f x t ≤ 8) (a : faceFoot T.f x t ∈ T.region Q)
    (k1 : T.k1 < 2^T.j) (k2 : T.k2 < 2^T.j) (b : p ∈ unitSq T) :
    dist (position Q x t) (faceEmb T.f p) ≤ gap Q.s T.j / Q.s := by
  have hn := h.normal hx ht hd T.j
  have v := h.left.1
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by unfold gap; positivity)).mpr fun o => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply]
  have ux {m z} (e : m < 2^T.j) (i : (x.1:ℝ) ∈ ivl1 Q T.j m) (d : z ∈ unitSeg T.j m) :=
    h.left.space h.cube.1.1 h.cube.1.2.2.1 e i d
  have uy {m z} (e : m < 2^T.j) (i : (x.2:ℝ) ∈ ivl2 Q T.j m) (d : z ∈ unitSeg T.j m) :=
    h.right.space h.cube.1.2.1 h.cube.1.2.2.2 e i d
  rw [unitSq,Set.mem_prod] at b
  cases e : T.f <;> simp only [e,faceFoot,Tile.region,Set.mem_prod] at a hn <;> fin_cases o
  all_goals first | exact hn | exact ux k1 a.1 b.1 | exact uy k1 a.1 b.1 |
    exact uy k2 a.2 b.2 | exact h.time a.2 b.2

#print axioms Thick.foot
end FH.H22
