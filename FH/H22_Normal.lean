import FH.H22_Round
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

variable {f : FH.Face}

def normal (Q : Box) (f : FH.Face) (x : Site) (t : ℝ) :=
    match f with
    | .x1lo => |position Q x t 0 - 0|
    | .x1hi => |position Q x t 0 - 1|
    | .x2lo => |position Q x t 1 - 0|
    | .x2hi => |position Q x t 1 - 1|
    | .tlo => |position Q x t 2 - 0|
    | .thi => |position Q x t 2 - 1|

theorem Thick.normal (h : Thick Q) (hx : x ∈ Q.sites) (ht : t ∈ Set.Icc Q.t0 Q.t1)
    (hd : faceDepth Q f x t ≤ 8) (j : ℕ) : normal Q f x t ≤ gap Q.s j / Q.s := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hx
  have a : (Q.x1:ℝ) ≤ x.1 := by exact_mod_cast hx.1.1
  have b : (Q.x2:ℝ) ≤ x.2 := by exact_mod_cast hx.2.1
  have c : (x.1:ℝ)+1 ≤ (Q.x1:ℝ)+Q.L1 := by
    exact_mod_cast (show x.1+1 ≤ Q.x1+Q.L1 by omega)
  have d : (x.2:ℝ)+1 ≤ (Q.x2:ℝ)+Q.L2 := by
    exact_mod_cast (show x.2+1 ≤ Q.x2+Q.L2 by omega)
  cases f <;> simp only [faceDepth,Box.t1,Set.mem_Icc] at hd ht <;>
    first | apply h.left.normal j | apply h.right.normal j | apply h.clock.normal j
  all_goals simp only [x0,y0,abs_le];constructor <;> linarith

#print axioms Thick.normal
end FH.H22
