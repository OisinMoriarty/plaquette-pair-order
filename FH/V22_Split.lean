/- Separate a fixed finite number of levels from a tail, without requiring the event at the finite levels to be measurable. -/
import FH.V22_Normal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}

def width (j : ℕ) : ℝ := (2^j:ℝ)⁻¹

def front (rk : RankRule) (c : Case) (j : ℕ) (h : MHist) (V : Box) : ℝ≥0∞ :=
  if 1 ≤ trR rk c 1 h V ∧ trR rk c (width j) h V < er (1/2) then 1 else 0

theorem split (rk : RankRule) (c : Case) (j : ℕ) (h : MHist) (V : Box) :
    bad5 rk c h V ≤ trR rk c (width j) h V + (trR rk c (width j) h V + front rk c j h V) := by
  unfold bad5
  split
  swap
  · exact zero_le _
  rename_i z
  by_cases e : trR rk c (width j) h V < er (1/2)
  · rw [front,if_pos ⟨z,e⟩]
    exact le_add_self.trans le_add_self
  have t := le_of_not_gt e
  have a : (1:ℝ≥0∞) = er (1/2) + er (1/2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact a.le.trans (add_le_add t (t.trans le_self_add))

theorem join (hm : FH.U.MeasOk rk) (m : FH.U.PotOkM c.P.ε₀ c.Φ) (h : FM w.ev)
    (k : w.EC rk c r (trR rk c (width j)) ≤ er (1/16))
    (y : w.EC rk c r (front rk c j) ≤ er (1/8)) :
    w.EC rk c r (bad5 rk c) ≤ er (1/4) := by
  refine (EC_mono c w r (ψ:=fun h V => trR rk c (width j) h V + (trR rk c (width j) h V + front rk c j h V)) (fun fl V => split rk c j (w.h fl) V)).trans ?_
  rw [FH.U.EC_add hm c w m h r (hm.tr c (width j)),FH.U.EC_add hm c w m h r (hm.tr c (width j))]
  refine (add_le_add k (add_le_add k y)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms split
#print axioms join
end FH.V22
