import FH.H22_Leg
import FH.H22_Graph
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

variable {f : Vec → ℝ}

theorem edge_cost (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (ha : a.In Q) (hu : u.In Q) (sd : Short a u) :
    |valueAt (wallProbe Q f) u - valueAt (wallProbe Q f) a -
      3*K*edgeFlow (display h g).val a u| ≤ K*(22/2^j) := by
  have hm : mid a u ∈ Set.Ioo Q.t0 Q.t1 := by
    constructor <;> unfold mid <;> linarith [ha.2,hu.2]
  have h₁ := leg h p g ha.1 ha.2 hm (by unfold mid;rw [abs_le];constructor <;> linarith [abs_le.mp sd.t])
  have h₂ := leg h p g hu.1 hm hu.2 (by unfold mid;rw [abs_le];constructor <;> linarith [abs_le.mp sd.t])
  have h₃ := jump_est h p g ha.1 hu.1 ⟨hm.1.le,hm.2⟩ sd.x sd.y
  change |wallProbe _ _ _ _ - wallProbe _ _ _ _ -
    3*K*(jump (display h g).val a.site u.site (mid a u) + edgeWire _ a u)| ≤ _
  rw [edgeWire,abs_le]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢ 
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem wire_cost (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (ag : FH.GraphOk Q G) (m : Full Q G e) :
    |wire G (wallProbe Q f) e - 3*K*flow (display h g).val G e| ≤ K*(22/2^j) := by
  have ne : |((G.edge e).ne:ℝ)| ≤ 1 := by
    rcases ag.lab e with he|he|he <;> simp [he]
  rw [wire,flow]
  dsimp only [hi,lo]
  rw [mul_left_comm (3*K),←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ne).trans
    (edge_cost h p g m.1 m.2 (edges_short ag e))

#print axioms wire_cost
end FH.H22
