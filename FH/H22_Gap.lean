import FH.H22_Raw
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

def speed (Y : Fixd) := (3-Y.P₀.γ) - (2+4*Y.P₀.σ)

theorem speed_pos (y : FixOk Y) : 0 < speed Y := by
  unfold speed
  linarith [y.g2,y.g11.1,y.g11.2.1]

theorem stock_id (d : 0 < c.D) (s : c.P.γ = Y.P₀.γ) (a : c.a = V22.primary c) :
    M22.stock c = c.D^((3:ℝ)-Y.P₀.γ) := by
  rw [M22.stock,a,V22.primary,s,mul_comm,←Real.rpow_natCast,←Real.rpow_add d]
  norm_num [sub_eq_add_neg]

theorem Genuine.raw_gap (a : Genuine rk c w fl) (u : CapsNear w.Q w.wall)
    (rank : FH.RankOk rk) (y : FixOk Y) (r : FH.U.SPrior rk Y c)
    (g : Sloped f K) (p : FHE.Smooth f) (b : Nice (FHE.grad f) L)
    (h : Thick w.Q) (d : (Y.P₀.B:ℝ) ≤ c.D) (e : c.a = V22.primary c) :
    |rawWall c w (wallProbe w.Q f) / M22.stock c - ideal c w f| ≤
      wallCost Y K L * c.D^(-speed Y) := by
  have hd : 0 < c.D := by rw [←a.cube.2]; exact h.left.1
  have hv := stock_id hd r.same.2.1 e
  rw [←fine_scale a.cube.2,←sub_div,abs_div,hv,abs_of_pos (Real.rpow_pos_of_pos hd _)]
  refine (div_le_div_of_nonneg_right (a.raw_error u rank y r g p b h d) ((Real.rpow_pos_of_pos hd ((3:ℝ)-Y.P₀.γ)).le)).trans_eq ?_
  rw [speed,neg_sub,Real.rpow_sub hd (2+4*Y.P₀.σ),mul_div_assoc]

#print axioms Genuine.raw_gap
end FH.H22
