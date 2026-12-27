import FH.H22_Growth
import FH.H22_Fine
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

def wallCost (Y : Fixd) (K L : ℝ) :=
  L*2 + (8*(2+(3+|Y.Cst|))+1)*(K*meshCost Y.P₀.σ Y.P₀.B)

theorem Genuine.raw_error (a : Genuine rk c w fl) (u : CapsNear w.Q w.wall)
    (rank : FH.RankOk rk) (y : FixOk Y) (r : FH.U.SPrior rk Y c)
    (g : Sloped f K) (p : FHE.Smooth f) (b : Nice (FHE.grad f) L)
    (h : Thick w.Q) (d : (Y.P₀.B:ℝ) ≤ c.D) :
    |rawWall c w (wallProbe w.Q f) - wallFine c.P w.Q w.wall f (depth c)| ≤
      wallCost Y K L * c.D^(2+4*Y.P₀.σ) := by
  have v := a.cube.2
  have hp : 1 ≤ c.D := by rw [←v];linarith [h.size]
  have sd := r.same.2.2.1
  have bd := r.same.2.2.2.2.2.2.2.2.1
  have hb : 0 < Y.P₀.B := by obtain ⟨m,x⟩ := y.bb.2;rw [x];positivity
  have hd : 0 < c.D := zero_lt_one.trans_le hp
  have hK := g.pos
  have hL := b.pos
  have m := mesh_pos y.g11.1 Y.P₀.B
  have nn := prior_nu r
  have hf := acts_length h.cube a.wall
  rw [v,sd] at hf
  have sz := h.sites
  rw [v] at sz
  have cc : (w.wall.caps.length:ℝ) ≤ c.D^(2+4*Y.P₀.σ) :=
    (show (w.wall.caps.length:ℝ) ≤ w.wall.acts.length by exact_mod_cast cap_count _).trans
      (hf.trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith [y.g11.1])))
  have ss : (w.Q.sites.card:ℝ) ≤ 4*c.D^(2+3*Y.P₀.σ) := by
    refine sz.trans ?_
    rw [←Real.rpow_two]
    gcongr
    all_goals linarith [y.g11.1]
  have yy := a.wall_error u g h (depth c)
  have ag : gap w.Q.s (depth c) ≤ meshCost Y.P₀.σ Y.P₀.B * c.D^Y.P₀.σ := by
    rw [depth,bd,v]
    exact gap_growth y.g11.1 hb d
  refine (abs_sub_le _ (actualWall c.P w.Q w.wall (wallProbe w.Q f)) _).trans ?_
  rw [abs_sub_comm _ (actualWall _ _ _ _)]
  refine (add_le_add (a.cap_error rank p b) yy).trans ?_
  calc
    _ ≤ c.D^(2+4*Y.P₀.σ) * (L*2) +
        (2*(4*c.D^(2+3*Y.P₀.σ))*(2+(3+|Y.Cst|))+ c.D^(2+3*Y.P₀.σ)) *
          (K*(meshCost Y.P₀.σ Y.P₀.B*c.D^Y.P₀.σ)) := by gcongr;rw [gap,v];positivity
    _ = _ := by
      unfold wallCost
      rw [show 2+4*Y.P₀.σ = 2+3*Y.P₀.σ+Y.P₀.σ by ring,Real.rpow_add hd]
      ring

#print axioms Genuine.raw_error
end FH.H22
