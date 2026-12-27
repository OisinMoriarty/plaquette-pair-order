import FH.H22_Approx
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
open FH.V22

def tangent (cs : ℕ → Case) (ws : ℕ → Wit) (f : Vec → ℝ) (v : Trial) :=
  work (cs v.1) (ws v.1) v.2 (wallProbe (ws v.1).Q f) (wallGrad (ws v.1).Q f)

theorem approximate (h : Selected rk cs ws es n U)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (p : FHE.Smooth f) (g : Nice (FHE.grad f) K) :
    Approx cs ws U (FHE.grad f) (tangent cs ws f) := by
  have hp := g.pos
  refine ⟨(64+12*|Y.Cst|)*K,by positivity,?_⟩
  filter_upwards [genuine h r] with v a k u
  exact a.work_error (at_place a.cube.1 (by rw [a.cube.2];exact u.1))
    p g (r.normal.sq.old.pri v.1)

theorem tangent_lim (h : Series rk cs ws es n U z)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) (u : FixOk Y)
    (hm : FH.U.MeasOk rk) (hd : 26 ≤ Df0) (p : FHE.Smooth f) :
    Tendsto (fun v => tangent cs ws f v / M22.stock (cs v.1)) (U : Filter Trial)
      (𝓝 (limit cs ws U (FHE.grad f))) := by
  obtain ⟨K,g⟩ := gradient_nice p
  exact h.work (fun m => by rw [(r.normal.sq.old.pri m).same.2.2.1];exact u.g11.1.le)
    (light r u hm hd) g (approximate h.selected r p g)

#print axioms tangent_lim
end FH.H22
