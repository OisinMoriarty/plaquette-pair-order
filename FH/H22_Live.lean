import FH.G22_All
import FH.B_Work
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
abbrev Energy := Site → ℝ → ℝ
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {B C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

structure Genuine (rk : RankRule) (c : Case) (w : Wit) (fl : FreeList) : Prop where
  cube : w.Q.IsCube ∧ w.Q.s = c.D
  graph : FH.U.GraphOk w.Q w.G
  wall : Admitted c.P c.H w.Q w.wall
  caps : w.wall.caps.Perm (capsOf rk w.Q w.G)
  timed : fl.2.1 ∈ simplex w.Q fl.1
  raw : piece c w c.g fl ≠ 0

theorem genuine (h : V22.Selected rk cs ws es n U)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) :
    ∀ᶠ v in (U : Filter V22.Trial), Genuine rk (cs v.1) (ws v.1) v.2 := by
  filter_upwards [h.support] with v a
  obtain ⟨p,hu⟩ := a
  have f := r.fails v.1
  exact ⟨f.cube,f.graph.1,f.adm.2.1,f.adm.2.2,hu.1,
    right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hu.2))⟩

theorem Genuine.moves (h : Genuine rk c w fl) (i) :
    (fl.2.2 i).ok w.Q.sites :=
  (FH.Fin.weight_ne h.raw).1 i

#print axioms genuine
end FH.H22
