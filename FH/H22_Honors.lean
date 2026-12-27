import FH.H22_Actual
import FH.H22_Discount
import FH.H22_Tangent
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {a u : Node}
    {C D L M N T K W t s d z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {l : FluxSys} {Z : ℝ}
open FH.V22
variable (h : Sharp rk Y cs ws es n U Z q (Cost q ℓ l).toReal)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (reg : V22.Regular cs) (y : FixOk Y) (rank : FH.RankOk rk)
    (cn : FH.U.Need_CapsNear rk Y) (x : V22.Trace cs ws l N)
include h r reg y rank cn x

variable (hm : FH.U.MeasOk rk) (hd : 26 ≤ Df0)
include hm hd

theorem honors (s : Sign U ws σ) :
    FHE.V16.Honors (limit cs ws U) l σ ℓ (uv U (dues Y cs ws)) := by
  intro ψ w
  have a := raw_lim h r reg y rank cn x w.1
  have b := tangent_lim h.toSeries r y hm hd w.1
  have c := h.limit_dues r.density (dues_nn h.selected r reg y)
  refine le_of_tendsto_of_tendsto (a.sub b) c ?_
  filter_upwards [genuine h.selected r,discount h.selected r reg y s w] with v live bound
  simp only [raw,tangent,live.identity (ac live.cube.1 w.1),
    add_div,add_sub_cancel_left]
  exact bound

theorem represented (u : 0 ≤ N) :
    ∃ J, FHE.V16.Current q cq Cq N J ∧
      ∀ f, Continuous f → FHE.ip FHE.Q J f = limit cs ws U f := by
  obtain ⟨σ,s⟩ := choice U ws
  exact G22.current h r.density u x (s.out h.selected r reg x) r.nonzero
    (dues_nn h.selected r reg y) (honors h r reg y rank cn x hm hd s)

#print axioms honors
#print axioms represented
end FH.H22
