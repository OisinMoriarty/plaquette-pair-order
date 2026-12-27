import FH.H22_Inner
import FH.H22_Identity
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

def actualWall (P : Params) (Q : Box) (lam : Record) (φ : Energy) :=
  B.bdry Q P.ν φ lam.wlo lam.whi - (lam.acts.map (pulse φ)).sum

def capBill (rk : RankRule) (Q : Box) (G : Graph) (φ : Energy) :=
  ∑ e, if Crossing Q G e then pulse φ (capOf rk Q G e) else 0

theorem split_caps (l : List Action) (f : Action → ℝ) :
    (l.map f).sum = ((l.filter (fun a => a.kind ≠ .cap)).map f).sum +
      ((l.filter (fun a => a.kind = .cap)).map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases e : b.kind = .cap <;>
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons] <;> simp [e] <;> ring

theorem Genuine.cash (h : Genuine rk c w fl) (φ : Energy) :
    actualWall c.P w.Q w.wall φ - rawWall c w φ =
      openEdge w.Q w.G φ - capBill rk w.Q w.G φ := by
  have a : (w.wall.acts.map (pulse φ)).sum = retained φ w.wall + capBill rk w.Q w.G φ := by
    rw [split_caps,retained]
    have z := (h.caps.map (pulse φ)).sum_eq
    rw [Record.caps] at z
    rw [z,capsOf,List.map_map,from_range]
    rfl
  rw [actualWall,rawWall,a]
  ring

theorem Genuine.tally (h : Genuine rk c w fl) :
    (Finset.univ.filter (Crossing w.Q w.G)).card = w.wall.caps.length := by
  rw [h.caps.length_eq,capsOf,List.length_map,finite_card]

theorem Genuine.slots (h : Genuine rk c w fl) (p : FH.RankOk rk)
    {e} (a : Crossing w.Q w.G e) : rk w.Q w.G e ≤ Ms w.Q.s :=
  ((p _ _ (h.tally.trans_le h.wall.2.2.1.2.1)).1 e a).2

#print axioms Genuine.cash
#print axioms Genuine.slots
end FH.H22
