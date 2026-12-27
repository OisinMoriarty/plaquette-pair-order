import FH.H22_Pres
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

def path (w : Wit) (fl : FreeList) :=
  allActs (presG w.Q w.wall w.G) fl.2.1 fl.2.2

def work (c : Case) (w : Wit) (fl : FreeList) (φ dφ : Energy) :=
  B.Xpath w.Q c.P.ν φ dφ w.wall.wlo (path w fl) fl.2.1 fl.2.2 +
    aggregate w.Q w.G (wire w.G φ)

def pins (w : Wit) (fl : FreeList) (φ : Energy) :=
  B.pinWork φ fl.2.1 fl.2.2 + dotNodes w.Q w.G φ Node.src

def rawWall (c : Case) (w : Wit) (φ : Energy) :=
  B.bdry w.Q c.P.ν φ w.wall.wlo w.wall.whi -
    retained φ w.wall - openEdge w.Q w.G φ

theorem Genuine.identity (h : Genuine rk c w fl) (p : B.ACOn w.Q φ dφ) :
    rawWall c w φ = work c w fl φ dφ + pins w fl φ := by
  have a := pres_ok h.wall.1 w.G
  have y := B.work_identity p (fun z hz => (a z hz).1) (fun z hz => (a z hz).2)
    h.timed h.raw
  rw [pres,balance h.graph.toGraphOk] at y
  unfold rawWall work pins path
  linarith only [y]

#print axioms Genuine.identity
end FH.H22
