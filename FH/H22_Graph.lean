import FH.H22_Live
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
    {B C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def hi (G : Graph) (e : Fin G.E) := G.node (G.edge e).hd
def lo (G : Graph) (e : Fin G.E) := G.node (G.edge e).tl
def valueAt (φ : Energy) (u : Node) := φ u.site u.time
def atQ (Q : Box) (φ : Energy) (u : Node) := if u.In Q then valueAt φ u else 0

def dotNodes (Q : Box) (G : Graph) (φ : Energy) (f : Node → ℤ) :=
  ∑ v, (f (G.node v) : ℝ) * atQ Q φ (G.node v)

def wire (G : Graph) (φ : Energy) (e : Fin G.E) :=
  ((G.edge e).ne : ℝ) * (valueAt φ (hi G e) - valueAt φ (lo G e))

def loose (Q : Box) (G : Graph) (φ : Energy) (e : Fin G.E) :=
  ((G.edge e).ne : ℝ) * (atQ Q φ (hi G e) - atQ Q φ (lo G e))

def openEdge (Q : Box) (G : Graph) (φ : Energy) :=
  ∑ e, if Crossing Q G e then loose Q G φ e else 0

theorem edges (Q : Box) (G : Graph) (φ : Energy) :
    (∑ e, loose Q G φ e) = aggregate Q G (wire G φ) + openEdge Q G φ := by
  rw [aggregate,openEdge,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases a : (hi G e).In Q <;> by_cases b : (lo G e).In Q <;>
    simp only [Full,Crossing,lo,hi] at a b ⊢ <;>
    simp [loose,wire,lo,hi,atQ,a,b]

#print axioms edges
end FH.H22
