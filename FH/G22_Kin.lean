import FH.G22_Coord
import FH.G22_Pairs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

def blocks (Q : Box) (j : ℕ) := cell Q (Q.s / 2^j) (last j)
def boardN (j : ℕ) := cells (last j)
def panel (Q : Box) (j : ℕ) := Fits Q (Q.s / 2^j) (last j)

theorem panel.cut (h : panel Q j) : Cut (boardN j) (blocks Q j) Q := cutting_cells h

def layer (Q : Box) (j : ℕ) :=
  pairs (boardN j) (blocks Q j) (boardN (j+1)) (blocks Q (j+1))

def grains (Q : Box) (j : ℕ) := cuts (blocks Q j) (blocks Q (j+1))

theorem spanClose (h : 0 < d) (p : Span d t n) (r : Span (d/2) t m) :
    2*n ≤ m+3 ∧ m ≤ 2*n+3 := by
  have a : 2*(n:ℝ)*d ≤ ((m:ℝ)+3)*d := by linarith [p.1,r.2]
  have b : (m:ℝ)*d ≤ (2*(n:ℝ)+3)*d := by linarith [p.2,r.1]
  exact_mod_cast And.intro (le_of_mul_le_mul_right a h) (le_of_mul_le_mul_right b h)

def Kin (i p : Ix) := ∀ o : Fin 3, 2*index i o ≤ index p o+3 ∧ index p o ≤ 2*index i o+3

theorem related {z : Ix × Ix} (h : panel Q j) (u : panel Q (j+1)) (e : z ∈ layer Q j) :
    Kin z.1 z.2 := by
  obtain ⟨⟨a,b⟩,x,g,w⟩ := pairs_mem.mp e
  intro o
  have s := near u b w o
  rw [pow_succ,div_mul_eq_div_div] at s
  exact spanClose (Fits.size h).pos (near h a g o) s

#print axioms related
end FH.G22
