import FH.G22_Axis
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

def index (i : Ix) : Fin 3 → ℕ := ![i.1,i.2.1,i.2.2]
def relative (Q : Box) (x : V3) : Vec :=
  ![x.1-x0 Q,x.2.1-y0 Q,x.2.2-Q.t0]

def corner (j : ℕ) (i : Ix) : Vec := fun o => index i o / (2^j:ℝ)
def loc (Q : Box) (x : V3) : Vec := fun o => relative Q x o / Q.s

theorem cell_mem : i ∈ cells n ↔ (i.1 ≤ n ∧ i.2.1 ≤ n ∧ i.2.2 ≤ n) := by
  simp [cells,Nat.lt_succ_iff]

theorem idx (h : i ∈ cells n) (o : Fin 3) : index i o ≤ n := by
  obtain ⟨a,b,c⟩ := cell_mem.mp h
  fin_cases o <;> [exact a;exact b;exact c]

theorem near (h : Fits Q d n) (hi : i ∈ cells n) (hx : x ∈ region (cell Q d n i))
    (o : Fin 3) : Span d (relative Q x o) (index i o) := by
  obtain ⟨a,b,c⟩ := cell_mem.mp hi
  fin_cases o
  · exact near_axis h.size h.near a x.1 (b:=Q.x1) hx.1.1 hx.1.2
  · have e : |(Q.L2:ℝ)-(n+1:ℝ)*d| ≤ 128 := by rw [←h.cube.2.1];exact h.near
    exact near_axis h.size e b x.2.1 (b:=Q.x2) hx.2.1.1 hx.2.1.2
  · refine near_time h.size.pos i.2.2 x.2.2 Q.t0 hx.2.2.1 ?_
    have e : (cell Q d n i).len = d := if_pos h.size.pos
    have z := hx.2.2.2
    rw [Box.t1,e] at z
    exact z

#print axioms near
end FH.G22
