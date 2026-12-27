/- Test geometry and the surface cost at scale D/N. -/
import FH.M22_Signs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}

def Small (R : Box) (s : ℝ) := (R.L1:ℝ) ≤ 8*s ∧ (R.L2:ℝ) ≤ 8*s ∧ R.len ≤ 8*s

def stock (c : Case) := c.a * c.D^3

theorem time_eq (c : Case) : c.T = c.a^2*c.D^3 := rfl

structure Frame (c : Case) (N W s t : ℝ) (I : Finset ι) (f : ι → Box) : Prop where
  div : N*s = c.D
  size : 1 ≤ s
  depth : 1 ≤ N
  quota : 1 ≤ W
  count : (I.card:ℝ) ≤ W*c.T
  surface : c.D^(2+c.P.σ) * N ≤ W*c.T
  area : c.D^(2+c.P.σ) * I.card ≤ W*c.T*N^2
  sep : (I:Set ι).PairwiseDisjoint (fun i => region (f i))
  box : ∀ i ∈ I, Small (f i) s
  vol : t^2 * (∑ i ∈ I, (f i).vol) ≤ 64*W*c.D^3
  tilt : 0 < t
  little : c.a*t ≤ 1/2

theorem Frame.fits (h : Frame c N W s t I f) : s ≤ c.D := by
  rw [←h.div];exact le_mul_of_one_le_left (zero_le_one.trans h.size) h.depth

theorem Frame.positive (h : Frame c N W s t I f) : 0 < c.D :=
  one_pos.trans_le (h.size.trans h.fits)

theorem power (h : Frame c N W s t I f) :
    c.D^(2+c.P.σ) = c.D^2*c.D^c.P.σ := by
  rw [Real.rpow_add h.positive,Real.rpow_two]

#print axioms Frame.positive
end FH.M22
