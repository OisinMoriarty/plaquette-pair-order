/- Uniform deterministic bound on the number of uncrowded event positions in a single propagation cone. -/
import FH.I17_Immobile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}

abbrev Mark := Site × ℝ

def center (fl : FreeList) (i : Fin fl.1) : Mark := (anchor (fl.2.2 i),fl.2.1 i)
def cellID (n : ℕ) (fl : FreeList) (i : Fin fl.1) : Cell :=
  (anchor (fl.2.2 i),clock n (fl.2.1 i))

def surrounds (n : ℕ) (z a : Mark) : Prop :=
  Near z.1 a.1 (reach n) ∧ |z.2 - a.2| ≤ 2*(n:ℝ)^2

def row (x : ℤ) (n : ℕ) := Finset.Icc (x - n) (x + n)

def spread (n : ℕ) (z : Mark) : Finset Cell :=
  (row z.1.1 (reach n) ×ˢ row z.1.2 (reach n)) ×ˢ row (clock n z.2) (2*n^4+1)

theorem row_card (i : ℤ) (n : ℕ) : (row i n).card = 2*n+1 := by
  rw [row,Int.card_Icc]
  omega

theorem row_mem : i ∈ row j n ↔ (j-i).natAbs ≤ n := by
  rw [row,Finset.mem_Icc]
  omega

theorem spread_mem {z : Mark} {i : Fin fl.1} (h : surrounds n z (center fl i)) :
    cellID n fl i ∈ spread n z := by
  unfold spread cellID
  simp only [Finset.mem_product,row_mem]
  refine ⟨h.1,?_⟩
  obtain ⟨a,b⟩ := abs_le.mp h.2
  change -(2 * (n:ℝ)^2) ≤ z.2 - fl.2.1 i at a
  change z.2 - fl.2.1 i ≤ 2 * (n:ℝ)^2 at b
  have e := clock_span (show fl.2.1 i ≤ z.2 + 2*(n:ℝ)^2 by linarith)
  have f := clock_span (show z.2 ≤ fl.2.1 i + 2*(n:ℝ)^2 by linarith)
  unfold ticks at e f
  omega

theorem spread_card (hn : 0 < n) (z : Mark) : (spread n z).card ≤ 1183*n^14 := by
  simp only [spread,Finset.card_product,row_card,reach]
  have h : 2*(6*n^5)+1 ≤ 13*n^5 := by linarith [show 0 < n^5 by positivity]
  have g : 2*(2*n^4+1)+1 ≤ 7*n^4 := by linarith [show 0 < n^4 by positivity]
  exact (Nat.mul_le_mul (Nat.mul_le_mul h h) g).trans_eq (by ring)

#print axioms spread_mem
#print axioms spread_card
end FH.I17
