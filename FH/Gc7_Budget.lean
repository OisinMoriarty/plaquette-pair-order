/-
FH.Gc7_Budget. Uniform slack for the two event tails.
-/
import FH.Gc7_Strip
import FH.Sc7_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' : ℝ}

/-- Uniform cost separation with A=x*T and a paid change of activity exp(1). -/
structure Room (x T L C W J N I : ℝ) : Prop where
  act : 1 ≤ x*L
  frac : x ≤ 1
  large : 16 ≤ x*T
  cost : C+1 ≤ x*T/32
  loss : W - (x*L-1)*(x*T/64) ≤ -J-(L-1)*N-2
  side : J ≤ I

theorem free_room (x0 : 0 ≤ x) (x1 : x ≤ 1) (t0 : 0 ≤ T)
    (l0 : 0 ≤ L) (n0 : 0 ≤ N)
    (l : 512*(|a|+|b'|+2) ≤ x^2*L)
    (n : 512*(N+1) ≤ x^2*T)
    (c : 32*(C+1) ≤ x^2*T)
    (w : W ≤ |a| *T) (j' : J ≤ |b'| *T) (j : J ≤ I) :
    Room x T L C W J N I := by
  have p : 0 ≤ x^2 := sq_nonneg _
  have d : x^2 ≤ x := by nlinarith
  have d1 := d.trans x1
  have dl := mul_le_mul_of_nonneg_right d l0
  have dt := mul_le_mul_of_nonneg_right d t0
  have s : 512 ≤ x^2*L := by linarith only [l,abs_nonneg a,abs_nonneg b']
  have h : 2 ≤ L := by linarith only [s,mul_le_mul_of_nonneg_right d1 l0]
  have t : 1 ≤ T := by linarith only [n,n0,mul_le_mul_of_nonneg_right d1 t0]
  refine ⟨by linarith only [s,dl],x1,by linarith only [n,n0,dt],by linarith only [c,dt],?_,j⟩
  have t1 := mul_le_mul_of_nonneg_right l t0
  have n1 := mul_le_mul_of_nonneg_left n l0
  have half := mul_le_mul_of_nonneg_right (show x*L/2 ≤ x*L-1 by linarith only [s,dl])
    (show 0 ≤ x*T by positivity)
  linarith only [t1,n1,half,w,j',t,h,n0,mul_nonneg p (mul_nonneg l0 t0)]

#print axioms free_room
end FH.Gc7
