/-
A support in a periodic ball has a lift of diameter at most twice the prescribed radius, plus two.
-/
import FH.CY_QSum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

def nearest (n : ℕ) (x : ℤ) (a : ℝ) : ℤ :=
  x - n * round (((x:ℝ)-a)/n)

def recentered (a : V3) (v : Pl d × Fin J) : Cell :=
  let z := centerCell v
  ((nearest d z.1.1 a.1,nearest d z.1.2 a.2.1),nearest J z.2 (a.2.2 - 1/2))

theorem near_mod (n : ℕ) (x : ℤ) (a : ℝ) : (n:ℤ) ∣ x-nearest n x a := by
  simp [nearest]

theorem near_reduced (a : V3) (v : Pl d × Fin J) :
    reduceCell d J (recentered a v) = v := by
  refine Eq.trans ?_ (center_reduced v)
  exact cell_mod.mpr ⟨⟨near_mod _ _ _,near_mod _ _ _⟩,near_mod _ _ _⟩

theorem nearest_close (n : ℕ) (x : ℤ) (a : ℝ) :
    |(nearest n x a:ℝ)-a| = |cdf n ((x:ℝ)-a)| := by
  unfold nearest cdf
  push_cast
  rw [sub_right_comm]

omit [NeZero d] [NeZero J]

theorem local_near (h : dP d J (pos (FH.SY.z0 v)) a ≤ R) :
    let z := recentered a v
    |(z.1.1 : ℝ) - a.1| ≤ R ∧ |(z.1.2 : ℝ) - a.2.1| ≤ R ∧
      |(z.2:ℝ) - (a.2.2-1/2)| ≤ R := by
  obtain ⟨ha,hu⟩ := max_le_iff.mp h
  obtain ⟨hb,hc⟩ := max_le_iff.mp hu
  simp only [pos, reduceCtorEq, if_false, add_zero] at ha hb hc
  dsimp only [recentered,centerCell]
  rw [nearest_close,nearest_close,nearest_close]
  push_cast
  rw [show (v.2:ℝ)-(a.2.2-1/2) = v.2+1/2-a.2.2 by ring]
  exact ⟨ha,hb,hc⟩

theorem short_axis {x y : ℤ} {a : ℝ} (hx : |(x:ℝ)-a| ≤ R) (hy : |(y:ℝ)-a| ≤ R) :
    ((x-y).natAbs : ℝ) ≤ 2*R := by
  have h : |(x:ℝ)-y| ≤ 2*R := abs_le.mpr (by
    constructor <;> linarith [abs_le.mp hx,abs_le.mp hy])
  simpa only [Int.cast_natAbs,Int.cast_abs,Int.cast_sub] using h

theorem local_dist (h : dP d J (pos (FH.SY.z0 v)) a ≤ R)
    {u : Pl d × Fin J} (h' : dP d J (pos (FH.SY.z0 u)) a ≤ R) :
    (cdist (recentered a u) (recentered a v) : ℝ) ≤ 2*R := by
  obtain ⟨h₁,h₂,h₃⟩ := local_near h
  obtain ⟨h₁',h₂',h₃'⟩ := local_near h'
  rw [cdist,Nat.cast_max,Nat.cast_max]
  exact max_le (max_le (short_axis h₁' h₁) (short_axis h₂' h₂)) (short_axis h₃' h₃)

#print axioms local_dist
end FH.CY.GT
