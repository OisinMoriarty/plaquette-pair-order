/-
Coarse visibility throughout the spatial and temporal neighbours of an interior point.
-/
import FH.CY_Chart
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}

variable {d J : ℕ} [NeZero d] [NeZero J]
  {S : Finset (RC d J)} {h : HB d J} {p : Pl d} {j : ℤ}

theorem rem_eq (J : ℕ) [NeZero J] (a : ℤ) :
    (((PA.tj J a).val:ℕ):ℝ) = (a:ℝ)-J*((a/J:ℤ):ℝ) := by
  have e : ((PA.tj J a).val:ℤ) = a-J*(a/J) := by
    simp only [PA.tj]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a (Nat.cast_ne_zero.mpr (NeZero.ne J))),
      Int.emod_def]
  exact_mod_cast e

theorem rem_cdf (J : ℕ) [NeZero J] (a b : ℤ) (u v : ℝ)
    (k : |(a:ℝ)+u-(b+v)| ≤ 4) :
    |cdf J (((PA.tj J a).val:ℝ)+u-((PA.tj J b).val+v))| ≤ 4 := by
  refine (cdf_min (Nat.cast_pos.mpr (NeZero.pos J)) _ (b/J-a/J)).trans ?_
  rw [rem_eq,rem_eq]
  push_cast
  convert k using 2
  ring

def closeSite (x y : Site) := |x.1-y.1| ≤ 1 ∧ |x.2-y.2| ≤ 1

theorem close_self (x : Site) : closeSite x x := by simp [closeSite]

theorem collar (z : zone S (tp d x) t) (r : closeSite y x)
    (k : ⌊t⌋ - 1 ≤ j) (l : j ≤ ⌊t⌋) : (tp d y,PA.tj J j) ∈ hul S := by
  have k' : (⌊t⌋:ℝ)-1 ≤ j := by exact_mod_cast k
  have l' : (j:ℝ) ≤ ⌊t⌋ := by exact_mod_cast l
  have a : |(y.1:ℝ)+0-(x.1+0)| ≤ 4 := by
    rw [add_zero,add_zero];exact_mod_cast r.1.trans (show (1:ℤ) ≤ 4 by decide)
  have b : |(y.2:ℝ)+0-(x.2+0)| ≤ 4 := by
    rw [add_zero,add_zero];exact_mod_cast r.2.trans (show (1:ℤ) ≤ 4 by decide)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl (z _ ?_)⟩
  rw [cellR]
  split
  · simp only [dP,pos,reduceCtorEq,↓reduceIte,show (2:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 1 by decide,Option.some.injEq]
    refine max_le (rem_cdf d _ _ _ _ a) (max_le (rem_cdf d _ _ _ _ b) ?_)
    rw [add_assoc,add_assoc]
    apply rem_cdf;rw [abs_le];push_cast;constructor <;> linarith
  simp only [dP,pos,reduceCtorEq,↓reduceIte]
  refine max_le (rem_cdf d _ _ _ _ a) (max_le (rem_cdf d _ _ _ _ b) ?_)
  rw [add_assoc,add_assoc]
  apply rem_cdf;rw [abs_le];constructor <;> linarith

#print axioms collar
end FH.CY
