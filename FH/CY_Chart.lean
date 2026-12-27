/-
The translated support misses the three seams, even if its shape is irregular.
-/
import FH.CY_Shift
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

structure Chart (S : Finset (RC d J)) (Y : Finset Cell) : Prop where
  back : ∀ p ∈ hul S, ∃ z ∈ Y, (tp d z.1,tj J z.2) = p
  range : ∀ z ∈ Y, 1 ≤ z.1.1 ∧ z.1.1 < d ∧ 1 ≤ z.1.2 ∧ z.1.2 < d ∧ 1 ≤ z.2 ∧ z.2 < J

theorem chart (k : fits d J Y) (b : hul S = img d J Y) (hd : 16 ≤ d) (hJ : 16 ≤ J) :
    Chart S (shiftCells (sA d Y) (sT J Y) Y) := by
  refine ⟨fun p m => Finset.mem_image.mp (show p ∈ img d J Y by rwa [←b]),?_⟩
  intro z hz
  obtain ⟨⟨_,i,_,l⟩,_,j⟩ := k.2 z hz
  refine ⟨?_,i,?_,l,?_,j⟩ <;> obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  · have e : PA.lo Y (fun z => z.1.1) ≤ q.1.1 := by
      rw [PA.lo,dif_pos k.1];exact Finset.inf'_le _ hq
    change 1 ≤ q.1.1+(sA d Y).1
    simp only [sA];omega
  · have e : PA.lo Y (fun z => z.1.2) ≤ q.1.2 := by
      rw [PA.lo,dif_pos k.1];exact Finset.inf'_le _ hq
    change 1 ≤ q.1.2+(sA d Y).2
    simp only [sA];omega
  have e : PA.lo Y (fun z => z.2) ≤ q.2 := by
    rw [PA.lo,dif_pos k.1];exact Finset.inf'_le _ hq
  change 1 ≤ q.2+sT J Y
  unfold sT;omega

theorem Chart.window (c : Chart S Y) (e : (x,j) ∈ Y) : inW d x := by
  obtain ⟨a,b,f,g,_⟩ := c.range _ e
  exact ⟨le_trans (by decide) a,b,le_trans (by decide) f,g⟩

omit [NeZero J] in
theorem lift_eq {i j : ℤ} (hi : 1 ≤ i) (hi' : i < J) (hj : 0 ≤ j) (hj' : j ≤ J)
    (h : (i % J).toNat = (j % J).toNat) : i = j := by
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ i) hi'] at h
  rcases hj'.eq_or_lt with rfl|l
  · simp at h;omega
  rw [Int.emod_eq_of_lt hj l] at h
  omega

theorem Chart.lift (c : Chart S Y) (e : (tp d x,tj J j) ∈ hul S)
    (b : 0 ≤ x.1 ∧ x.1 ≤ d ∧ 0 ≤ x.2 ∧ x.2 ≤ d ∧ 0 ≤ j ∧ j ≤ J) :
    (x,j) ∈ Y := by
  obtain ⟨z,hz,q⟩ := c.back _ e
  obtain ⟨i,k,l,m,f,g⟩ := c.range z hz
  obtain ⟨a,a',b,b',s,t⟩ := b
  have r : z = (x,j) := Prod.ext (Prod.ext
    (lift_eq i k a a' (congrArg (fun y => y.1.1.val) q))
    (lift_eq l m b b' (congrArg (fun y => y.1.2.val) q)))
    (lift_eq f g s t (congrArg (fun y => y.2.val) q))
  rwa [←r]

#print axioms Chart.lift
end FH.CY
