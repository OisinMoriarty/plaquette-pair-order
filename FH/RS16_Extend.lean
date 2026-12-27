/-
Integrate all completions of one fixed core path with crossing data. The lower bound holds for arbitrary measurable weights satisfying the pointwise comparison.
-/
import FH.RS16_Complete
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

theorem extend (P : Params) (ha : 0 ≤ h) (f : Frame Q d) (mG : MM G)
    (hD : 0 < D) (hq : 0 < Cq) (active : Active Q ts ev ct ce w v)
    (e : Budget D Cq Ce (List.ofFn ts))
    (pay : ∀ {l k : ℕ} {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}
        {st : Fin k → ℝ} {se : Fin k → FreeEvent},
        Complete Q d ts ev ct ce ot oe st se w v →
        K * massA P (Real.exp (-h)) oe * massA P (Real.exp (-h)) se ≤
          G (ms ts ev + (ms ct ce + (ms ot oe + ms st se)))) :
    K * er (Real.exp (-cost P D Cq Ce h d n)) ≤ J 0 d (finish G Q ts ev ct ce) := by
  let k := 5*(grid d).card
  let seam := er (Real.exp (-((k:ℝ)*h + k*Rate P k)))
  have h1 : 1 ≤ (d:ℝ) - Q.t1 := f.hi
  have h0 : 0 ≤ Q.t1 := by rw [Box.t1,f.t];linarith [Q.hlen]
  refine le_trans ?_ (temporal (mm_finish mG) h0 (show Q.t1 ≤ d by linarith))
  rw [cost,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_comm (er (Real.exp (-((5*n:ℕ)*h + sideCharge P D Cq Ce)))) _,← mul_assoc]
  have hB : (Set.range ts ∪ Set.range ct).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  refine insert_ext (w:=w) P ha f hD hq active.toCross e hB ?_
  intro u l ot oe op sep ook olen or'
  have runM := active.join active.inside ook active.live or'
  obtain ⟨par,out⟩ := (active.toCross.native f active.inside ook).restore runM
  change K * seam * massA P (Real.exp (-h)) oe ≤ _
  rw [mul_right_comm]
  refine insert_seam P ha h1 (grid_root f.hd) par out Set.countable_empty ?_
  intro j st se sp _ sok slen sr
  have done : Complete Q d ts ev ct ce ot oe st se w v :=
    { toActive := active, toFrame := f
      side := op, sep := sep, sideOk := ook, sideLen := olen
      seam := sp, seamOk := sok, seamLen := slen
      cycle := by rw [FH.Fin.run_append,runM];exact sr }
  beta_reduce
  rw [done.payment]
  exact pay done

#print axioms extend
end FH.RS16
