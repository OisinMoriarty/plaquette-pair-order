/-
Only successive crossing gaps are needed. There is no closing action before the end of the core, and the first preparation may use a half-unit buffer.
-/
import FH.RS16_Insert
import FH.R7_D4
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

variable {D Cq Ce : ℝ}

def scale (D Cq : ℝ) : ℝ := D ^ (-2:ℝ) / Cq
def gap (D Cq x : ℝ) := logp (scale D Cq / x)
structure Budget (D Cq Ce : ℝ) (l : List ℝ) : Prop where
  ordered : l.Pairwise (· < ·)
  size : (l.length:ℝ) ≤ Ce * D^2
  sum : gsm (gap D Cq) l ≤ Ce * D^2

theorem scale_pos (hD : 0 < D) (hq : 0 < Cq) : 0 < scale D Cq := by
  unfold scale;positivity

theorem lam_le {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    lam1 x ≤ logp (q/x) + |Real.log q| := by
  rw [lam1,logp,logp,Real.log_div hq.ne' hx.ne',Real.log_div one_ne_zero hx.ne',Real.log_one]
  refine max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
  linarith [le_max_right (0:ℝ) (Real.log q-Real.log x),neg_le_abs (Real.log q)]

def sideCharge (P : Params) (D Cq Ce : ℝ) :=
  5 * (Rate P 5 + Real.log 2 + Ce * D^2 * (1 + Rate P 5 + |Real.log (scale D Cq)|))

theorem side_bound (P : Params) (hD : 0 < D) (hq : 0 < Cq)
    (e : Budget D Cq Ce (req.map Prod.fst))
    (time : ∀ q ∈ req, 1/2 < q.1) :
    sides P 0 req ≤ sideCharge P D Cq Ce := by
  let l := req.map Prod.fst
  have c : 0 ≤ Rate P 5 + |Real.log (scale D Cq)| :=
    add_nonneg (rate_nonneg _ _) (abs_nonneg _)
  have j := gsm_le (f := fun x => Rate P 5 + lam1 x) (f' := gap D Cq)
    c (fun x hx => by
      have hi := lam_le (scale_pos hD hq) hx
      unfold gap;linarith) e.ordered
  have k := mul_le_mul_of_nonneg_right e.size c
  have i : gsm (fun x => Rate P 5 + lam1 x) l ≤ Ce*D^2 * (1+Rate P 5+|Real.log (scale D Cq)|) := by
    unfold l
    linarith [e.sum]
  have u : ∀ x ∈ l, 1/2 < x := by
    intro x hx
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hx
    exact time _ hq'
  unfold sides sideCharge
  change 5 * gsum _ 0 l ≤ _
  have p := rate_nonneg P 5
  have p' := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  generalize l = l' at i u ⊢
  cases l' with
  | nil => simp only [gsum,gsm] at i ⊢;linarith
  | cons x l =>
    have f : lam1 (x-0) ≤ Real.log 2 := by
      have z := lam1_le (q:=1/2) (by norm_num) (by norm_num)
        (show 1/2 ≤ x - 0 by simpa using (u x List.mem_cons_self).le)
      norm_num at z
      simpa using z
    simp only [gsum,gsm] at i ⊢
    linarith
#print axioms side_bound
end FH.RS16
