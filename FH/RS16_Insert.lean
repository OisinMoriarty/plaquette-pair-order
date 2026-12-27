/-
Mass of the side schedules and of the closing seam. The estimates hold inside a fixed fibre of the integral over core actions.
-/
import FH.RS16_Mass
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

theorem insert (P : Params) (ha : 0 ≤ h) (L : List FreeEvent)
    (r : List (Timed × List FreeEvent)) (ht : Inc b a r)
    (he : ∀ e ∈ evs L r, e.ok R) (hl : (evs L r).length ≤ n)
    (hw : (go L w).bind (goA r) = some v)
    (hr : ∀ M ∈ L :: r.map Prod.snd, Rate P M.length ≤ U)
    (hY : cst b U a L r ≤ Y) (hB : B.Countable)
    (pay : Pays P (Real.exp (-h)) a b R w v (r.map Prod.fst) n B K G) :
    K * er (Real.exp (-(n*h + Y))) ≤ J a b G := by
  have h0 := (Real.exp_pos (-h)).le
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have pins' : (pins (evs L r) : ℝ) ≤ n := by
    exact_mod_cast (List.countP_le_length.trans hl : pins (evs L r) ≤ n)
  have cost := pg_ge P h0 h1 r a L ht hr
  rw [← Real.exp_nat_mul,← Real.exp_add] at cost
  have cp := mul_le_mul_of_nonneg_right pins' ha
  have z : Real.exp (-(n*h + Y)) ≤ _ := le_trans (Real.exp_le_exp.mpr (by linarith :
    -(n*h + Y) ≤ (pins (evs L r):ℝ) * -h + -cst b U a L r)) cost
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal z) (zero_le K))
    (mass P h0 (pg b a L r) ?_ (pg_blt _ _ _ ht) ?_ ?_ ?_ hB ?_ pay)
  · rw [pg_acs]
  · exact fun q hq => (pg_frs _ _ _ ht q hq).2
  · exact fun q hq => he _ (pg_frs _ _ _ ht q hq).1
  · rw [pg_run,hw]
  rw [pg_len];exact hl

def sides (P : Params) (a : ℝ) (req : List (ℝ × Unit1)) : ℝ :=
  5 * gsum (fun g => Rate P 5 + lam1 g) a (req.map Prod.fst)

theorem insert_sides (P : Params) (ha : 0 ≤ h) (hab : a < b) (ready : Ready R req)
    (ord : (req.map Prod.fst).Pairwise (· < ·))
    (time : ∀ q ∈ req, a < q.1 ∧ q.1 < b) (hB : B.Countable)
    (pay : ∀ v, Pays P (Real.exp (-h)) a b R w v (req.map tm) (5*req.length) B K G) :
    K * er (Real.exp (-((5*req.length:ℕ)*h + sides P a req))) ≤ J a b G := by
  obtain ⟨v,L,r,hr,hw,he,sz⟩ := attend ready w
  have inc : Inc b a r := by
    refine inc_of ?_ ?_ hab
    · rw [hr,List.pairwise_map]
      exact List.pairwise_map.mp ord
    rw [hr]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact time y hy
  have len : r.length = req.length := by simpa using congrArg List.length hr
  refine insert P ha _ _ inc he ?_ hw (U := Rate P 5) ?_ ?_ hB ?_
  · simpa only [len,Nat.add_zero] using sz.len
  · exact fun M hM => rate_mono P (Szt.all le_rfl (by decide) sz _ hM)
  · have f := cst_t (T:=b) (rate_nonneg P 5) r a L sz
    have eq : r.map (fun q => q.1.t) = req.map Prod.fst := by
      simpa [tm,Function.comp_def] using congrArg (List.map Timed.t) hr
    simpa [sides,eq] using f
  rw [hr]
  exact pay v

theorem insert_seam (P : Params) (ha : 0 ≤ h) (hab : 1 ≤ b - a) (root : rooted R)
    (par : parity R w = parity R v) (out : ∀ x ∉ R, w x = v x)
    (hB : B.Countable) (pay : Pays P (Real.exp (-h)) a b R w v [] (5*R.card) B K G) :
    K * er (Real.exp (-((5*R.card:ℕ)*h + (5*R.card:ℕ)*Rate P (5*R.card)))) ≤ J a b G := by
  obtain ⟨L,he,hl,_,hw⟩ := sweep _ root le_rfl par out
  have eq : evs L [] = L := by simp [evs]
  refine insert P ha L [] (show a < b by linarith) (by rwa [eq]) (by rwa [eq])
    (by rw [hw];rfl) (U := Rate P (5*R.card)) ?_ ?_ hB pay
  · simpa using rate_mono P hl
  have gap : lam1 (b-a) = 0 := by
    unfold lam1 logp
    rw [max_eq_left]
    exact Real.log_nonpos (div_nonneg zero_le_one (by linarith))
      (one_div_le_one_div_of_le (by norm_num) hab |>.trans (by simp))
  rw [cst,gap,add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (rate_nonneg _ _)
#print axioms insert_seam
#print axioms insert_sides
end FH.RS16
