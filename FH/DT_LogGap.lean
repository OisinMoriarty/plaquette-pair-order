/-
Charging the positive logarithm of every short gap to dyadic small-interval tests, including the gap through the seam.
-/
import FH.DT_Pay
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
open Classical
variable {m n H : ℕ} {q C : ℝ} {g : Times n → ℝ≥0∞}

def logPay (m : ℕ) (q : ℝ) (ts : Times n) := ∑' k : ℕ, pay m (q/2^k) ts

theorem log_cover {d : ℝ} (hq : 0 < q) (hd : 0 < d) {ts : Times n}
    (h : ∀ q' > 0, d < q' → 1 ≤ pay m q' ts) :
    er (logp (q/d)) ≤ logPay m q ts := by
  let b := ⌈Real.log (q/d)⌉₊
  have hb : logp (q/d) ≤ (b:ℝ) := max_le (Nat.cast_nonneg _) (Nat.le_ceil _)
  refine (ENNReal.ofReal_le_ofReal hb).trans (le_trans (b := ∑ _ ∈ Finset.range b, (1:ℝ≥0∞))
    (by simp) (le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum (Finset.range b))))
  intro k hk
  refine h _ (by positivity) ?_
  have v : (k:ℝ) < Real.log (q/d) := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
  have w : 2^k < q/d := by
    have e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) e k).trans_lt ?_
    rw [← Real.exp_nat_mul,mul_one,← Real.lt_log_iff_exp_lt (by positivity)]
    exact v
  rw [lt_div_iff₀ (by positivity),mul_comm]
  exact (lt_div_iff₀ hd).1 w

theorem adj_ex (l : List ℝ) (h : l.Pairwise (· < ·)) :
    ∀ d ∈ ((l.zip l.tail).map fun p => p.2 - p.1), ∃ t ∈ l, ∃ u ∈ l, t < u ∧ d = u-t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y v =>
      intro d hd
      simp only [List.tail_cons,List.zip_cons_cons,List.map_cons,List.mem_cons] at hd
      obtain ⟨a,b⟩ := List.pairwise_cons.1 h
      rcases hd with rfl|hd
      · exact ⟨x,by simp,y,by simp,a y List.mem_cons_self,rfl⟩
      · obtain ⟨t,ht,u,hu,e,f⟩ := ih b d hd
        exact ⟨t,List.mem_cons_of_mem _ ht,u,List.mem_cons_of_mem _ hu,e,f⟩

theorem count_gaps (m : ℕ) (l : List ℝ) : (cycGaps m l).length ≤ l.length+1 := by
  unfold cycGaps gaps
  rw [List.length_append]
  simp only [List.length_map,List.length_zip,List.length_mergeSort]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem gap_cover (m : ℕ) (hq : 0 < q) {ts : Times n} (ht : StrictMono ts)
    (rng : ∀ i, 0 < ts i ∧ ts i < m)
    (d : ℝ) (hd : d ∈ cycGaps m (List.ofFn ts)) :
    er (logp (q/d)) ≤ logPay m q ts := by
  have so : (List.ofFn ts).Pairwise (· < ·) := List.pairwise_ofFn.2 fun _ _ h => ht h
  unfold cycGaps gaps at hd
  rw [List.mergeSort_of_sorted (so.imp (fun h => by simpa using h.le))] at hd
  rcases List.mem_append.1 hd with h|h
  · obtain ⟨x,hx,y,hy,e,rfl⟩ := adj_ex _ so d h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.1 hy
    exact log_cover hq (sub_pos.2 e) fun _ hq' hd' => close_pay m hq' (rng i).1 (rng j).2 e hd'
  · split at h
    next x y hx hy =>
      obtain ⟨i,rfl⟩ := List.mem_ofFn.1 (List.mem_of_head? hx)
      obtain ⟨j,rfl⟩ := List.mem_ofFn.1 (List.mem_of_getLast? hy)
      rw [List.mem_singleton] at h
      subst d
      exact log_cover hq (by linarith [(rng i).1,(rng j).2]) fun _ _ hd' =>
        seam_pay m (rng i).1 (by linarith [(rng j).2])
    next => simp at h

theorem list_sum_le (l : List ℝ) (B : ℝ≥0∞) (h : ∀ x ∈ l, er x ≤ B) :
    er l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ B]
    exact ENNReal.ofReal_add_le.trans (add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))))

theorem gap_all {ts : Times n} (ht : StrictMono ts) (rng : ∀ i, 0 < ts i ∧ ts i < m)
    (P : Params) (x : Word) (ev : Fin n → FreeEvent) :
    gapX P m (tH x ts ev) ≤ ((n:ℝ≥0∞)+1) * logPay m (qpr P m) ts := by
  unfold gapX
  rw [show ((tH x ts ev).2.map (·.1)) = List.ofFn ts by rw [tH,List.map_ofFn]; rfl]
  refine (list_sum_le _ _ (fun z hz => ?_)).trans (mul_le_mul_right' ?_ _)
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.1 hz
    exact gap_cover m (Real.exp_pos _) ht rng d hd
  · rw [List.length_map]
    have e := count_gaps m (List.ofFn ts)
    rw [List.length_ofFn] at e
    exact_mod_cast e

end Alter
end FH.DT
#print axioms FH.DT.Alter.gap_all
