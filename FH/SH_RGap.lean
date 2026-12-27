/-
  Each short-gap surcharge is attached to its first raw clock time.
  Passing to a sublist can only increase the gap following that time.
  This accounts for a physical clock gap once across the full tree.
-/
import FH.T8_Pot
noncomputable section
namespace FH.QG.SH.R
open FH FH.R7
variable {q x y a b c : ℝ} {l : List ℝ} {d : ℝ → ℝ}

def gapCost (q g : ℝ) := logp (q / g)
structure Charges (q : ℝ) (l : List ℝ) (d : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ d x
  pay : ∀ x ∈ l, ∀ y ∈ l, x < y → gapCost q (y-x) ≤ d x

theorem cost_mono (hq : 0 ≤ q) (ha : 0 < a) (h : a ≤ b) :
    gapCost q b ≤ gapCost q a := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · simp [gapCost]
  have hb := ha.trans_le h
  exact max_le_max le_rfl (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hq.le ha h))

theorem charge_sort (hq : 0 ≤ q) (h : l.Pairwise (· < ·)) :
    ∃ d, Charges q l d ∧ (l.map d).sum = gsm (gapCost q) l := by
  induction l with
  | nil => exact ⟨fun _ => 0, ⟨fun _ => le_rfl,by simp⟩,rfl⟩
  | cons x l ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.1 h
    obtain ⟨d,hd,he⟩ := ih hs
    cases l with
    | nil => exact ⟨fun _ => 0,⟨fun _ => le_rfl,by simp⟩,by simp [gsm,gsum]⟩
    | cons y l =>
      let d' (t : ℝ) := if t = x then gapCost q (y-x) else d t
      have hy := hx y List.mem_cons_self
      have old (t : ℝ) (ht : t ∈ y::l) : d' t = d t := if_neg (hx t ht).ne'
      have new : d' x = gapCost q (y-x) := if_pos rfl
      refine ⟨d',⟨fun t => ?_,fun t ht u hu htu => ?_⟩, ?_⟩
      · unfold d'
        split
        · exact le_max_left _ _
        exact hd.nn t
      · rcases List.mem_cons.1 ht with rfl | ht
        · rw [new]
          apply cost_mono hq (sub_pos.2 hy)
          rcases List.mem_cons.1 hu with rfl | hu
          · exact (lt_irrefl _ htu).elim
          rcases List.mem_cons.1 hu with rfl | hu
          · exact le_rfl
          linarith only [(List.pairwise_cons.1 hs).1 u hu]
        rw [old t ht]
        rcases List.mem_cons.1 hu with he | hu
        · exact (not_lt_of_ge (he.le.trans (hx _ ht).le) htu).elim
        exact hd.pay t ht u hu htu
      rw [List.map_cons,List.sum_cons,new,List.map_congr_left old,he]
      rfl

theorem charges (hq : 0 ≤ q) (h : l.Nodup) :
    ∃ d, Charges q l d ∧ (l.map d).sum = ((gaps l).map (gapCost q)).sum := by
  let m := l.mergeSort fun x y => decide (x ≤ y)
  have hp : m.Perm l := List.mergeSort_perm _ _
  have hm := List.Sorted.lt_of_le (List.sorted_mergeSort' (· ≤ ·) l) (hp.nodup_iff.2 h)
  obtain ⟨d,hd,he⟩ := charge_sort hq hm
  refine ⟨d,⟨hd.nn,fun x hx y hy => hd.pay x (hp.mem_iff.2 hx) y (hp.mem_iff.2 hy)⟩,?_⟩
  rw [← (hp.map d).sum_eq,he,gsm_gaps]

theorem price (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 < a) :
    lam1 a ≤ Real.log (1/q) + gapCost q a := by
  have h0 := Real.log_nonneg (show 1 ≤ 1/q from (le_div_iff₀ hq).2 (by linarith))
  unfold lam1 gapCost logp
  refine max_le (add_nonneg h0 (le_max_left _ _)) ?_
  calc
    _ = Real.log (1/q) + Real.log (q/a) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    _ ≤ _ := add_le_add_left (le_max_right _ _) _

#print axioms charges
end FH.QG.SH.R
