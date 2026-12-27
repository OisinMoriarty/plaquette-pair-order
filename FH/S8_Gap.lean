/-
FH.S8_Gap. The log cost of successive gaps decreases when
restricting the clock to a piece.
-/
import FH.S8_Prog
noncomputable section
namespace FH.S8
open FH FH.R7
variable {q : ℝ} {l l' : List ℝ}

def bill (q g : ℝ) : ℝ := logp (q/g)

theorem bill_nn (q g : ℝ) : 0 ≤ bill q g := le_max_left _ _

theorem anti (hq : 0 < q) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : bill q b ≤ bill q a :=
  max_le_max le_rfl (Real.log_le_log (div_pos hq (ha.trans_le hb))
    (div_le_div_of_nonneg_left hq.le ha hb))

theorem sub_gap (hq : 0 < q) (h : l.Sublist l') (hl : l'.Pairwise (· < ·)) :
    gsm (bill q) l ≤ gsm (bill q) l' ∧
       ∀ a, (a::l').Pairwise (· < ·) → gsum (bill q) a l ≤ gsum (bill q) a l' := by
  induction h with
  | slnil => exact ⟨le_rfl,fun _ _ => le_rfl⟩
  | @cons l m t h ih =>
    obtain ⟨x,y⟩ := ih (List.pairwise_cons.mp hl).2
    constructor
    · refine x.trans ?_
      cases m with
      | nil => exact le_rfl
      | cons b m => exact le_add_of_nonneg_left (bill_nn _ _)
    · intro a ha
      refine (y a (ha.sublist (List.Sublist.cons₂ _ (List.Sublist.cons t (List.Sublist.refl m))))).trans ?_
      cases m with
      | nil => exact le_add_of_nonneg_left (bill_nn _ _)
      | cons b m =>
        have at' := (List.pairwise_cons.mp ha).1 t List.mem_cons_self
        have tb := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
        have ab := anti hq (sub_pos.mpr tb) (show b-t ≤ b-a by linarith)
        simp only [gsum]
        linarith [bill_nn q (t-a)]
  | @cons₂ l m t h ih =>
    obtain ⟨_,y⟩ := ih (List.pairwise_cons.mp hl).2
    exact ⟨y t hl, fun _ _ => add_le_add le_rfl (y t hl)⟩

theorem sorted_sub {l m : List ℝ} (h : l.Sublist m) (nd : m.Nodup) :
    (l.mergeSort fun a b => decide (a ≤ b)).Sublist (m.mergeSort fun a b => decide (a ≤ b)) := by
  classical
  let s := fun t : List ℝ => t.mergeSort fun a b => decide (a ≤ b)
  have p : ∀ v, (s v).Perm v := fun v => List.mergeSort_perm _ _
  have sort : ∀ v, (s v).Pairwise (· ≤ ·) := by
    intro v
    refine (List.sorted_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (fun a b c h1 h2 => ?_) (fun a b => ?_) v).imp fun h => by simpa using h
    · simp only [decide_eq_true_eq] at *; exact h1.trans h2
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  let u := (s m).filter fun t => t ∈ l
  have e : s l = u := by
    refine List.eq_of_perm_of_sorted (r := (· ≤ ·)) ?_ (sort _) ((sort m).filter _)
    refine (List.perm_ext_iff_of_nodup ((p l).nodup_iff.mpr (nd.sublist h))
      (((p m).nodup_iff.mpr nd).filter _)).2 ?_
    intro t
    simp only [List.mem_filter,(p m).mem_iff,(p l).mem_iff,decide_eq_true_eq]
    exact ⟨fun ht => ⟨h.subset ht,ht⟩,And.right⟩
  change (s l).Sublist (s m)
  rw [e]
  exact List.filter_sublist

#print axioms sub_gap
#print axioms sorted_sub
end FH.S8
