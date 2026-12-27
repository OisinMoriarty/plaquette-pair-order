/-
  Passing from a full pairwise clock to the terminal timing condition.
  For a partial clock, summing over the retained raw times still works.
-/
import FH.SH_RMark
noncomputable section
namespace FH.QG.SH.R
open FH FH.X FH.Fin FH.R7 Finset
variable {P : Params} {W : Box} {lam r : Record} {I : Finset Face}
    {q : ℝ} {g : Face → Prop} {d : ℝ → ℝ}

theorem fee_nn (hd : Charges q lam.clock d) (I : Finset Face) (a : Action) :
    0 ≤ fee d I a := by
  unfold fee
  split
  · exact hd.nn _
  exact le_rfl

theorem fee_sum (I : Finset Face) (d : ℝ → ℝ) (l : List Action) :
    (l.map (fee d I)).sum =
      (((l.filter fun a => decide (a.f ∈ I ∧ a.kind ≠ .added)).map (·.t)).map d).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.f ∈ I ∧ a.kind ≠ .added <;> simp [fee,h] at ih ⊢ <;> exact ih

theorem root_tally (hd : Charges q lam.clock d) (hl : lam.clock.Nodup)
    (H : Clock P q lam W r I (relevant I)) : tally (fee d I) r ≤ (lam.clock.map d).sum := by
  classical
  let m := (r.acts.filter fun a => decide (a.f ∈ I ∧ a.kind ≠ .added)).map (·.t)
  have hm : m.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_filter]
    exact H.pair.imp fun h ha hb =>
      (h (.inl (of_decide_eq_true ha).1) (.inl (of_decide_eq_true hb).1)).1
  have sub : m.toFinset ⊆ lam.clock.toFinset := fun x hx => by
    obtain ⟨a,h,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨ha,hk⟩ := List.mem_filter.1 h
    exact List.mem_toFinset.2 (H.paid a ha (show a.f ∈ I ∧ a.kind ≠ .added from of_decide_eq_true hk))
  rw [tally,fee_sum,← List.sum_toFinset d hm,← List.sum_toFinset d hl]
  exact sum_le_sum_of_subset_of_nonneg sub fun x _ _ => hd.nn x

theorem timing (hd : Charges q lam.clock d) (h0 : 0 < q) (h1 : q ≤ 1)
    (hw : WellFormed W r) (H : Clock P q lam W r I (fun _ => True)) :
    Timing q (fee d I) W r := by
  have pp : r.acts.Pairwise fun a b => old I a ∧ old I b ∨ q ≤ |a.t-b.t| :=
    H.pair.imp fun h => (h trivial trivial).2
  refine ⟨h0,h1,?_,fun a ha => ?_,fee_nn hd I,fun a ha b hb h => ?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact H.pair.imp fun h => (h trivial trivial).1
  · obtain ⟨-,ha0,ha1,-⟩ := hw a ha
    have hl := H.plane a ha trivial 0 (Nat.zero_le _)
    have hr := H.plane a ha trivial _ le_rfl
    simp [tplane,abs_of_pos (sub_pos.2 ha0)] at hl
    have ht (j : ℕ) : tplane W j (2^j) = W.t1 := by
      simp [tplane, Box.t1]
    rw [ht,abs_sub_comm,abs_of_pos (sub_pos.2 ha1)] at hr
    exact ⟨hl,hr⟩
  have hs : Symmetric (fun a b => old I a ∧ old I b ∨ q ≤ |a.t-b.t|) := by
    intro x y
    beta_reduce
    rw [abs_sub_comm,and_comm]
    exact id
  have hn : a ≠ b := by intro e; subst b; exact lt_irrefl _ h
  rcases List.Pairwise.forall hs pp ha hb hn with ⟨h1a,h1b⟩ | hq
  · unfold old at h1a
    rw [fee,if_pos h1a]
    exact (price h0 h1 (sub_pos.2 h)).trans
      (add_le_add le_rfl (hd.pay _ (H.paid a ha h1a) _ (H.paid b hb h1b) h))
  · rw [abs_sub_comm,abs_of_pos (sub_pos.2 h)] at hq
    have pn := fee_nn hd I a
    have pq := Real.log_nonneg (show 1 ≤ 1/q from (le_div_iff₀ h0).2 (by simpa using h1))
    exact max_le (add_nonneg pq pn) ((Real.log_le_log (by have := sub_pos.2 h; positivity)
      (one_div_le_one_div_of_le h0 hq)).trans (le_add_of_nonneg_right pn))

#print axioms timing
#print axioms root_tally
end FH.QG.SH.R
