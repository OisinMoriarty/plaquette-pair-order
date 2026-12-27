/-
H18, transfer to the oscillation of R.  The conservation identity may
hold simultaneously in time, or just at each deterministic time pair
provided the selected version of B is almost surely right-continuous.
The proof in the latter case needs no regularity of the C primitives.
-/
import FH.Q84M_Sup

open MeasureTheory Filter Topology FH.HI FH.HR
noncomputable section
namespace FH.Q84M

private theorem right_le {v : ℝ → ℝ} {b : ℝ}
    (hv : ∀ t, 0 ≤ t → t < 1 → ContinuousWithinAt v (Set.Ici t) t)
    (h : ∀ t : ℚ, 0 ≤ (t : ℝ) → (t : ℝ) ≤ 1 → v t ≤ b)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : v x ≤ b := by
  rcases hx1.eq_or_lt with he | hl
  · rw [he]
    simpa using h 1 (by norm_num) (by norm_num)
  by_contra! hbad
  have hu : {t | b < v t} ∈ 𝓝[≥] x := (hv x hx hl).tendsto (lt_mem_nhds hbad)
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hu
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (lt_min hl hu)
  exact (not_lt_of_ge (h t (hx.trans ht.le) (lt_min_iff.mp ht').1.le))
    (hu' ⟨ht.le, (lt_min_iff.mp ht').2⟩)

/-- A single event controlling increments on rational times also controls
all real times, including the right endpoint 1 itself. -/
theorem rational_osc {v : ℝ → ℝ} {b : ℝ}
    (hv : ∀ t, 0 ≤ t → t < 1 → ContinuousWithinAt v (Set.Ici t) t)
    (h : ∀ s t : ℚ, 0 ≤ (s : ℝ) → (s : ℝ) ≤ t → (t : ℝ) ≤ 1 → |v t - v s| ≤ b)
    {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |v t - v s| ≤ b := by
  refine right_le (v := fun x => |v t - v x|)
    (fun x hx hx' => (continuousWithinAt_const.sub (hv x hx hx')).abs) ?_ hs hs1
  intro a ha ha'
  refine right_le (v := fun x => |v x - v a|)
    (fun x hx hx' => ((hv x hx hx').sub continuousWithinAt_const).abs) ?_ ht ht1
  intro d hd hd'
  rcases le_total (a : ℝ) (d : ℝ) with had | hda
  · exact h a d ha had hd'
  · dsimp only; rw [abs_sub_comm]
    exact h d a hd hda ha'

variable {L : ℕ} [NeZero L] {Q : HR.Path L} {k : ℕ}

/-- (H11) on one cell, with its deterministic test function fixed. -/
def ConservationAt (Q : HR.Path L) (k : ℕ) (g : HI.Site L → ℝ)
    (s t : ℝ) (ω : Q.Ω) : Prop :=
  ∑ x, g x * (Q.B x k t ω - Q.B x k s ω) =
    Q.X Q.C (fun e => g e.snd - g e.fst) k s t ω

/-- Pathwise form of (H11), allowing one null set for each fixed test. -/
def Simultaneous (Q : HR.Path L) (k : ℕ) : Prop :=
  ∀ g, ∀ᵐ ω ∂Q.ℙ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ConservationAt Q k g s t ω

/-- The per-time-pair form in HR.H_8b, restricted to rational times. -/
def RationalConservation (Q : HR.Path L) (k : ℕ) : Prop :=
  ∀ g, ∀ s t : ℚ, 0 ≤ (s : ℝ) → (s : ℝ) ≤ t → (t : ℝ) ≤ 1 →
    ∀ᵐ ω ∂Q.ℙ, ConservationAt Q k g s t ω

/-- Right continuity only inside the given cell. No hypothesis beyond t = 1. -/
def RightB (Q : HR.Path L) (k : ℕ) : Prop :=
  ∀ᵐ ω ∂Q.ℙ, ∀ (x : HI.Site L) (s : ℝ), 0 ≤ s → s < 1 →
    ContinuousWithinAt (fun t => Q.B x k t ω) (Set.Ici s) s

/-- Two sufficient ways to justify passing from (H11) to an oscillation. -/
def TimeInput (Q : HR.Path L) (k : ℕ) : Prop :=
  Simultaneous Q k ∨ (RationalConservation Q k ∧ RightB Q k)

theorem time_of_H8b {P : Fam} (h8 : H_8b P) (p : Pt) (hc : RightB (P p) k) :
    TimeInput (P p) k :=
  Or.inr ⟨fun g s t hs hst ht => h8 p g k s t hs hst ht, hc⟩

theorem Rt_right {ω : Q.Ω} (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (i : Link L)
    (hB : ∀ (x : HI.Site L) (s : ℝ), 0 ≤ s → s < 1 →
      ContinuousWithinAt (fun t => Q.B x k t ω) (Set.Ici s) s)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    ContinuousWithinAt (fun t => Rt Q f d i k t ω) (Set.Ici s) s := by
  unfold Rt
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  exact tendsto_finset_sum (f := fun x t => f i x * Q.B x k t ω)
    (a := fun x => f i x * Q.B x k s ω) Finset.univ fun x _ =>
    tendsto_const_nhds.mul (hB x s hs hs').tendsto

theorem Rt_eq_X (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (i : Link L)
    {s t : ℝ} {ω : Q.Ω} (h : ConservationAt Q k (f i) s t ω) :
    Rt Q f d i k t ω - Rt Q f d i k s ω =
      Q.X Q.C (fun e => f i e.snd - f i e.fst) k s t ω := by
  unfold ConservationAt at h
  unfold Rt
  rw [← h, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_sub]

/-- The second (H18) estimate reduces to the row gradient with no loss.
In the right-continuous case only the bound is extended from the rational
times, so the C primitives need not be continuous. -/
theorem osc_of_X (hT : TimeInput Q k)
    (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (i : Link L) {b : ℝ}
    (h : XBound Q Q.C k (fun e => f i e.snd - f i e.fst) b) :
    Q.SupL2 (fun s t ω => Rt Q f d i k t ω - Rt Q f d i k s ω) b := by
  rcases hT with ha | ⟨ha, hb⟩
  · refine sup_le h ?_
    filter_upwards [ha (f i)] with ω hω
    exact fun s t hs hst ht => (congrArg abs (Rt_eq_X f d i (hω s t hs hst ht))).le
  · obtain ⟨g, hg, hm, h0, he⟩ := h
    refine ⟨g, hg, ?_, h0, he⟩
    have hr : ∀ᵐ ω ∂Q.ℙ, ∀ s t : ℚ, 0 ≤ (s : ℝ) → (s : ℝ) ≤ t → (t : ℝ) ≤ 1 →
        ConservationAt Q k (f i) s t ω := by
      refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => ?_
      by_cases hc : 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ t ∧ (t : ℝ) ≤ 1
      · filter_upwards [ha (f i) s t hc.1 hc.2.1 hc.2.2] with ω hω
        exact fun _ _ _ => hω
      · exact Eventually.of_forall fun _ hs hst ht => False.elim (hc ⟨hs, hst, ht⟩)
    filter_upwards [hm, hr, hb] with ω hω hrω hbω
    intro s t hs hst ht
    refine rational_osc (Rt_right f d i hbω) ?_ hs (hst.trans ht) (hs.trans hst) ht
    intro a z ha haz hz
    rw [Rt_eq_X f d i (hrω a z ha haz hz)]
    exact hω a z ha haz hz

end FH.Q84M
#print axioms FH.Q84M.rational_osc
#print axioms FH.Q84M.time_of_H8b
#print axioms FH.Q84M.osc_of_X
