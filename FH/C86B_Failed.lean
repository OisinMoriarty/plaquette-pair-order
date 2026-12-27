/-
H.8. The signed correction to the proxy is read directly from the marked
configuration stt, without a choice of values at event times. Both spin
counts enter q. A failed label can contribute a fractional charge.
-/
import FH.C86B_Interface
import FH.R6_Fj
import FH.R6_Bal
open FH.PA FH.PB FH.HI FH.AR FH.R6 MeasureTheory Filter Topology
noncomputable section
namespace FH.C86B
open Classical

lemma clock_prefix {n : ℕ} {u : Fin n → ℝ} (hu : StrictMono u) (f : ℕ → ℝ) (t : ℝ) :
    f (Nt u t) - f 0 = ∑ i, if u i ≤ t then f ((i : ℕ) + 1) - f i else 0 := by
  have he : (Finset.range n).filter (· < Nt u t) = Finset.range (Nt u t) := by
    have hw : Nt u t ≤ n := by
      simpa [Nt] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => u i ≤ t)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hw,h⟩⟩
  rw [← Finset.sum_range_sub, ← he, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun i => if i < Nt u t then f (i + 1) - f i else 0)]
  simp only [lt_Nt hu]

variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool)
  {d J : ℕ} [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d

def residual (b : SBas D) (o : Option b.Λ) : ℝ := o.elim 0 b.q

/-- Occupation missing from the proxy. A bare history contributes only
the successful-word part. -/
def failedQ (θ : 𝐘.Ω) (x : Pl d) (t : ℝ) : ℝ := residual b (stt θ t x)

def stepQ (v : 𝐘.V) (x : Pl d) : ℝ := b.q (v.2.2 x) - b.q (v.2.1 x)
def stepP (v : 𝐘.V) (x : Pl d) : ℝ :=
  ((b.prox (v.2.2 x)).n : ℝ) - ((b.prox (v.2.1 x)).n : ℝ)

omit [NeZero d] in
theorem split_q (hD : D.Good) (i : b.Λ) :
    b.q i = ((b.prox i).n : ℝ) + residual b (mask (Y := 𝐘) i) := by
  by_cases hs : b.succ i = true
  · have h : mask (Y := 𝐘) i = none := if_pos hs
    rw [h, ← FH.PD.q_lab b hD, FH.PD.lab_prox b hs]
    exact (add_zero _).symm
  · have h : mask (Y := 𝐘) i = some i := if_neg hs
    have p : b.prox i = .e := dif_neg fun k => hs (decide_eq_true k)
    rw [h,p]
    simp [Letter.n,residual]

omit [NeZero d] in
theorem failed_bound (θ : 𝐘.Ω) (x : Pl d) (t : ℝ) : |failedQ b ε hor θ x t| ≤ 6 := by
  unfold failedQ
  cases stt θ t x with
  | none => norm_num [residual]
  | some i => exact q_le b i

omit [NeZero d] in
theorem failed_right (θ : 𝐘.Ω) (x : Pl d) (u : ℝ) :
    ∀ᶠ t in 𝓝[≥] u, failedQ b ε hor θ x t = failedQ b ε hor θ x u := by
  have ev : ∀ᶠ t in 𝓝[≥] u, ∀ i, θ.2 i ≤ t ↔ θ.2 i ≤ u := by
    refine eventually_all.mpr fun i => ?_
    rcases le_or_gt (θ.2 i) u with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (hi.trans ht) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with t ht
      exact iff_of_false (not_le_of_gt ht) (not_le_of_gt hi)
  filter_upwards [ev] with t ht
  unfold failedQ
  rw [stt_cong θ ht]

section
variable {θ : (Ysy b ε hor d).Ω}

omit [NeZero d] in
theorem failed_prefix (hD : D.Good) (hV : Valid true θ) (hT : StrictMono θ.2)
    (x : Pl d) (t : ℝ) :
    failedQ b ε hor θ x t - residual b (θ.1.2.2 x) =
      ∑ k : Fin θ.1.1, if θ.2 k ≤ t then
        stepQ b ε hor (θ.1.2.1 k) x - stepP b ε hor (θ.1.2.1 k) x else 0 := by
  obtain ⟨⟨n,v,η⟩,u⟩ := θ
  let S (i : ℕ) := residual b (stk v η i (x : Sl d))
  refine (clock_prefix (u := u) hT S t).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine if_congr Iff.rfl ?_ rfl
  show residual b (stk v η ((k : ℕ)+1) (x : Sl d)) - residual b (stk v η k (x : Sl d)) =
    stepQ b ε hor (v k) x - stepP b ε hor (v k) x
  rw [stk]
  dsimp only
  rw [dif_pos (show (k : ℕ) < n from k.2)]
  by_cases hx : x ∈ 𝐘.X (v k).1
  · have hin : stk v η k (x : Sl d) = mask (Y := 𝐘) ((v k).2.1 x) := hV.inp k x hx
    rw [if_pos hx, hin, stepQ, stepP, split_q b ε hor (d := d) hD ((v k).2.2 x),
      split_q b ε hor (d := d) hD ((v k).2.1 x)]
    ring
  · have ho : (v k).2.1 x = 𝐘.e ∧ (v k).2.2 x = 𝐘.e := hV.off k x hx
    rw [if_neg hx, stepQ, stepP, ho.1, ho.2, sub_self, sub_self, sub_self, sub_zero]

omit [NeZero d] in
theorem failed_interval (hD : D.Good) (hV : Valid true θ) (hT : StrictMono θ.2)
    (x : Pl d) (s t : ℝ) (hst : s ≤ t) :
    failedQ b ε hor θ x t - failedQ b ε hor θ x s =
      ∑ k : Fin θ.1.1, if s < θ.2 k ∧ θ.2 k ≤ t then
        stepQ b ε hor (θ.1.2.1 k) x - stepP b ε hor (θ.1.2.1 k) x else 0 := by
  rw [← sub_sub_sub_cancel_right _ _ (residual b (θ.1.2.2 x)),
      failed_prefix b ε hor hD hV hT, failed_prefix b ε hor hD hV hT,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (θ.2 i) s with h | h
  · simp [h, h.trans hst,not_lt_of_ge h]
  · simp [h,not_le_of_gt h]

omit [NeZero d] [NeZero J] in
theorem seam_eq (hV : Valid true θ) (hT : θ.2 ∈ Simp θ.1.1 J) :
    stt θ J = stt θ 0 := by
  have h0 : Nt θ.2 0 = 0 := by
    unfold Nt
    rw [Finset.filter_false_of_mem (fun i _ => not_le_of_gt (hT.1 i).1)]
    rfl
  have h1 : Nt θ.2 J = θ.1.1 := by
    unfold Nt
    rw [Finset.filter_true_of_mem (fun i _ => (hT.1 i).2.le), Finset.card_univ, Fintype.card_fin]
  unfold stt
  rw [h0,h1]
  exact hV.seam

/-- A footprint at positive depth puts the entire failed visit in the
interior, including the value right at the seam. -/
theorem failed_inside {Z : Finset (Sl d × Fin J)} {Q : Box}
    (hc : cfg b ε hor d J Z θ) (hd : ∀ z ∈ SZr d J Z, 0 < dep Q z)
    {x : Pl d} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ J) (hf : stt θ t x ≠ none) :
    inS Q x ∧ inT Q J t := by
  have hzero : stt θ 0 x ≠ none → inS Q x ∧ inT Q J 0 := by
    intro hz
    have hz' := hc.2.2 (foot_of b ε hor (J := J) (θ := θ) (x := x) le_rfl (dpos (d := J)) hz)
    have h : 0 < dep Q ((x,tj J ⌊(0:ℝ)⌋),none) :=
      hd _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hz'⟩)
    have hj : ((↑(tj J 0) : ℕ) : ℝ) = 0 := by simp [PA.tj]
    simp only [dep, rlc, pos, Int.floor_zero, reduceCtorEq, if_false, add_zero, hj] at h
    obtain ⟨a,c⟩ := lt_min_iff.1 (sub_pos.1 h)
    obtain ⟨a',c⟩ := lt_min_iff.1 c
    refine ⟨⟨by linarith only [a], by linarith only [a']⟩, ?_⟩
    have m := cdf_tri (p := J) dpos (0 + 1 / 2 - (Q.t0 + Q.len / 2)) (-(1 / 2))
    rw [show 0 + 1 / 2 - (Q.t0 + Q.len / 2) + -(1 / 2) = 0 - (Q.t0 + Q.len / 2) by ring] at m
    have l := cdf_le (p := J) dpos (-(1 / 2))
    norm_num at l
    unfold inT; linarith
  rcases ht.eq_or_lt with he | h0
  · subst t; exact hzero hf
  rcases ht'.eq_or_lt with he | h1
  · subst t
    rw [seam_eq b ε hor hc.1 hc.2.1] at hf
    rw [inT_J]
    exact hzero hf
  exact dep_in Q x t h0 h1 (hd _ (cell_of b ε hor hc.2.2 ht h1 hf))

end

omit [NeZero d] [NeZero J] in
/-- The field correction already used in swF is exactly this occupation. -/
theorem failed_integral (θ : 𝐘.Ω) :
    (∫ t in (0 : ℝ)..J, ∑ x : Pl d, failedQ b ε hor θ x t) = qin b ε hor d J θ := by
  rfl

omit [NeZero d] in
theorem failed_measurable (θ : 𝐘.Ω) (x : Pl d) :
    Measurable (failedQ b ε hor θ x) :=
  stt_meas θ (fun η => residual b (η x))

omit [NeZero d] in
theorem failed_integrable (θ : 𝐘.Ω) (x : Pl d) (s t : ℝ) :
    IntervalIntegrable (failedQ b ε hor θ x) volume s t := by
  refine (intervalIntegrable_const (c := (6 : ℝ))).mono_fun'
    (failed_measurable b ε hor θ x).aestronglyMeasurable ?_
  exact Eventually.of_forall fun r => by
    simpa [Real.norm_eq_abs] using failed_bound b ε hor θ x r

section
variable {θ : (Ysy b ε hor d).Ω} {ω : Hs d} {Q : Box} {e : ExB d J}

theorem veto_zero (hv : veto b ε hor d J ω θ) (x : Pl d) (hf : stt θ 0 x ≠ none) :
    vl ω x 0 = .e := by
  obtain ⟨q,hq,hj,m⟩ := rat_after (Finset.univ.image ω.2 ∪ Finset.univ.image θ.2) (dpos (d := J))
  have h1 := stt_cong θ (s := q) (t := 0) fun k =>
    m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have h2 := vl_cong ω x (s := q) (t := 0) fun k =>
    m _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  rw [← h2]
  exact hv.2 x q hq hj (by rw [h1]; exact hf)

/-- The actual label, including on a failed wire. -/
def actualLabel (θ : 𝐘.Ω) (ω : Hs d) (x : Pl d) (t : ℝ) : b.Λ :=
  (stt θ t x).getD (b.lab (vl ω x t))

theorem failed_proxy {Z : Finset (Sl d × Fin J)}
    (hc : cfg b ε hor d J Z θ) (hd : ∀ z ∈ SZr d J Z, 0 < dep Q z)
    (hv : veto b ε hor d J ω θ) (hw : Can J ω) (hk : Kin Q J e.1 e.2.1 ω)
    {x : Pl d} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ J) (hf : stt θ t x ≠ none) :
    vl ω x t = .e := by
  rcases ht.eq_or_lt with he | h0
  · subst t; exact veto_zero b ε hor hv x hf
  rcases ht'.eq_or_lt with he | h1
  · subst t
    rw [seam_eq b ε hor hc.1 hc.2.1] at hf
    have hx := failed_inside b ε hor hc hd le_rfl (dpos (d := J)).le hf
    rw [hk.2.2 x hx, ← vl_zero hw]
    exact veto_zero b ε hor hv x hf
  exact hv.2 x t h0 h1 hf

/-- The correction reconstructs the true charge at every sample, including
the two representatives of the seam. This statement uses the actual veto. -/
theorem failed_exact (hD : D.Good) {Z : Finset (Sl d × Fin J)}
    (hc : cfg b ε hor d J Z θ) (hd : ∀ z ∈ SZr d J Z, 0 < dep Q z)
    (hv : veto b ε hor d J ω θ) (hw : Can J ω) (hk : Kin Q J e.1 e.2.1 ω)
    (x : Pl d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ J) :
    proxy Q J ω x t + failedQ b ε hor θ x t =
      if inS Q x ∧ inT Q J t then b.q (actualLabel b ε hor θ ω x t) else 0 := by
  by_cases hf : stt θ t x = none
  · simp [proxy, failedQ, residual, actualLabel, hf, FH.PD.q_lab b hD]
  · have hv' := failed_proxy b ε hor (e := e) hc hd hv hw hk ht ht' hf
    have hx := failed_inside b ε hor hc hd ht ht' hf
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.1 hf
    simp [proxy, hx, failedQ, residual, actualLabel, hi, hv', Letter.n]
end
end FH.C86B
#print axioms FH.C86B.clock_prefix
#print axioms FH.C86B.split_q
#print axioms FH.C86B.failed_bound
#print axioms FH.C86B.failed_right
#print axioms FH.C86B.failed_prefix
#print axioms FH.C86B.failed_interval
#print axioms FH.C86B.seam_eq
#print axioms FH.C86B.failed_inside
#print axioms FH.C86B.failed_integral
#print axioms FH.C86B.failed_measurable
#print axioms FH.C86B.failed_integrable
#print axioms FH.C86B.veto_zero
#print axioms FH.C86B.failed_proxy
#print axioms FH.C86B.failed_exact
