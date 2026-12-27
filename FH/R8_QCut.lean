/-
FH.R8_QCut. Mixed-width version of FH.KQ.div_up. Exterior blocks keep the
parent strip. Every action on an interior block comes from a fresh cut,
so a separate strip of any nonnegative width is admissible there.
-/
import FH.R8_QTile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.Q
open FH FH.HX.Cu
local notation "er" => ENNReal.ofReal

lemma cut_strip {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
    {str : ℝ} (h0 : 0 ≤ str) (D : Dv I B Q S) {i} (hi : i ∈ I)
    (h : str = 16 ∨ Interior (B i) Q) {lam : Record} (hl : Unrestricted 16 Q lam)
    (L : List Ev) (u v : Word) : Unrestricted str (B i) (recP (B i) lam L u v) := by
  classical
  rcases h with rfl | h
  · exact FH.HX.Cu.KQ.recP_str h0 D hi hl L u v
  intro a ha
  rcases List.mem_append.1 ha with h' | h'
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h'
    obtain ⟨hx, ht, ht'⟩ := of_decide_eq_true h2
    obtain ⟨_, _, _, f, hf⟩ := hl a h1
    exact (not_le_of_gt (inside h hx ht ht' f) hf).elim
  · let r : Record := { lam with acts := [] }
    have hr : Unrestricted str Q r := by simp [r, Unrestricted]
    exact FH.HX.Cu.KQ.recP_str h0 D hi hr L u v a (List.mem_append.2 (Or.inr h'))

theorem mixed {S : State} {Φ : MPot} (h : FH.KQ.Sup S Φ)
    {b : V3_D} (hb : n3 b ≤ 1) {Q : Box} {n : ℕ × ℕ × ℕ}
    {a1 a2 : ℕ → ℕ} {a3 : ℕ → ℝ} (hd : FHGR.Div Q.L1 Q.L2 Q.len n a1 a2 a3)
    {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) (d3 : Q.len ≤ D)
    {str X : ℕ × ℕ × ℕ → ℝ} (h0 : ∀ i ∈ FHGR.grid n, 0 ≤ str i)
    (hs : ∀ i ∈ FHGR.grid n, str i = 16 ∨ Interior (FHGR.gbox Q a1 a2 a3 i) Q)
    (H : ∀ i ∈ FHGR.grid n, openSup S (str i) (FHGR.gbox Q a1 a2 a3 i) b ≤ (X i : EReal)) :
    openSup S 16 Q b ≤ (((16 + 2112 * S.P.τ) * ((n.1 + n.2.1 + n.2.2) * D ^ 2) +
      ∑ i ∈ FHGR.grid n, X i : ℝ) : EReal) := by
  classical
  unfold openSup
  refine iSup₂_le fun lam hl => FH.K.up_iff.2 ?_
  have h1 := axZ_of n.1 a1 Q.x1
  have h2 := axZ_of n.2.1 a2 Q.x2
  have h3 := axR_of n.2.2 a3 hd.p3 Q.t0
  rw [hd.s1] at h1; rw [hd.s2] at h2; rw [hd.s3] at h3
  have hB : IsP (FHGR.gbox Q a1 a2 a3) (Finset.range n.1) (Finset.range n.2.1) (Finset.range n.2.2) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 (fun i => Q.t0 + ∑ r ∈ Finset.range i, a3 r) a3 :=
    fun i hi => ⟨rfl, rfl, rfl, rfl, rfl, FHGR.gbox_len hd hi⟩
  have ne : (Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2)).Nonempty := ⟨(0, 0, 0), by simpa using hd.n0⟩
  have Dd := prod_dv h1 h2 h3 hB
  have hτ := S.P.hτ
  have key := FH.HX.Cu.KQ.cut_dv Dd ne (P := S.P) (g := 0) le_rfl zero_le_one hb h.2 (e := .open_) (lam := lam) (fun a ha => ⟨(hl a ha).1, (hl a ha).2.1, (hl a ha).2.2.1⟩)
    (C := fun i => Unrestricted (str i) (FHGR.gbox Q a1 a2 a3 i)) (fun i hi L u v => cut_strip (h0 i hi) Dd hi (hs i hi) hl L u v) trivial (Csite_ok h1 h2 h3 hB)
  have cost : 2 * ((∑ i ∈ Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2), (BR.bdC (FHGR.gbox Q a1 a2 a3 i)).card : ℕ) * S.P.ε₀) +
      2 * S.P.τ * (BR.evs (Csite (Finset.range n.1) (Finset.range n.2.1) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 Q)).card * (Q.t1 - Q.t0) +
      4 * (∑ i ∈ Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2), (FHGR.gbox Q a1 a2 a3 i).sites.card : ℕ) +
      2 * S.P.τ * (BR.evs (Csite (Finset.range n.1) (Finset.range n.2.1) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 Q)).card * (Q.t1 - Q.t0) ≤
      (16 + 2112 * S.P.τ) * ((n.1 + n.2.1 + n.2.2) * D ^ 2) := by
    have n1 := bd_sum h1 h2 h3 hB d1 d2 d3
    have n2 := ev_sum h1 h2 h3 hB d1 d2 d3
    have n3 := wd_sum h1 h2 h3 hB (D := D) d1 d2
    have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2.small).trans n1
    have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 2 * S.P.τ by positivity)
    rw [← mul_assoc] at m2
    simp only [Finset.card_range] at m1 m2 n3
    linarith
  have upper : ∀ i ∈ FHGR.grid n, FH.HX.Cu.KQ.SC S.P 0 b Φ (FHGR.gbox Q a1 a2 a3 i)
      (Unrestricted (str i) (FHGR.gbox Q a1 a2 a3 i)) ≤ er (Real.exp (X i)) := by
    intro i hi
    refine iSup₂_le fun a ha => ?_
    rw [← FH.KQ.zfree_zo h]
    exact FH.K.up_iff.1 ((le_iSup₂ (f := fun lam (_ : Unrestricted (str i) (FHGR.gbox Q a1 a2 a3 i) lam) =>
      logZ (Zfree S b .open_ (FHGR.gbox Q a1 a2 a3 i) lam)) a ha).trans (H i hi))
  have G := key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 cost))
      (Finset.prod_le_prod' upper))
  rw [FHGR.er_exp_sum, FHGR.er_exp_add] at G
  rw [FH.KQ.zfree_zo h]
  exact G

theorem mixed_frame {S : State} {Φ : MPot} (h : FH.KQ.Sup S Φ)
    {b : V3_D} (hb : n3 b ≤ 1) {Q : Box} {a1 a2 : ℕ → ℕ} {a3 : ℕ → ℝ}
    (hd : FHGR.Div Q.L1 Q.L2 Q.len trip a1 a2 a3)
    (hi : Interior (FHGR.gbox Q a1 a2 a3 mid) Q)
    {D : ℝ} (d1 : (Q.L1 : ℝ) ≤ D) (d2 : (Q.L2 : ℝ) ≤ D) (d3 : Q.len ≤ D)
    {str V E : ℝ} (h0 : 0 ≤ str)
    (outer : ∀ i ∈ FHGR.grid trip, openSup S 16 (FHGR.gbox Q a1 a2 a3 i) b ≤
       ((V * (FHGR.gbox Q a1 a2 a3 i).vol : ℝ) : EReal))
    (center : openSup S str (FHGR.gbox Q a1 a2 a3 mid) b ≤
       ((V * (FHGR.gbox Q a1 a2 a3 mid).vol + E : ℝ) : EReal)) :
    openSup S 16 Q b ≤ (((16 + 2112 * S.P.τ) * (9 * D ^ 2) + (V * Q.vol + E) : ℝ) : EReal) := by
  have vol : ∑ i ∈ FHGR.grid trip, (FHGR.gbox Q a1 a2 a3 i).vol = Q.vol := by
    rw [Finset.sum_congr rfl (fun i hi => FHGR.gbox_vol (Q := Q) hd hi)]
    unfold Box.vol
    rw [← hd.s1, ← hd.s2, ← hd.s3]
    push_cast
    exact FHGR.sum3 _ _ _ (fun i => (a1 i : ℝ)) (fun i => (a2 i : ℝ)) a3
  have z := mixed h hb hd d1 d2 d3
      (str := fun i => if i = mid then str else 16)
      (X := fun i => V * (FHGR.gbox Q a1 a2 a3 i).vol + if i = mid then E else 0)
      (fun i _ => by simp only; split <;> [exact h0; norm_num])
      (fun i _ => by by_cases a : i = mid <;> simp [a, hi])
      (fun i hi => by
        by_cases a : i = mid
        · subst i; simpa using center
        · simpa [a] using outer i hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, vol, Finset.sum_ite_eq', if_pos mid_in] at z
  norm_num [trip] at z
  exact z

end FH.R8.Q
#print axioms FH.R8.Q.mixed_frame
