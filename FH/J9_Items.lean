/- Pointwise multiset cut, with a factor depending on the retained
   crossing list and on BOTH endpoint words. -/
import FH.J9_Point
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.HX.Cu.J9
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FH.HX.Cu.KQ (InB SC recP_str)

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
open Classical in
def gate {ι : Type} (i i0 : ι) (φ : List Ev → Word → Word → ℝ≥0∞)
    (L : List Ev) (w v : Word) : ℝ≥0∞ := if i = i0 then φ L w v else 1

lemma gate_eq {i0 : ι} (hi0 : i0 ∈ I) (φ : List Ev → Word → Word → ℝ≥0∞)
    (L : List Ev) (u v : ι → Word) :
    ∏ i ∈ I, gate i i0 φ L (u i) (v i) = φ L (u i0) (v i0) := by
  classical
  rw [Finset.prod_eq_single_of_mem i0 hi0]
  · simp [gate]
  · intro i _ hi; simp [gate,hi]

open Classical in
/-- **the cut of one history, multisets** -/
theorem cut_ms (D : Dv I B Q S) {i0 : ι} (hi0 : i0 ∈ I) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hg : 0 ≤ g) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {lam : Record} (hU : InB Q lam)
    (he : FHGR.U.ExtOk e Q lam) {f : List Ev → ℝ≥0∞}
    {φ : List Ev → Word → Word → ℝ≥0∞} (reads : Reads (B i0) lam f φ) {k m n : ℕ} {s1 : Fin k → ℝ} {e1 : Fin k → FreeEvent} {s2 : Fin m → ℝ} {e2 : Fin m → FreeEvent} {t : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (hs1 : StrictMono s1) (nd : ((ms s1 e1 + (ms s2 e2 + ms t ev)).map Prod.fst).Nodup) (ht : ∀ y ∈ ms s1 e1 + (ms s2 e2 + ms t ev), Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S)
    (c1 : ∀ i, Kc (B i0) (s1 i) (e1 i)) (c2 : ∀ i, Cr I B (s2 i) (e2 i) ∧ ¬ Kc (B i0) (s2 i) (e2 i)) (c3 : ∀ i, ¬ Cr I B (t i) (ev i)) :
    FH.HX.Sh.up (fun n ts ev => Wk P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed n ts ev * f (lst ts ev)) (ms s1 e1 + (ms s2 e2 + ms t ev)) ≤
      ENNReal.ofReal (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * (FH.HX.Sh.ind (∀ i, (e1 i).ok Q.sites) * ENNReal.ofReal ((lst s1 e1).map (ampL P g b)).prod) *
        (FH.HX.Sh.ind (∀ i, (e2 i).ok Q.sites) * ENNReal.ofReal ((lst s2 e2).map (ampL P g b)).prod) *
        ∏ i ∈ I, ∑' c : Wd (B i).sites, gate i i0 φ (lst s1 e1) c.1.1 c.1.2 * FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) ((ms t ev).filter fun y => inP (B i) y.1 y.2) := by
  obtain ⟨N, ts, ev', hm, eM⟩ := srt_ex nd
  have so := srt_ofFn ev' hm
  rw [← eM, up_eq _ _ hm]
  show weight P g b _ Q _ _ _ ts ev' * f (lst ts ev') ≤ _
  rw [weight_wL]
  set ℓ : List Ev := lst ts ev' with hℓ
  have eℓ : (ℓ : Multiset Ev) = ms s1 e1 + (ms s2 e2 + ms t ev) := by rw [← eM, ms_list]
  by_cases h0 : wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ = 0
  · rw [h0, zero_mul]; exact zero_le _
  have a1 : ∀ x ∈ ms s1 e1, Kc (B i0) x.1 x.2 := ms_forall.2 c1
  have a2 : ∀ x ∈ ms s2 e2, Cr I B x.1 x.2 ∧ ¬ Kc (B i0) x.1 x.2 := (ms_forall (p := fun t e => Cr I B t e ∧ ¬ Kc (B i0) t e)).2 c2
  have a3 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2 := (ms_forall (p := fun t e => ¬ Cr I B t e)).2 c3
  have hL : (lst s1 e1 ++ lst s2 e2).Perm (ℓ.filter fun y => Cr I B y.1 y.2) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← ms_list, ← ms_list, ← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => D.kc hi0 (a1 x hx),
      Multiset.filter_eq_self.2 fun x hx => (a2 x hx).1, Multiset.filter_eq_nil.2 a3, add_zero]
  have hK : ℓ.filter (fun y => Kc (B i0) y.1 y.2) = lst s1 e1 := by
    refine srt_uniq (so.filter _) (srt_ofFn e1 hs1) ?_
    rw [← Multiset.filter_coe, eℓ, ← ms_list, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 a1, Multiset.filter_eq_nil.2 fun x hx => (a2 x hx).2,
      Multiset.filter_eq_nil.2 fun x hx h => a3 x hx (D.kc hi0 h), add_zero, add_zero]
  have hP : ∀ i ∈ I, ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) = (ms t ev).filter fun y => inP (B i) y.1 y.2 := fun i hi => by
    rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_nil.2 fun x hx h => D.kc hi0 (a1 x hx) i hi h, Multiset.filter_eq_nil.2 fun x hx h => (a2 x hx).1 i hi h, zero_add, zero_add]
  have ok : ∀ y ∈ ℓ, y.2.ok Q.sites := by
    by_contra h; apply h0; unfold wL; dsimp only; rw [if_neg fun h' => h h'.1]
  have mem : ∀ y ∈ lst s1 e1 ++ lst s2 e2, y ∈ ℓ := fun y hy => List.mem_of_mem_filter (hL.mem_iff.1 hy)
  have o1 : ∀ i, (e1 i).ok Q.sites := fun i => ok (s1 i, e1 i) (mem _ (List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)))
  have o2 : ∀ i, (e2 i).ok Q.sites := fun i => ok (s2 i, e2 i) (mem _ (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)))
  obtain ⟨u, v, huv, ends, -, H⟩ := J9.cut_pt D hg hΦ hU he so (fun y hy => ht y (by rw [← eℓ]; exact hy)) hL h0
  have pr0 : ∀ ℓ' : List Ev, 0 ≤ (ℓ'.map (ampL P g b)).prod := fun ℓ' => by
    induction ℓ' with
    | nil => simp
    | cons y ℓ' ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (mul_nonneg (by have := P.hτ; cases y.2 <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le) ih
  rw [ind_t o1, ind_t o2, one_mul, one_mul]
  have hc : cross (B i0) ℓ = lst s1 e1 := hK
  have hv := (ends i0 hi0).2
  unfold last at hv
  rw [recP_app lam (lst_forall.2 (fun i => (c2 i).2))] at hv
  have hf := reads ℓ (u i0) (v i0) (ends i0 hi0).1 (by rw [hc]; exact hv)
  rw [hc] at hf
  refine (mul_le_mul' H hf).trans ?_
  rw [List.map_append, List.prod_append, ENNReal.ofReal_mul (pr0 _)]
  have T : ∏ i ∈ I, gate i i0 φ (lst s1 e1) (u i) (v i) * wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i) (recP (B i) lam (lst s1 e1 ++ lst s2 e2) (u i) (v i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) ≤
      ∏ i ∈ I, ∑' c : Wd (B i).sites, gate i i0 φ (lst s1 e1) c.1.1 c.1.2 * FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) ((ms t ev).filter fun y => inP (B i) y.1 y.2) := by
    refine Finset.prod_le_prod' fun i hi => ?_
    rw [← hP i hi]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨(u i, v i), huv i hi⟩ : Wd (B i).sites))
    rw [up_wk _ _ _ _ _ _ _ _ (so.filter _)]
  rw [Finset.prod_mul_distrib, gate_eq hi0] at T
  refine le_trans (le_of_eq ?_) (mul_le_mul_left' T _)
  ring

end FH.HX.Cu.J9
#print axioms FH.HX.Cu.J9.cut_ms
