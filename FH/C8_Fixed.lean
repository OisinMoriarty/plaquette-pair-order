/-
Fixed crossing events in a partition. The list may concatenate two independent ordered families. Every crossing amplitude is kept once, and all piece kernels enter with their exact values.
-/
import FH.QF_Join
import FH.X_D17pp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {T₀ : Set ℝ} {lev : ι → ℕ}
  {S : State} {e : Ext} {lam : Record} {W₀ : ℝ → Word}

def wt (S : State) (e : Ext) (Q : Box) (lam : Record) := up (Wk S.P 0 z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed)
def loss (S : State) (I : Finset ι) (B : ι → Box) := 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)
open Classical in
theorem fixed (T : Lay I B Q T₀ lev) {S : State} (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) {e : Ext} {lam : Record} {W₀ : ℝ → Word} (w0 : ∀ x ∈ Q.sites, W₀ Q.t0 x = lam.wlo x) (w1 : ∀ x ∈ Q.sites, W₀ Q.t1 x = lam.whi x)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ T₀) (he : e.ok Q lam)
    (L : List Ev) (hok : ∀ y ∈ L, y.2.ok Q.sites) (hnd : (L.map Prod.fst).Nodup)
    (hcross : ∀ y ∈ L, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ T₀ ∧ Cr I B y.1 y.2) :
    er (Real.exp (-loss S I B)) * er (L.map (ampL S.P 0 z3)).prod *
      ∏ i ∈ I, Zfree S 0 .open_ (B i) (recP (B i) lam L (W₀ (B i).t0) (W₀ (B i).t1)) ≤
    J Q.t0 Q.t1 (fun M => HX.Sh.ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * wt S e Q lam ((L : Multiset Ev) + M)) := by
  have D := T.D
  let W := wt S e Q lam
  let K := er (Real.exp (-loss S I B))
  -- the pieces
  let H : ι → Multiset Ev → ℝ≥0∞ := fun i => up (Wk S.P 0 z3 (PhiOn S.Φ (B i) .open_) (B i) (W₀ (B i).t0) (W₀ (B i).t1) (recP (B i) lam L (W₀ (B i).t0) (W₀ (B i).t1)).timed)
  have mH : ∀ i, MM (H i) := fun i => wk_mm hP hM .open_ (B i) _ _ _
  have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  have fin : (T₀ ∪ (L.map Prod.fst).toFinset : Set ℝ).Finite := D.cnt.union (Finset.finite_toSet _)
  have b1 : J Q.t0 Q.t1 (fun M => (K * er (L.map (ampL S.P 0 z3)).prod) * (HX.Sh.ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) ≤
      J Q.t0 Q.t1 (fun M => HX.Sh.ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * W ((L : Multiset Ev) + M)) := by
    refine J_le fin.countable fun n t ev ht hS => ?_
    by_cases c3 : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2
    swap; · rw [ind_f c3, zero_mul, mul_zero]; exact zero_le _
    have c3' : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2 := fun x hx h => by obtain ⟨i, hi, h1⟩ := c3 x hx; exact h i hi h1
    rw [ind_t c3, one_mul, ind_t c3', one_mul]
    have nd : (((L : Multiset Ev) + ms t ev).map Prod.fst).Nodup := by
      rw [Multiset.map_add]
      refine Multiset.nodup_add.2 ⟨hnd, ms_nodup.2 ht.1.injective, ?_⟩
      refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
      have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
        unfold ms at hr; rw [Multiset.map_map] at hr
        obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
      obtain ⟨j, hj⟩ := me _ _ _ h4
      exact hS j (Or.inr (by simpa [hj] using h3))
    obtain ⟨n', ts', ev', st, hms⟩ := srt_ex nd
    set ℓ : List Ev := lst ts' ev' with hℓ
    have sℓ : Srt ℓ := srt_ofFn ev' st
    have eℓ : ((ℓ : List Ev) : Multiset Ev) = (L : Multiset Ev) + ms t ev := by rw [hℓ, lst_ms, hms]
    have mem : ∀ y ∈ ℓ, y ∈ (L : Multiset Ev) ∨ y ∈ ms t ev := fun y hy => Multiset.mem_add.1 (eℓ ▸ (Multiset.mem_coe.2 hy))
    have crS : ∀ y ∈ (L : Multiset Ev), Cr I B y.1 y.2 := fun y hy => (hcross y (Multiset.mem_coe.1 hy)).2.2.2
    have fC : (ℓ.filter fun y => Cr I B y.1 y.2 : List Ev).Perm L := by
      refine Multiset.coe_eq_coe.1 ?_
      rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_self.2 crS, Multiset.filter_eq_nil.2 c3', add_zero]
    have fP : ∀ i ∈ I, H i ((ms t ev).filter fun x => inP (B i) x.1 x.2) = wL S.P 0 z3 (PhiOn S.Φ (B i) .open_) (B i) (W₀ (B i).t0) (W₀ (B i).t1) (recP (B i) lam L (W₀ (B i).t0) (W₀ (B i).t1)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := fun i hi => by
      have : ((ms t ev).filter fun x => inP (B i) x.1 x.2) = ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) := by
        rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_nil.2 fun y hy => crS y hy i hi, zero_add]
      rw [this]; exact up_wk S.P 0 z3 _ (B i) _ _ _ (sℓ.filter _)
    have tℓ : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ T₀ := fun y hy => by
      rcases mem y hy with h | h
      · exact ⟨(hcross y (Multiset.mem_coe.1 h)).1, (hcross y (Multiset.mem_coe.1 h)).2.1, (hcross y (Multiset.mem_coe.1 h)).2.2.1⟩
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ T₀)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl h)⟩) y h
    have key := join_w T hP hE w0 w1 hU he sℓ tℓ fC.symm hok
    rw [Finset.prod_congr rfl fP]
    have e2 : W ((L : Multiset Ev) + ms t ev) = wL S.P 0 z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by rw [← eℓ]; exact up_wk _ _ _ _ _ _ _ _ sℓ
    rw [e2]
    exact key
  refine le_trans ?_ b1
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
  refine mul_le_mul_left' ?_ _
  refine Finset.prod_le_prod' fun i hi => ?_
  rw [zfree_J]
  refine J_grow (D.sub i hi).2.1 (D.sub i hi).2.2 fun n ts ev hts hn => ?_
  have sl : Srt (lst ts ev) := srt_ofFn ev hts.1
  show up _ (ms ts ev) = 0
  rw [← lst_ms]
  refine (up_wk S.P 0 z3 _ (B i) _ _ _ sl).trans ?_
  unfold wL; dsimp only
  refine if_neg fun h => hn fun j => ?_
  exact ⟨ok_units (h.1 (ts j, ev j) (by rw [List.mem_ofFn']; exact ⟨j, rfl⟩)), (hts.2 j).1, (hts.2 j).2⟩
end FH.C8
#print axioms FH.C8.fixed
