/-
FH.KG_Glue: **gluing summed over all orders of the crossing times.** The crossing moves are indexed by a finite set `E`; the move `e` has label `f e` and time window `Kt e`. The integral over the ordered lists of crossings
that contain exactly one element of each class factorises (`J_classes`) into the product of the lengths of the windows: no order is chosen and nothing is lost per event but the rate. No axioms, no `sorry`.
-/
import FH.KG_Join
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
local notation "er" => ENNReal.ofReal
variable {ι κ : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
/-- the class of the crossing `e` -/
def pc (f : κ → FreeEvent) (Kt : κ → Set ℝ) (e : κ) (t : ℝ) (ev : FreeEvent) : Prop := ev = f e ∧ t ∈ Kt e
theorem pc_meas {f : κ → FreeEvent} {Kt : κ → Set ℝ} (hK : ∀ e, MeasurableSet (Kt e)) (e : κ) (ev : FreeEvent) : MeasurableSet {t | pc f Kt e t ev} := by
  unfold pc; by_cases h : ev = f e
  · simpa [h] using hK e
  · simp [h]
open Classical in
/-- exactly one event of each class and nothing else -/
def Good (E : Finset κ) (f : κ → FreeEvent) (Kt : κ → Set ℝ) (M : Multiset Ev) : Prop :=
  (∀ x ∈ M, ∃ e ∈ E, pc f Kt e x.1 x.2) ∧ ∀ e ∈ E, (M.filter fun x => pc f Kt e x.1 x.2).card = 1
open Classical in
theorem card_classes {E : Finset κ} {p : κ → Ev → Prop} (dj : ∀ e ∈ E, ∀ e' ∈ E, ∀ x, p e x → p e' x → e = e') (M : Multiset Ev) (h : ∀ x ∈ M, ∃ e ∈ E, p e x) :
    M.card = ∑ e ∈ E, (M.filter (p e)).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    have ih := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨e, he, hp⟩ := h x (Multiset.mem_cons_self _ _)
    have : ∀ e' ∈ E, ((x ::ₘ M).filter (p e')).card = (if e' = e then 1 else 0) + (M.filter (p e')).card := fun e' he' => by
      by_cases c : p e' x
      · rw [Multiset.filter_cons_of_pos _ c, Multiset.card_cons, if_pos (dj e' he' e he x c hp), add_comm]
      · rw [Multiset.filter_cons_of_neg _ c, if_neg (by rintro rfl; exact c hp), zero_add]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' E e, if_pos he, Multiset.card_cons, ih, add_comm]
/-- one class: rate times length -/
theorem J_one {f : κ → FreeEvent} {Kt : κ → Set ℝ} {a b : ℝ} (e : κ) (h : ∀ t ∈ Kt e, a < t ∧ t < b) (hK : MeasurableSet (Kt e)) (c : ℝ≥0∞) :
    c * volume (Kt e) ≤ J a b fun M => ind (∀ x ∈ M, pc f Kt e x.1 x.2) * if M.card = 1 then c else 0 := by
  unfold J
  refine le_trans ?_ (ENNReal.le_tsum 1)
  refine le_trans ?_ (ENNReal.le_tsum fun _ => f e)
  let R : Set (Fin 1 → ℝ) := (fun ts : Fin 1 → ℝ => ts 0) ⁻¹' Kt e
  have hR : MeasurableSet R := measurable_pi_apply 0 hK
  have vR : volume R = volume (Kt e) := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hK.nullMeasurableSet
  have sR : R ⊆ Sx a b 1 := fun ts hts => ⟨fun i j hij => absurd hij (by have := Subsingleton.elim i j; rw [this]; exact lt_irrefl _), fun i => by rw [Subsingleton.elim i 0]; exact h _ hts⟩
  refine le_trans ?_ (lintegral_mono_set sR)
  rw [← vR, ← setLIntegral_const]
  refine setLIntegral_mono' hR fun ts hts => ?_
  beta_reduce
  rw [ind_t ((ms_forall (p := pc f Kt e)).2 fun i => ⟨rfl, by rw [Subsingleton.elim i 0]; exact hts⟩), one_mul, ms_card, Fintype.card_fin, if_pos rfl]
open Classical in
/-- **gluing, summed over all orders of the crossings** -/
theorem glue_all {lev : ι → ℕ} (T : Lay I B Q S lev) {S₀ : State} (hP : PotOk S₀.P S₀.Φ) (hM : DR.MeasOk S₀.Φ) {e : Ext} {Cb : ℝ} (hcut : Cutb I B Q S₀.Φ e Cb) {lam : Record} (hw : lam.whi = lam.wlo)
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ S) (he : e.ok Q lam)
    {E : Finset κ} {f : κ → FreeEvent} {Kt : κ → Set ℝ} (hK : ∀ e, MeasurableSet (Kt e)) (ok : ∀ e ∈ E, (f e).ok Q.sites)
    (hKt : ∀ e ∈ E, ∀ t ∈ Kt e, Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S ∧ Cr I B t (f e)) (dj : ∀ e ∈ E, ∀ e' ∈ E, ∀ t, f e = f e' → t ∈ Kt e → t ∈ Kt e' → e = e')
    {A : ℝ} (hA : 0 ≤ A) (hamp : ∀ e ∈ E, ∀ t, A ≤ ampL S₀.P 0 z3 (t, f e))
    (x : ι → ℝ) (hx : ∀ L : List Ev, Srt L → Good E f Kt (L : Multiset Ev) → ∀ i ∈ I, lower (x i) (Zfree S₀ 0 .open_ (B i) (recP (B i) lam L lam.wlo lam.wlo))) :
    er (Real.exp (-Cb)) * er (Real.exp (∑ i ∈ I, x i)) * ∏ e ∈ E, er A * volume (Kt e) ≤ Zfree S₀ 0 e Q lam := by
  have D := T.D
  set W := up (Wk S₀.P 0 z3 (PhiOn S₀.Φ Q e) Q lam.wlo lam.whi lam.timed) with hW
  have mG : MM W := wk_mm hP hM e Q _ _ _
  set K := er (Real.exp (-Cb)) with hKd
  have dj' : ∀ e ∈ E, ∀ e' ∈ E, ∀ t ev, pc f Kt e t ev → pc f Kt e' t ev → e = e' := fun e he e' he' t ev h h' => dj e he e' he' t (h.1.symm.trans h'.1) h.2 h'.2
  -- the crossings
  let Ge : κ → Multiset Ev → ℝ≥0∞ := fun _ M => if M.card = 1 then er A else 0
  have mGe : ∀ e, MM (Ge e) := fun e n ev => by simp only [Ge, ms_card]; exact measurable_const
  have mI : ∀ ev, MeasurableSet {t : ℝ | ∃ e ∈ E, pc f Kt e t ev} := fun ev => by
    rw [show {t : ℝ | ∃ e ∈ E, pc f Kt e t ev} = ⋃ e ∈ E, {t | pc f Kt e t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun e _ => pc_meas hK e ev
  have mC : MM fun M => ind (∀ x ∈ M, ∃ e ∈ E, pc f Kt e x.1 x.2) * ∏ e ∈ E, Ge e (M.filter fun x => pc f Kt e x.1 x.2) :=
    MM.indmul (G := fun M => ∏ e ∈ E, Ge e (M.filter fun x => pc f Kt e x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun e _ => ((mGe e).filt (pc_meas hK e)) n ev) (p := fun t ev => ∃ e ∈ E, pc f Kt e t ev) mI
  have step1 : ∏ e ∈ E, er A * volume (Kt e) ≤ J Q.t0 Q.t1 fun M => ind (∀ x ∈ M, ∃ e ∈ E, pc f Kt e x.1 x.2) * ∏ e ∈ E, Ge e (M.filter fun x => pc f Kt e x.1 x.2) := by
    rw [J_classes Q.t0 Q.t1 (fun e => pc_meas hK e) mGe E dj']
    exact Finset.prod_le_prod' fun e he => J_one e (fun t ht => ⟨(hKt e he t ht).1, (hKt e he t ht).2.1⟩) (hK e) _
  refine (mul_le_mul_left' step1 _).trans ?_
  rw [← J_mul mC, zfree_J, shuffleT mG Q.t0 Q.t1 (Cr_meas I B)]
  unfold J
  refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun e1 => setLIntegral_mono' (Sx_meas _ _ _) fun s hs => ?_
  change _ ≤ ind (∀ i, Cr I B (s i) (e1 i)) * J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * W (ms s e1 + M))
  beta_reduce
  by_cases c1 : ∀ x ∈ ms s e1, ∃ e ∈ E, pc f Kt e x.1 x.2
  swap; · rw [ind_f c1, zero_mul, mul_zero]; exact zero_le _
  by_cases c2 : ∀ e ∈ E, ((ms s e1).filter fun x => pc f Kt e x.1 x.2).card = 1
  swap
  · push_neg at c2; obtain ⟨e', he', h⟩ := c2
    rw [Finset.prod_eq_zero he' (show Ge e' _ = 0 from if_neg h), mul_zero, mul_zero]; exact zero_le _
  have good : Good E f Kt ((lst s e1 : List Ev) : Multiset Ev) := by rw [lst_ms]; exact ⟨c1, c2⟩
  have s1 : StrictMono s := hs.1
  have c1' : ∀ i, ∃ e ∈ E, pc f Kt e (s i) (e1 i) := (ms_forall (p := fun t ev => ∃ e ∈ E, pc f Kt e t ev)).1 c1
  have s2 : ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ∉ S ∧ Cr I B (s i) (e1 i) := fun i => by
    obtain ⟨e', he', h1, h2⟩ := c1' i; rw [h1]; exact hKt e' he' _ h2
  have ok1 : ∀ i, (e1 i).ok Q.sites := fun i => by obtain ⟨e', he', h1, h2⟩ := c1' i; rw [h1]; exact ok e' he'
  have amp1 : ∀ i, A ≤ ampL S₀.P 0 z3 (s i, e1 i) := fun i => by obtain ⟨e', he', h1, h2⟩ := c1' i; rw [h1]; exact hamp e' he' _
  have cm : m = E.card := by
    have := card_classes (E := E) (p := fun e x => pc f Kt e x.1 x.2) (fun e he e' he' x => dj' e he e' he' x.1 x.2) (ms s e1) c1
    rw [ms_card, Fintype.card_fin, Finset.sum_congr rfl c2] at this; simpa using this
  rw [ind_t c1, one_mul, Finset.prod_congr rfl fun e he => (show Ge e _ = er A from if_pos (c2 e he)), Finset.prod_const, ← cm, ind_t fun i => (s2 i).2.2.2, one_mul, ← ENNReal.ofReal_pow hA]
  rw [show K * er (Real.exp (∑ i ∈ I, x i)) * er (A ^ m) = K * er (A ^ m) * er (Real.exp (∑ i ∈ I, x i)) by ring]
  -- the pieces
  let H : ι → Multiset Ev → ℝ≥0∞ := fun i => up (Wk S₀.P 0 z3 (PhiOn S₀.Φ (B i) .open_) (B i) lam.wlo lam.wlo (recP (B i) lam (lst s e1) lam.wlo lam.wlo).timed)
  have mH : ∀ i, MM (H i) := fun i => wk_mm hP hM .open_ (B i) _ _ _
  have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  have fin : (S ∪ Set.range s : Set ℝ).Finite := D.cnt.union (Set.finite_range _)
  have b1 : J Q.t0 Q.t1 (fun M => (K * er (A ^ m)) * (ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) ≤
      J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * W (ms s e1 + M)) := by
    refine J_le fin.countable fun n t ev ht hS => ?_
    by_cases c3 : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2
    swap; · rw [ind_f c3, zero_mul, mul_zero]; exact zero_le _
    have c3' : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2 := fun x hx h => by obtain ⟨i, hi, h1⟩ := c3 x hx; exact h i hi h1
    rw [ind_t c3, one_mul, ind_t c3', one_mul]
    have nd : ((ms s e1 + ms t ev).map Prod.fst).Nodup := by
      rw [Multiset.map_add]
      refine Multiset.nodup_add.2 ⟨ms_nodup.2 s1.injective, ms_nodup.2 ht.1.injective, ?_⟩
      refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
      have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
        unfold ms at hr; rw [Multiset.map_map] at hr
        obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
      obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
      exact hS j (Or.inr ⟨i, hj.symm⟩)
    obtain ⟨n', ts', ev', st, hms⟩ := srt_ex nd
    set ℓ : List Ev := lst ts' ev' with hℓ
    have sℓ : Srt ℓ := srt_ofFn ev' st
    have eℓ : ((ℓ : List Ev) : Multiset Ev) = ms s e1 + ms t ev := by rw [hℓ, lst_ms, hms]
    have mem : ∀ y ∈ ℓ, y ∈ ms s e1 ∨ y ∈ ms t ev := fun y hy => Multiset.mem_add.1 (eℓ ▸ (Multiset.mem_coe.2 hy))
    have crS : ∀ y ∈ ms s e1, Cr I B y.1 y.2 := (ms_forall (p := fun t e => Cr I B t e)).2 fun i => (s2 i).2.2.2
    have fC : (ℓ.filter fun y => Cr I B y.1 y.2 : List Ev).Perm (lst s e1) := by
      refine Multiset.coe_eq_coe.1 ?_
      rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_self.2 crS, Multiset.filter_eq_nil.2 c3', add_zero, lst_ms]
    have fP : ∀ i ∈ I, H i ((ms t ev).filter fun x => inP (B i) x.1 x.2) = wL S₀.P 0 z3 (PhiOn S₀.Φ (B i) .open_) (B i) lam.wlo lam.wlo (recP (B i) lam (lst s e1) lam.wlo lam.wlo).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := fun i hi => by
      have : ((ms t ev).filter fun x => inP (B i) x.1 x.2) = ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) := by
        rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_nil.2 fun y hy => crS y hy i hi, zero_add]
      rw [this]; exact up_wk S₀.P 0 z3 _ (B i) _ _ _ (sℓ.filter _)
    have tℓ : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S := fun y hy => by
      rcases mem y hy with h | h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(s2 i).1, (s2 i).2.1, (s2 i).2.2.1⟩) y h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl h)⟩) y h
    have key := join_ch (P := S₀.P) T hcut hw hU he sℓ tℓ fC.symm (lst_forall (p := fun y => y.2.ok Q.sites) |>.2 ok1)
    rw [Finset.prod_congr rfl fP]
    have e2 : W (ms s e1 + ms t ev) = wL S₀.P 0 z3 (PhiOn S₀.Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by rw [← eℓ]; exact up_wk _ _ _ _ _ _ _ _ sℓ
    rw [e2]
    refine le_trans (mul_le_mul_right' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _) _) key
    rw [List.map_ofFn, List.prod_ofFn]
    calc A ^ m = ∏ _i : Fin m, A := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hA) fun i _ => amp1 i
  refine le_trans ?_ b1
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
  refine mul_le_mul_left' ?_ _
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod' fun i hi => (of_lower (hx _ (srt_ofFn e1 s1) good i hi)).trans ?_
  rw [zfree_J]
  refine J_grow (D.sub i hi).2.1 (D.sub i hi).2.2 fun n ts ev hts hn => ?_
  have sl : Srt (lst ts ev) := srt_ofFn ev hts.1
  show up _ (ms ts ev) = 0
  rw [← lst_ms]
  refine (up_wk S₀.P 0 z3 _ (B i) _ _ _ sl).trans ?_
  unfold wL; dsimp only
  refine if_neg fun h => hn fun j => ?_
  exact ⟨ok_units (h.1 (ts j, ev j) (by rw [List.mem_ofFn']; exact ⟨j, rfl⟩)), (hts.2 j).1, (hts.2 j).2⟩
end FH.KG
#print axioms FH.KG.glue_all
