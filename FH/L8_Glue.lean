/-
Integrating every crossing in its own time interval, keeping the
disjoint event labels sorted and reusing the local comparison in Q_Glue.
The sum of real lower bounds is uniform. The individual ones need not be.
-/
import FH.L8_Order
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {tm : ℝ}
set_option maxHeartbeats 1300000 in
theorem assemble (T : Two I B Q tm) {S : State} (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) {e : Ext} {lam : Record} {wm : Word}
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ≠ tm) (he : e.ok Q lam) {m : ℕ} (e1 : Fin m → FreeEvent) (ok : ∀ i, (e1 i).ok Q.sites) {Sl : Set (Fin m → ℝ)}
    (hSl : ∀ s ∈ Sl, ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ≠ tm ∧ Cr I B (s i) (e1 i)) {A : ℝ} (hA : 0 ≤ A) (hamp : ∀ i t, A ≤ ampL S.P 0 z3 (t, e1 i))
    : ∃ F : (Fin m → FreeEvent) → (Fin m → ℝ) → ℝ≥0∞, (∀ ev, Measurable (F ev)) ∧
      (∑' ev, ∫⁻ t in Sx Q.t0 Q.t1 m, F ev t) ≤ Zfree S 0 e Q lam ∧
      ∀ s : Fin m → ℝ, ∀ σ : Equiv.Perm (Fin m), StrictMono s → s ∘ σ.symm ∈ Sl →
        ∀ x : ι → ℝ, (∀ i ∈ I, lower (x i) (Zfree S 0 .open_ (B i) (rP B Q lam wm (lst s (e1 ∘ σ)) i))) →
          er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) * er (A ^ m) *
            er (Real.exp (∑ i ∈ I, x i)) ≤ F (e1 ∘ σ) s := by
  classical
  have D := T.D
  set W := up (Wk S.P 0 z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed) with hW
  have mG : MM W := wk_mm hP hM e Q _ _ _
  set K := er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) with hK
  let F := fun (ev : Fin m → FreeEvent) (s : Fin m → ℝ) =>
    ind (∀ i, Cr I B (s i) (ev i)) * J Q.t0 Q.t1 fun M =>
      ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * W (ms s ev + M)
  refine ⟨F, fun ev => ?_, ?_, ?_⟩
  · have hc := Cr_meas I B
    refine (ind_meas (all_meas hc ev)).mul ?_
    refine Measurable.ennreal_tsum fun n => Measurable.ennreal_tsum fun ev' => ?_
    have hm : Measurable fun z : (Fin m → ℝ) × (Fin n → ℝ) =>
        ind (∀ x ∈ ms z.2 ev', ¬ Cr I B x.1 x.2) * W (ms z.1 ev + ms z.2 ev') := by
      simp only [ms_forall (p := fun t e => ¬ Cr I B t e)]
      have nc : ∀ e, MeasurableSet {t | ¬ Cr I B t e} := fun e => (hc e).compl
      exact ((ind_meas (all_meas nc ev')).comp measurable_snd).mul (mG.joint ev ev')
    exact hm.lintegral_prod_right'
  · rw [zfree_J, shuffleT mG Q.t0 Q.t1 (Cr_meas I B)]
    exact ENNReal.le_tsum m
  intro s σ s1 hs x lo
  unfold F
  have s2 : ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ≠ tm ∧ Cr I B (s i) ((e1 ∘ σ) i) := by
    intro i
    simpa using hSl _ hs (σ i)
  have ok' : ∀ i, ((e1 ∘ σ) i).ok Q.sites := fun i => ok _
  rw [ind_t fun i => (s2 i).2.2.2, one_mul]
  -- the pieces
  let H : ι → Multiset Ev → ℝ≥0∞ := fun i => up (Wk S.P 0 z3 (PhiOn S.Φ (B i) .open_) (B i) (wl B Q lam wm i) (wr B Q lam wm i) (rP B Q lam wm (lst s (e1 ∘ σ)) i).timed)
  have mH : ∀ i, MM (H i) := fun i => wk_mm hP hM .open_ (B i) _ _ _
  have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  have fin : ({tm} ∪ Set.range s : Set ℝ).Finite := (Set.finite_singleton _).union (Set.finite_range _)
  have b1 : J Q.t0 Q.t1 (fun M => (K * er (A ^ m)) * (ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) ≤
      J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * W (ms s (e1 ∘ σ) + M)) := by
    refine J_le fin.countable fun n t ev ht hS => ?_
    by_cases c3 : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2
    swap; · rw [ind_f c3, zero_mul, mul_zero]; exact zero_le _
    have c3' : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2 := fun x hx h => by obtain ⟨i, hi, h1⟩ := c3 x hx; exact h i hi h1
    rw [ind_t c3, one_mul, ind_t c3', one_mul]
    have nd : ((ms s (e1 ∘ σ) + ms t ev).map Prod.fst).Nodup := by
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
    have eℓ : ((ℓ : List Ev) : Multiset Ev) = ms s (e1 ∘ σ) + ms t ev := by rw [hℓ, lst_ms, hms]
    have mem : ∀ y ∈ ℓ, y ∈ ms s (e1 ∘ σ) ∨ y ∈ ms t ev := fun y hy => Multiset.mem_add.1 (eℓ ▸ (Multiset.mem_coe.2 hy))
    have crS : ∀ y ∈ ms s (e1 ∘ σ), Cr I B y.1 y.2 := (ms_forall (p := fun t e => Cr I B t e)).2 fun i => (s2 i).2.2.2
    have fC : (ℓ.filter fun y => Cr I B y.1 y.2 : List Ev).Perm (lst s (e1 ∘ σ)) := by
      refine Multiset.coe_eq_coe.1 ?_
      rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_self.2 crS, Multiset.filter_eq_nil.2 c3', add_zero, lst_ms]
    have fP : ∀ i ∈ I, H i ((ms t ev).filter fun x => inP (B i) x.1 x.2) = wL S.P 0 z3 (PhiOn S.Φ (B i) .open_) (B i) (wl B Q lam wm i) (wr B Q lam wm i) (rP B Q lam wm (lst s (e1 ∘ σ)) i).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := fun i hi => by
      have : ((ms t ev).filter fun x => inP (B i) x.1 x.2) = ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) := by
        rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_nil.2 fun y hy => crS y hy i hi, zero_add]
      rw [this]; exact up_wk S.P 0 z3 _ (B i) _ _ _ (sℓ.filter _)
    have tℓ : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ≠ tm := fun y hy => by
      rcases mem y hy with h | h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ≠ tm)).2 (fun i => ⟨(s2 i).1, (s2 i).2.1, (s2 i).2.2.1⟩) y h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ≠ tm)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl h)⟩) y h
    have key := join_pt T hP hE (wm := wm) hU he sℓ tℓ fC.symm (lst_forall (p := fun y => y.2.ok Q.sites) |>.2 ok')
    rw [Finset.prod_congr rfl fP]
    have e2 : W (ms s (e1 ∘ σ) + ms t ev) = wL S.P 0 z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by rw [← eℓ]; exact up_wk _ _ _ _ _ _ _ _ sℓ
    rw [e2]
    refine le_trans (mul_le_mul_right' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _) _) key
    rw [List.map_ofFn, List.prod_ofFn]
    calc A ^ m = ∏ _i : Fin m, A := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hA) fun i _ => hamp (σ i) (s i)
  refine le_trans ?_ b1
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
  refine mul_le_mul_left' ?_ _
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod' fun i hi => (of_lower (lo i hi)).trans ?_
  rw [zfree_J]
  refine J_grow (D.sub i hi).2.1 (D.sub i hi).2.2 fun n ts ev hts hn => ?_
  have sl : Srt (lst ts ev) := srt_ofFn ev hts.1
  show up _ (ms ts ev) = 0
  rw [← lst_ms]
  refine (up_wk S.P 0 z3 _ (B i) _ _ _ sl).trans ?_
  unfold wL; dsimp only
  refine if_neg fun h => hn fun j => ?_
  exact ⟨ok_units (h.1 (ts j, ev j) (by rw [List.mem_ofFn']; exact ⟨j, rfl⟩)), (hts.2 j).1, (hts.2 j).2⟩

set_option maxHeartbeats 1300000 in
theorem collect (T : Two I B Q tm) {S : State} (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) {e : Ext} {lam : Record} {wm : Word}
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ≠ tm) (he : e.ok Q lam) {m : ℕ} (e1 : Fin m → FreeEvent) (ok : ∀ i, (e1 i).ok Q.sites) {Sl : Set (Fin m → ℝ)} (hSm : MeasurableSet Sl)
    (hSl : ∀ s ∈ Sl, ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ≠ tm ∧ Cr I B (s i) (e1 i)) {A : ℝ} (hA : 0 ≤ A) (hamp : ∀ i t, A ≤ ampL S.P 0 z3 (t, e1 i))
    (sep : ∀ t ∈ Sl, ∀ t' ∈ Sl, ∀ i j, e1 i = e1 j → t i = t' j → i = j)
    (X : ℝ) (hx : ∀ s : Fin m → ℝ, ∀ σ : Equiv.Perm (Fin m), StrictMono s → s ∘ σ.symm ∈ Sl →
      ∃ x : ι → ℝ, X ≤ ∑ i ∈ I, x i ∧
        ∀ i ∈ I, lower (x i) (Zfree S 0 .open_ (B i) (rP B Q lam wm (lst s (e1 ∘ σ)) i))) :
    er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) * er (A ^ m) * er (Real.exp X) * volume Sl ≤ Zfree S 0 e Q lam := by
  obtain ⟨F,_,upper,step⟩ := assemble T hP hM hE (wm := wm) hU he e1 ok hSl hA hamp
  refine le_trans ?_ upper
  refine ordered hSm e1 (fun s hs i => ⟨(hSl s hs i).1,(hSl s hs i).2.1⟩) sep ?_
  intro s σ s1 hs
  obtain ⟨x,x1,lo⟩ := hx s σ s1 hs
  exact le_trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr x1)) _) (step s σ s1 hs x lo)
end FH.L8
#print axioms FH.L8.collect
