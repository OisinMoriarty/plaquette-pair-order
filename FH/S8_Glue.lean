/-
FH.S8_Glue. Integration with arbitrary nonnegative pin rates,
following Q_Glue with the activity retained on both sides.
-/
import FH.S8_Join
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.S8
open FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {tm : ℝ}
def Zg (S : State) (g : ℝ) (e : Ext) (Q : Box) (lam : Record) :=
  Zcirc S.P g z3 (PhiOn S.Φ Q e) Q lam

variable {g : ℝ}
theorem zg_J (S : State) (e : Ext) (Q : Box) (lam : Record) : Zg S g e Q lam = J Q.t0 Q.t1 (up (Wk S.P g z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed)) := by
  rw [J_up]; unfold Zg Zcirc kernel
  exact tsum_congr fun n => tsum_congr fun ev => lintegral_congr fun ts => rfl
theorem mmG (g : ℝ) {S : State} (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (e : Ext) (Q : Box) (w w' : Word) (pres : List Timed) : MM (up (Wk S.P g z3 (PhiOn S.Φ Q e) Q w w' pres)) :=
  up_meas _ fun n ev => weight_meas hP hM g Q e w w' pres n ev
open Classical in
/-- **gluing, integrated** -/
theorem glueG (hg : 0 ≤ g) (T : Two I B Q tm) {S : State} (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) {e : Ext} {lam : Record} {wm : Word}
    (hU : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ≠ tm) (he : e.ok Q lam) {m : ℕ} (e1 : Fin m → FreeEvent) (ok : ∀ i, (e1 i).ok Q.sites) {Sl : Set (Fin m → ℝ)} (hSm : MeasurableSet Sl)
    (hSl : ∀ s ∈ Sl, StrictMono s ∧ ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ≠ tm ∧ Cr I B (s i) (e1 i)) {A : ℝ} (hA : 0 ≤ A) (hamp : ∀ i t, A ≤ ampL S.P g z3 (t, e1 i))
    (x : ι → ℝ) (hx : ∀ s ∈ Sl, ∀ i ∈ I, lower (x i) (Zg S g .open_ (B i) (rP B Q lam wm (lst s e1) i))) :
    er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) * er (A ^ m) * er (Real.exp (∑ i ∈ I, x i)) * volume Sl ≤ Zg S g e Q lam := by
  have D := T.D
  set W := up (Wk S.P g z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed) with hW
  have mG : MM W := mmG g hP hM e Q _ _ _
  set K := er (Real.exp (-(2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * S.P.ε₀)))) with hK
  rw [zg_J, shuffleT mG Q.t0 Q.t1 (Cr_meas I B)]
  refine le_trans ?_ (ENNReal.le_tsum m)
  refine le_trans ?_ (ENNReal.le_tsum e1)
  refine le_trans ?_ (lintegral_mono_set (s := Sl) fun s hs => ⟨(hSl s hs).1, fun i => ⟨((hSl s hs).2 i).1, ((hSl s hs).2 i).2.1⟩⟩)
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hSm fun s hs => ?_
  obtain ⟨s1, s2⟩ := hSl s hs
  rw [ind_t fun i => (s2 i).2.2.2, one_mul]
  -- the pieces
  let H : ι → Multiset Ev → ℝ≥0∞ := fun i => up (Wk S.P g z3 (PhiOn S.Φ (B i) .open_) (B i) (wl B Q lam wm i) (wr B Q lam wm i) (rP B Q lam wm (lst s e1) i).timed)
  have mH : ∀ i, MM (H i) := fun i => mmG g hP hM .open_ (B i) _ _ _
  have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  have fin : ({tm} ∪ Set.range s : Set ℝ).Finite := (Set.finite_singleton _).union (Set.finite_range _)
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
    have fP : ∀ i ∈ I, H i ((ms t ev).filter fun x => inP (B i) x.1 x.2) = wL S.P g z3 (PhiOn S.Φ (B i) .open_) (B i) (wl B Q lam wm i) (wr B Q lam wm i) (rP B Q lam wm (lst s e1) i).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := fun i hi => by
      have : ((ms t ev).filter fun x => inP (B i) x.1 x.2) = ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) := by
        rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_eq_nil.2 fun y hy => crS y hy i hi, zero_add]
      rw [this]; exact up_wk S.P g z3 _ (B i) _ _ _ (sℓ.filter _)
    have tℓ : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ≠ tm := fun y hy => by
      rcases mem y hy with h | h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ≠ tm)).2 (fun i => ⟨(s2 i).1, (s2 i).2.1, (s2 i).2.2.1⟩) y h
      · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ≠ tm)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl h)⟩) y h
    have key := joinG hg T hP hE (wm := wm) hU he sℓ tℓ fC.symm (lst_forall (p := fun y => y.2.ok Q.sites) |>.2 ok)
    rw [Finset.prod_congr rfl fP]
    have e2 : W (ms s e1 + ms t ev) = wL S.P g z3 (PhiOn S.Φ Q e) Q lam.wlo lam.whi lam.timed ℓ := by rw [← eℓ]; exact up_wk _ _ _ _ _ _ _ _ sℓ
    rw [e2]
    refine le_trans (mul_le_mul_right' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _) _) key
    rw [List.map_ofFn, List.prod_ofFn]
    calc A ^ m = ∏ _i : Fin m, A := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hA) fun i _ => hamp i (s i)
  refine le_trans ?_ b1
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
  refine mul_le_mul_left' ?_ _
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod' fun i hi => (of_lower (hx s hs i hi)).trans ?_
  rw [zg_J]
  refine J_grow (D.sub i hi).2.1 (D.sub i hi).2.2 fun n ts ev hts hn => ?_
  have sl : Srt (lst ts ev) := srt_ofFn ev hts.1
  show up _ (ms ts ev) = 0
  rw [← lst_ms]
  refine (up_wk S.P g z3 _ (B i) _ _ _ sl).trans ?_
  unfold wL; dsimp only
  refine if_neg fun h => hn fun j => ?_
  exact ⟨ok_units (h.1 (ts j, ev j) (by rw [List.mem_ofFn']; exact ⟨j, rfl⟩)), (hts.2 j).1, (hts.2 j).2⟩
end FH.S8
#print axioms FH.S8.glueG
