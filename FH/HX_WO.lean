/-
FH.HX_WO: tools for the surgery of kernels: (1) the shuffle identity for functions of ordered lists (`up`, `shuffleW`); (2) `chron` depends only on the lists of actions at each time (`chron_fib`);
(3) sums over the supports that meet a finite set of cells (`supp_sum`); (4) measurability of the weight of FH.Core (`weight_meas`). No axioms, no `sorry`.
-/
import FH.HX_WN
import FH.P_Meas
import FH.DX_D19
import FH.R4_Refl1
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX.Sh
section up
variable {E : Type}
theorem ms_card {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E) : (ms ts ev).card = Fintype.card ι := by unfold ms; rw [Multiset.card_map]; rfl
theorem ms_list {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → E) : ms ts ev = (List.ofFn fun i => (ts i, ev i) : List (ℝ × E)) := by
  unfold ms; rw [Fin.univ_val_map]
theorem ms_uniq {n n' : ℕ} {ts : Fin n → ℝ} {ev : Fin n → E} {ts' : Fin n' → ℝ} {ev' : Fin n' → E} (h : StrictMono ts) (h' : StrictMono ts') (e : ms ts ev = ms ts' ev') :
    ∃ q : n = n', (ts = fun i => ts' (Fin.cast q i)) ∧ ev = fun i => ev' (Fin.cast q i) := by
  have hn : n = n' := by have := congrArg Multiset.card e; rwa [ms_card, ms_card, Fintype.card_fin, Fintype.card_fin] at this
  subst hn
  rw [ms_list, ms_list, Multiset.coe_eq_coe] at e
  haveI : IsAntisymm (ℝ × E) fun q q' => q.1 < q'.1 := ⟨fun _ _ a b => absurd (a.trans b) (lt_irrefl _)⟩
  have srt : ∀ {ts : Fin n → ℝ} {ev : Fin n → E}, StrictMono ts → (List.ofFn fun i => (ts i, ev i)).Pairwise fun q q' => q.1 < q'.1 := fun h => List.pairwise_ofFn.2 fun i j hij => h hij
  have := List.ofFn_injective (List.eq_of_perm_of_sorted (r := fun q q' : ℝ × E => q.1 < q'.1) e (srt h) (srt h'))
  exact ⟨rfl, funext fun i => congrArg Prod.fst (congrFun this i), funext fun i => congrArg Prod.snd (congrFun this i)⟩
variable (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
/-- a function of ordered lists as a function of multisets -/
def up (M : Multiset (ℝ × E)) : ℝ≥0∞ := ⨆ n, ⨆ ts : Fin n → ℝ, ⨆ ev : Fin n → E, ⨆ _ : StrictMono ts ∧ ms ts ev = M, W n ts ev
theorem up_eq {n : ℕ} {ts : Fin n → ℝ} (ev : Fin n → E) (h : StrictMono ts) : up W (ms ts ev) = W n ts ev := by
  refine le_antisymm (iSup_le fun n' => iSup_le fun ts' => iSup_le fun ev' => iSup_le fun ⟨h', e⟩ => ?_) (le_iSup_of_le n <| le_iSup_of_le ts <| le_iSup_of_le ev <| le_iSup_of_le ⟨h, rfl⟩ le_rfl)
  obtain ⟨q, e1, e2⟩ := ms_uniq h' h e
  subst q; rw [e1, e2]; exact le_rfl
theorem ms_nodup {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → E} : ((ms ts ev).map Prod.fst).Nodup ↔ Function.Injective ts := by
  unfold ms
  rw [Multiset.map_map]
  constructor
  · intro h i j hij; exact Multiset.inj_on_of_nodup_map h i (Finset.mem_univ_val i) j (Finset.mem_univ_val j) hij
  · intro h; exact Finset.univ.nodup.map h
theorem up_meas (hW : ∀ n ev, Measurable fun ts => W n ts ev) (n : ℕ) (ev : Fin n → E) : Measurable fun ts : Fin n → ℝ => up W (ms ts ev) := by
  classical
  have e : (fun ts : Fin n → ℝ => up W (ms ts ev)) = fun ts => ⨆ σ : Equiv.Perm (Fin n), if StrictMono (ts ∘ σ) then W n (ts ∘ σ) (ev ∘ σ) else 0 := by
    funext ts
    refine le_antisymm (iSup_le fun n' => iSup_le fun ts' => iSup_le fun ev' => iSup_le fun ⟨h', e⟩ => ?_) (iSup_le fun σ => ?_)
    · have inj : Function.Injective ts := by rw [← ms_nodup (ev := ev), ← e, ms_nodup]; exact h'.injective
      obtain ⟨σ, hσ, -⟩ := sort_unique inj
      obtain ⟨q, e1, e2⟩ := ms_uniq h' hσ (e.trans (ms_equiv σ ts ev).symm)
      subst q
      refine le_iSup_of_le σ ?_
      rw [if_pos hσ, e1, e2]; exact le_rfl
    · split_ifs with h
      · rw [← ms_equiv σ ts ev, up_eq W _ h]
      · exact zero_le _
  rw [e]
  exact Measurable.iSup fun σ => Measurable.ite ((sm_meas n).preimage (perm_mp σ).measurable) ((hW n _).comp (perm_mp σ).measurable) measurable_const
/-- distinct times can be ordered -/
theorem merge_ex {k l : ℕ} (s : Fin k → ℝ) (e1 : Fin k → E) (t : Fin l → ℝ) (e2 : Fin l → E) (h : ((ms s e1 + ms t e2).map Prod.fst).Nodup) :
    ∃ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → E), StrictMono ts ∧ ms ts ev = ms s e1 + ms t e2 := by
  let e : Fin (k + l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
  have h1 : ms (Sum.elim s t ∘ e) (Sum.elim e1 e2 ∘ e) = ms s e1 + ms t e2 := by rw [ms_equiv, ms_sum]; rfl
  have inj : Function.Injective (Sum.elim s t ∘ e) := by rw [← ms_nodup (ev := Sum.elim e1 e2 ∘ e), h1]; exact h
  obtain ⟨σ, hσ, -⟩ := sort_unique inj
  exact ⟨_, _, _, hσ, (ms_equiv σ _ _).trans h1⟩
theorem shuffleW [Countable E] (hW : ∀ n ev, Measurable fun ts => W n ts ev) (a b : ℝ) (p : E → Prop) : ∑' n : ℕ, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, W n ts ev =
    ∑' k : ℕ, ∑' e1 : Fin k → {e // p e}, ∫⁻ s in Sx a b k, ∑' l : ℕ, ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Sx a b l, up W (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1) := by
  rw [← shuffle (up W) (up_meas W hW) a b p]
  exact tsum_congr fun n => tsum_congr fun ev => setLIntegral_congr_fun (Sx_meas a b n) fun ts hts => (up_eq W ev hts.1).symm
end up
/-! ## `chron` -/
open FH
def fib (t : ℝ) (l : List Timed) : List Timed := l.filter fun a => decide (a.t = t)
theorem fib_chron (t : ℝ) (l : List Timed) : fib t (chron l) = fib t l := by
  have h1 : (fib t l).Sublist (chron l) := by
    refine List.sublist_mergeSort (le := fun a b : Timed => decide (a.t ≤ b.t)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) ?_ List.filter_sublist
    refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {a b} ha hb _ => ?_) (List.pairwise_of_forall fun _ _ => trivial)
    have := (List.mem_filter.1 ha).2; have := (List.mem_filter.1 hb).2
    simp only [decide_eq_true_eq] at *; linarith
  have h2 := h1.filter fun a => decide (a.t = t)
  have h3 : (fib t l).filter (fun a => decide (a.t = t)) = fib t l := by unfold fib; rw [List.filter_filter]; simp
  rw [h3] at h2
  exact (h2.eq_of_length (((List.mergeSort_perm l _).filter _).length_eq).symm).symm
theorem fib_ext : ∀ {l l' : List Timed}, l.Pairwise (fun a b => a.t ≤ b.t) → l'.Pairwise (fun a b => a.t ≤ b.t) → (∀ t, fib t l = fib t l') → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons b l' => have := h b.t; simp [fib] at this
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => have := h a.t; simp [fib] at this
    | cons b l' =>
      have ha : a ∈ b :: l' := by
        have : a ∈ fib a.t (a :: l) := by simp [fib]
        rw [h] at this; exact List.mem_of_mem_filter this
      have hb : b ∈ a :: l := by
        have : b ∈ fib b.t (b :: l') := by simp [fib]
        rw [← h] at this; exact List.mem_of_mem_filter this
      have h1' := List.pairwise_cons.1 h1; have h2' := List.pairwise_cons.1 h2
      have e : a.t = b.t := by
        refine le_antisymm ?_ ?_
        · rcases List.mem_cons.1 hb with h | h; exacts [by rw [h], h1'.1 _ h]
        · rcases List.mem_cons.1 ha with h | h; exacts [by rw [h], h2'.1 _ h]
      have h3 := h a.t
      simp only [fib, List.filter_cons, decide_true, if_true, e] at h3
      have hab : a = b := (List.cons.inj h3).1
      subst hab
      congr 1
      refine ih h1'.2 h2'.2 fun t => ?_
      have := h t
      simp only [fib, List.filter_cons] at this ⊢
      split_ifs at this
      · exact (List.cons.inj this).2
      · exact this
theorem chron_fib {l l' : List Timed} (h : ∀ t, fib t l = fib t l') : chron l = chron l' :=
  fib_ext (R4.chron_le l) (R4.chron_le l') fun t => by rw [fib_chron, fib_chron, h]
theorem fib_append (t : ℝ) (l l' : List Timed) : fib t (l ++ l') = fib t l ++ fib t l' := List.filter_append ..
/-- permuting actions whose times are all different does not change the order -/
theorem fib_perm {l l' : List Timed} (h : l.Perm l') (hd : l.Pairwise fun a b => a.t ≠ b.t) (t : ℝ) : fib t l = fib t l' := by
  have hp : (fib t l).Perm (fib t l') := h.filter _
  have : (fib t l).length ≤ 1 := by
    have h1 : (fib t l).Pairwise fun a b => a.t ≠ b.t := hd.filter _
    match hl : fib t l, h1 with
    | [], _ => simp
    | [_], _ => simp
    | a :: b :: r, h1 =>
      have ha : a ∈ fib t l := by rw [hl]; simp
      have hb : b ∈ fib t l := by rw [hl]; simp
      have := (List.mem_filter.1 ha).2; have := (List.mem_filter.1 hb).2
      simp only [decide_eq_true_eq] at *
      exact absurd (by linarith) ((List.pairwise_cons.1 h1).1 b (by simp))
  match hl : fib t l, this with
  | [], _ => rw [hl] at hp; exact (hp.symm.eq_nil).symm
  | [a], _ => rw [hl] at hp; exact (List.perm_singleton.1 hp.symm).symm
theorem chron_map {φ : Timed → Timed} (h : ∀ a, (φ a).t = a.t) (l : List Timed) : chron (l.map φ) = (chron l).map φ := by
  unfold chron
  exact (List.map_mergeSort (f := φ) (r := fun a b : Timed => decide (a.t ≤ b.t)) (s := fun a b : Timed => decide (a.t ≤ b.t)) fun i _ j _ => by simp only [h]).symm
theorem run_map {φ : Timed → Timed} (h : ∀ a, (φ a).us = a.us) (l : List Timed) (w : Word) : run (l.map φ) w = run l w := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, run, h]; congr 1; funext v; exact ih v
theorem wordAt_map {φ : Timed → Timed} (h : ∀ a, (φ a).t = a.t) (h' : ∀ a, (φ a).us = a.us) (w : Word) (l : List Timed) (t : ℝ) : wordAt w (l.map φ) t = wordAt w l t := by
  unfold wordAt
  rw [List.filter_map, chron_map h, run_map h']
  congr 5; funext a; simp [h]
/-! ## sums over supports -/
theorem beta_nn {P : Params} {Φ : Potential} {β : Finset Cell → ℝ} (h : ∀ X h, |Φ X h| ≤ β X) (X) : 0 ≤ β X := (abs_nonneg _).trans (h X ⟨fun _ => .e, []⟩)
open Classical in
theorem supp_sum {ε : ℝ} {β : Finset Cell → ℝ} (h0 : ∀ X, 0 ≤ β X) (h : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε) (T : Finset Cell) :
    Summable (fun X => if ∃ z ∈ T, z ∈ X then β X else 0) ∧ ∑' X, (if ∃ z ∈ T, z ∈ X then β X else 0) ≤ T.card * ε := by
  have nn : ∀ X, 0 ≤ (if ∃ z ∈ T, z ∈ X then β X else 0) := fun X => by split_ifs; exacts [h0 X, le_rfl]
  have key : ∀ S : Finset (Finset Cell), ∑ X ∈ S, (if ∃ z ∈ T, z ∈ X then β X else 0) ≤ T.card * ε := fun S => by
    calc _ ≤ ∑ X ∈ S, ∑ z ∈ T, (if z ∈ X then β X else 0) := Finset.sum_le_sum fun X _ => by
          split_ifs with hX
          · obtain ⟨z, hz, hX⟩ := hX
            calc β X = if z ∈ X then β X else 0 := by rw [if_pos hX]
              _ ≤ _ := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by dsimp only; split_ifs; exacts [h0 X, le_rfl]) hz
          · exact Finset.sum_nonneg fun z _ => by split_ifs; exacts [h0 X, le_rfl]
      _ = ∑ z ∈ T, ∑ X ∈ S, (if z ∈ X then β X else 0) := Finset.sum_comm
      _ ≤ ∑ z ∈ T, ε := Finset.sum_le_sum fun z _ => by
          rw [← Finset.sum_filter]
          refine le_trans (Finset.sum_le_sum fun X _ => ?_) (h z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.1 hX).2)
          exact le_mul_of_one_le_left (h0 X) (one_le_pow₀ (by have : (0 : ℝ) ≤ cdiam X := Nat.cast_nonneg _; linarith))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨summable_of_sum_le nn key, (summable_of_sum_le nn key).tsum_le_of_sum_le key⟩
/-- the terms of the convention -/
def sel (Q : Box) : Ext → Finset Cell → Prop | .open_, X => Q.inside X | .cond _, X => Q.meets X
def hst (e : Ext) (h : History) : History := match e with | .open_ => h | .cond x => merge x h
open Classical in
theorem PhiOn_eq (Φ : Potential) (Q : Box) (e : Ext) (h : History) : PhiOn Φ Q e h = ∑' X, if sel Q e X then Φ X (hst e h) else 0 := by cases e <;> rfl
/-- the cells of a box -/
def bxc (Q : Box) : Finset Cell := Q.sites ×ˢ Finset.Icc ⌊Q.t0⌋ ⌈Q.t1⌉
theorem sel_cells {Q : Box} {e : Ext} {X : Finset Cell} (h : sel Q e X) (hX : X.Nonempty) : ∃ z ∈ bxc Q, z ∈ X := by
  cases e with
  | open_ =>
    obtain ⟨z, hz⟩ := hX
    obtain ⟨h1, h2⟩ := h z hz
    have h3 := h2 (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl, by linarith⟩)
    exact ⟨z, Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨by exact_mod_cast (Int.floor_le _).trans h3.1, by exact_mod_cast h3.2.trans (Int.le_ceil _)⟩⟩, hz⟩
  | cond x =>
    obtain ⟨z, hz, h1, t, h2, h3⟩ := h
    refine ⟨z, Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, hz⟩
    · have : (⌊Q.t0⌋ : ℝ) < z.2 + 1 := (Int.floor_le _).trans_lt (h3.1.trans h2.2)
      have : ⌊Q.t0⌋ < z.2 + 1 := by exact_mod_cast this
      omega
    · have : (z.2 : ℝ) < ⌈Q.t1⌉ := (h2.1.trans_lt h3.2).trans_le (Int.le_ceil _)
      exact le_of_lt (by exact_mod_cast this)
open Classical in
theorem sel_summable {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (Q : Box) (e : Ext) (h : History) : Summable fun X => if sel Q e X then Φ X h else 0 := by
  obtain ⟨β, h1, h2⟩ := hΦ.norm
  have h0 : ∀ X, 0 ≤ β X := beta_nn (P := P) h1
  refine Summable.of_norm_bounded (g := fun X => (if ∃ z ∈ bxc Q, z ∈ X then β X else 0) + if X = ∅ then β ∅ else 0) ((supp_sum h0 h2 (bxc Q)).1.add (summable_of_ne_finset_zero (s := {∅}) fun X hX => if_neg (by simpa using hX))) fun X => ?_
  have nn : 0 ≤ (if ∃ z ∈ bxc Q, z ∈ X then β X else 0) := by split_ifs; exacts [h0 X, le_rfl]
  have nn' : 0 ≤ (if X = ∅ then β ∅ else 0) := by split_ifs; exacts [h0 _, le_rfl]
  by_cases hs : sel Q e X
  · rw [if_pos hs]
    rcases X.eq_empty_or_nonempty with rfl | hX
    · beta_reduce; rw [if_pos (rfl : (∅ : Finset Cell) = ∅)]; exact (h1 _ _).trans (by linarith)
    · beta_reduce; rw [if_pos (sel_cells hs hX)]; exact (h1 _ _).trans (by linarith)
  · rw [if_neg hs, norm_zero]; exact add_nonneg nn nn'
/-! ## measurability -/
section meas
open FH.P
variable {X : Type} [MeasurableSpace X]
theorem phi_tame {Φ : Potential} (hΦ : DR.MeasOk Φ) {L : X → List Timed} (h : TameA L) (Y : Finset Cell) (w : Word) : Measurable fun x => Φ Y ⟨w, L x⟩ :=
  h.fn (F := fun l => Φ Y ⟨w, l⟩) fun I hI => by
    have e : ∀ x, (evL I x).map tmd = List.ofFn fun i : Fin I.length => (⟨(I.get i).1 x, (I.get i).2.1, (I.get i).2.2⟩ : Timed) := fun x => by
      unfold evL; rw [List.map_map]; conv_lhs => rw [← List.ofFn_get I]
      rw [List.map_ofFn]; rfl
    simp only [e]
    exact (hΦ Y w I.length fun i => (I.get i).2).comp (measurable_pi_lambda _ fun i => hI _ (List.get_mem I i))
theorem phiOn_tame {P : Params} {Φ : Potential} (hP : PotOk P Φ) (hΦ : DR.MeasOk Φ) {L : X → List Timed} (h : TameA L) (Q : Box) (e : Ext) (w : Word) : Measurable fun x => PhiOn Φ Q e ⟨w, L x⟩ := by
  classical
  simp only [PhiOn_eq]
  have m : ∀ Y, Measurable fun x => if sel Q e Y then Φ Y (hst e ⟨w, L x⟩) else 0 := fun Y => by
    by_cases hs : sel Q e Y
    · simp only [if_pos hs]
      cases e with
      | open_ => exact phi_tame hΦ h Y w
      | cond y => exact phi_tame hΦ ((TameA.const y.acts).append h).chron Y y.w
    · simp only [if_neg hs]; exact measurable_const
  haveI : (atTop : Filter (Finset (Finset Cell))).IsCountablyGenerated := inferInstance
  exact measurable_of_tendsto_metrizable' atTop (fun S => Finset.measurable_sum S fun Y _ => m Y) (tendsto_pi_nhds.2 fun x => (sel_summable hP Q e _).hasSum)
theorem weight_meas {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) (g : ℝ) (Q : Box) (e : Ext) (w w' : Word) (pres : List Timed) (n : ℕ) (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => weight S.P g 0 (PhiOn S.Φ Q e) Q w w' pres ts ev := by
  classical
  have tA : TameA fun ts : Fin n → ℝ => allActs pres ts ev := ((TameA.const pres).append (TameA.ofFn fun i => ((ev i).units, (ev i).isPin))).chron
  unfold weight
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ((measurable_const.mul (tA.occ w (fun v => (count Q.sites v : ℝ)) _ _)).add (phiOn_tame hP hΦ tA Q e w))))) measurable_const
  have := (tA.run w (β := Prop) fun o => (∀ i, (ev i).ok Q.sites) ∧ ∃ v, o = some v ∧ ∀ x ∈ Q.sites, v x = w' x)
  exact measurableSet_setOf.2 this
end meas
end FH.HX.Sh
#print axioms FH.HX.Sh.shuffleW
#print axioms FH.HX.Sh.weight_meas
#print axioms FH.HX.Sh.chron_fib
