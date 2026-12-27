/-
FH.HX_WU: the potential of a box against the open potentials of the pieces of a division: difference at most `2 ε₀ ×` (number of boundary cells of the pieces); a conditional exterior agrees with the open one
strictly inside (Lemma B.7(1),(2)). No axioms, no `sorry`.
-/
import FH.HX_WT
import FH.BR_B71
import FH.P_MeasG
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
/-- a division of `Q` into boxes, up to a finite set `S` of seam times -/
structure Dv {ι : Type} (I : Finset ι) (B : ι → Box) (Q : Box) (S : Set ℝ) : Prop where
  sub : ∀ i ∈ I, (B i).sites ⊆ Q.sites ∧ Q.t0 ≤ (B i).t0 ∧ (B i).t1 ≤ Q.t1
  cov : ∀ x ∈ Q.sites, ∀ t, Q.t0 < t → t < Q.t1 → t ∉ S → ∃ i ∈ I, x ∈ (B i).sites ∧ (B i).t0 < t ∧ t < (B i).t1
  dis : ∀ i ∈ I, ∀ j ∈ I, ∀ x t, x ∈ (B i).sites → ((B i).t0 < t ∧ t < (B i).t1) → x ∈ (B j).sites → ((B j).t0 < t ∧ t < (B j).t1) → i = j
  vol : ∑ i ∈ I, (B i).vol = Q.vol
  cnt : S.Finite
/-- all cells strictly inside -/
def Str (Q : Box) (X : Finset Cell) : Prop := ∀ z ∈ X, z.1 ∈ Q.sites ∧ ∀ t ∈ cellTime z.2, Q.t0 < t ∧ t < Q.t1
theorem off {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (h : a < b) : ∃ t, a < t ∧ t < b ∧ t ∉ S := by
  obtain ⟨t, h1, h2⟩ := ((Set.Ioo_infinite h).diff hS).nonempty
  exact ⟨t, h1.1, h1.2, h2⟩
theorem cm_str {Q : Box} {X : Finset Cell} (h : ∀ z ∈ X, cm Q z) (hb : ∀ z ∈ X, z ∉ bdC Q) : Str Q X := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := h z hz
  have hn := hb z hz
  have hn : ¬ (z.2 = ⌊Q.t0⌋ ∨ z.2 = ⌊Q.t1⌋ ∨ z.2 = ⌈Q.t1⌉ - 1) := fun h => hn (Finset.mem_union_right _ (Finset.mem_product.2 ⟨h1, by simpa using h⟩))
  push_neg at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have a1 : ⌊Q.t0⌋ < z.2 := by
    have : ⌊Q.t0⌋ < z.2 + 1 := by rw [Int.floor_lt]; push_cast; exact h2
    omega
  have a2 : z.2 + 1 < ⌈Q.t1⌉ := by have : z.2 < ⌈Q.t1⌉ := Int.lt_ceil.2 h3
                                   omega
  have b1 : Q.t0 < z.2 := by rwa [Int.floor_lt] at a1
  have b2 : (z.2 : ℝ) + 1 < Q.t1 := by rw [Int.lt_ceil] at a2; push_cast at a2; exact a2
  exact ⟨h1, fun t ht => ⟨b1.trans_le ht.1, ht.2.trans b2⟩⟩
theorem cm_all {Q : Box} {X : Finset Cell} (hX : B.Conn X) (hb : ∀ z ∈ X, z ∉ bdC Q) {z : Cell} (hz : z ∈ X) (hc : cm Q z) : ∀ z ∈ X, cm Q z := by
  intro z' hz'
  have : z' ∈ X ∧ cm Q z' := by
    have hp := hX z hz z' hz'
    clear hz'
    induction hp with
    | refl => exact ⟨hz, hc⟩
    | tail _ hab ih =>
      refine ⟨hab.1, ?_⟩
      by_contra hn
      exact hb _ ih.1 (exit_bd ih.2 hn hab.2)
  exact this.2
theorem ins_cm {Q : Box} {X : Finset Cell} (h : Q.inside X) {z : Cell} (hz : z ∈ X) : cm Q z := by
  obtain ⟨h1, h2⟩ := h z hz
  have a := (h2 (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl, by linarith⟩)).1
  have b := (h2 (show (z.2 : ℝ) + 1 / 2 ∈ cellTime z.2 from ⟨by linarith, by linarith⟩)).2
  exact ⟨h1, by linarith, by linarith⟩
theorem Str.inside {Q : Box} {X : Finset Cell} (h : Str Q X) : Q.inside X := fun z hz => ⟨(h z hz).1, fun t ht => ⟨((h z hz).2 t ht).1.le, ((h z hz).2 t ht).2.le⟩⟩
theorem Str.meets {Q : Box} {X : Finset Cell} (h : Str Q X) (hX : X.Nonempty) : Q.meets X := by
  obtain ⟨z, hz⟩ := hX
  exact ⟨z, hz, (h z hz).1, z.2, ⟨le_rfl, by linarith⟩, (h z hz).2 _ ⟨le_rfl, by linarith⟩⟩
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
theorem Dv.cm (h : Dv I B Q S) {z : Cell} (hz : cm Q z) : ∃ i ∈ I, BR.cm (B i) z := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hl : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  obtain ⟨t, t1, t2, t3⟩ := off h.cnt (show max Q.t0 (z.2 : ℝ) < min Q.t1 (z.2 + 1) from max_lt (lt_min hl h2) (lt_min h3 (by linarith)))
  rw [max_lt_iff] at t1; rw [lt_min_iff] at t2
  obtain ⟨i, hi, a, b, c⟩ := h.cov z.1 h1 t t1.1 t2.1 t3
  exact ⟨i, hi, a, by linarith, by linarith⟩
theorem Dv.str (h : Dv I B Q S) {i} (hi : i ∈ I) {X : Finset Cell} (hX : Str (B i) X) : Str Q X := fun z hz =>
  ⟨(h.sub i hi).1 (hX z hz).1, fun t ht => ⟨(h.sub i hi).2.1.trans_lt ((hX z hz).2 t ht).1, ((hX z hz).2 t ht).2.trans_le (h.sub i hi).2.2⟩⟩
theorem Dv.one (h : Dv I B Q S) {i j} (hi : i ∈ I) (hj : j ∈ I) {X : Finset Cell} (hne : X.Nonempty) (h1 : (B i).inside X) (h2 : (B j).inside X) : i = j := by
  obtain ⟨z, hz⟩ := hne
  have key : ∀ k, (FH.Box.inside (B k) X) → z.1 ∈ (B k).sites ∧ (B k).t0 < (z.2 : ℝ) + 1 / 2 ∧ (z.2 : ℝ) + 1 / 2 < (B k).t1 := fun k hk => by
    obtain ⟨a, b⟩ := hk z hz
    have c := (b (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl, by linarith⟩)).1
    have d := (b (show (z.2 : ℝ) + 3 / 4 ∈ cellTime z.2 from ⟨by linarith, by linarith⟩)).2
    exact ⟨a, by linarith, by linarith⟩
  exact h.dis i hi j hj z.1 _ (key i h1).1 (key i h1).2 (key j h2).1 (key j h2).2
open Classical in
def sl (Q : Box) : FHG.ExtM → Finset Cell → Prop | .open_, X => Q.inside X | .cond _ _, X => Q.meets X
def hs (e : FHG.ExtM) (h : History) : History := match e with | .open_ => h | .cond x _ => merge x h
def mk (e : FHG.ExtM) : FHG.Marks := match e with | .open_ => [] | .cond _ m => m ++ []
open Classical in
theorem phi_eq (Φ : FHG.MPot) (Q : Box) (e : FHG.ExtM) (h : History) : FHG.PhiOnM Φ Q e [] h = ∑' X, (if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e) := by
  cases e <;> (unfold FHG.PhiOnM; exact tsum_congr fun X => by simp [sl, hs, mk])
theorem sl_cells {e : FHG.ExtM} {X : Finset Cell} (h : sl Q e X) (hX : X.Nonempty) : ∃ z ∈ X, cm Q z := by
  cases e with
  | open_ => obtain ⟨z, hz⟩ := hX; exact ⟨z, hz, ins_cm h hz⟩
  | cond => exact cm_iff h
theorem Str.sl {e : FHG.ExtM} {X : Finset Cell} (h : Str Q X) (hX : X.Nonempty) : sl Q e X := by
  cases e; exacts [h.inside, h.meets hX]
open Classical in
theorem sl_sum {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) (Q : Box) (e : FHG.ExtM) (h : History) (m : FHG.Marks) : Summable fun X => (if sl Q e X then (1 : ℝ) else 0) * Φ X h m :=
  P.sum_ok hΦ (P.Tb Q) h m _ (fun X => by split_ifs <;> simp) fun X hX h0 => by
    have : sl Q e X := by by_contra hc; exact h0 (if_neg hc)
    obtain ⟨z, hz, a, b, c⟩ := sl_cells this hX
    exact ⟨z, P.Tb_mem a b c.le, hz⟩
open Classical in
/-- **B.7(1) for a division** -/
theorem phi_cut (D : Dv I B Q S) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {h : History} {h' : ι → History}
    (h1 : ∀ i ∈ I, ∀ X, Str (B i) X → AgreeOn X h (h' i)) (h2 : ∀ X, Str Q X → AgreeOn X (hs e h) h) (h3 : ∀ X, Str Q X → (mk e).filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = []) :
    |FHG.PhiOnM Φ Q e [] h - ∑ i ∈ I, FHG.PhiOnM Φ (B i) .open_ [] (h' i)| ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) := by
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X h [])
  have e0 : 0 ≤ ε₀ := by simpa using b2 (0, 0) ∅ (by simp)
  set Z := I.biUnion fun i => bdC (B i) with hZ
  obtain ⟨s1, s2⟩ := supp_sum b0 b2 Z
  rw [phi_eq]; simp only [phi_eq]
  rw [← Summable.tsum_finsetSum fun i _ => sl_sum hΦ.toPotOkM (B i) .open_ _ _, ← (sl_sum hΦ.toPotOkM Q e _ _).tsum_sub (summable_sum fun i _ => sl_sum hΦ.toPotOkM (B i) .open_ _ _)]
  have key : ∀ X, |(if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e) - ∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_)| ≤ 2 * (if ∃ z ∈ Z, z ∈ X then β X else 0) := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [hΦ.empty]
    by_cases hc : FH.B.Conn X
    swap
    · simp only [hΦ.conn X hc, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
      have := b0 X; split_ifs <;> linarith
    by_cases hz : ∃ z ∈ Z, z ∈ X
    · rw [if_pos hz]
      have a1 : |(if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e)| ≤ β X := by
        split_ifs
        · rw [one_mul]; exact b1 _ _ _
        · simpa using b0 X
      have a2 : |∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_)| ≤ β X := by
        by_cases hi : ∃ i ∈ I, (B i).inside X
        · obtain ⟨i, hi, hin⟩ := hi
          rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [if_neg (show ¬ sl (B j) .open_ X from fun h => hne (D.one hj hi hX h hin)), zero_mul]]
          rw [if_pos (show sl (B i) .open_ X from hin), one_mul]; exact b1 _ _ _
        · push_neg at hi
          rw [Finset.sum_eq_zero fun i h => by rw [if_neg (show ¬ sl (B i) .open_ X from hi i h), zero_mul], abs_zero]; exact b0 X
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * β X := by linarith
    · rw [if_neg hz, mul_zero]
      have hz : ∀ i ∈ I, ∀ z ∈ X, z ∉ bdC (B i) := fun i hi z hzX hb => hz ⟨z, Finset.mem_biUnion.2 ⟨i, hi, hb⟩, hzX⟩
      refine le_of_eq (abs_eq_zero.2 ?_)
      by_cases hi : ∃ i ∈ I, ∃ z ∈ X, cm (B i) z
      · obtain ⟨i, hi, z, hzX, hcm⟩ := hi
        have st := cm_str (cm_all hc (hz i hi) hzX hcm) (hz i hi)
        have stQ := D.str hi st
        rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [if_neg (show ¬ sl (B j) .open_ X from fun h => hne (D.one hj hi hX h st.inside)), zero_mul]]
        rw [if_pos (stQ.sl hX), if_pos (st.sl hX), one_mul, one_mul, sub_eq_zero]
        rw [hΦ.reads X (hs e h) h (mk e) [] (h2 X stQ) (by rw [h3 X stQ]; rfl)]
        exact hΦ.reads X h (h' i) [] [] (h1 i hi X st) rfl
      · push_neg at hi
        have g1 : ¬ sl Q e X := fun h => by
          obtain ⟨z, hzX, hcm⟩ := sl_cells h hX
          obtain ⟨i, h4, h5⟩ := D.cm hcm; exact hi i h4 z hzX h5
        have g2 : ∀ i ∈ I, ¬ sl (B i) .open_ X := fun i h h6 => by
          obtain ⟨z, hzX, hcm⟩ := sl_cells h6 hX; exact hi i h z hzX hcm
        rw [if_neg g1, Finset.sum_eq_zero fun i h => by rw [if_neg (g2 i h), zero_mul], zero_mul, sub_zero]
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key (s1.mul_left 2)
  have cd : (Z.card : ℝ) ≤ (∑ i ∈ I, (bdC (B i)).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
  calc _ ≤ ∑' X, |(if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e) - ∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_)| := by
        have := norm_tsum_le_tsum_norm (f := fun X => (if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e) - ∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_)) (by simpa only [Real.norm_eq_abs] using sd)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' X, 2 * (if ∃ z ∈ Z, z ∈ X then β X else 0) := sd.tsum_le_tsum key (s1.mul_left 2)
    _ = 2 * ∑' X, (if ∃ z ∈ Z, z ∈ X then β X else 0) := tsum_mul_left
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right cd e0; linarith
/-- a conditional exterior agrees with the open one strictly inside -/
theorem ext_agree {lam : Record} {e : FHG.ExtM} (he : FHGR.U.ExtOk e Q lam) {l : List Timed} (hl : So' Timed.t l) (hin : ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites)
    {v : Word} (hr : run l lam.wlo = some v) (hv : ∀ x ∈ Q.sites, v x = lam.whi x) :
    (∀ X, Str Q X → AgreeOn X (hs e ⟨lam.wlo, l⟩) ⟨lam.wlo, l⟩) ∧ ∀ X, Str Q X → (mk e).filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = [] := by
  cases e with
  | open_ => exact ⟨fun X _ z _ => ⟨fun _ _ => rfl, rfl⟩, fun X _ => rfl⟩
  | cond h m =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
    refine ⟨fun X hX => ?_, fun X hX => List.filter_eq_nil_iff.2 fun p hp => ?_⟩
    · have r := h3 l hin ⟨v, by rw [chron_id hl]; exact hr, hv⟩
      obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 r
      have ht : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
      refine piece_agree (l := chron (h.acts ++ l)) (l' := l) (A := Q.sites) (a := Q.t0) (b := Q.t1) (chron_so _) hl hV ht ?_ ?_ ?_ hX
      · intro x hx
        rw [← h2 x hx]
        unfold wordAt
        have : chron ((chron (h.acts ++ l)).filter fun a => decide (a.t ≤ Q.t0)) = chron (h.acts.filter fun a => decide (a.t ≤ Q.t0)) := by
          refine chron_fib fun s => ?_
          have g : (fib s l).filter (fun a => decide (a.t ≤ Q.t0)) = [] := List.filter_eq_nil_iff.2 fun a ha => by
            have := (hin a (List.mem_of_mem_filter ha)).1; simpa using this
          have g' : fib s ((chron (h.acts ++ l)).filter fun a => decide (a.t ≤ Q.t0)) = (fib s (chron (h.acts ++ l))).filter fun a => decide (a.t ≤ Q.t0) := by unfold fib; rw [List.filter_comm]
          rw [g', fib_chron, fib_append, List.filter_append, g, List.append_nil]; unfold fib; rw [List.filter_comm]
        rw [this]
      · intro x hx
        refine fibg_ext Prod.fst (alx_sorted hl x) ((alx_sorted (chron_so _) x).filter _) fun s => ?_
        rw [List.filter_comm, alx_chron, fib_append, alx_append]
        have e1 : (alx x l).filter (fun q => decide (q.1 = s)) = alx x (fib s l) := (alx_filter x l fun r => decide (r = s)).symm
        rw [e1, List.filter_append]
        have mem : ∀ {l : List Timed} {q : Al}, q ∈ alx x (fib s l) → ∃ a ∈ l, a.t = s ∧ q.1 = s ∧ ∃ u ∈ a.us, u.x = x := fun hq => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
          obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
          obtain ⟨a3, a4⟩ := List.mem_filter.1 a1
          exact ⟨a, a3, of_decide_eq_true a4, of_decide_eq_true a4, of_decide_eq_true a2⟩
        rw [List.filter_eq_nil_iff.2 fun q hq => ?_, List.nil_append, List.filter_eq_self.2 fun q hq => ?_]
        · obtain ⟨a, a1, a2, a3, -⟩ := mem hq
          have := hin a a1; rw [a3, ← a2]; simpa using ⟨this.1, this.2.1⟩
        · obtain ⟨a, a1, a2, a3, u, u1, u2⟩ := mem hq
          simp only [decide_eq_true_eq]; rw [a3, ← a2]
          exact fun hh => h1 a a1 u u1 ⟨by rw [u2]; exact hx, hh.1, hh.2⟩
      · intro x hx
        unfold alx
        rw [List.filter_eq_nil_iff.2 fun a ha => ?_]; · rfl
        simp only [decide_eq_true_eq]; rintro ⟨u, hu, e⟩; exact hx (e ▸ (hin a ha).2.2 u hu)
    · simp only [mk, List.append_nil] at hp
      simp only [decide_eq_true_eq]
      intro hX'
      obtain ⟨a, b⟩ := hX _ hX'
      have := b p.2 ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      exact h4 p hp ⟨a, this.1.le, this.2.le⟩
end FH.HX.Cu
#print axioms FH.HX.Cu.phi_cut
#print axioms FH.HX.Cu.ext_agree
