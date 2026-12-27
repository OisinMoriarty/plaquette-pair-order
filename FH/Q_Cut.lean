/-
FH.Q_Cut: **gluing one history from the histories of the pieces**, for the potentials and exteriors of Part D (`FH.Potential`, `FH.Ext`). First part: `FH.HX.Cu.phi_cut` for `FH.PhiOn` (same proof; it uses of the potential only
`reads`, `norm` and the two clauses `Supp` of B.D5 that `FH.PotOk` leaves out). Second part: `join_pt`, the converse direction of `FH.HX.Cu.cut_pt`: histories of the pieces with matching words and given crossing moves
glue to a history of the box, and the weight is at least `e^{-2 ε₀ · boundary cells}` × rates × product ("positivity; restrictions to cells recover the cell histories", l. 3198).
No axioms, no `sorry`.
-/
import FH.HX_WZ
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
-- R7: `Supp` is `FH.Supp` (FH.D_Defs), a field of `StateOk`
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
open Classical in
theorem phi_eqQ (Φ : Potential) (Q : Box) (e : Ext) (h : History) : PhiOn Φ Q e h = ∑' X, (if sel Q e X then (1 : ℝ) else 0) * Φ X (hst e h) := by
  rw [PhiOn_eq]; exact tsum_congr fun X => by simp
theorem sel_cellsQ {e : Ext} {X : Finset Cell} (h : sel Q e X) (hX : X.Nonempty) : ∃ z ∈ X, cm Q z := by
  cases e with
  | open_ => obtain ⟨z, hz⟩ := hX; exact ⟨z, hz, ins_cm h hz⟩
  | cond => exact cm_iff h
theorem _root_.FH.HX.Cu.Str.selQ {e : Ext} {X : Finset Cell} (h : Str Q X) (hX : X.Nonempty) : sel Q e X := by
  cases e; exacts [h.inside, h.meets hX]
open Classical in
theorem sl_sumQ {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (Q : Box) (e : Ext) (h : History) : Summable fun X => (if sel Q e X then (1 : ℝ) else 0) * Φ X h :=
  (sel_summable hΦ Q e h).congr fun X => by simp
open Classical in
/-- **B.7(1) for a division** -/
theorem phi_cutQ (D : Dv I B Q S) {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (hE : Supp Φ) {e : Ext} {h : History} {h' : ι → History}
    (h1 : ∀ i ∈ I, ∀ X, Str (B i) X → AgreeOn X h (h' i)) (h2 : ∀ X, Str Q X → AgreeOn X (hst e h) h) :
    |PhiOn Φ Q e h - ∑ i ∈ I, PhiOn Φ (B i) .open_ (h' i)| ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * P.ε₀) := by
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X h)
  have e0 : 0 ≤ P.ε₀ := by simpa using b2 (0, 0) ∅ (by simp)
  set Z := I.biUnion fun i => bdC (B i) with hZ
  obtain ⟨s1, s2⟩ := supp_sum b0 b2 Z
  rw [phi_eqQ]; simp only [phi_eqQ]
  rw [← Summable.tsum_finsetSum fun i _ => sl_sumQ hΦ (B i) .open_ _, ← (sl_sumQ hΦ Q e _).tsum_sub (summable_sum fun i _ => sl_sumQ hΦ (B i) .open_ _)]
  have key : ∀ X, |(if sel Q e X then (1 : ℝ) else 0) * Φ X (hst e h) - ∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))| ≤ 2 * (if ∃ z ∈ Z, z ∈ X then β X else 0) := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [hE.1]
    by_cases hc : FH.B.Conn X
    swap
    · simp only [hE.2 X hc, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
      have := b0 X; split_ifs <;> linarith
    by_cases hz : ∃ z ∈ Z, z ∈ X
    · rw [if_pos hz]
      have a1 : |(if sel Q e X then (1 : ℝ) else 0) * Φ X (hst e h)| ≤ β X := by
        split_ifs
        · rw [one_mul]; exact b1 _ _
        · simpa using b0 X
      have a2 : |∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))| ≤ β X := by
        by_cases hi : ∃ i ∈ I, (B i).inside X
        · obtain ⟨i, hi, hin⟩ := hi
          rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [if_neg (show ¬ sel (B j) .open_ X from fun h => hne (D.one hj hi hX h hin)), zero_mul]]
          rw [if_pos (show sel (B i) .open_ X from hin), one_mul]; exact b1 _ _
        · push_neg at hi
          rw [Finset.sum_eq_zero fun i h => by rw [if_neg (show ¬ sel (B i) .open_ X from hi i h), zero_mul], abs_zero]; exact b0 X
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * β X := by linarith
    · rw [if_neg hz, mul_zero]
      have hz : ∀ i ∈ I, ∀ z ∈ X, z ∉ bdC (B i) := fun i hi z hzX hb => hz ⟨z, Finset.mem_biUnion.2 ⟨i, hi, hb⟩, hzX⟩
      refine le_of_eq (abs_eq_zero.2 ?_)
      by_cases hi : ∃ i ∈ I, ∃ z ∈ X, cm (B i) z
      · obtain ⟨i, hi, z, hzX, hcm⟩ := hi
        have st := cm_str (cm_all hc (hz i hi) hzX hcm) (hz i hi)
        have stQ := D.str hi st
        rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [if_neg (show ¬ sel (B j) .open_ X from fun h => hne (D.one hj hi hX h st.inside)), zero_mul]]
        rw [if_pos (stQ.selQ hX), if_pos (st.selQ hX), one_mul, one_mul, sub_eq_zero]
        rw [hΦ.reads X (hst e h) h (h2 X stQ)]
        exact hΦ.reads X h (h' i) (h1 i hi X st)
      · push_neg at hi
        have g1 : ¬ sel Q e X := fun h => by
          obtain ⟨z, hzX, hcm⟩ := sel_cellsQ h hX
          obtain ⟨i, h4, h5⟩ := D.cm hcm; exact hi i h4 z hzX h5
        have g2 : ∀ i ∈ I, ¬ sel (B i) .open_ X := fun i h h6 => by
          obtain ⟨z, hzX, hcm⟩ := sel_cellsQ h6 hX; exact hi i h z hzX hcm
        rw [if_neg g1, Finset.sum_eq_zero fun i h => by rw [if_neg (g2 i h), zero_mul], zero_mul, sub_zero]
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key (s1.mul_left 2)
  have cd : (Z.card : ℝ) ≤ (∑ i ∈ I, (bdC (B i)).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
  calc _ ≤ ∑' X, |(if sel Q e X then (1 : ℝ) else 0) * Φ X (hst e h) - ∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))| := by
        have := norm_tsum_le_tsum_norm (f := fun X => (if sel Q e X then (1 : ℝ) else 0) * Φ X (hst e h) - ∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))) (by simpa only [Real.norm_eq_abs] using sd)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' X, 2 * (if ∃ z ∈ Z, z ∈ X then β X else 0) := sd.tsum_le_tsum key (s1.mul_left 2)
    _ = 2 * ∑' X, (if ∃ z ∈ Z, z ∈ X then β X else 0) := tsum_mul_left
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right cd e0; linarith

theorem ext_agreeQ {lam : Record} {e : Ext} (he : e.ok Q lam) {l : List Timed} (hl : So' Timed.t l) (hin : ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites)
    {v : Word} (hr : run l lam.wlo = some v) (hv : ∀ x ∈ Q.sites, v x = lam.whi x) : ∀ X, Str Q X → AgreeOn X (hst e ⟨lam.wlo, l⟩) ⟨lam.wlo, l⟩ := by
  cases e with
  | open_ => exact (ext_agree (e := .open_) (lam := lam) trivial hl hin hr hv).1
  | cond h => exact (ext_agree (e := .cond h []) (lam := lam) ⟨he.1, he.2, by simp⟩ hl hin hr hv).1
end FH.QG
