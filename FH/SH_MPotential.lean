/-
  B.7(1) with the same fixed graph markers on every part of a division, following the unmarked proof in HX_WU.
-/
import FH.SH_MRead
import FH.U_T1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
open Classical in
theorem phi_mark (Φ : FHG.MPot) (Q : Box) (e : FHG.ExtM) (m : FHG.Marks) (h : History) :
    FHG.PhiOnM Φ Q e m h =
      ∑' X, (if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e ++ m) := by
  cases e <;> (unfold FHG.PhiOnM; exact tsum_congr fun X => by simp [sl, hs, FH.HX.Cu.mk])

open Classical in
theorem phi_marked (m : FHG.Marks) (D : Dv I B Q S) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {h : History} {h' : ι → History}
    (h1 : ∀ i ∈ I, ∀ X, Str (B i) X → AgreeOn X h (h' i)) (h2 : ∀ X, Str Q X → AgreeOn X (hs e h) h) (h3 : ∀ X, Str Q X → (mk e).filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = []) :
    |FHG.PhiOnM Φ Q e m h - ∑ i ∈ I, FHG.PhiOnM Φ (B i) .open_ m (h' i)| ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) := by
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X h [])
  have e0 : 0 ≤ ε₀ := by simpa using b2 (0, 0) ∅ (by simp)
  set Z := I.biUnion fun i => bdC (B i) with hZ
  obtain ⟨s1, s2⟩ := supp_sum b0 b2 Z
  rw [phi_mark]; simp only [phi_mark]
  rw [← Summable.tsum_finsetSum fun i _ => sl_sum hΦ.toPotOkM (B i) .open_ _ _, ← (sl_sum hΦ.toPotOkM Q e _ _).tsum_sub (summable_sum fun i _ => sl_sum hΦ.toPotOkM (B i) .open_ _ _)]
  have key : ∀ X, |(if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e ++ m) - ∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_ ++ m)| ≤ 2 * (if ∃ z ∈ Z, z ∈ X then β X else 0) := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [hΦ.empty]
    by_cases hc : FH.B.Conn X
    swap
    · simp only [hΦ.conn X hc, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
      have := b0 X; split_ifs <;> linarith
    by_cases hz : ∃ z ∈ Z, z ∈ X
    · rw [if_pos hz]
      have a1 : |(if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e ++ m)| ≤ β X := by
        split_ifs
        · rw [one_mul]; exact b1 _ _ _
        · simpa using b0 X
      have a2 : |∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_ ++ m)| ≤ β X := by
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
        rw [hΦ.reads X (hs e h) h (mk e ++ m) m (h2 X stQ) (by rw [List.filter_append,h3 X stQ]; rfl)]
        exact hΦ.reads X h (h' i) m m (h1 i hi X st) rfl
      · push_neg at hi
        have g1 : ¬ sl Q e X := fun h => by
          obtain ⟨z, hzX, hcm⟩ := sl_cells h hX
          obtain ⟨i, h4, h5⟩ := D.cm hcm; exact hi i h4 z hzX h5
        have g2 : ∀ i ∈ I, ¬ sl (B i) .open_ X := fun i h h6 => by
          obtain ⟨z, hzX, hcm⟩ := sl_cells h6 hX; exact hi i h z hzX hcm
        rw [if_neg g1, Finset.sum_eq_zero fun i h => by rw [if_neg (g2 i h), zero_mul], zero_mul, sub_zero]
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key (s1.mul_left 2)
  have cd : (Z.card : ℝ) ≤ (∑ i ∈ I, (bdC (B i)).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
  calc _ ≤ ∑' X, |(if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e ++ m) - ∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_ ++ m)| := by
        have := norm_tsum_le_tsum_norm (f := fun X => (if sl Q e X then (1 : ℝ) else 0) * Φ X (hs e h) (mk e ++ m) - ∑ i ∈ I, (if sl (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ (h' i)) (mk .open_ ++ m)) (by simpa only [Real.norm_eq_abs] using sd)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' X, 2 * (if ∃ z ∈ Z, z ∈ X then β X else 0) := sd.tsum_le_tsum key (s1.mul_left 2)
    _ = 2 * ∑' X, (if ∃ z ∈ Z, z ∈ X then β X else 0) := tsum_mul_left
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right cd e0; linarith


#print axioms phi_marked
end FH.QG.SH.MF
