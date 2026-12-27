/-
FH.HX_WZQ: opening a torus: the potential (difference at most `ε₀(2·boundary cells + 64)`), one history (`tor_pt`), and the integral (`tor_open`): `Z_per ≤ e^{C d²}·sup Z^open` on the cube `d × d × d`.
Lemma B.7(2) for the two seams of the torus and the time seam. No axioms, no `sorry`.
-/
import FH.HX_WZP
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FHG FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
theorem supp_sum' {ε : ℝ} {β : Finset Cell → ℝ} (h0 : ∀ X, 0 ≤ β X) (h : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, β X ≤ ε) (T : Finset Cell) :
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
          exact h z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.1 hX).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨summable_of_sum_le nn key, (summable_of_sum_le nn key).tsum_le_of_sum_le key⟩
section pot
variable {d n : ℕ} (hd : 2 ≤ d) {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt d d w ts ev) {L Ml : List Ev} (hp : (L ++ Ml).Perm (lst ts ev)) (hL : ∀ y ∈ L, Wr d y.2) (hM : ∀ y ∈ Ml, ¬ Wr d y.2)
include hd D hp hL hM
theorem tor_phi {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) :
    |PhiT Φ d d w (FH.R4.b0 ts ev) [] - FHG.PhiOnM Φ (tbox d d) FHG.ExtM.open_ [] ⟨w, chron (rawT d L Ml)⟩| ≤ (2 * (bdC (tbox d d)).card + 64) * ε₀ := by
  classical
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0' : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X ⟨w, []⟩ [])
  have e0 : 0 ≤ ε₀ := by simpa using b2 (0, 0) ∅ (by simp)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Q := tbox d d with hQ
  have q0 : Q.t0 = 0 := rfl
  have q1 : Q.t1 = d := by simp [Q, tbox, Box.t1, show 0 < d by omega]
  have cmt : ∀ z : Cell, cm Q z ↔ z ∈ tcells d d := fun z => by
    unfold cm tcells; rw [Finset.mem_product, Finset.mem_Ico, q0, q1]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · constructor
      · intro h; have : (0:ℤ) < z.2 + 1 := by exact_mod_cast h
        omega
      · intro h; have : (0:ℝ) ≤ z.2 := by exact_mod_cast h
        linarith
    · exact_mod_cast Iff.rfl
  let γ : Finset Cell → ℝ := fun X => if d ≤ 4 * cdiam X then β X else 0
  have g0 : ∀ X, 0 ≤ γ X := fun X => by simp only [γ]; split_ifs; exacts [b0' X, le_rfl]
  have g1 : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, γ X ≤ 64 / (d:ℝ) ^ 3 * ε₀ := fun z S hS => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b2 z S hS) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    simp only [γ]
    split_ifs with h
    · rw [← mul_assoc]
      refine le_mul_of_one_le_left (b0' X) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      have h : (d:ℝ) ≤ 4 * cdiam X := by exact_mod_cast h
      have c : (0:ℝ) ≤ cdiam X := Nat.cast_nonneg _
      calc (d:ℝ) ^ 3 ≤ (4 * cdiam X) ^ 3 := by gcongr
        _ = 64 * (cdiam X : ℝ) ^ 3 := by ring
        _ ≤ 64 * (1 + (cdiam X : ℝ)) ^ 3 := by gcongr; linarith
        _ ≤ 64 * (1 + (cdiam X : ℝ)) ^ 6 := by gcongr <;> [linarith; norm_num]
    · have := b0' X; positivity
  obtain ⟨s1, s2⟩ := supp_sum b0' b2 (bdC Q)
  obtain ⟨s3, s4⟩ := supp_sum' g0 g1 (tcells d d)
  have S1 : Summable fun X => kap d d (tcells d d) X * Φ X (liftH d d w (FH.R4.b0 ts ev)) [] := FH.P.sum_ok hΦ.toPotOkM (tcells d d) _ [] _ (kap_le d d _) fun X _ h0 => (kap_mem h0).2
  have S2 := sl_sum hΦ.toPotOkM Q .open_ (hs .open_ ⟨w, chron (rawT d L Ml)⟩) (mk .open_)
  rw [PhiT_TT, phi_eq]; unfold FH.R4.TT
  rw [← S1.tsum_sub S2]
  have key : ∀ X, |kap d d (tcells d d) X * Φ X (liftH d d w (FH.R4.b0 ts ev)) [] - (if sl Q .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ ⟨w, chron (rawT d L Ml)⟩) (mk .open_)| ≤
      2 * (if ∃ z ∈ bdC Q, z ∈ X then β X else 0) + (if ∃ z ∈ tcells d d, z ∈ X then γ X else 0) := fun X => by
    have n1 : 0 ≤ (if ∃ z ∈ tcells d d, z ∈ X then γ X else 0) := by split_ifs; exacts [g0 X, le_rfl]
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [hΦ.empty]
    by_cases hc : FH.B.Conn X
    swap
    · simp only [hΦ.conn X hc, mul_zero, sub_zero, abs_zero]
      have := b0' X; split_ifs at n1 ⊢ <;> linarith
    by_cases hz : ∃ z ∈ bdC Q, z ∈ X
    · rw [if_pos hz]
      have a1 : |kap d d (tcells d d) X * Φ X (liftH d d w (FH.R4.b0 ts ev)) []| ≤ β X := by
        rw [abs_mul]; exact (mul_le_mul (kap_le d d _ X) (b1 _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have a2 : |(if sl Q .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ ⟨w, chron (rawT d L Ml)⟩) (mk .open_)| ≤ β X := by
        split_ifs
        · rw [one_mul]; exact b1 _ _ _
        · simpa using b0' X
      have a3 := abs_le.1 a1; have a4 := abs_le.1 a2
      exact abs_le.2 ⟨by linarith [a3.1, a4.2], by linarith [a3.2, a4.1]⟩
    · rw [if_neg hz, mul_zero, zero_add]
      have hz : ∀ z ∈ X, z ∉ bdC Q := fun z h h' => hz ⟨z, h', h⟩
      by_cases hi : ∃ z ∈ X, cm Q z
      · obtain ⟨z, hzX, hcm⟩ := hi
        have al := cm_all hc hz hzX hcm
        have st := cm_str al hz
        rw [if_pos (⟨z, (cmt z).1 hcm, hzX⟩ : ∃ z ∈ tcells d d, z ∈ X), if_pos (st.sl hX), one_mul]
        have ea : Φ X (liftH d d w (FH.R4.b0 ts ev)) [] = Φ X (hs .open_ ⟨w, chron (rawT d L Ml)⟩) (mk .open_) := hΦ.reads X _ _ _ _ (agree_bx hd D hp hL hM st) rfl
        unfold kap
        by_cases h4 : 4 * cdiam X < min d d
        · have ei : X ∩ tcells d d = X := Finset.inter_eq_left.2 fun z hz => (cmt z).1 (al z hz)
          have cp : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
          rw [if_pos ⟨hX, h4⟩, ei, div_self cp, one_mul, ea, sub_self, abs_zero]; exact g0 X
        · rw [if_neg fun h => h4 h.2, zero_mul, zero_sub, abs_neg]
          simp only [γ]; rw [if_pos (by simpa using h4)]; exact b1 _ _ _
      · push_neg at hi
        have g1 : ¬ sl Q .open_ X := fun h => by obtain ⟨z, hzX, hcm⟩ := sl_cells h hX; exact hi z hzX hcm
        have g2 : kap d d (tcells d d) X = 0 := by
          by_contra h; obtain ⟨-, z, h1, h2⟩ := kap_mem h; exact hi z h2 ((cmt z).2 h1)
        rw [if_neg g1, g2, zero_mul, zero_mul, sub_zero, abs_zero]; exact n1
  have sR := (s1.mul_left 2).add s3
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key sR
  have ct : ((tcells d d).card : ℝ) = (d:ℝ) ^ 3 := by simp [tcells, tbox, Box.sites]; ring
  rw [ct] at s4
  have e4 : (d:ℝ) ^ 3 * (64 / (d:ℝ) ^ 3 * ε₀) = 64 * ε₀ := by field_simp
  rw [e4] at s4
  refine le_trans ?_ ((sd.tsum_le_tsum key sR).trans ?_)
  · have := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using sd : Summable fun X => ‖kap d d (tcells d d) X * Φ X (liftH d d w (FH.R4.b0 ts ev)) [] - (if sl Q .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ ⟨w, chron (rawT d L Ml)⟩) (mk .open_)‖)
    simpa only [Real.norm_eq_abs] using this
  · rw [(s1.mul_left 2).tsum_add s3, tsum_mul_left]; linarith
/-- **one history** -/
theorem tor_pt {P : Params} {g : ℝ} (g0 : 0 ≤ g) (b : Fin 3 → ℝ) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) :
    weightT P g (Fld.of b) Φ (FH.P.TH d d w ts ev) ≤ er (Real.exp ((2 * (bdC (tbox d d)).card + 64) * ε₀)) * er (L.map (ampL P g b)).prod *
      wL P g b (FHG.PhiOnM Φ (tbox d d) .open_ []) (tbox d d) w w (recT d w L).timed Ml := by
  have sk : skewF (Fld.of b) (FH.P.TH d d w ts ev).fl = 1 := by unfold skewF Fld.of; simp
  have pr0 : ∀ ℓ' : List Ev, 0 ≤ (ℓ'.map (ampL P g b)).prod := fun ℓ' => by
    induction ℓ' with
    | nil => simp
    | cons y ℓ' ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (ampL_nn g0 y) ih
  have C : (∀ i, okT d (ev i)) ∧ ∃ v, run (FH.P.TH d d w ts ev).acts w = some v ∧ ∀ x ∈ (tbox d 1).sites, v x = w x := ⟨D.ok, by rw [acts_bT _ D.mono]; exact (run_bT (by omega)).2 D.run⟩
  have ok := ok_all D hp
  have okM : ∀ y ∈ Ml, y.2.ok (tbox d d).sites := fun y hy => by
    have h1 := ok y (List.mem_append_right _ hy)
    have h2 := hM y hy; unfold Wr at h2; push_neg at h2
    cases h : y.2 with
    | move x o a c a' c' => rw [h] at h1 h2; exact ⟨h1.1, h2 ⟨FH.nbr x o, c, c'⟩ (by simp [FreeEvent.units]), h1.2⟩
    | pin x a a' => rw [h] at h1; exact ⟨h1.1, h1.2⟩
  have rr : chron ((recT d w L).timed ++ Ml.map tmE) = chron (rawT d L Ml) := rfl
  refine (le_of_eq (if_pos C)).trans ?_
  rw [sk, mul_one]
  unfold wL; dsimp only
  rw [rr, if_pos ⟨okM, w, run_bx hd D hp hL hM, fun _ _ => rfl⟩, occ_bx hd D hp hL hM, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pr0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have ph := (abs_le.1 (tor_phi hd D hp hL hM hΦ)).2
  have vv : (Fld.of b).vec = b := by funext i; fin_cases i <;> rfl
  have e1 : (L.map (ampL P g b)).prod * (Ml.map (ampL P g b)).prod = (∏ i, amplitude P g (ev i)) * Real.exp (∑ i, mvE b (ev i)) := by
    rw [← List.prod_append, ← List.map_append, (hp.map _).prod_eq, List.map_ofFn, List.prod_ofFn, Real.exp_sum, ← Finset.prod_mul_distrib]; rfl
  have amp0 : 0 ≤ ∏ i, amplitude P g (ev i) := Finset.prod_nonneg fun i _ => by have := P.hτ; cases ev i <;> simp only [amplitude] <;> positivity
  have e2 : ∑ i, (Fld.of b).vec i * current P (tbox d d) ev (FH.P.TH d d w ts ev).occ i = (∑ i, mvE b (ev i)) + b 2 * ((FH.P.TH d d w ts ev).occ - P.ν * (tbox d d).vol) := by rw [vv]; exact cur_eq P (tbox d d) b ev _
  show (∏ i, amplitude P g (ev i)) * Real.exp (P.τ * P.μ * (FH.P.TH d d w ts ev).occ + ∑ i, (Fld.of b).vec i * current P (tbox d d) ev (FH.P.TH d d w ts ev).occ i + PhiT Φ d d w (FH.R4.b0 ts ev) []) ≤ _
  rw [e2]
  set o := (FH.P.TH d d w ts ev).occ
  set K := (2 * ((bdC (tbox d d)).card : ℝ) + 64) * ε₀
  set ψ := FHG.PhiOnM Φ (tbox d d) .open_ [] ⟨w, chron (rawT d L Ml)⟩
  calc _ ≤ (∏ i, amplitude P g (ev i)) * Real.exp (K + (∑ i, mvE b (ev i)) + (P.τ * P.μ * o + b 2 * (o - P.ν * (tbox d d).vol) + ψ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) amp0
    _ = _ := by rw [Real.exp_add, Real.exp_add K, show ∀ a b c d : ℝ, a * b * (c * d) = a * (b * c) * d from fun _ _ _ _ => by ring, e1]; ring
end pot
end FH.HX.Cu
#print axioms FH.HX.Cu.tor_phi
#print axioms FH.HX.Cu.tor_pt
