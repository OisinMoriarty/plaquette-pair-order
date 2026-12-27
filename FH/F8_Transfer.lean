/-
Prefix transfer for an open cube at an arbitrary time. The cell
incidence uses the actual volume estimate also at nonintegral faces.
-/
import FH.F8_Dyadic
import FH.HX_WZT
import FH.F4_Press
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHG
theorem inc_box {Φ Φ' : FHG.MPot} {B : ℝ} {e e' : ℝ} (h1 : FHGR.U.PotOkM e Φ) (h2 : FHGR.U.PotOkM e' Φ') (h : IncL Φ Φ' B) {Q : Box} (hq : 1 ≤ Q.len) (x : History) :
    |FHG.PhiOnM Φ Q .open_ [] x - FHG.PhiOnM Φ' Q .open_ [] x| ≤ 3 * Q.vol * B := by
  classical
  obtain ⟨β, b1, b2⟩ := h
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X x [])
  obtain ⟨s1, s2⟩ := FH.HX.Sh.supp_sum b0 b2 (BR.cellsOf Q)
  have hb : 0 ≤ B := by simpa using b2 ((0,0),0) ∅ (by simp)
  have s2 := s2.trans (mul_le_mul_of_nonneg_right (BR.cells_card hq) hb)
  rw [phi_eq, phi_eq, ← (sl_sum h1.toPotOkM _ _ _ _).tsum_sub (sl_sum h2.toPotOkM _ _ _ _)]
  have key : ∀ X, |(if sl Q .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ x) (mk .open_) - (if sl Q .open_ X then (1 : ℝ) else 0) * Φ' X (hs .open_ x) (mk .open_)| ≤ if ∃ z ∈ BR.cellsOf Q, z ∈ X then β X else 0 := fun X => by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · rw [h1.empty, h2.empty]; simp only [mul_zero, sub_zero, abs_zero]; split_ifs; exacts [b0 _, le_rfl]
    by_cases h : sl Q .open_ X
    · obtain ⟨z, hm, hz⟩ := BR.inside_cell (Q:=Q) h hX.ne_empty
      rw [if_pos h, one_mul, one_mul, if_pos (⟨z, hm, hz⟩ : ∃ z ∈ BR.cellsOf Q, z ∈ X)]
      exact b1 _ _ _
    · rw [if_neg h, zero_mul, zero_mul, sub_zero, abs_zero]; split_ifs; exacts [b0 X, le_rfl]
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key s1
  have := norm_tsum_le_tsum_norm (f := fun X => (if sl Q .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ x) (mk .open_) - (if sl Q .open_ X then (1 : ℝ) else 0) * Φ' X (hs .open_ x) (mk .open_)) (by simpa only [Real.norm_eq_abs] using sd)
  simp only [Real.norm_eq_abs] at this
  exact this.trans ((sd.tsum_le_tsum key s1).trans s2)

theorem zw_open (rk : FHG.RankRule) (P : Params) (g : ℝ) (H : ℝ≥0∞) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (ext : FHG.ExtM) (Q : Box) {lam : Record} (h : FHG.Unrestr Q lam) :
    FHG.Zw rk P g b Φ ext Q lam FHG.Graph.empty H [] (fun _ => 1) = FHG.Zo P g b Φ ext Q lam := by
  classical
  have e1 : FHG.nSrc Q FHG.Graph.empty = 0 := by unfold FHG.nSrc; rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem fun v => v.elim0
  have e2 : ∀ D f, FHG.edgeX Q D FHG.Graph.empty f = 0 := fun D f => Finset.sum_eq_zero fun e _ => e.elim0
  have e4 : (FHG.Graph.empty).marks = [] := by simp [FHG.Graph.marks, FHG.Graph.empty]
  have e5 : (∑ e : Fin FHG.Graph.empty.E, if FHG.Full Q FHG.Graph.empty e then (FHG.Graph.empty.edge e).charge else 0) = 0 := Finset.sum_eq_zero fun e _ => e.elim0
  have e6 : FHG.presG Q lam FHG.Graph.empty = lam.timed := by
    have : lam.acts.filter (fun a => a.kind ≠ .cap) = lam.acts := by
      apply List.filter_eq_self.2; intro a ha; rw [(h a ha).1]; rfl
    unfold FHG.presG; rw [this]; simp [Record.timed, FHG.Graph.empty]
  unfold FHG.Zw FHG.ZG FHG.Zo FHG.ZoF
  rw [e1, e2, e4, e5, e6]
  simp

theorem exact_cube [FHGR.U.Item3] {Q : Box} {s : ℝ} {P : Params} {rk : FHG.RankRule} {X : FHG.Fixd}
    {Λ r₀ : ℝ} {Φ Φ' : FHG.MPot} {H Hact : ℝ≥0∞} {b : Fin 3 → ℝ}
    (v : Q.vol = s^3) (sq : Q.IsCube) (side : Q.s = s) 
    (hQ : 1 ≤ Q.len)
    (hp : FHGR.U.AssertP rk X P Λ r₀ Φ' s)
    (ph : er (cstar P * s^P.ξ₁) ≤ H) (p9 : FHG.B9 P s H Hact) (p10 : FHG.B10 P s H b)
    (po : FHGR.U.PotOkM P.ε₀ Φ) (po' : FHGR.U.PotOkM P.ε₀ Φ')
    (h : ∃ B, s^3 * B ≤ 1/100 ∧ IncL Φ Φ' B) :
    SS P (gOf Hact) b Φ Q ≤ er (Real.exp (1 + (P.p * Q.vol + X.C₁ * FHG.n3 b ^ 2 * Q.vol + X.C₂ * s ^ (2 + P.σ)))) := by
  obtain ⟨B,hB,hin⟩ := h
  have a : ∀ x, FHG.PhiOnM Φ Q .open_ [] x ≤ FHG.PhiOnM Φ' Q .open_ [] x + 1 := by
    intro x
    have t := (abs_le.mp (inc_box po po' hin hQ x)).2
    rw [v] at t
    linarith only [t,hB]
  unfold SS
  refine iSup_le fun lam => iSup_le fun hl => ?_
  have k := hp Q H Hact b lam .open_ FHG.Graph.empty [] sq side ph p9 p10 hl trivial
    ⟨⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩, fun v => v.elim0, fun v => v.elim0, fun i => i.elim0⟩ (fun i => i.elim0)
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  rw [zw_open rk _ _ _ b Φ' .open_ Q hl] at k
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (Zo_tail P _ b a lam).trans (mul_le_mul' le_rfl (FH.K.up_iff.1 k))
end FH.F8
#print axioms FH.F8.exact_cube
