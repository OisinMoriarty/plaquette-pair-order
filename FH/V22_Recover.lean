/- Recover the exact F.22 target from normalized failure sequences. The gauge construction is adapted from X_F1.F22_III. -/
import FH.V22_Reprice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U.X
open FH FH.U.Y FH.U.W FH.V22
variable {rk : RankRule} {X : Fixd} {kmax cq Cq : ℝ}

set_option maxHeartbeats 1200000 in
theorem recover_normalized (hX : FixOk X) (hm : MeasOk rk) (hcn : Need_CapsNear rk X)
    (h6 : F_6 rk X) (hn : Normalized rk X kmax cq Cq) :
    Core_F22 rk X kmax cq Cq := by
  classical
  let C1 := X.Cadm
  have hC1 : 0 < C1 := hX.pos.2.2.2.2.2.1
  obtain ⟨D6, h6⟩ := h6
  obtain ⟨Df0, finish⟩ := hn
  obtain ⟨C2, hC2, hF2⟩ := F_2_proved hX
  refine ⟨max D6 Df0, fun c w e q ℓ hℓ hsq hr hl hHH hL hqok hg hd hf => ?_⟩
  have hL0 := hL
  obtain ⟨C6, hC6, h6⟩ := h6 ℓ
  have hq := hsq.old
  set cρ := (min ℓ 1).toReal / 8
  have hmin0 : min ℓ 1 ≠ 0 := by rw [ne_eq, min_eq_iff]; simp [hℓ]
  have hmint : min ℓ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hcρ : 0 < cρ := by have := ENNReal.toReal_pos hmin0 hmint; positivity
  have hcρ1 : cρ ≤ 1 := by
    have : (min ℓ 1).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right ℓ 1); simpa using this
    show (min ℓ 1).toReal / 8 ≤ 1; linarith
  have h4c : er (4 * cρ) < ℓ := by
    have e1 : 4 * cρ = (min ℓ 1).toReal / 2 := by show 4 * ((min ℓ 1).toReal / 8) = _; ring
    have h2 : er (4 * cρ) < er (min ℓ 1).toReal := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hmin0 hmint)).2 (by
      rw [e1]; have := ENNReal.toReal_pos hmin0 hmint; linarith)
    rw [er_toReal hmint] at h2
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  have hξ : X.P₀.ξ₁ + X.P₀.θ₁ - 1 < 0 := by have := hX.g4; have := θ_pos hX; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_rates hX hq C6 one_pos).and ((Filter.Eventually.of_forall hL).and ((h6 c ⟨hq, fun n => ⟨(hsq.pri n).old, (hsq.pri n).F, (le_max_left _ _).trans (hsq.pri n).df⟩⟩ hr hl hL0).and
    ((hl.eventually_const_lt h4c).and ((hq.top.eventually_ge_atTop X.P₀.B).and
      (hq.top.eventually (small_pow hξ 1 (show 0 < 4 * cρ by positivity))))))))
  have hs : StrictMono fun n : ℕ => n + N := fun a b h => Nat.add_lt_add_right h N
  replace hN := fun n : ℕ => hN (n + N) (Nat.le_add_left _ _)
  set c' := fun n => c (n + N)
  set B' : ℕ → ℝ := fun n => (C1 + (c' n).D ^ (-(c' n).P.δ) + C6 * (c' n).D ^ (-(c' n).P.δ / 2)) * (c' n).T
  set w' : ℕ → Wit := fun n => (w (n + N)).withB (B' n)
  have hq' : Sq rk X c' := hq.sub hs
  have hD1 : ∀ n, 1 ≤ (c' n).D := fun n => by linarith [(hN n).1.1]
  have hT0 : ∀ n, 0 ≤ (c' n).T := fun n => T_nn (by linarith [hD1 n])
  have hev : ∀ n fl, (w' n).ev fl = (e (n + N)).prob rk (c' n).P (c' n).H ((w' n).h fl) := fun n fl => (hf (n + N)).ev fl
  have mk : ∀ (md : Mode) (gg : ℕ → ℝ), md.Ok cρ ℓ c' w' gg → (∀ n, gg n ≤ 12 * (c' n).T) → WSqv rk X Df0 1 (C1 + 4 + 12) cρ ℓ md c' w' gg := by
    intro md gg hg hgT
    refine ⟨⟨hq', fun n => ⟨(hsq.pri _).old, (hsq.pri _).F, (le_max_right _ _).trans (hsq.pri _).df⟩⟩, fun n => hr _, fun n => ?_, fun n => (hf (n + N)).graph.2, fun n k ev => ?_, hl.comp hs.tendsto_atTop, hg, fun n => ?_⟩
    · exact fail_ok hX (hq'.pri n) (hD1 n) (hf (n + N)) (hcn _ _ _ (hf (n + N))) (hN n).2.1 (hN n).2.2.1
    · simp only [hev]; exact prob_meas hm _ _ _ _ _ _ k ev
    · obtain ⟨r1, r2, r3, r4, -⟩ := (hN n).1
      have := fail_A (g := gg n) hX (hq'.pri n) (hD1 n) (hf (n + N)) hC1.le hC6.le r2 le_rfl r3 r4
      have h2 := hgT n
      change (w' n).A (c' n) (gg n) ≤ _ at this
      linarith
  have fin : ∀ (md : Mode) (gg : ℕ → ℝ), WSqv rk X Df0 1 (C1 + 4 + 12) cρ ℓ md c' w' gg →
      Finishes rk c w e := by
    intro md gg hW
    apply reindex B' N
    exact finish (q:=q) (q₀:=cρ) (md:=md) (ℓ:=ℓ) (gg:=gg)
      ⟨hW,hcρ,hℓ,hHH.imp (fun t n => t _) (fun t n => t _),
       fun n => hL0 _,hqok,sub_sharp hg hs,sub_tasks hd hs,
       fun n => with_price (hf _) _⟩
  rcases hHH with hH | hH
  · exact fin .top (fun _ => 0) (mk .top _ (fun n => ⟨(hf (n + N)).adm.1, hH _, rfl⟩) fun n => by have := hT0 n; positivity)
  · refine fin .pos (fun n => 2 * cρ * (c' n).a * (c' n).D * |((w' n).m : ℝ)|) (mk .pos _ ⟨hℓ, fun n => ⟨(hf (n + N)).adm.1, hH _, ?_, rfl⟩⟩ fun n => ?_)
    · have h0 : 0 < (c' n).D := by linarith [hD1 n]
      have ha : 0 < (c' n).a := amp_pos _ _ h0
      have h2 : er (4 * cρ) ≤ (c' n).Hact / er ((c' n).a * (c' n).D) := (hN n).2.2.2.1.le
      rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (mul_pos ha h0)).ne') (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)] at h2
      convert h2 using 2; ring
    · have h0 : 0 < (c' n).D := by linarith [hD1 n]
      have hP := (hq'.pri n).same
      have ha : 0 < amp (c' n).P (c' n).H (c' n).D := amp_pos _ _ h0
      have hp1 : 0 < (c' n).P.p₁ := by rw [hP.2.2.2.2.2.1]; exact hX.g12.1
      -- the parent is regular
      have hreg : ¬ Screened (c' n).P (c' n).H (c' n).D := by
        intro hsc
        have t1 := T_screened hp1 (hq'.pos n) h0 hsc
        have t2 : (c' n).D ^ (-X.P₀.θ₁) ≤ amp (c' n).P (c' n).H (c' n).D := by
          refine le_of_sq_le_sq ?_ ha.le
          have hD3 : 0 < (c' n).D ^ 3 := by positivity
          refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) t1) hD3
          rw [hP.2.2.2.2.1, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; congr 1; push_cast; ring
        have h2 : er (4 * cρ) < (c' n).Hact / er ((c' n).a * (c' n).D) := (hN n).2.2.2.1
        have h3 : (c' n).Hact ≤ er ((c' n).D ^ X.P₀.ξ₁) := (hq'.rate n).2.trans (by have := hsc; unfold Screened at this; rwa [same_ξ hP] at this)
        have h4 : (c' n).Hact / er ((c' n).a * (c' n).D) ≤ er (4 * cρ) := by
          have hpos : 0 < (c' n).a * (c' n).D := mul_pos ha h0
          rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
          refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
          have h5 := (hN n).2.2.2.2.2
          rw [Real.rpow_zero, mul_one, one_mul] at h5
          change (c' n).D ^ (X.P₀.ξ₁ + X.P₀.θ₁ - 1) ≤ 4 * cρ at h5
          calc (c' n).D ^ X.P₀.ξ₁ = (c' n).D ^ (X.P₀.ξ₁ + X.P₀.θ₁ - 1) * ((c' n).D ^ (-X.P₀.θ₁) * (c' n).D) := by
                nth_rewrite 4 [← Real.rpow_one (c' n).D]
                rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
            _ ≤ 4 * cρ * ((c' n).a * (c' n).D) := by
                have : (c' n).D ^ (-X.P₀.θ₁) ≤ (c' n).a := t2
                gcongr
        exact absurd h2 (not_lt.2 h4)
      have hQs : (w' n).Q.s = (c' n).D := (hf (n + N)).cube.2
      have hm := (hF2 (c' n).P (c' n).H (w' n).Q (w' n).wall hP (by rw [hQs]; exact hD1 n)
        (by rw [hQs, hP.2.2.2.2.2.2.2.2.1]; exact (hN n).2.2.2.2.1) (hf (n + N)).cube.1 (hq'.pos n) (hf (n + N)).adm.2.1).2
        (by rw [hQs]; exact hreg)
      rw [hQs] at hm
      change |((w' n).m : ℝ)| ≤ 6 * (c' n).a * (c' n).D ^ 2 at hm
      have ha' : 0 < (c' n).a := ha
      calc _ ≤ 2 * 1 * (c' n).a * (c' n).D * (6 * (c' n).a * (c' n).D ^ 2) := by gcongr
        _ = _ := by unfold Case.T TT Case.a; ring

#print axioms recover_normalized
end FH.U.X
