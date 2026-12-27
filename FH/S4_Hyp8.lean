/-
FH.S4_Hyp8 (checker S4): **all hypotheses of `D_8'_c`** (Lemma D.8′ with the new `RawFrom`) for a corner cell with three raw faces, anchors `H_a = 167772/8192² ≠ 0`, half-actions and two pins on one raw lateral tile,
two bad raw tiles with the largest palette count, `h = h₀ = 1/400`, `𝖡 = 8192`. The conclusion is not evaluated. No axioms, no `sorry`.
-/
import FH.S4_Rec
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S4
open FH FH.DR FH.X FH.R4 FH.Fin
abbrev k0 : Ix := ⟨0, 0, 0⟩
theorem k0_ok : k0.Ok 2 := ⟨by norm_num, by norm_num, by norm_num⟩
theorem II0 : II 2 k0 = {.x1lo, .x2lo, .tlo} := by decide
theorem hyp8 (L₀ rs : ℝ) : ∃ n : ℕ, ∀ ts ∈ SL 2, let S := exS1; let Q := QQ 5 n 2; let lam := rr2 5 n 2 0 167772 33386660; let W := cel 5 n k0; let lamW := rc2 5 n 2 0 167772 33386660 ts k0; let I := II 2 k0
    let v := an 5 167772; let Ha := Aq 5 167772; let Tt := Q.s ^ (2.1 : ℝ)
    MOk (exP 1 0 one_pos) ((exC 0).kk 33792) S ∧ L₀ ≤ Q.s ∧ W.s ≤ Q.s ∧ Near ((exC 0).kk 33792) W ∧ rs ≤ W.s ∧ Ext.ok W lamW .open_ ∧ I.card = 3 ∧ 0 < Tt ∧
    RootTests S.P 1 (1 * S.P.C₀) S.P.ζ (Q.s ^ (-(9 * S.P.σ)) * Tt) Tt Q lam ∧ RawFrom S.P.B Q lam W lamW I ∧ CondQ S.P Q lam ∧ (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-(1 : ℝ)) ≤ |a.t - t|) ∧
    SlotsC pal2 S.P 1 rs S.P.ζ Q lam W lamW I ∧ (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P S.P.h₀ W lamW T → T.width W ≤ Q.s ^ S.P.ζ) ∧ RawBox pal2 S.P S.P.h₀ W lamW I v ∧
    (∀ f, |v f| ≤ Ha) ∧ 0 < Ha ∧ lamW.added.length = 2 ∧ Bad S.P S.P.h₀ W lamW (tb n 0) ∧ tb n 0 ∈ allTiles S.P.B W := by
  have t : Filter.Tendsto (fun n : ℕ => (QQ 5 n 2).s) Filter.atTop Filter.atTop := by
    refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id)
    have a := gB_pos 5
    have b : n < 2 ^ (n + 2) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right n 2))
    show n ≤ gB 5 * 2 ^ (n + 2); nlinarith
  obtain ⟨n, hn, n1, hζ, h12, hL, hr⟩ := ((hq_ex 2).and ((Filter.eventually_ge_atTop 1).and ((t.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < (exP 1 0 one_pos).ζ by norm_num [exP])).eventually_ge_atTop (gB 5 : ℝ))).and
    ((t.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop 12)).and ((t.eventually_ge_atTop L₀).and (t.eventually_ge_atTop (4 * rs + 4))))))).exists
  refine ⟨n, fun ts hts => ?_⟩
  have hz := hz_ext n n1 hn 0
  have s1 := QQ1 (i := 5) (n := n) (e := 2)
  have sd : (cel 5 n k0).s = (QQ 5 n 2).s / 4 := by rw [side_cel (e := 2) k0]; norm_num
  have e0 : 0 ≤ (exC 0).cP := by norm_num [exC]
  dsimp only
  refine ⟨exS1_ok, hL, by rw [sd]; linarith, near_cel _ (show (0 : ℝ) ≤ 33792 by norm_num) e0, by rw [sd]; linarith, trivial, by rw [II0]; decide, by positivity, rootT2 hz le_rfl (by positivity) (by positivity),
    ?_, condQ2 hz, fun a ha => (sepC2 hz hts k0_ok).clock a ha, ⟨by rw [sd]; linarith, ?_, sepC2 hz hts k0_ok⟩, fun T hT _ hb => ?_, rawBox2 hz hts k0_ok, an_le, by norm_num [Aq, gB], by rw [add2]; rfl, bad2 hz ts (by norm_num), ?_⟩
  · have := (rawEmb2 (i := 5) (n := n) (κ := 0) (q := 167772) (g := 33386660) (ts := ts) k0_ok).rawFrom; rwa [← hz.hy.B] at this
  · have x0 : 0 < (QQ 5 n 2).s := by linarith
    have : (QQ 5 n 2).s = (QQ 5 n 2).s ^ (1 / 10 : ℝ) * (QQ 5 n 2).s ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add x0]; norm_num
    rw [sd]; show 3 * (QQ 5 n 2).s ^ (9 / 10 : ℝ) ≤ _
    have p : 0 ≤ (QQ 5 n 2).s ^ (9 / 10 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right h12 p
    linarith
  · have hT : T ∈ allTiles (gB 5) (cel 5 n k0) := by rw [← hz.hy.B]; exact hT
    have : IsB n k0 T := by by_contra hc; exact good2 hz ts k0_ok hT hc hb
    refine le_trans (le_of_eq ?_) hζ
    rcases this.2 with rfl | rfl
    · exact (wid (T := tb n 0) _ le_rfl).trans (by simp [tb])
    · exact (wid (T := tb n 1) _ le_rfl).trans (by simp [tb])
  · have := tb_mem (i := 5) (m := 0) n1 (by norm_num) k0; rwa [← hz.hy.B] at this
#print axioms hyp8
end FH.S4
