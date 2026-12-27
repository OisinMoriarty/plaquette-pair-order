/-
FH.W18_Thr. `ThrP` of `W14_Asm`: PROVED (`thrP`). The threshold on R₀ for all stages, for constants with C₄ ≥ 69984 C_v².
`CN.pre6` states the same with an unnamed constant for C₄; the proof here is that of `CN.uniform_pre` without the thinner disc.
-/
import FH.W14_Asm
import FH.Plus_Thin
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical

set_option maxHeartbeats 1000000 in
theorem bound18 {c : Cst} (C₅ Cr : ℝ) (hc : c.Ok) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ThU c C₅ R₀ ∧ FH.RiskH.NP.Track.Bound c C₅ Cr R₀ := by
  obtain ⟨a3,h6⟩ := C_6g c hc
  obtain ⟨a5,_,ht⟩ := thr c C₅ hc
  refine ⟨max 1 (max a3 (max a5 (200 * Cr))), le_max_left _ _,
    fun R₀ hR => ⟨(ht R₀ (by simp only [max_le_iff] at hR; exact hR.2.2.1)).1, fun P mG Ki g agree F₀ ok i hM hk hI hm hper hl k => ?_⟩⟩
  simp only [max_le_iff] at hR
  obtain ⟨r1,r3,r5,r6⟩ := hR
  obtain ⟨th₀,h5⟩ := ht R₀ r5
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  induction k with
  | zero =>
    intro _
    refine ⟨fun a => ⟨hI.ok a, ?_⟩, fun a => a.elim, fun i hi => absurd hi (Nat.not_lt_zero _), hI.B, hm⟩
    have hs := hI.size a
    have m1 : (1 : ℝ) ≤ (F₀.lab a).m := by exact_mod_cast (hI.ok a).m1
    have d0 := diam_nonneg (F₀.lab a).S
    have c0 : (0 : ℝ) ≤ (F₀.lab a).S.card := Nat.cast_nonneg _
    haveI := hI.flag a
    show C10 c R₀ 0 (F₀.lab a)
    unfold C10; rw [e0]
    have hCr : Cr * (F₀.lab a).m ≤ 1 / 200 * R₀ * (F₀.lab a).m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
    refine ⟨(hI.ok a).m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
    · rw [pow_zero, div_one]; linarith
    · rw [pow_zero, div_one]; nlinarith
    · rw [show (F₀.lab a).fsum = 0 by unfold Label.fsum; simp]; positivity
  | succ k ih =>
    intro hk1
    have p := ih (by omega)
    have pk : 200 * c.Rj R₀ k ≤ P.per := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hϱ (by omega)) (by linarith)) (by norm_num)) hper
    have st : StartS mG ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 :=
      ⟨pk, hl k (by omega), p.lab, p.okm, p.pot, p.c17, p.B⟩
    have hc' := hc
    have th := th₀
    have hM' : Mod6 P mG Ki ok g agree c C₅ R₀ := hM
    have h4'' : 4374 * c.Cv ≤ c.C4 := by have := hc.v; nlinarith
    obtain ⟨b1,b2⟩ := new_ok hM' hc' th hk st h4''
    have b3 := new_lab hM' hc' th hk st h4
    have b4 := new_B hM' hc' th hk st h5
    have b5 : 5 / c.Rj R₀ k ^ 50 ≤ 1 := by
      have hh : 48 * c.Cv ≤ R₀ := Cv48 (c:=c) hM' hc' th hk st
      have r : 48 ≤ c.Rj R₀ k := by linarith [Rj_ge0 hc r1 k, hc.v]
      rw [div_le_one (by positivity)]
      calc (5:ℝ) ≤ 48 := by norm_num
        _ ≤ c.Rj R₀ k := r
        _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
    have g6 := h6 R₀ r3 P g hM.bgeo.tri hM.bgeo.symm hM.bgeo.ball hM.geo.ball_card k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.eps R₀ k) fun a => (p.lab a).2
    have small : ∀ a, Elig (2 ^ k) ((stage c R₀ F₀ k).2.lab a) → ((stage c R₀ F₀ k).2.lab a).S ⊆ P.B ((stage c R₀ F₀ k).2.lab a).anchor (c.Rj R₀ k / 20) := fun a ha => by
      have Rk : R₀ ≤ c.Rj R₀ k := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hϱ)
      have hd := (p.lab a).2.2.1
      have h2 : ((stage c R₀ F₀ k).2.lab a).m / (2:ℝ) ^ k ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; have : ((stage c R₀ F₀ k).2.lab a).m < 2 * 2 ^ k := ha
        exact_mod_cast this.le
      refine (hM.geo.bary _ _ (p.lab a).1.conn Rk pk (hd.trans ?_))
      rw [show c.Rj R₀ k = c.Rj R₀ k from rfl]
      nlinarith
    have Rk0 : 0 ≤ c.Rj R₀ k := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    refine ⟨fun a => ⟨b3 a, g6 a⟩, b2, b1, fun z T hT => (b4 z T hT).trans b5, fun a => ⟨ok_new hk _ _ _ _ _ _ _ (fun a => (p.okm a).1) (fun a ha => (small a ha).trans (hM.bgeo.mono _ _ _ (by linarith))) a, sep_new _ _ _ _ _ _ _ (fun a => (p.lab a).1.inside) (fun a => (p.lab a).1.res) small (fun a => (p.okm a).2) a⟩⟩
end FH.R6.CN
namespace FH.W18.Probe
open FH.R6 FH.C FH.W14.Asm FH.RiskH.NP.Spin

theorem thrP : ThrP := by
  intro c A hc hl h4
  obtain ⟨R₁,r1,h⟩ := FH.R6.CN.bound18 (c := lw c A) c5 14 hl h4
  refine ⟨max R₁ (max (2 * c.C4) (max (2 * |c5|) (3 * (8 * |c5| * (Csh (lw c A) + 1) + 16 * c.Cv)))),r1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  simp only [max_le_iff] at hR
  exact ⟨⟨r1.trans hR.1,hR.2.1,hR.2.2.1,hR.2.2.2⟩,(h R₀ hR.1).2⟩
#print axioms thrP
end FH.W18.Probe
