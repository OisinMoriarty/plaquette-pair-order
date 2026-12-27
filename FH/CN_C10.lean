/-
FH.CN_C10: copy of FH.R6_C10 for the corrected condition `LCrS` (FH.CN_Sep: marks separated from the flags) and the class `StartS`; only the statement of (C12) and the invariant `LokS` differ. No axioms, no `sorry`.
-/
import FH.CN_KP2
import FH.R6_C10
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
/-- the constant of (C17), (C18): it depends on `C_v` only -/
def C40 (Cv : ℝ) : ℝ := 69984 * Cv ^ 2
theorem thr (c : Cst) (C₅ : ℝ) (hc : c.Ok) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ThU c C₅ R₀ ∧ 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀ := by
  refine ⟨max 1 (max (2 * c.C4) (max (2 * |C₅|) (max (3 * (8 * |C₅| * (Csh c + 1) * c.cs + 16 * c.Cv)) (2 * (2 + c.CP * (3 + 2 * c.ϱ)) / c.c₀)))), le_max_left _ _, fun R₀ h => ?_⟩
  simp only [max_le_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨h1, h2, h3, fun _ => h4⟩, by rw [div_le_iff₀ hc.c0.1] at h5; linarith⟩
/-- **Proposition C.10** (l. 1194): one stage -/
theorem C_10_6 : ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ →
    ∀ (M : PM) (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ) (g : ℝ) agree (ok : Finset M.Cell → ML M → Prop), Mod6 M mG Ki ok g agree c C₅ R₀ → OkC ok → ∀ (j : ℕ) (U : Pot M) (F : Fam M g), StartS mG ok agree c R₀ j U F →
      let V := Vpot U F (c.Rj R₀ j) (2 ^ j) j
      let F' := newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j)
      FH.C.C17 c R₀ (j + 1) (U.add V) ∧ PotOkC agree c R₀ (j + 1) (U.add V) ∧ (∀ a, Ok5 mG agree c.κ (c.del R₀ (j + 1)) (F'.lab a)) ∧
        BLe c F' (c.lam R₀ (j + 1)) (5 / c.Rj R₀ j ^ 50) ∧ 5 / c.Rj R₀ j ^ 50 ≤ 1 := by
  intro Cv hCv
  refine ⟨C40 Cv, fun c C₅ hc hv h4 => ?_⟩
  obtain ⟨R₁, -, h⟩ := thr c C₅ hc
  refine ⟨R₁, fun R₀ hR M mG Ki g agree ok hM hk j U F st => ?_⟩
  obtain ⟨th, h5⟩ := h R₀ hR
  have h4' : 69984 * c.Cv ^ 2 ≤ c.C4 := by rw [hv]; exact h4
  have h4'' : 4374 * c.Cv ≤ c.C4 := by have := hc.v; nlinarith
  obtain ⟨a, b⟩ := new_ok hM hc th hk st h4''
  refine ⟨a, b, new_lab hM hc th hk st h4', new_B hM hc th hk st h5, ?_⟩
  have r : 48 ≤ c.Rj R₀ j := by linarith [Rj_ge0 hc th.h1 j, Cv48 hM hc th hk st, hc.v]
  rw [div_le_one (by positivity)]
  calc (5:ℝ) ≤ 48 := by norm_num
    _ ≤ c.Rj R₀ j := r
    _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)

/-! ## all stages -/
/-- the state before stage `j`, without (LC_j) -/
structure Pre5 {M : PM} {g : ℝ} (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  lab : ∀ a, Ok5 mG agree c.κ (c.del R₀ j) (F.lab a) ∧ C10 c R₀ j (F.lab a)
  pot : PotOkC agree c R₀ j U
  c17 : FH.C.C17 c R₀ j U
  B : BLe c F (c.lam R₀ j) 1
  okm : ∀ a, LokS ok (F.lab a)
/-- **the prefix of Theorem C.11(a)**: the stages `k ≤ i + 1`, from (LC_k), `k ≤ i`, and the primitive labels -/
theorem pre6 : ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ Cr : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∀ (P : PM) (mG : MeasurableSpace (ML P)) (Ki : P.Cb → P.Hist → ℕ) (g : ℝ) (agree) (F₀ : Fam P g) (ok : Finset P.Cell → ML P → Prop) (i : ℕ), Mod6 P mG Ki ok g agree c C₅ R₀ → OkC ok →
      In5 mG agree c (c.lam R₀ 0) Cr F₀ → (∀ a, LokS ok (F₀.lab a)) → 200 * c.Rj R₀ i ≤ P.per →
      (∀ k ≤ i, LCrS P ok g (c.Rj R₀ k) (stage c R₀ F₀ k).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
      ∀ k ≤ i + 1, Pre5 mG ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 := by
  intro Cv hCv
  obtain ⟨C₄₀, h10⟩ := C_10_6 Cv hCv
  refine ⟨C₄₀, fun c C₅ Cr hc hv h4 => ?_⟩
  obtain ⟨a3, h6⟩ := C_6g c hc
  obtain ⟨a5, h10⟩ := h10 c C₅ hc hv h4
  refine ⟨max 1 (max a3 (max a5 (200 * Cr))), le_max_left _ _, fun R₀ hR P mG Ki g agree F₀ ok i hM hk hI hm hper hl k => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨r1, r3, r5, r6⟩ := hR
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
    intro hk'
    have p := ih (by omega)
    have pk : 200 * c.Rj R₀ k ≤ P.per := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hper
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hϱ (by omega)) (by linarith)
    have st : StartS mG ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 := ⟨pk, hl k (by omega), p.lab, p.okm, p.pot, p.c17, p.B⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := h10 R₀ r5 P mG Ki g agree ok hM hk k _ _ st
    have g6 := h6 R₀ r3 P g hM.bgeo.tri hM.bgeo.symm hM.bgeo.ball hM.geo.ball_card k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.eps R₀ k) fun a => (p.lab a).2
    have small : ∀ a, Elig (2 ^ k) ((stage c R₀ F₀ k).2.lab a) → ((stage c R₀ F₀ k).2.lab a).S ⊆ P.B ((stage c R₀ F₀ k).2.lab a).anchor (c.Rj R₀ k / 20) := fun a ha => by
      have Rk : R₀ ≤ c.Rj R₀ k := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hϱ)
      have hd := (p.lab a).2.2.1
      have h2 : ((stage c R₀ F₀ k).2.lab a).m / (2:ℝ) ^ k ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; have : ((stage c R₀ F₀ k).2.lab a).m < 2 * 2 ^ k := ha
        exact_mod_cast this.le
      refine (hM.geo.bary _ _ (p.lab a).1.conn Rk pk (hd.trans ?_))
      nlinarith
    have Rk0 : 0 ≤ c.Rj R₀ k := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    refine ⟨fun a => ⟨b3 a, g6 a⟩, b2, b1, fun z T hT => (b4 z T hT).trans b5, fun a => ⟨ok_new hk _ _ _ _ _ _ _ (fun a => (p.okm a).1) (fun a ha => (small a ha).trans (hM.bgeo.mono _ _ _ (by linarith))) a, sep_new _ _ _ _ _ _ _ (fun a => (p.lab a).1.inside) (fun a => (p.lab a).1.res) small (fun a => (p.okm a).2) a⟩⟩
end FH.R6.CN
#print axioms FH.R6.CN.C_10_6
#print axioms FH.R6.CN.pre6
