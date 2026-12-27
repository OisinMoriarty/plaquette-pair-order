/-
Uniform zero-field use of the stage estimates for arbitrary nonnegative lower prices A.
The constants A and cs only determine the disc of the proof, without changing stage c.
-/
import FH.CN_C10
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical

/-- Narrow the auxiliary proof disc by the precise weight factor. -/
def thin (c : Cst) (A : ℝ) : Cst :=
  { c with Clow := A, cs := c.cs / (Csh {c with Clow := A} + 1) }

theorem thin_ok {c : Cst} {A : ℝ} (hc : c.Ok) (hA : 0 ≤ A) : (thin c A).Ok := by
  have z : 1 ≤ Csh {c with Clow := A} + 1 := by
    change 1 ≤ c.Cn + A + 8 * c.Cv + 1
    linarith [hc.pos.1,hc.v]
  refine ⟨hc.c0,hc.k,hc.v,hc.K1,hc.r,hc.n,hc.P,
    ⟨div_pos hc.s.1 (by linarith),?_,hc.s.2.2⟩,hc.pos.1,hA,hc.pos.2.2⟩
  exact (div_le_self hc.s.1.le z).trans hc.s.2.1

theorem thin_thr {c : Cst} {C₅ R₀ A : ℝ} (hc : c.Ok) (hA : 0 ≤ A) (h : ThU c C₅ R₀) :
    ThU (thin c A) C₅ R₀ := by
  refine ⟨h.h1,h.h2,h.h3,fun _ => ?_⟩
  have z : 0 < Csh {c with Clow := A} + 1 := by
    change 0 < c.Cn + A + 8 * c.Cv + 1
    linarith [hc.pos.1,hc.v]
  have nz : 1 ≤ Csh c + 1 := by
    unfold Csh
    linarith [hc.pos.1,hc.pos.2.1,hc.v]
  change 3 * (8 * |C₅| * (Csh {c with Clow := A} + 1) *
    (c.cs / (Csh {c with Clow := A} + 1)) + 16 * c.Cv) ≤ R₀
  rw [mul_assoc (8 * |C₅|),mul_div_cancel₀ _ z.ne']
  refine le_trans ?_ (h.h4 hc)
  have hh := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (show 0 ≤ 8 * |C₅| by positivity) nz) hc.s.1.le
  linarith

/-- A zero-field threshold independent of the later lower-price parameter. -/
def Ready (c : Cst) (C₅ Cr R₀ : ℝ) : Prop :=
  ∀ (A : ℝ), 0 ≤ A →
    ∀ (P : PM) (mG : MeasurableSpace (ML P)) (Ki : P.Cb → P.Hist → ℕ) (g : ℝ) (agree)
      (F₀ : Fam P g) (ok : Finset P.Cell → ML P → Prop),
      Mod6 P mG Ki ok g agree c C₅ R₀ → OkC ok →
      In5 mG agree c (c.lam R₀ 0) Cr F₀ → (∀ a, LokS ok (F₀.lab a)) →
      ∀ k : ℕ, (∀ j < k, 200 * c.Rj R₀ j ≤ P.per) →
      (∀ j < k, LCrS P ok g (c.Rj R₀ j) (stage c R₀ F₀ j).1 c.r₀ c.K c.Ccl c.ccl A) →
      Pre5 mG ok agree (thin c A) R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2

set_option maxHeartbeats 1000000 in
theorem uniform_pre {c : Cst} (C₅ Cr : ℝ) (hc : c.Ok) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → Ready c C₅ Cr R₀ := by
  obtain ⟨a3,h6⟩ := C_6g c hc
  obtain ⟨a5,_,ht⟩ := thr c C₅ hc
  refine ⟨max 1 (max a3 (max a5 (200 * Cr))), le_max_left _ _,
    fun R₀ hR A hA P mG Ki g agree F₀ ok hM hk hI hm k => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨r1,r3,r5,r6⟩ := hR
  obtain ⟨th₀,h5⟩ := ht R₀ r5
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  induction k with
  | zero =>
    intro _ _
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
    intro hper hl
    have p := ih (fun j hj => hper j (by omega)) (fun j hj => hl j (by omega))
    have pk := hper k k.lt_succ_self
    have st : StartS mG ok agree (thin c A) R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 :=
      ⟨pk, hl k k.lt_succ_self, p.lab, p.okm, p.pot, p.c17, p.B⟩
    have hc' := thin_ok hc hA
    have th := thin_thr hc hA th₀
    have hM' : Mod6 P mG Ki ok g agree (thin c A) C₅ R₀ :=
      ⟨hM.rate,hM.crude,hM.geo,hM.bgeo,hM.balg,hM.bconn,hM.den,hM.ms,hM.loc,hM.gx,hM.lx,hM.mx⟩
    have h4'' : 4374 * c.Cv ≤ c.C4 := by have := hc.v; nlinarith
    obtain ⟨b1,b2⟩ := new_ok hM' hc' th hk st h4''
    have b3 := new_lab hM' hc' th hk st h4
    have b4 := new_B hM' hc' th hk st h5
    have b5 : 5 / c.Rj R₀ k ^ 50 ≤ 1 := by
      have hh : 48 * c.Cv ≤ R₀ := Cv48 (c:=thin c A) hM' hc' th hk st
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
      rw [show (thin c A).Rj R₀ k = c.Rj R₀ k from rfl]
      nlinarith
    have Rk0 : 0 ≤ c.Rj R₀ k := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    refine ⟨fun a => ⟨b3 a, g6 a⟩, b2, b1, fun z T hT => (b4 z T hT).trans b5, fun a => ⟨ok_new hk _ _ _ _ _ _ _ (fun a => (p.okm a).1) (fun a ha => (small a ha).trans (hM.bgeo.mono _ _ _ (by linarith))) a, sep_new _ _ _ _ _ _ _ (fun a => (p.lab a).1.inside) (fun a => (p.lab a).1.res) small (fun a => (p.okm a).2) a⟩⟩

end FH.R6.CN
#print axioms FH.R6.CN.uniform_pre
