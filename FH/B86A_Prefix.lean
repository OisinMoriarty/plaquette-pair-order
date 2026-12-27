import FH.B86A_Step
import FH.B86D_Reserve
import FH.CN_C10
open FH.C FH.R6
noncomputable section
namespace FH.B86A
variable {M : PM} {g : ℝ}

def fee (c : Cst) (R₀ C : ℝ) (D j : ℕ) (s : ℝ) :=
  C * c.Rj R₀ j ^ (D+12) * Real.exp (-((c.lam R₀ j - s)*2^j))

structure Prefix (c : Cst) (R₀ C : ℝ) (D : ℕ) (h : ℕ → ℝ) (F : Fam M g) (N : ℕ) : Prop where
  decay : ∀ j, c.Rj R₀ j ^ c.ν ≤ (c.lam R₀ j - h j) * 2^j
  site : ∀ j ≤ N, BLe c (lifted (h j) (stage c R₀ F j).2) (c.lam R₀ j - h j) 1
  pay : ∀ j < N, let p := stage c R₀ F j
    ∀ a, need p.1 p.2 (c.Rj R₀ j) (2^j) j D c.c₀ (c.eps R₀ j) (h j)
      (fee c R₀ C D j (h j)) a ≤
      (liftA (h (j+1)) ((stage c R₀ F (j+1)).2.lab a)).A
set_option maxHeartbeats 1200000 in
theorem uniform (c : Cst) (hc : c.Ok) (D : ℕ) (B C : ℝ) (hb : 0 ≤ B) (hc' : 0 ≤ C) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, h 0 = B ∧
      ∀ {P : PM} {q : ℝ} (F : Fam P q) (N : ℕ),
      (∀ j ≤ N, BLe c (stage c R₀ F j).2 (c.lam R₀ j) 1) →
      (∀ j < N, ∀ a, let L := (stage c R₀ F j).2.lab a;
                       0 ≤ L.A ∧ 2^j ≤ L.m) →
      Prefix c R₀ C D h F N := by
  obtain ⟨r,hr,H⟩ := FH.B86D.reserve c hc (D+1) B hb
  refine ⟨max r C, le_max_of_le_left hr, fun R₀ hr0 => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hr0
  obtain ⟨h,h0,mono,hn,hp,hd⟩ := H R₀ h1
  refine ⟨h,h0,fun F N hB hL => ⟨?_,fun j hj => siteBound _ (hB j hj),?_⟩⟩
  · intro j
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^j)).mp (by linarith [hd j])
  intro j hj
  have hR := Rj1 hc (hr.trans h1) j
  have hC := h2.trans (Rj_ge0 hc (hr.trans h1) j)
  have hpow := hp j
  have hsmall := (pow_le_pow_right₀ hR (Nat.le_succ D)).trans hpow
  have big : c.Rj R₀ j ^ (D+1) ≤ Real.exp ((h (j+1)-h j)*((2^j : ℕ):ℝ)) := by
    simpa using hpow
  have h4 := hc.pos.2.2.2.2
  have Hfee : fee c R₀ C D j (h j) ≤ c.eps R₀ j * Real.exp (h (j+1)*((2^j : ℕ):ℝ)) := by
    have u := residual (l := c.lam R₀ j) (by linarith : 0 ≤ c.C4) le_rfl hR big
    unfold fee Cst.eps
    push_cast at u ⊢
    apply le_trans _ u
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [show D+1+12 = D+12+1 by omega, pow_succ _ (D+12)]
    have hmul := mul_le_mul_of_nonneg_right
      (hC.trans (le_mul_of_one_le_left (by linarith : 0 ≤ c.Rj R₀ j) h4))
      (by positivity : 0 ≤ c.Rj R₀ j ^ (D+12))
    linarith only [hmul]
  exact step _ _ _ _ _ _ _ _ _ _ (fun a => (hL j hj a).1) (fun a => (hL j hj a).2)
    hR (mono (Nat.le_succ j)) (by simpa using hsmall) (hn _) _
    (by unfold fee; positivity) Hfee
#print axioms uniform
end FH.B86A
