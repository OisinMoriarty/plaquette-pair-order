import FH.CN_V
import FH.B86T_Clock
open MeasureTheory Real
noncomputable section
namespace FH.B86T
open FH FH.C FH.PB FH.BR FH.B Classical FH.R5 FH.R6 FH.R6.CN

variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}

abbrev E (F : Fam M g) (j : ℕ) := {a : F.ι // Elig (2^j) (F.lab a)}
def supp (c : Cst) (R : ℝ) {F : Fam M g} {j : ℕ} (a : E F j) :=
  M.B (F.lab a.val).anchor (4*c.Rj R j)

/-- This geometry does not read the allowance. Transfer unchanged across a lift. -/
structure Geo (c : Cst) (R : ℝ) (j : ℕ) (F : Fam M g) : Prop where
  gx : Gx M c.Cv
  mass : ∀ a, (2:ℝ)^j ≤ (F.lab a).m
  near : ∀ (a : E F j) (z : M.Cell), z ∈ supp c R a →
    ∃ z' ∈ (F.lab a.val).S, M.dist z z' ≤ 9 * c.Rj R j
  diam : ∀ a : E F j, M.diam (supp c R a) ≤ 9 * c.Rj R j

theorem geometry (hM : Mod6 M mG Ki ok g agree c C₅ R) (hc : c.Ok)
    (th : ThU c C₅ R) (hk : OkC ok) (st : StartS mG ok agree c R j U F) :
    Geo c R j F := by
  have h := Rj1 hc th.h1 j
  refine ⟨hM.gx, fun a => by exact_mod_cast (st.lab a).2.1, ?_, ?_⟩
  · intro a z hz
    obtain ⟨z', h1, h2⟩ := el_near hM hc th hk st a.2 (ρ := 4*c.Rj R j) (by linarith) hz
    exact ⟨z', h1, by linarith⟩
  · intro a
    unfold supp
    exact (hM.bgeo.ball _ _ (by linarith)).trans (by linarith)

variable {l v D : ℝ} {z : M.Cell} {T : Finset (E F j)}
/-- The stage book need not use the scalar exponent or the scalar allowance. -/
structure Book (c : Cst) (R : ℝ) (j : ℕ) (F : Fam M g) (l v : ℝ) : Prop where
  geo : Geo c R j F
  pos : ∀ a, 0 ≤ (F.lab a).A
  ble : BLe c F l 1
  decay : (c.Rj R j)^v ≤ l * 2^j
  r1 : 1 ≤ c.Rj R j
  cv : 1 ≤ c.Cv

theorem localSum (h : Book c R j F l v) (hz : ∀ a ∈ T, z ∈ supp c R a) :
    ∑ a ∈ T, (F.lab a.val).book c.c₀ ≤
    729 * c.Cv * c.Rj R j ^ 3 * exp (-((c.Rj R j)^v)) := by
  let x := c.Rj R j
  have hx : 1 ≤ x := h.r1
  have hx0 : 0 < x := by linarith
  have h1 := near_sum h.geo.gx h.pos h.ble z (ρ := 9*x) (by linarith)
    (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      exact h.geo.near b z (hz b hb))
  rw [Finset.sum_map] at h1
  have h0 : 0 ≤ l := nonneg_of_mul_nonneg_left
    ((rpow_nonneg hx0.le v).trans h.decay) (by positivity)
  rw [show 729 * c.Cv * c.Rj R j ^ 3 * exp (-((c.Rj R j)^v)) =
    exp (-(x^v)) * (c.Cv * (9*x)^3) by unfold x; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  change _ ≤ exp (-(x^v)) * ((F.lab a.val).book c.c₀ * exp (l * (F.lab a.val).m))
  rw [mul_left_comm, ← exp_add]
  exact le_mul_of_one_le_right (book0 (h.pos _) _) (one_le_exp
    (by rw [neg_add_eq_sub]; exact sub_nonneg.mpr (h.decay.trans (mul_le_mul_of_nonneg_left (h.geo.mass _) h0))))
def jetC (Cv : ℝ) (k : ℕ) : ℝ := 729 * Cv * 10^k

theorem jet (h : Book c R j F l v) (hz : ∀ a ∈ T, z ∈ supp c R a)
    (k : ℕ) (f : E F j → ℝ)
    (hf : ∀ a ∈ T, f a ≤ (c.Rj R j)^D * (F.lab a.val).book c.c₀) :
    ∑ a ∈ T, (1 + M.diam (supp c R a))^k * f a ≤
    jetC c.Cv k * (c.Rj R j)^(D+9+k) * exp (-((c.Rj R j)^v)) := by
  let x := c.Rj R j
  have hx : 1 ≤ x := h.r1
  have hx0 : 0 < x := by linarith
  have hc : 0 < c.Cv := zero_lt_one.trans_le h.cv
  calc
    _ ≤ ∑ a ∈ T, ((10*x)^k * x^D) * (F.lab a.val).book c.c₀ := by
      apply Finset.sum_le_sum
      intro a ha
      have hd := diam_nonneg (supp c R a)
      rw [mul_assoc ((10*x)^k)]
      apply (mul_le_mul_of_nonneg_left (hf a ha) (pow_nonneg (by linarith) k)).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
        (by have hh : M.diam (supp c R a) ≤ 9*x := h.geo.diam a
            linarith) k) (mul_nonneg (rpow_nonneg hx0.le D) (book0 (h.pos _) _))
    _ ≤ ((10*x)^k * x^D) * (729 * c.Cv * x^3 * exp (-(x^v))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (localSum h hz) (by positivity)
    _ = jetC c.Cv k * x^(D+3+k) * exp (-(x^v)) := by
      rw [rpow_add hx0, rpow_add hx0, rpow_natCast, show x^(3:ℝ) = x^3 by norm_cast, mul_pow]
      unfold jetC; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (by linarith : D+3+k ≤ D+9+k)) (by unfold jetC; positivity)) (exp_pos _).le

theorem h15 (h : Book c R j F l v) (hz : ∀ a ∈ T, z ∈ supp c R a)
    {δ B : ℝ} (hd : 0 ≤ δ) (f : E F j → ℝ)
    (hf : ∀ a ∈ T, f a ≤ (F.lab a.val).book c.c₀ * exp (B * (c.Rj R j)^(3:ℝ)) * δ) :
    ∑ a ∈ T, f a ≤ δ * (729 * c.Cv * (c.Rj R j)^(3:ℝ)) * exp (B * (c.Rj R j)^(3:ℝ)) := by
  let x := c.Rj R j
  have hc : 0 < c.Cv := zero_lt_one.trans_le h.cv
  have hx : 0 < x := zero_lt_one.trans_le h.r1
  have hb : ∑ a ∈ T, (F.lab a.val).book c.c₀ ≤ 729 * c.Cv * x^3 :=
    (localSum h hz).trans (mul_le_of_le_one_right (by change 0 ≤ 729 * c.Cv * x^3; positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg hx.le v))))
  apply (Finset.sum_le_sum hf).trans
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (exp_pos _).le) hd).trans
    (le_of_eq (by unfold x; rw [show (c.Rj R j)^(3:ℝ) = (c.Rj R j)^3 by norm_cast]; ring))
#print axioms geometry
#print axioms localSum
#print axioms jet
#print axioms h15
end FH.B86T
