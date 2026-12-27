/-
  Operation B. Ordered slots for all the crossings on the shell.
  A repeatable cell contributes two exterior moves per transverse
  position, time slab and cut index. The loss for very short windows
  is controlled by CellRecOk.short, including the actual weight τ/2.
-/
import FH.SH_BSlots
import FH.SH_BCell
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG Finset
local notation "er" => ENNReal.ofReal
variable {U : Type} {r : CellRec} {m b : ℕ} {hm : 0 < m} {S : State}
    {CH a ε T σ τ C R : ℝ} {v : V3_D} {Pal : Palette}

abbrev Rep (b : ℕ) := Fin b × Fin b × Bool
abbrev Rid (b : ℕ) (r : CellRec) := Rep b × Fin r.n
abbrev All (U : Type) (b : ℕ) (r : CellRec) := U ⊕ Rid b r

def wlen (Pal : Palette) : All U b r → ℝ
  | .inl _ => Pal.len
  | .inr j => (r.ev j.2).len / 2

def width (Pal : Palette) (m : ℕ) (i : All U b r) := wlen Pal i / (m : ℝ)^6

theorem wlen_pos (g : Geo m hm r) (i : All U b r) : 0 < wlen Pal i := by
  cases i with
  | inl => exact Pal.hlen
  | inr j => exact half_pos (g.geo j.2).2.2.2.2.2.2.1

theorem width_pos (g : Geo m hm r) (i : All U b r) : 0 < width Pal m i :=
  div_pos (wlen_pos g _) (by positivity)

theorem width_std (h : 1 / Pal.len ≤ (m : ℝ)) (hm : 0 < m) (i : U) :
    (m : ℝ)^(-(7 : ℝ)) ≤ width (b := b) (r := r) Pal m (.inl i) := by
  have m0 : (0 : ℝ) < m := by positivity
  rw [Real.rpow_neg m0.le, Real.rpow_ofNat, width, wlen, ← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ _ 6, mul_comm ((m : ℝ)^6), ← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by rw [mul_comm]; exact (div_le_iff₀ Pal.hlen).1 h)

theorem cut_count (hr : CellRecOk S CH a ε m hm v r) :
    (r.n : ℝ) ≤ (m : ℝ)^(2 + 3 * S.P.σ) := by
  have hc := center_mem (geo_of hr)
  have hh := (hr.bounds _ hc _ hc).cnt
  simp only [CellRec.data, List.length_append, List.length_ofFn, Nat.cast_add] at hh
  linarith [Nat.cast_nonneg (α := ℝ) r.n]

variable [Fintype U]

theorem num_all (hU : (Fintype.card U : ℝ) ≤ C * (m : ℝ)^2)
    (hR : (Fintype.card (Rep b) : ℝ) ≤ R)
    (hc : (r.n : ℝ) ≤ (m : ℝ)^(2 + 3 * σ)) (hσ : 0 < σ)
    (hm : 0 < m) (hC : 0 ≤ C) :
    (Fintype.card (All U b r) : ℝ) ≤ (C + R) * (m : ℝ)^(2 + 3 * σ) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 ≤ R := (Nat.cast_nonneg _).trans hR
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, add_mul]
  refine add_le_add (hU.trans (mul_le_mul_of_nonneg_left ?_ hC)) (mul_le_mul hR hc (by positivity) (by positivity))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le m1 (by push_cast; linarith)

theorem enough_room (hσ : 3 * σ ≤ 1) (hm : 0 < m)
    (hN : (Fintype.card (All U b r) : ℝ) ≤ C * (m : ℝ)^(2 + 3 * σ))
    (hC : 0 ≤ C) (hb : 4 * (C + 2) ≤ (m : ℝ)) (i : All U b r)
    (g : Geo m hm r) :
    4 * width Pal m i * (((∅ : Finset ℝ).card : ℝ) + Fintype.card (All U b r) + 2) ≤ wlen Pal i := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have k : (Fintype.card (All U b r) : ℝ) + 2 ≤ (C + 2) * (m : ℝ)^5 := by
    rw [add_mul]
    refine add_le_add (hN.trans (mul_le_mul_of_nonneg_left ?_ hC)) (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ m1))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le m1 (by push_cast; linarith)
  have u : 4 * ((Fintype.card (All U b r) : ℝ) + 2) ≤ (m : ℝ)^6 := by
    refine (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc, pow_succ' _ 5]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  simp only [width, card_empty, Nat.cast_zero, zero_add, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [div_le_iff₀ (by positivity), mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left u (wlen_pos g i).le

def fee (Pal : Palette) (τ : ℝ) := |Real.log (τ * Pal.len / 2)| + |Real.log (τ / 4)|
theorem fee_pos : 0 ≤ fee Pal τ := add_nonneg (abs_nonneg _) (abs_nonneg _)
def budget (Pal : Palette) (τ σ C R : ℝ) := (C + R) * (fee Pal τ + 6 / σ) + R
theorem budget_pos (hσ : 0 < σ) (hc : 0 ≤ C) (hr : 0 ≤ R) : 0 ≤ budget Pal τ σ C R :=
  add_nonneg (mul_nonneg (add_nonneg hc hr) (add_nonneg fee_pos (by positivity))) hr

theorem log_width (hτ : 0 < τ) (g : Geo m hm r)
    (hs : ∑ j, Real.log (1 / (r.ev j).len) ≤ ε * T) :
    -((Fintype.card (All U b r) : ℝ) * (fee Pal τ + 6 * Real.log m) +
      Fintype.card (Rep b) * (ε * T)) ≤
      ∑ i : All U b r, Real.log (τ / 2 * width Pal m i) := by
  have m0 : (0 : ℝ) < m := by positivity
  let D := fee Pal τ + 6 * Real.log m
  have h1 (i : U) : -D ≤ Real.log (τ / 2 * width (b := b) (r := r) Pal m (.inl i)) := by
    dsimp [width, wlen, D]
    rw [show τ / 2 * (Pal.len / (m : ℝ)^6) = (τ * Pal.len / 2) / (m : ℝ)^6 by ring,
      Real.log_div (by have := Pal.hlen; positivity) (by positivity), Real.log_pow]
    unfold fee
    push_cast
    linarith only [neg_abs_le (Real.log (τ * Pal.len / 2)), abs_nonneg (Real.log (τ / 4))]
  have h2 (i : Rep b) : -(r.n * D + ε * T) ≤
      ∑ j : Fin r.n, Real.log (τ / 2 * width (U := U) (b := b) (r := r) Pal m (.inr (i, j))) := by
    have hh (j : Fin r.n) : -D - Real.log (1 / (r.ev j).len) ≤
        Real.log (τ / 2 * width (U := U) (b := b) (r := r) Pal m (.inr (i, j))) := by
      have hL := (g.geo j).2.2.2.2.2.2.1
      dsimp [width, wlen, D]
      rw [show τ / 2 * ((r.ev j).len / 2 / (m : ℝ)^6) =
        (τ / 4 * (r.ev j).len) / (m : ℝ)^6 by ring, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hL.ne', Real.log_one, Real.log_pow]
      unfold fee
      push_cast
      linarith only [neg_abs_le (Real.log (τ / 4)), abs_nonneg (Real.log (τ * Pal.len / 2))]
    refine le_trans ?_ (sum_le_sum fun j _ => hh j)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (add_le_add (sum_le_sum fun i _ => h1 i) (sum_le_sum fun i _ => h2 i))
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, D]
  exact le_of_eq (by ring)

theorem loss_charge (hσ : 0 < σ) (hm : 0 < m) (hC : 0 ≤ C) (hR : 0 ≤ R) (he : 0 ≤ ε * T)
    (hN : (Fintype.card (All U b r) : ℝ) ≤ (C + R) * (m : ℝ)^(2 + 3 * σ))
    (hr : (Fintype.card (Rep b) : ℝ) ≤ R) :
    (Fintype.card (All U b r) : ℝ) * (fee Pal τ + 6 * Real.log m) +
      Fintype.card (Rep b) * (ε * T) ≤ lossB σ (budget Pal τ σ C R) ε T m := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by positivity
  have g := Real.rpow_nonneg m0.le (2 + 4 * σ)
  have g1 : 1 ≤ (m : ℝ)^σ := Real.one_le_rpow m1 hσ.le
  have k := le_mul_of_one_le_right (fee_pos (Pal := Pal) (τ := τ)) g1
  have k2 : fee Pal τ + 6 * Real.log m ≤ (fee Pal τ + 6 / σ) * (m : ℝ)^σ := by
    have hlog := Real.log_le_rpow_div m0.le hσ
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have hl : 0 ≤ fee Pal τ + 6 * Real.log m := add_nonneg fee_pos (mul_nonneg (by norm_num) (Real.log_nonneg m1))
  refine le_trans (add_le_add (mul_le_mul hN k2 hl (by positivity)) (mul_le_mul_of_nonneg_right hr he)) ?_
  let W := (C + R) * (fee Pal τ + 6 / σ)
  have wp : 0 ≤ W := mul_nonneg (by positivity) (add_nonneg fee_pos (by positivity))
  rw [show (C + R) * (m : ℝ)^(2 + 3 * σ) * ((fee Pal τ + 6 / σ) * (m : ℝ)^σ) =
      W * (m : ℝ)^(2 + 4 * σ) by
        rw [show 2 + 4 * σ = 2 + 3 * σ + σ by ring, Real.rpow_add m0 (2 + 3 * σ) σ]
        dsimp [W]; ring]
  unfold lossB budget
  change _ ≤ (W + R) * _
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) he) wp)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hR)

theorem vol_charge {K : Type} [Fintype K] {d : K → ℝ} (hd : ∀ i, 0 < d i)
    (hτ : 0 < τ) {E : ℝ} (h : -E ≤ ∑ i, Real.log (τ / 2 * d i)) :
    er (Real.exp (-E)) ≤ er ((τ / 2)^Fintype.card K) * ∏ i, er (d i) := by
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)) (le_of_eq ?_)
  rw [Real.exp_sum, prod_congr rfl (fun i _ => Real.exp_log (show 0 < τ / 2 * d i by have := hd i; positivity)),
    prod_mul_distrib, prod_const, card_univ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hd i).le)]

/-- Simultaneous availability of ordinary slots and all the copies of
the raw crossing windows, with one order and the ShellDat weight. -/
theorem slots_loss (hr : CellRecOk S CH a ε m hm v r)
    (hσ : ExpOk S.P) (hτ : 0 < S.P.τ) (he : 0 ≤ ε)
    (hU : (Fintype.card U : ℝ) ≤ C * (m : ℝ)^2)
    (hR : (Fintype.card (Rep b) : ℝ) ≤ R)
    (hC : 0 ≤ C) (hb : 4 * (C + R + 2) ≤ (m : ℝ)) (lo : All U b r → ℝ) (Pal : Palette) :
    ∃ (e : Fin (Fintype.card (All U b r)) ≃ All U b r)
        (Sl : Set (Fin (Fintype.card (All U b r)) → ℝ)),
      MeasurableSet Sl ∧
      (er (Real.exp (-lossB S.P.σ (budget Pal S.P.τ S.P.σ C R) ε (a ^ 2 * (m : ℝ) ^ 3) m)) ≤
        er ((S.P.τ / 2) ^ Fintype.card (All U b r)) * volume Sl) ∧
      ∀ t ∈ Sl, StrictMono t ∧ Pick lo (wlen Pal) (width Pal m) ∅ (fun i => t (e.symm i)) := by
  have hR0 := (Nat.cast_nonneg _).trans hR
  have hh := num_all hU hR (cut_count hr) hσ.σpos hm hC
  have h3 : 3 * S.P.σ ≤ 1 := by linarith [hσ.d17b, hσ.θpos, hσ.σpos]
  have g := geo_of hr
  obtain ⟨e, Sl, hS, hV, hP⟩ := ordered_slots lo (wlen Pal) (width Pal m)
    (width_pos g) (wlen_pos g) ∅ (fun i => enough_room h3 hm hh (add_nonneg hC hR0) hb i g)
  refine ⟨e, Sl, hS, ?_, hP⟩
  rw [hV]
  refine vol_charge (width_pos g) hτ
    (le_trans (neg_le_neg (loss_charge hσ.σpos hm hC hR0 (by positivity) hh hR)) (log_width hτ g hr.short))

#print axioms width_std
#print axioms slots_loss
end FH.QG.SH.B
