/- Normalized one-link multipliers. Character calculations are on the finite
group itself, including the seam. There is no real-coordinate phase lift. -/
import FH.Q84S_Region

open FH.HI FH.HR FH.HX.Pm
open scoped ComplexConjugate
noncomputable section
namespace FH.Q84.S
variable {L : ℕ} [NeZero L] {n : ℕ} {s : ℝ} {j : Bool} {q : HI.Site L}

def num (s : ℝ) (b : Bool) (q : HI.Site L) : ℂ :=
  (s:ℂ)⁻¹ * (1 - chi q (e1 L b))

def extra (s : ℝ) (d : Option Bool) (q : HI.Site L) : ℂ :=
  match d with
  | none => 1
  | some k => -conj (num s k q)

def den (s : ℝ) (q : HI.Site L) : ℂ := ((kap2 q / s^2 : ℝ) : ℂ)

def normalized (s : ℝ) (b : Bool) (d : Option Bool) (q : HI.Site L) : ℂ :=
  num s b q * extra s d q * (den s q)⁻¹

lemma fd_chi (v x q : HI.Site L) (n : ℕ) :
    fd v n (fun p => chi p x) q = (chi v x - 1)^n * chi q x := by
  induction n generalizing q with
  | zero => simp [fd]
  | succ n ih =>
    rw [fd_succ, ih, ih, chi_add', pow_succ]
    ring

lemma chi_step_bound (q : HI.Site L) (b : Bool) :
    ‖1 - chi q (e1 L b)‖ ≤ pinf q := by
  rw [← FH.HX.Pm.chi_e1]
  exact (exp1 _).trans (pj_le q b)

lemma jet_num (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : ∀ i : ℕ, i ≤ n → pinf (q + i • e1 L j) ≤ 5*s) (b : Bool) :
    Jet (e1 L j) n q (grid L / s) 5 (num s b) := by
  intro i k hik
  unfold num
  rw [fd_const_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  cases k with
  | zero =>
    simp only [fd, pow_zero, mul_one]
    rw [inv_mul_le_iff₀ hs, mul_comm]
    exact (chi_step_bound _ _).trans (hu i hik)
  | succ k =>
    rw [fd_sub, fd_const_succ, zero_sub, norm_neg, fd_chi, norm_mul, norm_pow, HX.chi_n1,
      mul_one, norm_sub_rev]
    have hc := (chi_step_bound (e1 L j) b).trans (step_pinf j)
    have hg := grid_pos L
    have ht : grid L ≤ grid L / s := (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hg.le hs1)
    calc
      _ ≤ s⁻¹ * (grid L)^(k+1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc (k+1)) (by positivity)
      _ = (grid L / s) * (grid L)^k := by rw [pow_succ, div_eq_mul_inv]; ring
      _ ≤ (grid L / s) * (grid L / s)^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le ht k) (by positivity)
      _ ≤ 5 * (grid L / s)^(k+1) := by
          rw [← pow_succ']
          exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma jet_extra (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : ∀ i : ℕ, i ≤ n → pinf (q + i • e1 L j) ≤ 5*s) (d : Option Bool) :
    Jet (e1 L j) n q (grid L / s) 5 (extra s d) := by
  cases d with
  | none =>
    have hh : 0 ≤ grid L / s := div_nonneg (grid_pos _).le hs.le
    exact (jet_const hh 1).mono hh (by norm_num)
  | some k => exact (jet_num hs hs1 hu k).conjugate.neg

lemma den_eq (s : ℝ) (q : HI.Site L) :
    den s q = num s true q * conj (num s true q) + num s false q * conj (num s false q) := by
  rw [den, kap2, Fintype.sum_bool, FH.HX.Pm.chi_e1, FH.HX.Pm.chi_e1,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [num, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow,
    sq_abs, div_eq_mul_inv, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma den_lower (hs : 0 < s) (hl : s / 8 ≤ pinf q) : 1 / 256 ≤ ‖den s q‖ := by
  have hk : 0 ≤ kap2 q := (by positivity : 0 ≤ pinf q ^ 2 / 4).trans (kap2_lb q)
  rw [den, Complex.norm_real, Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  refine le_trans ?_ (kap2_lb q)
  have h := pow_le_pow_left₀ (by positivity) hl 2
  nlinarith

def denCost (n : ℕ) : ℝ := (2:ℝ)^n * 5 * 5 + 2^n * 5 * 5

lemma denCost_nonneg (n : ℕ) : 0 ≤ denCost n := by unfold denCost; positivity

lemma jet_den (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : ∀ i : ℕ, i ≤ n → pinf (q + i • e1 L j) ≤ 5*s) :
    Jet (e1 L j) n q (grid L / s) (denCost n) (den s) := by
  have hh : 0 ≤ grid L / s := div_nonneg (grid_pos _).le hs.le
  have ht := jet_num hs hs1 hu true
  have hf := jet_num hs hs1 hu false
  exact ((ht.mul ht.conjugate hh (by norm_num) (by norm_num)).add
    (hf.mul hf.conjugate hh (by norm_num) (by norm_num))).congr (fun _ _ => (den_eq _ _).symm)

def symbolCost (n : ℕ) : ℝ :=
  2^n * (2^n * 5 * 5) * invCost (denCost n) (1/256) n

lemma symbolCost_nonneg (n : ℕ) : 0 ≤ symbolCost n := by
  have hn := invCost_nonneg (denCost_nonneg n) (by norm_num : (0:ℝ) < 1 / 256) n
  unfold symbolCost
  positivity

theorem jet_normalized (hs : 0 < s) (hs1 : s ≤ 1)
    (hr : ∀ i : ℕ, i ≤ n → s / 8 ≤ pinf (q + i • e1 L j) ∧ pinf (q + i • e1 L j) ≤ 5 * s)
    (b : Bool) (d : Option Bool) :
    Jet (e1 L j) n q (grid L / s) (symbolCost n) (normalized s b d) := by
  have hu := fun i hi => (hr i hi).2
  have hh : 0 ≤ grid L / s := div_nonneg (grid_pos _).le hs.le
  have hn := (jet_num hs hs1 hu b).mul (jet_extra hs hs1 hu d) hh (by norm_num) (by norm_num)
  have hd := (jet_den hs hs1 hu).inv hh (denCost_nonneg n) (by norm_num : (0:ℝ) < 1 / 256)
    (fun i hi => den_lower hs (hr i hi).1)
  exact hn.mul hd hh (by positivity) (invCost_nonneg (denCost_nonneg n) (by norm_num) n)

omit [NeZero L] in
/-- Restore exactly the weight in the original multiplier, including at zero
momentum where division in ℂ is total. -/
lemma symbol_eq (hs : 0 < s) (b : Bool) (d : Option Bool) (q : HI.Site L) :
    symbol b d q = (amp d s : ℂ) * normalized s b d q := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  cases d <;>
    simp only [symbol, adj, normalized, num, extra, amp, Option.isSome, Bool.false_eq_true,
      ↓reduceIte, Complex.ofReal_one, Complex.ofReal_inv, den, Complex.ofReal_div,
      Complex.ofReal_pow, inv_div, map_mul, map_inv₀, Complex.conj_ofReal, map_sub, map_one] <;>
    field_simp [hn]
  ring

omit [NeZero L] in
lemma piece_eq (hs : 0 < s) (top : Bool) (t : ℝ) (b : Bool) (d : Option Bool) :
    piece (L := L) top s t b d =
      fun q => (amp d s : ℂ) * ((window top s t q : ℂ) * normalized s b d q) := by
  funext q
  rw [piece, symbol_eq hs]
  ring

end FH.Q84.S
#print axioms FH.Q84.S.jet_normalized
#print axioms FH.Q84.S.piece_eq
