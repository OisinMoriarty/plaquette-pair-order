/-
FH.R6_Sum: numbers of the stages (`x_i = C₄ R_i⁹ e^{-λ_i 2^i}`, `∑ x_i R_i^{10} ≤ 1`) and the functions `U[X]` of an earlier potential: size, difference to the field 0 (Schwarz lemma for potentials, proof of C.8),
holomorphy, measurability, reality, reading. Copy of FH.R5_Sum with the class `Mod6`. No axioms, no `sorry`.
-/
import FH.R6_Cls
import FH.PB_Out
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6
open FH.R5
open FH FH.C FH.PB FH.BR Classical

/-! ## numbers -/
section num
variable {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀)
def xj (c : Cst) (R₀ : ℝ) (i : ℕ) : ℝ := c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))
include hc h1
theorem rh4 : 4 ≤ c.ϱ := hc.r.2.2.1
theorem Rj1 (i : ℕ) : 1 ≤ c.Rj R₀ i := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by linarith [rh4 hc h1]))
theorem Rj0 (i : ℕ) : 0 < c.Rj R₀ i := by linarith [Rj1 hc h1 i]
theorem Rj_ge (i : ℕ) : R₀ * 4 ^ i ≤ c.Rj R₀ i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (rh4 hc h1) i) (by linarith)
theorem Rj_ge0 (i : ℕ) : R₀ ≤ c.Rj R₀ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith [rh4 hc h1]))
theorem Rj_mon {i k : ℕ} (h : i ≤ k) : c.Rj R₀ i ≤ c.Rj R₀ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [rh4 hc h1]) h) (by linarith)
theorem Rj_succ' (i : ℕ) : c.Rj R₀ (i + 1) = c.ϱ * c.Rj R₀ i := by unfold Cst.Rj; rw [pow_succ]; ring
theorem Rj_lt {i k : ℕ} (h : i < k) : 4 * c.Rj R₀ i ≤ c.Rj R₀ k := by
  refine le_trans ?_ (Rj_mon hc h1 (Nat.succ_le_of_lt h))
  rw [Nat.succ_eq_add_one, Rj_succ' hc h1]; exact mul_le_mul_of_nonneg_right (rh4 hc h1) (Rj0 hc h1 i).le
theorem lam200 (i : ℕ) : 200 * Real.log (2 * c.Rj R₀ i) ≤ c.lam R₀ i * 2 ^ i := by
  have := lam_two hc h1 i
  have : 0 ≤ c.Rj R₀ i ^ c.ν := Real.rpow_nonneg (Rj0 hc h1 i).le _
  linarith
theorem exp200 (i : ℕ) : Real.exp (-(c.lam R₀ i * 2 ^ i)) ≤ 1 / c.Rj R₀ i ^ 200 := by
  have r := Rj0 hc h1 i
  calc _ ≤ Real.exp (-(200 * Real.log (2 * c.Rj R₀ i))) := Real.exp_le_exp.2 (neg_le_neg (lam200 hc h1 i))
    _ = 1 / (2 * c.Rj R₀ i) ^ 200 := by
        rw [Real.exp_neg, show (200:ℝ) = ((200:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
    _ ≤ _ := by gcongr; linarith
theorem xj0 (i : ℕ) : 0 ≤ xj c R₀ i := by
  have := Rj0 hc h1 i; have : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  unfold xj; positivity
theorem xj_le (i : ℕ) : xj c R₀ i * c.Rj R₀ i ^ 10 ≤ c.C4 / R₀ * (1 / 4) ^ i := by
  have r := Rj0 hc h1 i; have r1 := Rj1 hc h1 i
  have c4 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  have R0 : 0 < R₀ := by linarith
  calc xj c R₀ i * c.Rj R₀ i ^ 10 = c.C4 * c.Rj R₀ i ^ 19 * Real.exp (-(c.lam R₀ i * 2 ^ i)) := by unfold xj; ring
    _ ≤ c.C4 * c.Rj R₀ i ^ 19 * (1 / c.Rj R₀ i ^ 200) := by gcongr; exact exp200 hc h1 i
    _ ≤ c.C4 * c.Rj R₀ i ^ 19 * (1 / c.Rj R₀ i ^ 20) := by gcongr <;> [exact r1; norm_num]
    _ = c.C4 * (1 / c.Rj R₀ i) := by field_simp
    _ ≤ c.C4 * (1 / (R₀ * 4 ^ i)) := by gcongr; exact Rj_ge hc h1 i
    _ = _ := by rw [one_div_pow]; field_simp
theorem Tj_le (h2 : 2 * c.C4 ≤ R₀) (j : ℕ) : ∑ i ∈ Finset.range j, xj c R₀ i * c.Rj R₀ i ^ 10 ≤ 1 := by
  have R0 : 0 < R₀ := by linarith
  have c4 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  have g : ∑ i ∈ Finset.range j, (1 / 4 : ℝ) ^ i ≤ 2 := by
    refine (Summable.sum_le_tsum _ (fun i _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc _ ≤ ∑ i ∈ Finset.range j, c.C4 / R₀ * (1 / 4) ^ i := Finset.sum_le_sum fun i _ => xj_le hc h1 i
    _ = c.C4 / R₀ * ∑ i ∈ Finset.range j, (1 / 4 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ c.C4 / R₀ * 2 := by gcongr
    _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one R0]; linarith
theorem Sj_le (h2 : 2 * c.C4 ≤ R₀) (j : ℕ) : ∑ i ∈ Finset.range j, xj c R₀ i ≤ 1 :=
  (Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (xj0 hc h1 i) (one_le_pow₀ (Rj1 hc h1 i))).trans (Tj_le hc h1 h2 j)
theorem del_mon {i k : ℕ} (h : i ≤ k) : c.del R₀ k ≤ c.del R₀ i := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih => rcases Nat.lt_or_ge i (k + 1) with h' | h'
                 · exact (del_anti hc h1 k).trans (ih (by omega))
                 · rw [le_antisymm h h']
theorem del0 (k : ℕ) : 0 < c.del R₀ k := by
  cases k with
  | zero => exact hc.s.1.trans_le hc.s.2.1
  | succ k => exact div_pos hc.s.1 (pow_pos (Rj0 hc h1 k) _)
theorem del8 (k : ℕ) : c.del R₀ k ≤ 1 / 8 := (del_mon hc h1 (Nat.zero_le k)).trans hc.s.2.2
theorem del_lt {i j : ℕ} (h : i < j) : c.del R₀ (j + 1) < c.del R₀ (i + 1) := by
  have a := Rj_lt hc h1 h; have b := Rj0 hc h1 i
  show c.cs / _ < c.cs / _
  exact div_lt_div_of_pos_left hc.s.1 (by positivity) (pow_lt_pow_left₀ (by linarith) b.le (by norm_num))
end num

/-! ## sums over a potential -/
section pot
variable {M : PM} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {R₀ : ℝ} {j : ℕ} {U : Pot M}
theorem val_le {δ : ℝ} {f : M.Hist → ML M → Fld → ℂ} {y : Fld} (hy : ‖y‖ ≤ δ) (w : M.Hist) (G : ML M) : er ‖f w G y‖ ≤ supN δ f :=
  le_iSup_of_le w (le_iSup_of_le G (le_iSup (fun y : {y : Fld // ‖y‖ ≤ δ} => er ‖f w G y.1‖) ⟨y, hy⟩))
/-- sums over the functions that meet `X`, with a weight that depends on the stage -/
theorem usum (hU : FH.C.C17 c R₀ j U) (hg : ∀ a, U.gen a < j) (X : Finset M.Cell) (w : ℕ → ℝ≥0∞) :
    ∑' a, (if Disjoint (U.sup a) X then 0 else w (U.gen a) * supN (c.del R₀ (U.gen a + 1)) (U.val a)) ≤ X.card * ∑ i ∈ Finset.range j, w i * er (xj c R₀ i) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  let N : U.ι → ℝ≥0∞ := fun a => w (U.gen a) * supN (c.del R₀ (U.gen a + 1)) (U.val a)
  calc ∑ a ∈ T, (if Disjoint (U.sup a) X then 0 else N a) ≤ ∑ a ∈ T, ∑ z ∈ X, (if z ∈ U.sup a then N a else 0) := Finset.sum_le_sum fun a _ => by
        split_ifs with h
        · exact zero_le _
        · obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.1 h
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) h2)
          rw [if_pos h1]
    _ = ∑ z ∈ X, ∑ a ∈ T, (if z ∈ U.sup a then N a else 0) := Finset.sum_comm
    _ ≤ ∑ z ∈ X, ∑ i ∈ Finset.range j, w i * er (xj c R₀ i) := Finset.sum_le_sum fun z _ => by
        rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range j) (g := U.gen) (fun a _ => Finset.mem_range.2 (hg a))]
        refine Finset.sum_le_sum fun i hi => ?_
        have e : ∑ a ∈ (T.filter fun a => z ∈ U.sup a).filter (fun a => U.gen a = i), N a = w i * ∑ a ∈ (T.filter fun a => z ∈ U.sup a).filter (fun a => U.gen a = i), supN (c.del R₀ (i + 1)) (U.val a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
          simp only [N]; rw [(Finset.mem_filter.1 ha).2]
        rw [e]
        refine mul_le_mul_left' (hU i (Finset.mem_range.1 hi) z _ fun a ha => ?_) _
        exact ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
/-- the real majorant of the functions that meet `X` -/
theorem maj (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ j U) (hg : ∀ a, U.gen a < j) (X : Finset M.Cell) (w : ℕ → ℝ) (w0 : ∀ i, 0 ≤ w i) :
    ∃ b : U.ι → ℝ, (∀ a, 0 ≤ b a) ∧ (∀ a, ¬ Disjoint (U.sup a) X → supN (c.del R₀ (U.gen a + 1)) (U.val a) ≠ ⊤ ∧
      b a = w (U.gen a) * (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal) ∧ Summable b ∧ ∑' a, b a ≤ X.card * ∑ i ∈ Finset.range j, w i * xj c R₀ i := by
  have fin1 : ∀ a, ¬ Disjoint (U.sup a) X → supN (c.del R₀ (U.gen a + 1)) (U.val a) ≠ ⊤ := fun a ha => by
    obtain ⟨z, h2, h3⟩ := Finset.not_disjoint_iff.1 ha
    have := hU (U.gen a) (hg a) z {a} (by intro b hb; rw [Finset.mem_singleton] at hb; subst hb; exact ⟨rfl, h2⟩)
    rw [Finset.sum_singleton] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  let N : U.ι → ℝ≥0∞ := fun a => if Disjoint (U.sup a) X then 0 else er (w (U.gen a)) * supN (c.del R₀ (U.gen a + 1)) (U.val a)
  have le := usum hU hg X fun i => er (w i)
  have e : (X.card : ℝ≥0∞) * ∑ i ∈ Finset.range j, er (w i) * er (xj c R₀ i) = er (X.card * ∑ i ∈ Finset.range j, w i * xj c R₀ i) := by
    rw [er, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (w0 i) (xj0 hc h1 i)]
    congr 1; exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (w0 i)).symm
  rw [e] at le
  have fin : ∑' a, N a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top le
  refine ⟨fun a => (N a).toReal, fun a => ENNReal.toReal_nonneg, fun a ha => ⟨fin1 a ha, ?_⟩, ENNReal.summable_toReal fin, ?_⟩
  · simp only [N]; rw [if_neg ha, ENNReal.toReal_mul, er, ENNReal.toReal_ofReal (w0 _)]
  · rw [← ENNReal.tsum_toReal_eq fun a => ENNReal.ne_top_of_tsum_ne_top fin a]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans (le_of_eq (ENNReal.toReal_ofReal ?_))
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (xj0 hc h1 i))
theorem toR {δ : ℝ} {f : M.Hist → ML M → Fld → ℂ} (h : supN δ f ≠ ⊤) {y : Fld} (hy : ‖y‖ ≤ δ) (w : M.Hist) (G : ML M) : ‖f w G y‖ ≤ (supN δ f).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (val_le hy w G)

variable (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) (hU : FH.C.C17 c R₀ j U) (hp : PotOkC agree c R₀ j U)
include hc h1 h2 hU hp
/-- size -/
theorem on_bd (X : Finset M.Cell) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M) : ‖U.on X y ω G‖ ≤ X.card := by
  obtain ⟨b, b0, b1, b2, b3⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun _ => 1) fun _ => zero_le_one
  have le : ∀ a, ‖(if Disjoint (U.sup a) X then 0 else U.val a ω G y)‖ ≤ b a := fun a => by
    split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      rw [h4, one_mul]; exact toR h3 (hy.trans (del_mon hc h1 (hp a).1)) _ _
  refine (tsum_of_norm_bounded b2.hasSum le).trans (b3.trans ?_)
  simp only [one_mul]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Sj_le hc h1 h2 j)
/-- **Schwarz lemma for potentials** -/
theorem on_lip (X : Finset M.Cell) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) (G : ML M) : ‖U.on X y ω G - U.on X 0 ω G‖ ≤ 2 / c.cs * ‖y‖ * X.card := by
  have cs0 := hc.s.1
  obtain ⟨b, b0, b1, b2, b3⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun i => 2 / c.cs * ‖y‖ * c.Rj R₀ i ^ 10) fun i => by have := Rj0 hc h1 i; positivity
  obtain ⟨b', b0', b1', b2', -⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun _ => 1) fun _ => zero_le_one
  have sm : ∀ y' : Fld, ‖y'‖ ≤ c.del R₀ j → Summable fun a => (if Disjoint (U.sup a) X then 0 else U.val a ω G y') := fun y' hy' => Summable.of_norm_bounded b2' fun a => by
    split_ifs with h
    · rw [norm_zero]; exact b0' a
    · obtain ⟨h3, h4⟩ := b1' a h
      rw [h4, one_mul]; exact toR h3 (hy'.trans (del_mon hc h1 (hp a).1)) _ _
  have s1 := sm y (hy.trans (del_mon hc h1 (Nat.le_succ j)))
  have s2 := sm 0 (by rw [norm_zero]; exact (del0 hc h1 j).le)
  unfold Pot.on
  rw [← s1.tsum_sub s2]
  have le : ∀ a, ‖(if Disjoint (U.sup a) X then 0 else U.val a ω G y) - (if Disjoint (U.sup a) X then 0 else U.val a ω G 0)‖ ≤ b a := fun a => by
    split_ifs with h
    · rw [sub_zero, norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      have dl := del0 hc h1 (U.gen a + 1)
      have := schwarz_ray dl ((hp a).2.2.2.1 ω G) (fun y' hy' => toR h3 hy'.le ω G) (hy.trans_lt (del_lt hc h1 (hp a).1))
      refine this.trans (le_of_eq ?_)
      rw [h4]; show _ / (c.cs / _) * _ = _
      have := Rj0 hc h1 (U.gen a); field_simp
  refine (tsum_of_norm_bounded b2.hasSum le).trans (b3.trans ?_)
  have e : ∑ i ∈ Finset.range j, 2 / c.cs * ‖y‖ * c.Rj R₀ i ^ 10 * xj c R₀ i = 2 / c.cs * ‖y‖ * ∑ i ∈ Finset.range j, xj c R₀ i * c.Rj R₀ i ^ 10 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, mul_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (Tj_le hc h1 h2 j)) (Nat.cast_nonneg _)
/-- holomorphic -/
theorem on_hol (X : Finset M.Cell) (ω : M.Hist) (G : ML M) : DifferentiableOn ℂ (fun y => U.on X y ω G) (Metric.ball 0 (c.del R₀ j)) := by
  obtain ⟨b, b0, b1, b2, b3⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun _ => 1) fun _ => zero_le_one
  refine hol_tsum (b := b) (fun a => ?_) (fun a y hy => ?_) b2
  · split_ifs with h
    · exact differentiableOn_const _
    · exact ((hp a).2.2.2.1 ω G).mono (Metric.ball_subset_ball (del_mon hc h1 (hp a).1))
  · split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3, h4⟩ := b1 a h
      rw [h4, one_mul]; exact toR h3 ((mem_ball_zero_iff.1 hy).le.trans (del_mon hc h1 (hp a).1)) _ _
omit hc h1 h2 hU
theorem on_real (X : Finset M.Cell) (ω : M.Hist) (G : ML M) (y : Fin 4 → ℝ) : (U.on X (fun i => (y i : ℂ)) ω G).im = 0 :=
  im_tsum _ fun a => by split_ifs <;> [rfl; exact (hp a).2.2.2.2.1 ω G y]
theorem on_reads {X X' : Finset M.Cell} (hs : ∀ a, ¬ Disjoint (U.sup a) X → U.sup a ⊆ X') (hm : ∀ {Y : Finset M.Cell} {p q : M.Hist × ML M}, Y ⊆ X' → Same M agree X' p q → Same M agree Y p q)
    {p q : M.Hist × ML M} (h : Same M agree X' p q) (y : Fld) : U.on X y p.1 p.2 = U.on X y q.1 q.2 :=
  tsum_congr fun a => by
    split_ifs with h'
    · rfl
    · exact (hp a).2.2.1 p q y (hm (hs a h') h)
end pot
/-- the value with marks, from the value without -/
theorem val_marks {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ R₀ : ℝ} {j : ℕ} {U : Pot M}
    (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hp : PotOkC agree c R₀ j U) (a : U.ι) (ω : M.Hist) (G : ML M) (y : Fld) : U.val a ω G y = if M.has (U.sup a) G then 0 else U.val a ω ∅ y := by
  split_ifs with h
  · exact (hp a).2.2.2.2.2.1 ω G y h
  · exact (hp a).2.2.1 (ω, G) (ω, ∅) y (same_empty hM h)
theorem meas_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι] {f : ι → α → ℂ} (h : ∀ i, Measurable (f i)) : Measurable fun a => ∑' i, f i a := by
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have m : Measurable fun p : α × ι => f p.2 p.1 := measurable_from_prod_countable_left fun i => h i
  have e : (fun a => ∑' i, f i a) = fun a => ∫ i, f i a ∂(Measure.count : Measure ι) := by
    funext a
    by_cases hs : Summable fun i => ‖f i a‖
    · rw [integral_countable' ((integrable_count_iff).2 hs)]
      exact tsum_congr fun i => by simp
    · rw [integral_undef (fun hi => hs ((integrable_count_iff).1 hi)), tsum_eq_zero_of_not_summable fun h' => hs (summable_norm_iff.2 h')]
  rw [e]
  exact (StronglyMeasurable.integral_prod_right (f := fun a i => f i a) m.stronglyMeasurable).measurable
/-- `U[X]` is jointly measurable in the history and the marks -/
theorem on_meas {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ R₀ : ℝ} {j : ℕ} {U : Pot M}
    (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hp : PotOkC agree c R₀ j U) (X : Finset M.Cell) (y : Fld) : Measurable fun p : M.Hist × ML M => U.on X y p.1 p.2 :=
  meas_tsum fun a => by
    by_cases h : Disjoint (U.sup a) X
    · simp only [if_pos h]; exact measurable_const
    · simp only [if_neg h]
      have e : (fun p : M.Hist × ML M => U.val a p.1 p.2 y) = fun p => if M.has (U.sup a) p.2 then 0 else U.val a p.1 ∅ y := funext fun p => val_marks hM hp a _ _ _
      rw [e]
      exact Measurable.ite (measurable_snd (hM.mx.has _)) measurable_const (((hp a).2.2.2.2.2.2 ∅ y).comp measurable_fst)
/-- with the cube as a parameter -/
theorem on_measQ {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ R₀ : ℝ} {j : ℕ} {U : Pot M}
    (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hp : PotOkC agree c R₀ j U) (y : Fld) : Measurable fun p : M.Cb × M.Hist × ML M => U.on (M.cells p.1) y p.2.1 p.2.2 := by
  letI : MeasurableSpace (Finset M.Cell) := ⊤
  haveI : MeasurableSingletonClass (Finset M.Cell) := ⟨fun _ => trivial⟩
  have mc : Measurable M.cells := by
    refine measurable_to_countable' fun X => ?_
    have : M.cells ⁻¹' {X} = ⋂ z, {Q | z ∈ M.cells Q ↔ z ∈ X} := by ext Q; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun z => ?_
    by_cases hz : z ∈ X
    · simpa [hz] using hM.ms.mcells z
    · have e : {Q | z ∈ M.cells Q ↔ z ∈ X} = {Q | z ∈ M.cells Q}ᶜ := by ext Q; simp [hz]
      rw [e]; exact (hM.ms.mcells z).compl
  have m : Measurable fun p : (M.Hist × ML M) × Finset M.Cell => U.on p.2 y p.1.1 p.1.2 := measurable_from_prod_countable_left fun X => on_meas hM hp X y
  exact m.comp (measurable_snd.prodMk (mc.comp measurable_fst))
end FH.R6
#print axioms FH.R6.on_lip
#print axioms FH.R6.on_hol
#print axioms FH.R6.on_measQ
