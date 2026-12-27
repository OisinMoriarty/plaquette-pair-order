/-
FH.DT_Outer. Sum the estimate for one fixed time and label list in FH.DT_In over all cut moves, their times, and the initial word. Overcount all torus labels, and use all of the cube of times. Neither the graph of a projection nor a measurable choice of a bad half-time is needed.
-/
import FH.DT_In
import FH.KQ_R13b
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal

/-- Upper bound on the number of admissible labels. Moves that wrap around the torus must be counted. -/
theorem mv_sum (m : ℕ) : ∑' e, HX.Sh.ind (Mv m e) ≤ er (528 * (m : ℝ) ^ 2) := by
  classical
  have mem : ∀ e, Mv m e → e ∈ BR.evs (bxS m (0,0)) := by
    rintro _ ⟨x, h, a, b, a', b', rfl, hx, -⟩
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x,h,a,b,a',b'), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, rfl⟩)
  rw [tsum_eq_sum (s := BR.evs (bxS m (0,0))) fun e h => ind_f fun he => h (mem e he)]
  refine (Finset.sum_le_sum (fun e _ => ind_le (Mv m e))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := BR.evs_card (bxS m (0,0))
  rw [card_bxS] at h
  exact_mod_cast h

theorem mv_sum_k (m k : ℕ) : ∑' e : Fin k → FreeEvent, HX.Sh.ind (∀ i, Mv m (e i)) ≤ er ((528 * (m : ℝ) ^ 2) ^ k) := by
  have eq : ∀ e : Fin k → FreeEvent, HX.Sh.ind (∀ i, Mv m (e i)) = ∏ i, HX.Sh.ind (Mv m (e i)) := fun e => by
    by_cases h : ∀ i, Mv m (e i)
    · simp only [ind_t h, ind_t (h _), Finset.prod_const_one]
    · rw [ind_f h]
      push_neg at h; obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_f hi)).symm
  rw [tsum_congr eq, BR.tsum_fin_prod (fun e => HX.Sh.ind (Mv m e)), ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left₀ (zero_le _) (mv_sum m) _

theorem volS {m : ℕ} (hm : 0 < m) (k : ℕ) : volume (Sx 0 (m : ℝ) k) ≤ er ((m : ℝ) ^ k) := by
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  refine (Sx_vol mr k).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sub_zero]
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)

theorem cardWW {m : ℕ} (hd : b₀ ∣ m) (hm : 0 < m) : Fintype.card (WW m) = 4 ^ (m ^ 2) := by
  unfold WW
  rw [Fintype.card_fun, Fintype.card_coe, cube_sites hd hm, card_bxS]
  rfl

/-- The charge of all labels, both words, dyadic scales, times, seam factors, and the geometric series over the number of cuts. -/
def charge (d τ E : ℝ) (k : ℕ) : ℝ :=
  d ^ 2 * Real.log 16 + k * Real.log (528 * d ^ 3 * (⌊2 * E⌋₊ + 1 : ℝ) * τ) + Real.log 2

/-- The contribution of a fixed number of cut moves, still summing over the labels and times. -/
def Zk (m : ℕ) (p : Site) (G : Multiset Ev → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∑' e : Fin k → FreeEvent, ∫⁻ s in Sx 0 (m : ℝ) k, HX.Sh.ind (∀ i, Crs m p (e i)) *
    J 0 (m : ℝ) fun M => HX.Sh.ind (∀ z ∈ M, ¬ Crs m p z.2) * G (ms s e + M)

theorem sumk {m : ℕ} (hd : b₀ ∣ m) (hm : 0 < m) {P : Params} {Ψ : ℕ → History → ℝ}
    (hΨ : MeasT Ψ m) {E : THist → Prop} (he : EvMeas E) (p : Site) :
    ZperF P Ψ m 0 (FH.ind E) = ∑ w : WW m, ∑' k : ℕ, Zk m p (up (Wg P Ψ m E w)) k := by
  classical
  rw [zperF_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  have sx : ∀ n : ℕ, simplex (cubeBox (m / b₀)) n = Sx 0 (m : ℝ) n := fun n => by
    unfold simplex Sx
    rw [(cube_len hd hm).1, (cube_len hd hm).2]
  have mg : MM (up (Wg P Ψ m E w)) := up_meas _ fun n ev =>
    (wT_meas hΨ 0 _ ev).mul (Measurable.ite (he _ _ _) measurable_const measurable_const)
  simp only [sx]
  refine Eq.trans (J_up (a := 0) (b := (m : ℝ)) (Wg P Ψ m E w)).symm ?_
  exact shuffleT mg _ _ (p := fun _ e => Crs m p e) (fun e => MeasurableSet.const _)

theorem sumk_bd {m k : ℕ} (hm : 0 < m) {p : Site} {G : Multiset Ev → ℝ≥0∞} (y : ℝ) (c : Prop) (Z : ℝ≥0∞)
    (h : ∀ (s : Fin k → ℝ) (e : Fin k → FreeEvent), s ∈ Sx 0 (m : ℝ) k → (∀ i, s i ≠ y) → (∀ i, Crs m p (e i)) →
      J 0 (m : ℝ) (fun M => HX.Sh.ind (∀ z ∈ M, ¬ Crs m p z.2) * G (ms s e + M)) ≤ HX.Sh.ind (c ∧ ∀ i, Mv m (e i)) * Z) :
    Zk m p G k ≤ HX.Sh.ind c * (er ((528 * (m : ℝ) ^ 2) ^ k) * Z * er ((m : ℝ) ^ k)) := by
  have b : ∀ e : Fin k → FreeEvent, (∫⁻ s in Sx 0 (m : ℝ) k, HX.Sh.ind (∀ i, Crs m p (e i)) *
    J 0 (m : ℝ) fun M => HX.Sh.ind (∀ z ∈ M, ¬ Crs m p z.2) * G (ms s e + M)) ≤
      HX.Sh.ind c * (HX.Sh.ind (∀ i, Mv m (e i)) * Z * er ((m : ℝ) ^ k)) := fun e => by
    refine le_trans (b := ∫⁻ _s in Sx 0 (m : ℝ) k, HX.Sh.ind (c ∧ ∀ i, Mv m (e i)) * Z) ?_ ?_
    · refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' (Set.countable_singleton y)).mono fun s h1 hs => ?_))
      by_cases cr : ∀ i, Crs m p (e i)
      · rw [ind_t cr, one_mul]
        exact h s e hs h1 cr
      · rw [ind_f cr, zero_mul]; exact zero_le _
    · rw [setLIntegral_const, ind_and, mul_assoc (HX.Sh.ind c), mul_assoc (HX.Sh.ind c)]
      exact mul_le_mul_left' (mul_le_mul_left' (volS hm k) _) _
  refine (ENNReal.tsum_le_tsum b).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  exact mul_le_mul_left' (mul_le_mul_right' (mul_le_mul_right' (mv_sum_k m k) _) _) _


set_option maxHeartbeats 640000 in
theorem charge_one {m k : ℕ} (hd : b₀ ∣ m) (hm : 0 < m) {τ E K x Y : ℝ} (hτ : 0 < τ) (b : charge m τ E k + K ≤ Y) :
    (Fintype.card (WW m) : ℝ≥0∞) *
       (er ((528 * (m : ℝ) ^ 2) ^ k) *
         (Fintype.card (WW m × (Fin k → Fin (⌊2 * E⌋₊ + 1))) * er ((τ / 2) ^ k * Real.exp K * Real.exp x)) * er ((m : ℝ) ^ k)) ≤
       er (Real.exp (Y + x) / 2 * (1 / 2) ^ k) := by
  rw [Fintype.card_prod, cardWW hd hm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (add_le_add_right b x)) (by norm_num)) (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity))
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : (0 : ℝ) < 528 * (m : ℝ) ^ 3 * (⌊2 * E⌋₊ + 1 : ℝ) * τ := by positivity
  unfold charge
  push_cast
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 16), Real.exp_log hL, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [show (16 : ℝ) = 4 * 4 by norm_num]
  simp only [mul_pow, div_pow, Nat.cast_pow]
  ring

theorem outer_aux {m : ℕ} (hd : b₀ ∣ m) (hm : 0 < m) {τ σ E K x Y : ℝ} (hτ : 0 < τ)
    (b : ∀ k : ℕ, (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * σ) → charge m τ E k + K ≤ Y)
    {F : WW m → ℕ → ℝ≥0∞}
    (h : ∀ w k, F w k ≤ HX.Sh.ind ((2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * σ)) *
         (er ((528 * (m : ℝ) ^ 2) ^ k) *
           (Fintype.card (WW m × (Fin k → Fin (⌊2 * E⌋₊ + 1))) * er ((τ / 2) ^ k * Real.exp K * Real.exp x)) * er ((m : ℝ) ^ k))) :
    ∑ w : WW m, ∑' k, F w k ≤ er (Real.exp (Y + x)) := by
  classical
  rw [← Summable.tsum_finsetSum fun w _ => ENNReal.summable]
  have hh : ∀ k, ∑ w, F w k ≤ er (Real.exp (Y + x) / 2 * (1 / 2) ^ k) := fun k => by
    refine (Finset.sum_le_sum fun w _ => h w k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases v : (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * σ)
    · rw [ind_t v, one_mul]
      exact charge_one hd hm hτ (b k v)
    · rw [ind_f v, zero_mul, mul_zero]; exact zero_le _
  refine (ENNReal.tsum_le_tsum hh).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  congr 1; ring

section
variable {S : State} {Ψ : ℕ → History → ℝ} {m : ℕ} (hm : 0 < m) (hd : b₀ ∣ m) {y : Site × ℝ} {cp C' M₀ CH a ε K₁ K₂ x Y : ℝ} {u : V3_D}
include hd in
/-- If every record fails, the good histories at the specified placement have total mass at most the threshold times the counting loss. -/
theorem outer (ok : PotOk S.P S.Φ) (me : DR.MeasOk S.Φ) (mp : MeasT Ψ m) (a0 : a ≠ 0) (ε0 : 0 ≤ ε) (y0 : 0 ≤ y.2) (y1 : y.2 < m) (N : Num S m a ε K₂)
    (hΨ : ∀ h, RegT m y h → Ψ m ⟨h.1, h.timed m⟩ ≤ PhiDel S.Φ (cutBox m hm y) (boxH m y h) + K₁)
    (b : ∀ k : ℕ, (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) → charge m S.P.τ (ε * (a ^ 2 * (m : ℝ) ^ 3)) k + (K₁ + K₂) ≤ Y)
    (hx : x = S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3))
    (NR : ∀ (v : V3_D) (r : CellRec), r.y = y → (cp * M₀ / 2 ≤ dot3_D u v ∧ Real.sqrt (V3_D.sq v) ≤ C' * M₀) → ¬ CellRecOk S CH a ε m hm v r) :
    ZperF S.P Ψ m 0 (FH.ind (GoodT S.P cp C' M₀ CH a m hm u y)) ≤ er (Real.exp (Y + x)) := by
  classical
  rw [sumk hd hm mp (goodEv hm u y) y.1]
  refine outer_aux hd hm S.P.hτ b fun w k => sumk_bd hm y.2 _ _ ?_
  exact fun s e hs hsy c1 => inner hm hd ok me a0 ε0 y0 y1 N hΨ hx NR w hs hsy c1

include hd in
/-- **D.11 at one placement** under the explicit finite-size estimates and the comparison of potentials. -/
theorem one (ok : PotOk S.P S.Φ) (me : DR.MeasOk S.Φ) (mp : MeasT Ψ m) (a0 : 0 < a) (ε0 : 0 < ε) (y0 : 0 ≤ y.2) (y1 : y.2 < m) (N : Num S m a ε K₂)
    (hΨ : ∀ h, RegT m y h → Ψ m ⟨h.1, h.timed m⟩ ≤ PhiDel S.Φ (cutBox m hm y) (boxH m y h) + K₁)
    (b : ∀ k : ℕ, (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) → charge m S.P.τ (ε * (a ^ 2 * (m : ℝ) ^ 3)) k + (K₁ + K₂) ≤ ε / 2 * (a ^ 2 * (m : ℝ) ^ 3))
    (hl : lower (S.P.p * (m : ℝ) ^ 3 - CH * (a ^ 2 * (m : ℝ) ^ 3)) (ZperF S.P Ψ m 0 (FH.ind (GoodT S.P cp C' M₀ CH a m hm u y)))) :
    ∃ v r, r.y = y ∧ (cp * M₀ / 2 ≤ dot3_D u v ∧ Real.sqrt (V3_D.sq v) ≤ C' * M₀) ∧ CellRecOk S CH a ε m hm v r := by
  by_contra hn
  push_neg at hn
  have bnd := (low_iff.1 hl).trans (outer hm hd ok me mp a0.ne' ε0.le y0 y1 N hΨ b rfl hn)
  have lr := Real.exp_le_exp.1 ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 bnd)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : 0 < ε * (a ^ 2 * (m : ℝ) ^ 3) := by positivity
  linarith
end
end FH.DT
#print axioms FH.DT.one

