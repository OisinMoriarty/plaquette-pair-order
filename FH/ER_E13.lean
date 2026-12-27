/-
FH.ER_E13: Lemma E.13 (line 1608 of `../the working text.md`): everything except the bound in `H^{-1/2}` is proved outright.
* `level_bound`: `Σ_{𝒟_j} |ω(P)| ≤ (6·4^j)^{1/2}(A 2^{-(1+α)j})^{1/2} + A a 2^{(1-α)j}`;
* `tele`: the telescoping sum, for every additive family (no measure is needed);
* `E13_flux`: subsequence, additivity and (E14) with the SAME `A` for the limit. The second hypothesis of (E15), `2^{-j_D}|ω_D|(∂Q) → 0`, is
  not used here: it serves only the integrals `∫ φ dω_D`;
* `E13_est`: (E16) for measures on the disjoint union of the six half-open faces, with the absolute constant `C = 4`.
-/
import FH.ER_Tile
import FH.ER_E3
import FH.E_Use
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Geometry of the faces -/
theorem fpt_cont (a : Face) : Continuous (fpt a) := by
  refine continuous_pi fun i => ?_
  refine Fin.succAboveCases (α := fun i => Continuous fun p : P2 => fpt a p i) a.1 ?_ ?_ i
  · simp only [fpt, Fin.insertNth_apply_same]; exact continuous_const
  · intro k; simp only [fpt, Fin.insertNth_apply_succAbove]; exact continuous_apply k
theorem fpt_dist {j : ℕ} {P : Dy j} {p p' : P2} (h : p ∈ tile P) (h' : p' ∈ tile P) (a : Face) : nE (fpt a p - fpt a p') ≤ 2 * (2 ^ j)⁻¹ := by
  have h3 : (0:ℝ) < 2 ^ j := by positivity
  have h1 : sq (fpt a p - fpt a p') = ∑ k, (p k - p' k) ^ 2 := by
    unfold sq; rw [Fin.sum_univ_succAbove _ a.1]; simp [fpt]
  have h2 : ∀ k, (p k - p' k) ^ 2 ≤ ((2 ^ j)⁻¹) ^ 2 := fun k => by
    obtain ⟨u1, u2⟩ := h k; obtain ⟨v1, v2⟩ := h' k
    have e : (((P.2 k : ℕ) : ℝ) + 1) / 2 ^ j = ((P.2 k : ℕ) : ℝ) / 2 ^ j + (2 ^ j)⁻¹ := by field_simp
    rw [e] at u2 v2
    exact sq_le_sq' (by linarith) (by linarith)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [h1, Fin.sum_univ_two]
  have := h2 0; have := h2 1; have : 0 ≤ ((2 ^ j)⁻¹ : ℝ) ^ 2 := sq_nonneg _
  nlinarith
theorem Lip.nn {φ : V → ℝ} {L : ℝ} (h : Lip φ L) : 0 ≤ L := by
  have h1 := (abs_nonneg _).trans (h (Pi.single 0 1) 0)
  rw [sub_zero, nE_single, abs_one, mul_one] at h1; exact h1
theorem Lip.cont {φ : V → ℝ} {L : ℝ} (h : Lip φ L) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun x => L * nE (x - p)) (𝓝 p) (𝓝 0) := by
    have := (continuous_const.mul (nE_cont.comp (continuous_id.sub continuous_const)) : Continuous fun x => L * nE (x - p)).tendsto p
    simpa [nE_zero] using this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x => h x p) h1
theorem sq01_Icc : sq01 ⊆ Set.Icc (0 : P2) 1 := fun p hp => ⟨fun i => (hp i).1, fun i => (hp i).2.le⟩
theorem face_int {φ : V → ℝ} (h : Continuous φ) (μ : Measure P2) [IsFiniteMeasure μ] (a : Face) {S : Set P2} (hS : S ⊆ sq01) : IntegrableOn (fun p => φ (fpt a p)) S μ :=
  ((h.comp (fpt_cont a)).integrableOn_Icc (a := 0) (b := 1)).mono_set (hS.trans sq01_Icc)
/-- mean over a tile -/
def tme (φ : V → ℝ) {j : ℕ} (P : Dy j) : ℝ := 4 ^ j * tint φ P
theorem pairJ_eq (l : Flux) (j : ℕ) (φ : V → ℝ) : pairJ l j φ = ∑ P : Dy j, l j P * tme φ P := Finset.sum_congr rfl fun _ _ => by unfold tme; ring
theorem vol_real {j : ℕ} (P : Dy j) : volume.real (tile P) = ((4:ℝ) ^ j)⁻¹ := by
  rw [Measure.real, vol_tile]; exact ENNReal.toReal_ofReal (by positivity)
theorem vol_sq01 : volume sq01 = 1 := by
  rw [← tile_cover 0 (0, true), measure_iUnion (fun k k' h => tile_disj h) fun k => meas_tile _]; simp [vol_tile, er]
instance : IsFiniteMeasure (volume.restrict sq01) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, vol_sq01]; exact ENNReal.one_lt_top⟩
theorem face_int' {φ : V → ℝ} (h : Continuous φ) (a : Face) {S : Set P2} (hS : S ⊆ sq01) : IntegrableOn (fun p => φ (fpt a p)) S volume :=
  ((h.comp (fpt_cont a)).integrableOn_Icc (a := 0) (b := 1)).mono_set (hS.trans sq01_Icc)
/-- if `φ` is within `ε` of `c` on the tile, so is the mean -/
theorem tme_close {φ : V → ℝ} (h : Continuous φ) {j : ℕ} (P : Dy j) {c ε : ℝ} (hc : ∀ p ∈ tile P, |φ (fpt P.1 p) - c| ≤ ε) : |tme φ P - c| ≤ ε := by
  have hv : volume (tile P) < ⊤ := by rw [vol_tile]; exact ENNReal.ofReal_lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun p => φ (fpt P.1 p) - c) (C := ε) hv hc
  rw [integral_sub (face_int' h P.1 (tile_sub P)) (integrableOn_const hv.ne), setIntegral_const, vol_real, smul_eq_mul, Real.norm_eq_abs] at h1
  have h4 : (0:ℝ) < 4 ^ j := by positivity
  have e : tme φ P - c = 4 ^ j * ((∫ p in tile P, φ (fpt P.1 p)) - (4 ^ j)⁻¹ * c) := by unfold tme tint; field_simp
  rw [e, abs_mul, abs_of_pos h4]
  calc _ ≤ 4 ^ j * (ε * (4 ^ j)⁻¹) := by gcongr
    _ = ε := by field_simp
theorem tile_ne {j : ℕ} (P : Dy j) : (tile P).Nonempty := by
  refine ⟨fun i => ((P.2 i : ℕ) : ℝ) / 2 ^ j, fun i => ⟨le_rfl, ?_⟩⟩
  have : (0:ℝ) < 2 ^ j := by positivity
  exact div_lt_div_of_pos_right (by linarith) this
/-- oscillation of the means between a square and its parent -/
theorem tme_par {φ : V → ℝ} {L : ℝ} (h : Lip φ L) {j : ℕ} (P' : Dy (j + 1)) : |tme φ P' - tme φ (par P')| ≤ 4 * L * (2 ^ j)⁻¹ := by
  obtain ⟨p₀, hp₀⟩ := tile_ne P'
  have hL := h.nn
  have h1 : ∀ p ∈ tile (par P'), |φ (fpt P'.1 p) - φ (fpt P'.1 p₀)| ≤ 2 * L * (2 ^ j)⁻¹ := fun p hp => by
    refine (h _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (fpt_dist hp (mem_child hp₀) P'.1) hL
    linarith
  have h2 := tme_close h.cont P' fun p hp => h1 p (mem_child hp)
  have h3 := tme_close h.cont (par P') h1
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ## Telescoping -/
theorem pairJ_step {l : Flux} (hl : Additive l) (j : ℕ) (φ : V → ℝ) : pairJ l (j + 1) φ - pairJ l j φ = ∑ P' : Dy (j + 1), l (j + 1) P' * (tme φ P' - tme φ (par P')) := by
  classical
  have h1 : pairJ l j φ = ∑ P' : Dy (j + 1), l (j + 1) P' * tme φ (par P') := by
    rw [pairJ_eq]
    calc _ = ∑ P : Dy j, ∑ P' : Dy (j + 1), if par P' = P then l (j + 1) P' * tme φ (par P') else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hl j P, Finset.sum_mul]
          refine Finset.sum_congr rfl fun P' _ => ?_
          by_cases h : par P' = P
          · rw [if_pos h, if_pos h, h]
          · rw [if_neg h, if_neg h, zero_mul]
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P' _ => ?_
          rw [Finset.sum_ite_eq]; simp
  rw [h1, pairJ_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem pairJ_step_le {l : Flux} (hl : Additive l) (j : ℕ) {φ : V → ℝ} {L b : ℝ} (h : Lip φ L) (hb : ∑ P : Dy (j + 1), |l (j + 1) P| ≤ b) :
    |pairJ l (j + 1) φ - pairJ l j φ| ≤ 4 * L * (2 ^ j)⁻¹ * b := by
  rw [pairJ_step hl]
  have hL := h.nn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ P' : Dy (j + 1), |l (j + 1) P'| * (4 * L * (2 ^ j)⁻¹) := Finset.sum_le_sum fun P' _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (tme_par h P') (abs_nonneg _)
    _ = 4 * L * (2 ^ j)⁻¹ * ∑ P' : Dy (j + 1), |l (j + 1) P'| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-! ## The level bound from (E15) -/
theorem sq_sum_card {ι : Type} (s : Finset ι) (f : ι → ℝ) : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simpa using this
theorem card_Dy (j : ℕ) : (Fintype.card (Dy j) : ℝ) = 6 * 4 ^ j := by
  have h1 : Fintype.card Face = 6 := by decide
  have h2 : Fintype.card (Dy j) = 6 * (2 ^ j) ^ 2 := by
    rw [Fintype.card_prod, h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [h2]; push_cast; rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
/-- the minimum in (E15) -/
def mn (j : ℕ) (a x : ℝ) : ℝ := min (2 ^ j * x ^ 2) (((2:ℝ) ^ j)⁻¹ * |x| / a)
theorem mn_nn (j : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ mn j a x := le_min (by positivity) (by positivity)
theorem mn_abs (j : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) : |x| ≤ Real.sqrt ((2 ^ j)⁻¹ * mn j a x) + a * 2 ^ j * mn j a x := by
  have h0 := mn_nn j ha x
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  rcases min_choice (2 ^ j * x ^ 2) (((2:ℝ) ^ j)⁻¹ * |x| / a) with h | h
  · have : Real.sqrt ((2 ^ j)⁻¹ * mn j a x) = |x| := by
      unfold mn; rw [h, ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul, Real.sqrt_sq_eq_abs]
    rw [this]; have : 0 ≤ a * 2 ^ j * mn j a x := by positivity
    linarith
  · have : a * 2 ^ j * mn j a x = |x| := by unfold mn; rw [h]; field_simp
    rw [this]; linarith [Real.sqrt_nonneg ((2 ^ j)⁻¹ * mn j a x)]
theorem level_min {α a A : ℝ} (ha : 0 < a) {jD : ℕ} {l : Flux} (h : E15a α a A jD l) {j : ℕ} (hj : j ≤ jD) : ∑ P : Dy j, mn j a (l j P) ≤ A * 2 ^ (-(α * j)) := by
  have h1 := (Finset.single_le_sum (f := fun j : ℕ => (2:ℝ) ^ (α * j) * ∑ P : Dy j, mn j a (l j P))
    (fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => mn_nn j ha _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans h
  have h2 : (0:ℝ) < 2 ^ (α * j) := by positivity
  rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, le_div_iff₀ h2]; linarith
/-- `Σ_P |ω(P)|` at one level; stated for any numbers `A' ≥ Σ min` -/
theorem level_abs {a B : ℝ} (ha : 0 < a) {j : ℕ} {y : Dy j → ℝ} (h : ∑ P, mn j a (y P) ≤ B) : ∑ P, |y P| ≤ Real.sqrt (6 * 2 ^ j * B) + a * 2 ^ j * B := by
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  refine (Finset.sum_le_sum fun P _ => mn_abs j ha (y P)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  refine Real.le_sqrt_of_sq_le ?_
  refine (sq_sum_card _ _).trans ?_
  have e : ∀ P, Real.sqrt ((2 ^ j)⁻¹ * mn j a (y P)) ^ 2 = (2 ^ j)⁻¹ * mn j a (y P) := fun P => Real.sq_sqrt (mul_nonneg (by positivity) (mn_nn j ha _))
  simp only [e]
  rw [Finset.card_univ, card_Dy, ← Finset.mul_sum]
  have h4 : (4:ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  calc _ ≤ 6 * 4 ^ j * ((2 ^ j)⁻¹ * B) := by gcongr
    _ = _ := by rw [h4]; field_simp
/-- the two exponents: `2^{-j}·Σ|ω| ≤ 3 A^{1/2} 2^{-(1+α)j/2} + A a 2^{-αj}` -/
theorem level_bound {α a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) {j : ℕ} {y : Dy j → ℝ} (h : ∑ P, mn j a (y P) ≤ A * 2 ^ (-(α * j))) :
    ((2:ℝ) ^ j)⁻¹ * ∑ P, |y P| ≤ 3 * Real.sqrt A * 2 ^ (-((1 + α) * j / 2)) + A * a * 2 ^ (-(α * j)) := by
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  refine (mul_le_mul_of_nonneg_left (level_abs ha h) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq (by field_simp))
  have e1 : (2:ℝ) ^ (-(α * j)) * 2 ^ j = (2 ^ j * 2 ^ (-((1 + α) * j / 2))) ^ 2 := by
    rw [← Real.rpow_natCast 2 j, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
  have e2 : 6 * 2 ^ j * (A * (2:ℝ) ^ (-(α * j))) = 6 * A * (2 ^ j * 2 ^ (-((1 + α) * j / 2))) ^ 2 := by rw [← e1]; ring
  have h6 : Real.sqrt (6 * A) ≤ 3 * Real.sqrt A := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc _ = Real.sqrt (6 * A) * 2 ^ (-((1 + α) * j / 2)) := by field_simp
    _ ≤ _ := by gcongr
/-- geometric tail -/
theorem geom_Ico {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (m n : ℕ) : ∑ j ∈ Finset.Ico m n, r ^ (j + 1) ≤ r ^ m / (1 - r) := by
  have hr : 0 < 1 - r := by linarith
  rcases le_total n m with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity
  · have key : ∀ k, ∑ j ∈ Finset.Ico m (m + k), r ^ (j + 1) = (r ^ (m + 1) - r ^ (m + k + 1)) / (1 - r) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]; field_simp; ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [key]
    gcongr
    have h3 : r ^ (m + 1) ≤ r ^ m := pow_le_pow_of_le_one h0 h1.le (by omega)
    linarith [pow_nonneg h0 (m + k + 1)]
/-- `C_α` of (E16) -/
def Cal (α : ℝ) : ℝ := 24 / (1 - 2 ^ (-(α / 2)))
theorem Cal_pos {α : ℝ} (h : 0 < α) : 0 < Cal α := by
  have : (2:ℝ) ^ (-(α / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  unfold Cal; apply div_pos (by norm_num); linarith
/-- **Telescoping**: for an additive family with `Σ_{𝒟_j} min ≤ A 2^{-αj}` at the levels `≤ J` -/
theorem tele {α a A : ℝ} (hα : 0 < α) (ha : 0 < a) (hA : 0 ≤ A) {l : Flux} (hl : Additive l) {J₀ J : ℕ} (hJ : J₀ ≤ J)
    (h : ∀ j ≤ J, ∑ P, mn j a (l j P) ≤ A * 2 ^ (-(α * j))) {φ : V → ℝ} {L : ℝ} (hφ : Lip φ L) :
    |pairJ l J φ - pairJ l J₀ φ| ≤ Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * a * 2 ^ (-(α * J₀))) := by
  have hL := hφ.nn
  set r₁ : ℝ := 2 ^ (-((1 + α) / 2)) with hr₁
  set r₂ : ℝ := 2 ^ (-α) with hr₂
  set ρ : ℝ := 2 ^ (-(α / 2)) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1ρ : r₁ ≤ ρ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2ρ : r₂ ≤ ρ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hr10 : 0 < r₁ := by positivity
  have hr20 : 0 < r₂ := by positivity
  have p1 : ∀ j : ℕ, (2:ℝ) ^ (-((1 + α) * j / 2)) = r₁ ^ j := fun j => by rw [hr₁, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have p2 : ∀ j : ℕ, (2:ℝ) ^ (-(α * j)) = r₂ ^ j := fun j => by rw [hr₂, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have step : ∀ j ∈ Finset.Ico J₀ J, |pairJ l (j + 1) φ - pairJ l j φ| ≤ 8 * L * (3 * Real.sqrt A * r₁ ^ (j + 1) + A * a * r₂ ^ (j + 1)) := by
    intro j hj
    have hj' : j + 1 ≤ J := (Finset.mem_Ico.1 hj).2
    have h3 := level_bound ha hA (h (j + 1) hj')
    rw [p1, p2] at h3
    refine (pairJ_step_le hl j hφ le_rfl).trans ?_
    have e : 4 * L * (2 ^ j)⁻¹ * ∑ P : Dy (j + 1), |l (j + 1) P| = 8 * L * (((2:ℝ) ^ (j + 1))⁻¹ * ∑ P : Dy (j + 1), |l (j + 1) P|) := by
      generalize ∑ P : Dy (j + 1), |l (j + 1) P| = S
      rw [pow_succ]; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : |pairJ l J φ - pairJ l J₀ φ| ≤ ∑ j ∈ Finset.Ico J₀ J, |pairJ l (j + 1) φ - pairJ l j φ| := by
    have := dist_le_Ico_sum_dist (fun j => pairJ l j φ) hJ
    rw [dist_comm, Real.dist_eq] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [dist_comm, Real.dist_eq]
  refine h4.trans ((Finset.sum_le_sum step).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p1, p2]
  have g1 := (geom_Ico hr10.le (h1ρ.trans_lt hρ1) J₀ J).trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ r₁ ^ J₀) (by linarith : 0 < 1 - ρ) (by linarith))
  have g2 := (geom_Ico hr20.le (h2ρ.trans_lt hρ1) J₀ J).trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ r₂ ^ J₀) (by linarith : 0 < 1 - ρ) (by linarith))
  have h1 : 0 < 1 - ρ := by linarith
  calc _ ≤ 8 * L * (3 * Real.sqrt A * (r₁ ^ J₀ / (1 - ρ)) + A * a * (r₂ ^ J₀ / (1 - ρ))) := by gcongr
    _ = 1 / (1 - ρ) * L * (24 * (Real.sqrt A * r₁ ^ J₀) + 8 * (A * a * r₂ ^ J₀)) := by field_simp; ring
    _ ≤ 1 / (1 - ρ) * L * (24 * (Real.sqrt A * r₁ ^ J₀) + 24 * (A * a * r₂ ^ J₀)) := by gcongr; norm_num
    _ = _ := by unfold Cal; rw [← hρ]; field_simp

/-! ## Limits of additive families -/
theorem mn_tendsto (j : ℕ) {a x : ℕ → ℝ} {y : ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => mn j (a n) (x n)) atTop (𝓝 (2 ^ j * y ^ 2)) := by
  have h1 : Tendsto (fun n => 2 ^ j * x n ^ 2) atTop (𝓝 (2 ^ j * y ^ 2)) := (hx.pow 2).const_mul _
  by_cases hy : y = 0
  · subst hy
    rw [show (2:ℝ) ^ j * 0 ^ 2 = 0 by ring] at h1 ⊢
    exact squeeze_zero' (ha.mono fun n hn => mn_nn j hn _) (Eventually.of_forall fun n => min_le_left _ _) h1
  · refine h1.congr' ?_
    have h2 : Tendsto (fun n => ((2:ℝ) ^ j)⁻¹ * |x n| / a n) atTop atTop := by
      have h3 : Tendsto (fun n => ((2:ℝ) ^ j)⁻¹ * |x n|) atTop (𝓝 ((2 ^ j)⁻¹ * |y|)) := hx.abs.const_mul _
      have h4 : Tendsto (fun n => (a n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ha0, ha⟩)
      exact h3.pos_mul_atTop (by have := abs_pos.2 hy; positivity) h4
    have h5 := h1.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h5, h2.eventually_ge_atTop (2 ^ j * y ^ 2 + 1)] with n h6 h7
    unfold mn; rw [min_eq_left (h6.le.trans h7)]
/-- **E.13, limits of tile values** (first half of (E15) only) -/
theorem E13_flux {α A : ℝ} (hα : 0 < α) {a : ℕ → ℝ} {jD : ℕ → ℕ} {om : ℕ → Flux} (ha : ∀ᶠ n in atTop, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hj : Tendsto jD atTop atTop) (h15 : ∀ᶠ n in atTop, E15a α (a n) A (jD n) (om n)) (hadd : ∀ n, Additive (om n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ l : Flux, (∀ j P, Tendsto (fun n => om (s n) j P) atTop (𝓝 (l j P))) ∧ Additive l ∧ E14 α A l := by
  have hA : 0 ≤ A := by
    obtain ⟨n, h1, h2⟩ := (ha.and h15).exists
    exact (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => mn_nn j h1 _)).trans h2
  -- bounds
  have hbd : ∀ i : (Σ j, Dy j), ∃ R : ℝ, ∀ n, |om n i.1 i.2| ≤ R := by
    rintro ⟨j, P⟩
    have h1 : ∀ᶠ n in atTop, |om n j P| ≤ Real.sqrt (6 * 2 ^ j * (A * 2 ^ (-(α * j)))) + 1 * 2 ^ j * (A * 2 ^ (-(α * j))) := by
      filter_upwards [ha, h15, hj.eventually_ge_atTop j, ha0.eventually (gt_mem_nhds one_pos)] with n h1 h2 h3 h4
      refine (Finset.single_le_sum (f := fun P => |om n j P|) (fun _ _ => abs_nonneg _) (Finset.mem_univ P)).trans ?_
      refine (level_abs h1 (level_min h1 h2 h3)).trans ?_
      gcongr
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨(∑ n ∈ Finset.range N, |om n j P|) + (Real.sqrt (6 * 2 ^ j * (A * 2 ^ (-(α * j)))) + 1 * 2 ^ j * (A * 2 ^ (-(α * j)))), fun n => ?_⟩
    have h2 : 0 ≤ ∑ n ∈ Finset.range N, |om n j P| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ Real.sqrt (6 * 2 ^ j * (A * 2 ^ (-(α * j)))) + 1 * 2 ^ j * (A * 2 ^ (-(α * j))) := by positivity
    by_cases hn : n < N
    · have := Finset.single_le_sum (f := fun n => |om n j P|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn)
      simp only at this ⊢; linarith
    · have := hN n (not_lt.1 hn); simp only; linarith
  choose R hR using hbd
  have hc : IsCompact (Set.univ.pi fun i : (Σ j, Dy j) => Set.Icc (-R i) (R i)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨y, _, s, hs, ht⟩ := hc.tendsto_subseq (x := fun n (i : Σ j, Dy j) => om n i.1 i.2) fun n i _ => abs_le.1 (hR i n)
  have ht' : ∀ j P, Tendsto (fun n => om (s n) j P) atTop (𝓝 (y ⟨j, P⟩)) := fun j P => (tendsto_pi_nhds.1 ht) ⟨j, P⟩
  refine ⟨s, hs, fun j P => y ⟨j, P⟩, ht', fun j P => ?_, fun J => ?_⟩
  · refine tendsto_nhds_unique (ht' j P) ?_
    have h1 : Tendsto (fun n => ∑ P' : Dy (j + 1), if par P' = P then om (s n) (j + 1) P' else 0) atTop (𝓝 (∑ P' : Dy (j + 1), if par P' = P then y ⟨j + 1, P'⟩ else 0)) :=
      tendsto_finset_sum _ fun P' _ => by split_ifs; exacts [ht' _ _, tendsto_const_nhds]
    exact h1.congr fun n => (hadd (s n) j P).symm
  · have h1 : Tendsto (fun n => ∑ j ∈ Finset.range J, (2:ℝ) ^ (α * j) * ∑ P : Dy j, mn j (a (s n)) (om (s n) j P)) atTop
        (𝓝 (∑ j ∈ Finset.range J, (2:ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * y ⟨j, P⟩ ^ 2)) :=
      tendsto_finset_sum _ fun j _ => (tendsto_finset_sum _ fun P _ => mn_tendsto j (hs.tendsto_atTop.eventually ha) (ha0.comp hs.tendsto_atTop) (ht' j P)).const_mul _
    refine le_of_tendsto h1 ?_
    filter_upwards [hs.tendsto_atTop.eventually ha, hs.tendsto_atTop.eventually h15, (hj.comp hs.tendsto_atTop).eventually_ge_atTop J] with n h2 h3 h4
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ_of_le h4)) fun j _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => mn_nn j h2 _)) h3
/-- the levels of a limit system: (E14) is the case `a → 0` of (E15) -/
theorem E14_min {α A : ℝ} {l : Flux} (h : E14 α A l) {a : ℝ} (ha : 0 < a) (j : ℕ) : ∑ P, mn j a (l j P) ≤ A * 2 ^ (-(α * j)) := by
  have h1 := (Finset.single_le_sum (f := fun j : ℕ => (2:ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * l j P ^ 2)
    (fun j _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self j))).trans (h (j + 1))
  have h2 : (0:ℝ) < 2 ^ (α * j) := by positivity
  have h3 : ∑ P, mn j a (l j P) ≤ ∑ P : Dy j, 2 ^ j * l j P ^ 2 := Finset.sum_le_sum fun P _ => min_le_left _ _
  rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, le_div_iff₀ h2]
  have := mul_le_mul_of_nonneg_left h3 h2.le
  linarith
theorem E14_nn {α A : ℝ} {l : Flux} (h : E14 α A l) : 0 ≤ A := by simpa using h 0
/-- telescoping for a limit system -/
theorem tele14 {α A : ℝ} (hα : 0 < α) {l : Flux} (hl : Additive l) (h : E14 α A l) {J₀ J : ℕ} (hJ : J₀ ≤ J) {φ : V → ℝ} {L : ℝ} (hφ : Lip φ L) :
    |pairJ l J φ - pairJ l J₀ φ| ≤ Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2))) := by
  have h1 : ∀ a : ℝ, 0 < a → |pairJ l J φ - pairJ l J₀ φ| ≤ Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * a * 2 ^ (-(α * J₀))) := fun a ha =>
    tele hα ha (E14_nn h) hl hJ (fun j _ => E14_min h ha j) hφ
  have h2 : Tendsto (fun a : ℝ => Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * a * 2 ^ (-(α * J₀)))) (𝓝[>] 0)
      (𝓝 (Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * 0 * 2 ^ (-(α * J₀))))) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds; fun_prop
  have h3 := ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun a ha => h1 a ha)
  simpa using h3
theorem decay {x : ℝ} (hx : 0 < x) : Tendsto (fun J₀ : ℕ => (2:ℝ) ^ (-(x * J₀))) atTop (𝓝 0) := by
  have h1 : (2:ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).congr fun j => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
theorem decay' {α : ℝ} (hx : 0 < α) : Tendsto (fun J₀ : ℕ => (2:ℝ) ^ (-((1 + α) * J₀ / 2))) atTop (𝓝 0) :=
  (decay (show 0 < (1 + α) / 2 by linarith)).congr fun j => by congr 1; ring
/-- `lim_j ∫ g_j φ` exists for Lipschitz `φ` -/
theorem lim_exists {α A : ℝ} (hα : 0 < α) {l : Flux} (hl : Additive l) (h : E14 α A l) {φ : V → ℝ} {L : ℝ} (hφ : Lip φ L) : ∃ y, Tendsto (fun j => pairJ l j φ) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun J₀ => 2 * (Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2))))) ?_ ?_)
  · intro n m N hn hm
    have h1 := tele14 hα hl h hn hφ
    have h2 := tele14 hα hl h hm hφ
    rw [Real.dist_eq]
    have e : pairJ l n φ - pairJ l m φ = (pairJ l n φ - pairJ l N φ) - (pairJ l m φ - pairJ l N φ) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith
  · have := (((decay' hα).const_mul (Real.sqrt A)).const_mul (Cal α * L)).const_mul 2
    simpa using this

/-! ## (E16) for measures -/
theorem fl_add (w : FaceMeas) : Additive w.fl := by
  intro j P
  have f1 := w.fp P.1; have f2 := w.fn P.1
  unfold FaceMeas.fl
  have key : ∀ μ : Measure P2, IsFiniteMeasure μ → (μ (tile P)).toReal = ∑ P' : Dy (j + 1), if par P' = P then (μ (tile P')).toReal else 0 := by
    intro μ _
    rw [meas_children μ P, ENNReal.toReal_sum fun P' _ => by split_ifs; exacts [measure_ne_top _ _, ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun P' _ => by split_ifs <;> simp
  rw [key _ f1, key _ f2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P' _ => ?_
  by_cases h : par P' = P
  · have : P'.1 = P.1 := congrArg Prod.fst h
    simp only [if_pos h, this]
  · simp only [if_neg h, sub_zero]
theorem int_tiles (μ : Measure P2) [IsFiniteMeasure μ] (hs : μ sq01ᶜ = 0) {φ : V → ℝ} (h : Continuous φ) (j : ℕ) (a : Face) :
    ∫ p, φ (fpt a p) ∂μ = ∑ k, ∫ p in tile ((a, k) : Dy j), φ (fpt a p) ∂μ := by
  have h1 : μ.restrict sq01 = μ := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hs |>.mono fun x hx => not_not.1 hx)
  conv_lhs => rw [← h1, ← tile_cover j a]
  rw [integral_iUnion (fun k => meas_tile _) (fun k k' h => tile_disj h) (by rw [tile_cover]; exact face_int h μ a subset_rfl), tsum_fintype]
theorem int_tile_close (μ : Measure P2) [IsFiniteMeasure μ] {φ : V → ℝ} {L : ℝ} (h : Lip φ L) {j : ℕ} (P : Dy j) :
    |∫ p in tile P, φ (fpt P.1 p) ∂μ - (μ (tile P)).toReal * tme φ P| ≤ 4 * L * (2 ^ j)⁻¹ * (μ (tile P)).toReal := by
  have hL := h.nn
  have h0 : ∀ p ∈ tile P, |φ (fpt P.1 p) - tme φ P| ≤ 4 * L * (2 ^ j)⁻¹ := by
    intro p hp
    have h1 := tme_close h.cont P (c := φ (fpt P.1 p)) (ε := 2 * L * (2 ^ j)⁻¹) fun p' hp' => (h _ _).trans (by
      have := mul_le_mul_of_nonneg_left (fpt_dist hp' hp P.1) hL; linarith)
    rw [abs_sub_comm]; refine h1.trans ?_
    have : 0 ≤ L * (2 ^ j)⁻¹ := by positivity
    linarith
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun p => φ (fpt P.1 p) - tme φ P) (C := 4 * L * (2 ^ j)⁻¹) (measure_lt_top μ (tile P)) h0
  rw [integral_sub (face_int h.cont μ P.1 (tile_sub P)) (integrableOn_const (measure_ne_top _ _)), setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at h1
  exact h1
/-- **(E16)**, with `C_α = Cal α` and `C = 4` -/
theorem E13_est {α a A : ℝ} (hα : 0 < α) (ha : 0 < a) {jD : ℕ} {w : FaceMeas} (h : E15a α a A jD w.fl) {φ : V → ℝ} {L : ℝ} (hφ : Lip φ L) {J₀ : ℕ} (hJ : J₀ ≤ jD) :
    |w.int φ - pairJ w.fl J₀ φ| ≤ Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * a * 2 ^ (-(α * J₀))) + 4 * L * (((2:ℝ) ^ jD)⁻¹ * w.tv) := by
  have hA : 0 ≤ A := (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => mn_nn j ha _)).trans h
  have h1 := tele hα ha hA (fl_add w) hJ (fun j hj => level_min ha h hj) hφ
  have hL := hφ.nn
  have h2 : |w.int φ - pairJ w.fl jD φ| ≤ 4 * L * (((2:ℝ) ^ jD)⁻¹ * w.tv) := by
    have := w.fp; have := w.fn
    have e : w.int φ - pairJ w.fl jD φ = ∑ a, ∑ k, ((∫ p in tile ((a, k) : Dy jD), φ (fpt a p) ∂w.p a - (w.p a (tile ((a, k) : Dy jD))).toReal * tme φ ((a, k) : Dy jD)) -
        (∫ p in tile ((a, k) : Dy jD), φ (fpt a p) ∂w.n a - (w.n a (tile ((a, k) : Dy jD))).toReal * tme φ ((a, k) : Dy jD))) := by
      rw [pairJ_eq, Fintype.sum_prod_type, FaceMeas.int, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [int_tiles (w.p a) (w.sp a) hφ.cont jD a, int_tiles (w.n a) (w.sn a) hφ.cont jD a, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold FaceMeas.fl; ring
    rw [e]
    have tsum : ∀ (μ : Measure P2) [IsFiniteMeasure μ] (a : Face), μ sq01ᶜ = 0 → ∑ k, (μ (tile ((a, k) : Dy jD))).toReal = (μ Set.univ).toReal := by
      intro μ _ a hs
      rw [← ENNReal.toReal_sum fun k _ => measure_ne_top _ _, sum_tile, ← measure_add_measure_compl meas_sq01 (μ := μ), hs, add_zero]
    calc _ ≤ ∑ a, ∑ k, (4 * L * (2 ^ jD)⁻¹ * (w.p a (tile ((a, k) : Dy jD))).toReal + 4 * L * (2 ^ jD)⁻¹ * (w.n a (tile ((a, k) : Dy jD))).toReal) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          exact (abs_sub _ _).trans (add_le_add (int_tile_close (w.p a) hφ (a, k)) (int_tile_close (w.n a) hφ (a, k)))
      _ = 4 * L * (2 ^ jD)⁻¹ * w.tv := by
          unfold FaceMeas.tv; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tsum _ a (w.sp a), tsum _ a (w.sn a), mul_add]
      _ = _ := by ring
  have e : w.int φ - pairJ w.fl J₀ φ = (w.int φ - pairJ w.fl jD φ) + (pairJ w.fl jD φ - pairJ w.fl J₀ φ) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith
theorem pairJ_lim {om : ℕ → Flux} {l : Flux} (h : ∀ j P, Tendsto (fun n => om n j P) atTop (𝓝 (l j P))) (j : ℕ) (φ : V → ℝ) :
    Tendsto (fun n => pairJ (om n) j φ) atTop (𝓝 (pairJ l j φ)) :=
  tendsto_finset_sum _ fun P _ => ((h j P).mul_const _).mul_const _
/-- convergence of `∫ φ dω_D` along the subsequence -/
theorem E13_conv {α A : ℝ} (hα : 0 < α) {a : ℕ → ℝ} {jD : ℕ → ℕ} {w : ℕ → FaceMeas} (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) (hj : Tendsto jD atTop atTop)
    (h15 : ∀ n, E15a α (a n) A (jD n) (w n).fl) (htv : Tendsto (fun n => ((2:ℝ) ^ jD n)⁻¹ * (w n).tv) atTop (𝓝 0)) {l : Flux}
    (hlim : ∀ j P, Tendsto (fun n => (w n).fl j P) atTop (𝓝 (l j P))) (hl : Additive l) (h14 : E14 α A l) {φ : V → ℝ} {L y : ℝ} (hφ : Lip φ L)
    (hy : Tendsto (fun j => pairJ l j φ) atTop (𝓝 y)) : Tendsto (fun n => (w n).int φ) atTop (𝓝 y) := by
  have hL := hφ.nn; have hA := E14_nn h14; have hC := (Cal_pos hα).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `J₀`
  have t1 : Tendsto (fun J₀ : ℕ => Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * 1 * 2 ^ (-(α * J₀)))) atTop (𝓝 0) := by
    have := (((decay' hα).const_mul (Real.sqrt A)).add ((decay hα).const_mul (A * 1))).const_mul (Cal α * L)
    simp only [mul_zero, add_zero] at this; exact this
  obtain ⟨J₀, h1, h2⟩ := ((t1.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith))).and ((Metric.tendsto_nhds.1 hy) (ε / 4) (by linarith))).exists
  have h3 := (Metric.tendsto_nhds.1 (pairJ_lim hlim J₀ φ)) (ε / 4) (by linarith)
  have h4 : ∀ᶠ n in atTop, 4 * L * (((2:ℝ) ^ jD n)⁻¹ * (w n).tv) < ε / 4 := by
    have := htv.const_mul (4 * L); rw [mul_zero] at this; exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((h3.and h4).and (hj.eventually_ge_atTop J₀)).and (ha0.eventually (gt_mem_nhds one_pos)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := hN n hn
  have h9 := E13_est hα (ha n) (h15 n) hφ h7
  have h10 : Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * a n * 2 ^ (-(α * J₀))) ≤ Cal α * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * 1 * 2 ^ (-(α * J₀))) := by
    have := h8.le; gcongr
  rw [Real.dist_eq] at h2 h5 ⊢
  have e : (w n).int φ - y = ((w n).int φ - pairJ (w n).fl J₀ φ) + (pairJ (w n).fl J₀ φ - pairJ l J₀ φ) + (pairJ l J₀ φ - y) := by ring
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt ?_
  linarith
/-- `ℓ(1)`: `∫ g_j = m` at every level, and `|m| ≤ (6A)^{1/2}` -/
theorem tot_le {α A : ℝ} {l : Flux} (h : E14 α A l) : |tot l| ≤ Real.sqrt (6 * A) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h1 := h 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, pow_zero] at h1
  unfold tot
  refine (sq_sum_card _ _).trans ?_
  rw [Finset.card_univ, card_Dy, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)
theorem Lip_one : Lip one 0 := fun x y => by simp [one]
theorem tme_one {j : ℕ} (P : Dy j) : tme one P = 1 := by
  unfold tme tint one; rw [setIntegral_const, vol_real]; field_simp; simp
theorem pairJ_one {l : Flux} (hl : Additive l) (j : ℕ) : pairJ l j one = tot l := by
  induction j with
  | zero => rw [pairJ_eq]; simp [tme_one, tot]
  | succ j ih =>
    have := pairJ_step hl j one
    simp only [tme_one, sub_self, mul_zero, Finset.sum_const_zero] at this
    linarith
#print axioms E13_flux
#print axioms E13_est
#print axioms E13_conv
#print axioms tot_le
end FHE
