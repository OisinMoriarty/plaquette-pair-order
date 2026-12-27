/-
FH.R6_GZ: **`Γ_Z ≤ e^{-Λ|Z|}` and `B_0 ≤ 1` with an explicit order of the constants** (`GZ_exp`, `BLe_exp`): `ε ≤ c_D e^{-(6Λ+66κ)}/(1+m₀)`, where `c_D` depends on `D` only. FH.PC_Gam gives "`ε₀` after `Λ`"; in 0.5 `ε` is bounded by a number that is fixed before `R₀` and by `e^{-R₀}`,
while `λ₀(R₀)` grows with `R₀`, so the order needs this form (l. 58: "for `R₀` large this follows from `ε ≤ e^{-R₀}`, since `ν_t < 1`"). The proof is that of FH.PC_Gam with the threshold computed. No axioms, no `sorry`.
-/
import FH.PC_Gam
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm FH.AR FH.PC.A8
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PC
open FH.PB (sitL sitL_ap)
variable {D : Local} (hD : D.Good) (b : SBas D)
set_option maxHeartbeats 2000000 in
include hD in
/-- **`Γ_Z ≤ e^{-Λ|Z|}`**, the threshold of `ε` is exponential in `Λ` -/
theorem GZ_exp : ∃ c : ℝ, 0 < c ∧ ∀ κ Λ m₀ : ℝ, 0 ≤ κ → 0 ≤ Λ → 0 ≤ m₀ → ∀ ε, 0 < ε → ε ≤ c * Real.exp (-(6 * Λ + 66 * κ)) / (1 + m₀) → ∀ (P : Params), |P.τ * P.μ| ≤ m₀ → ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d →
    ∀ Z : Finset (Sl d × Fin J), Z.Nonempty → GZ b ε P hor d J κ Z ≤ ENNReal.ofReal (Real.exp (-(Λ * Z.card))) := by
  have t0 := hD.τpos; have as := aStar_pos hD
  have K1 : 1 ≤ KN D := by
    have := aN0 D; have := aA0 D; have : 0 ≤ D.aStar⁻¹ := (inv_pos.2 as).le
    have : 0 ≤ K2 D := by unfold K2; positivity
    have : 0 ≤ (1 + 2 * D.aStar⁻¹) * (8 * MM0 D ^ 2) := by positivity
    have : 0 ≤ 32 * D.aStar⁻¹ * aN D := by positivity
    unfold KN; linarith
  have g0 : 0 < D.g := by unfold Local.g; positivity
  set e₀ := Real.exp (32 * Real.log 2 + 2) with he₀
  have e₀p : 1 ≤ e₀ := Real.one_le_exp (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); linarith)
  set C1 := 16 * Real.log 2 + 2 with hC1
  have C1p : 0 < C1 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); rw [hC1]; linarith
  have KN0 : 0 < KN D := by linarith
  refine ⟨min 1 (min (D.g / (2 ^ 43 * e₀ ^ 2 * (2 * KN D))) (min (1 / (2 ^ 21 * e₀ * (2 * KN D))) (min (1 / (2 * D.τ * (2 ^ 20 * e₀ * (2 * KN D)) ^ 3)) (7 * (D.τ * D.g) / (16 * (C1 + 7)))))), by positivity, ?_⟩
  intro κ Λ m₀ hκ hΛ hm
  set L' := Λ + 16 * Real.log 2 + 1 with hL'
  have L0 : 0 ≤ L' := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); rw [hL']; linarith
  set ex := Real.exp (2 * (L' + 2 * κ) + κ * 18) with hex
  have ex0 : 0 < ex := Real.exp_pos _
  set K := 2 * KN D with hK
  have K0 : 1 ≤ K := by rw [hK]; linarith
  set Q := 2 ^ 20 * ex * K + 2 ^ 40 * ex ^ 2 * K with hQ
  set W := 2 ^ 20 * ex * K with hW
  have Q0 : 0 < Q := by positivity
  have W0 : 0 < W := by positivity
  set C := L' + 2 * κ + κ * 18 + 1 + 6 * m₀ with hC
  have C0 : 0 < C := by rw [hC]; positivity
  intro ε e0 he P hP hor d J _ _ hev hd Z hZ
  set E := Real.exp (2 * Λ + 22 * κ) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have exE : ex = E * e₀ := by rw [hex, hL', hE, he₀, ← Real.exp_add]; congr 1; ring
  have E3 : Real.exp (-(6 * Λ + 66 * κ)) = (E ^ 3)⁻¹ := by rw [hE, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have m1 : (0:ℝ) < 1 + m₀ := by linarith
  have CE : C ≤ (C1 + 7) * (1 + m₀) * E := by
    have a1 : Λ + 20 * κ ≤ E := by have := Real.add_one_le_exp (2 * Λ + 22 * κ); rw [hE]; linarith
    have a2 : C1 ≤ C1 * E := le_mul_of_one_le_right C1p.le E1
    have a3 : 6 * m₀ ≤ 6 * m₀ * E := le_mul_of_one_le_right (by positivity) E1
    have a4 : 0 ≤ C1 * m₀ * E := by positivity
    have a5 : 0 ≤ m₀ * E := by positivity
    have a6 : C = Λ + 20 * κ + C1 + 6 * m₀ := by rw [hC, hL', hC1]; ring
    rw [a6]; nlinarith
  have he : ε ≤ min 1 (min (D.g / (4 * Q)) (min (1 / (2 * W)) (min (1 / (2 * D.τ * W ^ 3)) (7 * (D.τ * D.g) / (16 * C))))) := by
    rw [E3] at he
    have red : ∀ x : ℝ, 0 < x → ∀ y : ℝ, x * (E ^ 3)⁻¹ / (1 + m₀) ≤ y → min 1 (min (D.g / (2 ^ 43 * e₀ ^ 2 * (2 * KN D))) (min (1 / (2 ^ 21 * e₀ * (2 * KN D))) (min (1 / (2 * D.τ * (2 ^ 20 * e₀ * (2 * KN D)) ^ 3)) (7 * (D.τ * D.g) / (16 * (C1 + 7)))))) ≤ x → ε ≤ y := fun x hx y hy hc => by
      refine he.trans (le_trans ?_ hy); gcongr
    have E31 : (E ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ E1)
    have dm : ∀ z : ℝ, 0 ≤ z → z / (1 + m₀) ≤ z := fun z hz => div_le_self hz (by linarith)
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    · refine red 1 one_pos _ ?_ (min_le_left _ _)
      rw [one_mul]; exact (dm _ (by positivity)).trans E31
    · refine red (D.g / (2 ^ 43 * e₀ ^ 2 * (2 * KN D))) (by positivity) _ ((dm _ (by positivity)).trans ?_) ((min_le_right _ _).trans (min_le_left _ _))
      have q1 : 4 * Q ≤ 2 ^ 43 * e₀ ^ 2 * (2 * KN D) * E ^ 3 := by
        rw [hQ, exE, hK]
        have b1 : E * e₀ ≤ E ^ 3 * e₀ ^ 2 := by
          have : E ≤ E ^ 3 := le_self_pow₀ E1 (by norm_num)
          have : e₀ ≤ e₀ ^ 2 := le_self_pow₀ e₀p (by norm_num)
          gcongr
        have b2 : (E * e₀) ^ 2 ≤ E ^ 3 * e₀ ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ E1 (by norm_num)) (by positivity)
        have b3 : 0 ≤ E ^ 3 * e₀ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right b1 KN0.le, mul_le_mul_of_nonneg_right b2 KN0.le, mul_nonneg b3 KN0.le]
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (E ^ 3)]
      exact div_le_div_of_nonneg_left g0.le (by positivity) q1
    · refine red (1 / (2 ^ 21 * e₀ * (2 * KN D))) (by positivity) _ ((dm _ (by positivity)).trans ?_) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have q1 : 2 * W ≤ 2 ^ 21 * e₀ * (2 * KN D) * E ^ 3 := by
        rw [hW, exE, hK]
        have : E ≤ E ^ 3 := le_self_pow₀ E1 (by norm_num)
        calc _ = 2 ^ 21 * e₀ * (2 * KN D) * E := by ring
          _ ≤ _ := by gcongr
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (E ^ 3)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) q1
    · refine red (1 / (2 * D.τ * (2 ^ 20 * e₀ * (2 * KN D)) ^ 3)) (by positivity) _ ((dm _ (by positivity)).trans ?_) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      rw [hW, exE, hK]; refine le_of_eq ?_; field_simp
    · refine red (7 * (D.τ * D.g) / (16 * (C1 + 7))) (by positivity) _ ?_ ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have q1 : 16 * C ≤ 16 * (C1 + 7) * (E ^ 3 * (1 + m₀)) := by
        have : E ≤ E ^ 3 := le_self_pow₀ E1 (by norm_num)
        calc _ ≤ 16 * ((C1 + 7) * (1 + m₀) * E) := by linarith
          _ ≤ 16 * ((C1 + 7) * (1 + m₀) * E ^ 3) := by gcongr
          _ = _ := by ring
      have e : 7 * (D.τ * D.g) / (16 * (C1 + 7)) * (E ^ 3)⁻¹ / (1 + m₀) = 7 * (D.τ * D.g) / (16 * (C1 + 7) * (E ^ 3 * (1 + m₀))) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) q1
  obtain ⟨h1, h⟩ := le_min_iff.1 he; obtain ⟨h2, h⟩ := le_min_iff.1 h; obtain ⟨h3, h⟩ := le_min_iff.1 h; obtain ⟨h4, h5⟩ := le_min_iff.1 h
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4 h5
  have ok : (FHG.tor d).Ok := by unfold FHG.Shape.Ok; rw [if_pos (show (FHG.tor d).per = true from rfl)]; exact ⟨hev, hev, hd, hd⟩
  have hG := gr_ok ok
  haveI : Nonempty (FHG.tor d).V := ⟨(⟨0, by show 0 < d; omega⟩, ⟨0, by show 0 < d; omega⟩)⟩
  have ep : ∀ n : ℕ, Real.exp (ysF * n) ≤ 2 ^ n := fun n => by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
    refine (show Real.exp ysF ≤ Real.exp (Real.log 2) from Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log (by norm_num))
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); unfold ysF; norm_num at this ⊢; linarith
  have sm : ∀ (n : ℕ) (I : Finset (Lt (FHG.tor d))), (∀ l ∈ I, l.deg = n) → ∀ B, ∑ l ∈ I, opN (l.mat D ε hor) ≤ B → 0 ≤ B →
      ∑ l ∈ I, (nc D ε hor d false l + nc D ε hor d true l) ≤ D.τ * 2 ^ n * B := fun n I hI B hB B0 => by
    have : ∑ l ∈ I, (nc D ε hor d false l + nc D ε hor d true l) = D.τ * Real.exp (ysF * n) * ∑ l ∈ I, opN (l.mat D ε hor) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl => by rw [nc_add, hI l hl]
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ep n) t0.le) hB (Finset.sum_nonneg fun _ _ => opN_nonneg _) (by positivity)
  have nm := fun x I h => mat_norms hD hG ε e0 hor x I h
  have E2 : 0 < ε ^ 2 := by positivity
  have gt0 : 0 < gtF D ε := by unfold gtF; positivity
  have main := gam_small (Y := Ysy b ε hor d) (M := J) (Z := Z) (hZ := hZ) (hM := Nat.pos_of_ne_zero (NeZero.ne J))
    (fun l => (X_facts (D := D) l).1) (fun l => (X_facts (D := D) l).2.1) (fun l => (X_facts (D := D) l).2.2)
    (by
      have : Fintype.card b.Λ = Fintype.card (Loc × Loc) := Fintype.card_congr b.cardE
      show Fintype.card b.Λ ≤ 2 ^ 16
      rw [this, Fintype.card_prod]; simp [Loc, LMode, ZMod.card])
    (by
      show (Finset.univ.filter fun l : b.Λ => b.succ l = true).card = 4
      have : (Finset.univ.filter fun l : b.Λ => b.succ l = true) = Finset.univ.image b.lab := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; unfold SBas.succ; rw [decide_eq_true_iff]
      rw [this, Finset.card_image_of_injective _ b.lab_inj]; rfl)
    (fun l hl β α h => by
      refine sand_of b (FHG.tor d) hD ε hor l hl (β := β) (α := α) fun k => ?_
      rcases h with h | h
      · apply h; show (if Lt.skew l then (0:ℂ) else _ * sit b (FHG.tor d) (Lt.mat D ε hor l) β α) = 0; rw [k, mul_zero, ite_self]
      · apply h; show (if Lt.skew l then _ * sit b (FHG.tor d) (Lt.mat D ε hor l) β α else (0:ℂ)) = 0; rw [k, mul_zero, ite_self])
    (μ := P.τ * P.μ) (κ := κ) (Cs := 18) (τ := 1) (gt := gtF D ε) (q := gtF D ε / 2) (cc := 1) (Λ := L') (B1 := D.τ * K / ε) (B2 := D.τ * (2 * K)) (B := fun n => D.τ * K ^ n * ε ^ n / ε ^ 2)
    hκ (by norm_num) one_pos (by positivity) zero_le_one L0 (nc_ople hD b ε hor d)
    (fun x I hx hI => (sm 1 I hI _ ((nm x I hx).1 hI) (by positivity)).trans_eq (by rw [hK]; ring))
    (fun x I hx hI => (sm 2 I hI _ ((nm x I hx).2.1 hI) (by positivity)).trans_eq (by rw [hK]; ring))
    (fun x n hn I hx hI => (sm n I hI _ ((nm x I hx).2.2 n hn hI) (by positivity)).trans_eq (by dsimp only; rw [hK, mul_pow]; ring))
    hex (by positivity) (by positivity)
    (by
      have a1 : 2 ^ 20 * ex * (D.τ * K / ε) + 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) ≤ D.τ * (2 * Q) / ε / 2 + D.τ * (2 * Q) / ε / 2 := by
        have z1 : 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) ≤ 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) / ε := le_div_self (by positivity) e0 h1
        have z2 : 2 ^ 20 * ex * (D.τ * K / ε) = D.τ * (2 ^ 20 * ex * K) / ε := by ring
        have z3 : 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) / ε = 2 * (D.τ * (2 ^ 40 * ex ^ 2 * K) / ε) := by ring
        have z4 : D.τ * (2 * Q) / ε / 2 = D.τ * (2 ^ 20 * ex * K) / ε + D.τ * (2 ^ 40 * ex ^ 2 * K) / ε := by rw [hQ]; ring
        have z5 : 0 ≤ D.τ * (2 ^ 20 * ex * K) / ε := by positivity
        rw [z2, z4]; linarith
      refine a1.trans ?_
      rw [add_halves]; unfold gtF
      rw [div_le_iff₀ e0]
      have : D.τ * D.g / ε ^ 2 / 2 * ε = D.τ * D.g / ε / 2 := by field_simp
      rw [this, le_div_iff₀ (by norm_num), le_div_iff₀ e0]
      nlinarith [mul_le_mul_of_nonneg_left h2 t0.le]) ?_ ?_
  · refine main.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
    rw [hL']; ring
  · -- the geometric series
    have r1 : W * ε ≤ 1 / 2 := by linarith
    have t : ∀ n : ℕ, 2 ^ (10 * (2 * (n + 3))) * ex ^ (n + 3) * (D.τ * K ^ (n + 3) * ε ^ (n + 3) / ε ^ 2) = D.τ * W ^ 3 * ε * (W * ε) ^ n := fun n => by
      rw [hW, show 10 * (2 * (n + 3)) = 20 * (n + 3) by ring, pow_mul]; field_simp; ring
    simp only [t]
    have hs : HasSum (fun n : ℕ => D.τ * W ^ 3 * ε * (W * ε) ^ n) (D.τ * W ^ 3 * ε * (1 - W * ε)⁻¹) := (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have i2 : (1 - W * ε)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc _ ≤ D.τ * W ^ 3 * ε * 2 := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ ≤ 1 := by linarith
  · -- the gap
    intro l hl
    have hl : b.succ l = false := hl
    have eg := en_gap b (FHG.tor d) hD l hl
    show _ ≤ (if b.succ l then 0 else D.τ * (b.en l / (D.aStar * ε ^ 2)) - 6 * ysF) - P.τ * P.μ * b.q l
    rw [if_neg (by simp [hl])]
    have g1 : gtF D ε ≤ D.τ * (b.en l / (D.aStar * ε ^ 2)) := by
      unfold gtF Local.g
      calc _ = D.τ * (0.018 / (D.aStar * ε ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    have q1 : P.τ * P.μ * b.q l ≤ 6 * m₀ := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      have := mul_le_mul hP (q_le b l) (abs_nonneg _) hm; linarith
    have g2 : 16 / 7 * C ≤ gtF D ε := by
      unfold gtF; rw [le_div_iff₀ E2]
      have : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_left e0.le h1) C0.le
      linarith
    unfold ysF; rw [div_one]
    have : C = L' + 2 * κ + κ * 18 + 1 + 6 * m₀ := hC
    linarith
/-! B -/
include hD in
theorem BLe_exp : ∃ cc : ℝ, 0 < cc ∧ ∀ (c : FH.C.Cst) (lam0 m₀ : ℝ), 0 ≤ c.κ → 0 ≤ lam0 → 0 ≤ m₀ → ∀ ε, 0 < ε → ε ≤ cc * Real.exp (-(6 * lam0 + 66 * c.κ)) / (1 + m₀) → ∀ (P : Params), |P.τ * P.μ| ≤ m₀ → ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d →
    ∀ g : ℝ, FH.C.BLe c (FH.PB.F0B b ε P hor d J c.κ g) lam0 1 := by
  obtain ⟨cc, h0, h⟩ := GZ_exp hD b
  refine ⟨cc * Real.exp (-(6 * Real.log 38)), by positivity, fun c lam0 m₀ hκ hl0 hm ε e0 he P hP hor d J _ _ hev hd g z T hT => ?_⟩
  classical
  have he : ε ≤ cc * Real.exp (-(6 * max 0 (lam0 + Real.log 38) + 66 * c.κ)) / (1 + m₀) := by
    rw [max_eq_right (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 38); linarith)]
    refine he.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 3; ring
  have hh := h c.κ (max 0 (lam0 + Real.log 38)) m₀ hκ (le_max_left _ _) hm ε e0 he P hP hor d J hev hd
  let Γ : Finset (Sl d × Fin J) → ℝ := fun Z => if Z.Nonempty then (GZ b ε P hor d J c.κ Z).toReal else 0
  have hΓ : ∀ Z, Γ Z ≤ Real.exp (-(max 0 (lam0 + Real.log 38) * Z.card)) := fun Z => by
    show (if _ then _ else _) ≤ _
    split_ifs with k
    · exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hh Z k)
    · exact (Real.exp_pos _).le
  have tr : ∑ a ∈ T, ((FH.PB.F0B b ε P hor d J c.κ g).lab a).book c.c₀ * Real.exp (lam0 * ((FH.PB.F0B b ε P hor d J c.κ g).lab a).m) = ∑ Z ∈ T.image Subtype.val, Γ Z * Real.exp (lam0 * Z.card) := by
    rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext e]
    refine Finset.sum_congr rfl fun a _ => ?_
    have b1 : ((FH.PB.F0B b ε P hor d J c.κ g).lab a).book c.c₀ = (GZ b ε P hor d J c.κ a.1).toReal := by
      have : ((FH.PB.F0B b ε P hor d J c.κ g).lab a).fsum = 0 := by unfold FH.C.Label.fsum; exact Finset.sum_of_isEmpty (ι := Empty) _
      unfold FH.C.Label.book; rw [this, mul_zero, neg_zero, Real.exp_zero, mul_one]; rfl
    rw [b1]; congr 1; exact (if_pos a.2.1).symm
  rw [tr]
  obtain ⟨p, o⟩ := z
  have mem : ∀ Z ∈ T.image Subtype.val, FH.A.Hist.CConn (cadj (nbS d) J true) Z ∧ (((p, o) : RC d J) ∈ SZr d J Z) := fun Z hZ => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hZ; exact ⟨a.2.2.1, hT a ha⟩
  refine FH.A.Hist.A_10_3 (cadj (nbS d) J true) (count_cells d J) Γ hΓ (le_max_right _ _) p (match o with | none => p | some k => nxt p k) _ fun Z hZ => ⟨(mem Z hZ).1, ?_⟩
  have m := (mem Z hZ).2
  unfold SZr at m; rw [Finset.mem_filter] at m
  cases o with
  | none => exact Or.inl m.2
  | some k => exact m.2
end FH.R6
#print axioms FH.R6.GZ_exp
#print axioms FH.R6.BLe_exp
