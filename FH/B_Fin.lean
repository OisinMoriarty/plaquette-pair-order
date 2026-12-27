/-
FH.B_Fin: elementary facts of Part B, proved: B.1(1), the arithmetic of B.2, B.9(2), B.10 ((B21), (B22), thresholds of depth), the
size facts of B.D7, the last inequality of (B24), the threshold of B.13, the tail bound of B.D5, B.15. 
-/
import FH.B_Stmt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory
open scoped ENNReal
namespace FH.B
open FH FH.Fin

/-! ## B.1(1) -/

theorem rnd_near (o : ℤ) (up : Bool) (y : ℝ) : |(rndR o up y : ℝ) - y| ≤ b₀ := by
  have hb : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
  unfold rndR
  cases up <;> simp only [if_true, Bool.false_eq_true, if_false]
  · have h1 := Int.floor_le ((y - o) / (b₀ : ℝ)); have h2 := Int.lt_floor_add_one ((y - o) / (b₀ : ℝ))
    rw [hb] at h1 h2
    have h3 : (y - o) / 256 * 256 = y - o := by ring
    push_cast; rw [hb, abs_le]; constructor <;> nlinarith
  · have h1 := Int.le_ceil ((y - o) / (b₀ : ℝ)); have h2 := Int.ceil_lt_add_one ((y - o) / (b₀ : ℝ))
    rw [hb] at h1 h2
    have h3 : (y - o) / 256 * 256 = y - o := by ring
    push_cast; rw [hb, abs_le]; constructor <;> nlinarith

theorem Lof_near (u : ℝ) (hu : 0 ≤ u) : |(Lof u : ℝ) - u| ≤ b₀ / 2 := by
  have hb : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
  unfold Lof
  have h0 : 0 ≤ u / (b₀ : ℝ) + 1 / 2 := by positivity
  have h1 := Nat.floor_le h0; have h2 := Nat.lt_floor_add_one (u / (b₀ : ℝ) + 1 / 2)
  rw [hb] at h1 h2
  have h3 : u / 256 * 256 = u := by ring
  push_cast; rw [hb, abs_le]; constructor <;> nlinarith

theorem B_1_1_holds : B_1_1 := by
  have hb : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
  have main : ∀ (ph : Phase) (x v : V3) (u : ℝ), 2 ^ 12 ≤ u → v ∈ shifts u →
      boxSet (cand ph x u v) ⊆ ball x (5 / 8 * u + 2 * b₀) ∧ ball x (3 / 8 * u - 2 * b₀) ⊆ boxSet (cand ph x u v) := by
    intro ph x v u hu hv
    have u0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hv
    have L := abs_le.1 (Lof_near u u0.le)
    have r1 := abs_le.1 (rnd_near ph.o.1 ph.up1 (x.1 + 1 / 2 + v.1 - Lof u / 2))
    have r2 := abs_le.1 (rnd_near ph.o.2 ph.up2 (x.2.1 + 1 / 2 + v.2.1 - Lof u / 2))
    rw [hb] at *
    constructor
    · rintro y ⟨h1, h2, h3, h4, h5, h6⟩
      simp only [cand, Box.t1, if_pos u0] at h1 h2 h3 h4 h5 h6
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
    · rintro y ⟨h1, h2, h3⟩
      rw [abs_le] at h1 h2 h3
      simp only [boxSet, cand, Box.t1, if_pos u0, Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨main, 10240, fun ph x v u r hr hu hur hv => ((main ph x v u hu hv).1).trans ?_⟩
  rintro y ⟨h1, h2, h3⟩
  rw [hb] at *
  exact ⟨h1.trans (by linarith), h2.trans (by linarith), h3.trans (by linarith)⟩

/-! ## B.2: the station identity and the count `C_* = 18` -/

/-- the balance at the station of a vertex (l. 662), `D = n^a - n` before and after -/
theorem B_2_station (na na' n n' ς : ℤ) :
    ((na' - na) - ς) + (na - n) - (na' - n') - ((n' - n) - ς) = 0 := by ring

/-- steps of a failed piece -/
theorem B_2_steps (u₁ u₂ : ℝ) : ((⌊u₂⌋ - ⌊u₁⌋ : ℤ) : ℝ) ≤ (u₂ - u₁) + 1 ∧ ((⌈u₂⌉ - ⌈u₁⌉ : ℤ) : ℝ) ≤ (u₂ - u₁) + 1 := by
  push_cast
  constructor
  · linarith [Int.floor_le u₂, Int.lt_floor_add_one u₁]
  · linarith [Int.ceil_lt_add_one u₂, Int.le_ceil u₁]

/-- **Count of B.2(1).** Vertices `i` of degree `d i ≥ 1`; `sp, fl, pc` = numbers of spokes, spatial edges, pieces that start there;
pieces `p` of rescaled length `ℓ p`, `st p` steps, each drawn with at most `6` edges; circles without a vertex have `st = ℓ`.
The bounds used are those of the text (`4d`, `2d`, `2d`). For a pin, `d ≥ 1` is needed ("degree at most two"). -/
theorem B_2_count {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] (d sp fl pc : ι → ℕ) (ℓ : κ → ℝ) (st e : κ → ℕ)
    (ℓ' : κ' → ℝ) (st' e' : κ' → ℕ) (Tf : ℝ)
    (h1 : ∀ i, sp i ≤ 4 * d i) (h2 : ∀ i, fl i ≤ 2 * d i) (h3 : ∀ i, pc i ≤ 2 * d i)
    (h4 : Fintype.card κ ≤ ∑ i, pc i) (h5 : ∀ p, (st p : ℝ) ≤ ℓ p + 1) (h6 : ∀ p, e p ≤ 6 * st p)
    (h7 : ∀ p, (st' p : ℝ) ≤ ℓ' p) (h8 : ∀ p, e' p ≤ 6 * st' p) (h9 : ∑ p, ℓ p + ∑ p, ℓ' p ≤ Tf) (h10 : 0 ≤ Tf) :
    ((∑ i, sp i + ∑ i, fl i + ∑ p, e p + ∑ p, e' p : ℕ) : ℝ) ≤ 18 * (((∑ i, d i : ℕ) : ℝ) + Tf) := by
  have a1 : (∑ i, sp i : ℕ) ≤ 4 * ∑ i, d i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h1 i
  have a2 : (∑ i, fl i : ℕ) ≤ 2 * ∑ i, d i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h2 i
  have a3 : Fintype.card κ ≤ 2 * ∑ i, d i := h4.trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h3 i)
  have a4 : ((∑ p, e p : ℕ) : ℝ) ≤ 6 * (∑ p, ℓ p + Fintype.card κ) := by
    push_cast
    calc ∑ p, (e p : ℝ) ≤ ∑ p, 6 * (ℓ p + 1) := Finset.sum_le_sum fun p _ => by
          have := h5 p; have h : (e p : ℝ) ≤ 6 * st p := by exact_mod_cast h6 p
          linarith
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
  have a5 : ((∑ p, e' p : ℕ) : ℝ) ≤ 6 * ∑ p, ℓ' p := by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => by
      have := h7 p; have h : (e' p : ℝ) ≤ 6 * st' p := by exact_mod_cast h8 p
      linarith
  have b1 : ((∑ i, sp i : ℕ) : ℝ) ≤ 4 * ((∑ i, d i : ℕ) : ℝ) := by exact_mod_cast a1
  have b2 : ((∑ i, fl i : ℕ) : ℝ) ≤ 2 * ((∑ i, d i : ℕ) : ℝ) := by exact_mod_cast a2
  have b3 : ((Fintype.card κ : ℕ) : ℝ) ≤ 2 * ((∑ i, d i : ℕ) : ℝ) := by exact_mod_cast a3
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  linarith

/-! ## B.9(2): radii of discarded flags -/

/-- reserved ball in `Q` and `16u ≤` half a side; `L ≤ s + b₀/2` -/
theorem B_9_case1 {s u : ℝ} (hs : 2 ^ 13 ≤ s) (h : 32 * u ≤ s + 128) : u ≤ s / 16 := by norm_num at hs; linarith
/-- read ball meets `Q⁺`: this is where the read radius `4u` matters -/
theorem B_9_case2 {s u r y : ℝ} (hs : 2 ^ 13 ≤ s) (hr : 0 ≤ r) (h1 : 16 * (u + r) ≤ y)
    (h2 : y ≤ 5 / 8 * s + 2 * 256 + 8 + 4 * u) : u ≤ 0.0521 * s + 44 ∧ u ≤ s / 16 := by
  norm_num at hs; constructor <;> linarith

/-! ## B.10: the two decompositions, for lists of trials of any finite sizes -/

/-- **(B21).** `adm j q`: trial `q` of list `j` is admitted; `F j` = "no trial of list `j` is admitted" for `j ≥ 1`. -/
theorem B21 (J : ℕ) (m : ℕ → ℕ) (adm : (j : ℕ) → Fin (m j) → Prop) [∀ j q, Decidable (adm j q)] (F : ℕ → Prop) [DecidablePred F]
    (hF : ∀ j, 1 ≤ j → (F j ↔ ∀ q, ¬ adm j q)) (h0 : F 0) :
    1 ≤ (if F J then 1 else 0) + ∑ j ∈ Finset.range J, ∑ q : Fin (m (j + 1)),
      (if adm (j + 1) q then 1 else 0) * if F j then 1 else 0 := by
  by_cases hJ : F J
  · rw [if_pos hJ]; omega
  -- the last `j < J` with `F j`
  have : ∃ j < J, F j ∧ ¬ F (j + 1) := by
    by_contra hc
    push_neg at hc
    have : ∀ j, j ≤ J → F j := by
      intro j; induction j with
      | zero => exact fun _ => h0
      | succ j ih => exact fun h => hc j (by omega) (ih (by omega))
    exact hJ (this J le_rfl)
  obtain ⟨j, hj, h1, h2⟩ := this
  rw [hF (j + 1) (by omega)] at h2
  push_neg at h2
  obtain ⟨q, hq⟩ := h2
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
  rw [if_pos hq, if_pos h1]

/-- **(B22)**, `J ≥ 1`. -/
theorem B22 (J : ℕ) (hJ : 1 ≤ J) (m : ℕ → ℕ) (adm : (j : ℕ) → Fin (m j) → Prop) [∀ j q, Decidable (adm j q)] (F : ℕ → Prop)
    [DecidablePred F] (hF : ∀ j, 1 ≤ j → (F j ↔ ∀ q, ¬ adm j q)) :
    1 ≤ (if F 1 then 1 else 0) + (∑ j ∈ Finset.Ico 1 J, ∑ q : Fin (m j), (if adm j q then 1 else 0) * if F (j + 1) then 1 else 0) +
      ∑ q : Fin (m J), if adm J q then 1 else 0 := by
  by_cases h1 : F 1
  · rw [if_pos h1]; omega
  have adm' : ∀ j, 1 ≤ j → ¬ F j → ∃ q, adm j q := fun j hj h => by
    rw [hF j hj] at h; push_neg at h; exact h
  by_cases hJ' : F J
  · have : ∃ j, 1 ≤ j ∧ j < J ∧ ¬ F j ∧ F (j + 1) := by
      by_contra hc
      push_neg at hc
      have : ∀ j, 1 ≤ j → j ≤ J → ¬ F j := by
        intro j hj; induction j, hj using Nat.le_induction with
        | base => exact fun _ => h1
        | succ j hj ih => exact fun h => hc j hj (by omega) (ih (by omega))
      exact this J hJ le_rfl hJ'
    obtain ⟨j, a, b, c, d⟩ := this
    obtain ⟨q, hq⟩ := adm' j a c
    have : 1 ≤ ∑ j ∈ Finset.Ico 1 J, ∑ q : Fin (m j), (if adm j q then 1 else 0) * if F (j + 1) then 1 else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨a, b⟩))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
      rw [if_pos hq, if_pos d]
    omega
  · obtain ⟨q, hq⟩ := adm' J hJ hJ'
    have : 1 ≤ ∑ q : Fin (m J), if adm J q then 1 else 0 :=
      le_trans (by rw [if_pos hq]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
    omega

/-- Step 1: a trial cube has `x` at depth at least `ds`; ratios of sides. `K ≥ 8/d`, `d < 1/10`. -/
theorem B_10_depth {d s : ℝ} (hd : d < 1 / 10) (hs : 2 ^ 12 ≤ s) : d * s ≤ 3 / 8 * s - 2 * 256 := by
  norm_num at hs; nlinarith
/-- Step 2: trial cubes about a point of depth `3dD` stay at depth `≥ 2.8 dD - c`, read balls of remaining flags at depth `< 3dD/2` -/
theorem B_10_noflag {d K D r : ℝ} (hd : 0 < d) (hD : 0 < D) (hK : 8 / d ≤ K) (hr : r ≤ D / K) :
    1.3 * D / K ≤ 1 / 5 * d * D ∧ d * D + 4 * r ≤ 3 / 2 * (d * D) := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h1 : 8 ≤ K * d := by rwa [div_le_iff₀ hd] at hK
  have h2 : D / K ≤ d * D / 8 := by
    rw [div_le_div_iff₀ hK0 (by norm_num)]; nlinarith [mul_pos hD hK0]
  constructor
  · rw [mul_div_assoc]; nlinarith [mul_pos hd hD]
  · linarith

/-! ## B.D7: sizes -/

theorem rpow_anti {s a b : ℝ} (hs : 1 ≤ s) (h : a ≤ b) : s ^ a ≤ s ^ b := Real.rpow_le_rpow_of_exponent_le hs h

/-- a screened side has `a_s = s^{-θ₁}` (l. 580) -/
theorem amp_screened {P : Params} (hP : ExpOk P) {H : ℝ≥0∞} {s : ℝ} (hs : 1 ≤ s) (h0 : H ≠ 0) (h : Screened P H s) :
    amp P H s = s ^ (-P.θ₁) := by
  have s0 : 0 < s := by linarith
  have hf : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h1 : H.toReal ≤ s ^ P.ξ₁ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h2 : 0 < H.toReal := ENNReal.toReal_pos h0 hf
  have h3 : s ^ (-P.θ₁) ≤ (H ^ (-P.p₁)).toReal := by
    rw [← ENNReal.toReal_rpow]
    have : (s ^ P.ξ₁) ^ (-P.p₁) = s ^ (-P.θ₁) := by
      rw [← Real.rpow_mul s0.le]; congr 1; unfold Params.ξ₁; have := hP.p0; field_simp
    rw [← this]
    exact Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith [hP.p0])
  unfold amp
  rw [min_eq_left h3, max_eq_right (rpow_anti hs (by linarith [hP.th.2]))]

/-- `s^{-γ} ≤ a_s ≤ 1` and `s^{β_*} ≤ T_s ≤ s³` (l. 580), for `s ≥ 1` -/
theorem T_range {P : Params} (hP : ExpOk P) (H : ℝ≥0∞) {s : ℝ} (hs : 1 ≤ s) :
    s ^ (-P.γ) ≤ amp P H s ∧ amp P H s ≤ 1 ∧ s ^ (3 - 2 * P.γ) ≤ TT P H s ∧ TT P H s ≤ s ^ 3 := by
  have s0 : 0 < s := by linarith
  have h1 : s ^ (-P.γ) ≤ amp P H s := le_max_left _ _
  have h2 : amp P H s ≤ 1 := max_le (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith [hP.g0]))
    ((min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith [hP.th.1])))
  have h3 : 0 ≤ s ^ (-P.γ) := by positivity
  refine ⟨h1, h2, ?_, ?_⟩
  · have : s ^ (3 - 2 * P.γ) = (s ^ (-P.γ)) ^ 2 * s ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul s0.le, ← Real.rpow_add s0]
      congr 1; push_cast; ring
    rw [this]; unfold TT
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h3 h1 2) (by positivity)
  · unfold TT
    have : amp P H s ^ 2 ≤ 1 := pow_le_one₀ (h3.trans h1) h2
    nlinarith [pow_pos s0 3]

/-- `a_s` does not increase with `s` -/
theorem amp_anti {P : Params} (hP : ExpOk P) (H : ℝ≥0∞) {s t : ℝ} (hs : 1 ≤ s) (h : s ≤ t) : amp P H t ≤ amp P H s := by
  have s0 : 0 < s := by linarith
  exact max_le_max (Real.rpow_le_rpow_of_nonpos s0 h (by linarith [hP.g0]))
    (min_le_min (Real.rpow_le_rpow_of_nonpos s0 h (by linarith [hP.th.1])) le_rfl)

/-- `s^{-δ} T_s ≥ s^{2+49σ}` (proof of (B20)) -/
theorem B_20_size {P : Params} (hP : ExpOk P) (H : ℝ≥0∞) {s : ℝ} (hs : 1 ≤ s) : s ^ (2 + 49 * P.σ) ≤ s ^ (-P.δ) * TT P H s := by
  have s0 : 0 < s := by linarith
  calc s ^ (2 + 49 * P.σ) ≤ s ^ (-P.δ + (3 - 2 * P.γ)) := rpow_anti hs (by unfold Params.δ; linarith [hP.be, hP.s0])
    _ = s ^ (-P.δ) * s ^ (3 - 2 * P.γ) := Real.rpow_add s0 _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (T_range hP H hs).2.2.1 (by positivity)

/-- `m_r ≤ r⁶ + 1` -/
theorem mTr_le {P : Params} (hP : ExpOk P) (H : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) : (mTr P H r : ℝ) ≤ r ^ 6 + 1 := by
  have h := T_range hP H hr
  have h0 : 0 ≤ TT P H r := le_trans (by positivity) h.2.2.1
  have h1 : TT P H r ^ 2 ≤ r ^ 6 := by
    calc TT P H r ^ 2 ≤ (r ^ 3) ^ 2 := pow_le_pow_left₀ h0 h.2.2.2 2
      _ = r ^ 6 := by ring
  unfold mTr
  linarith [Nat.ceil_lt_add_one (sq_nonneg (TT P H r))]

/-- the last inequality of (B24): the bracket is at most `C' s³` when `H_act ≤ s^{ξ₁}`; `C' = 7` for `ε₀, |b| ≤ 1` -/
theorem B_24_last {P : Params} (hP : ExpOk P) {s Ha β : ℝ} (hs : 1 ≤ s) (h : Ha ≤ s ^ P.ξ₁) (he : P.ε₀ ≤ 1) (hb : β ≤ 1) :
    shellCost P s Ha + (P.ε₀ + β) * s ^ 3 ≤ (5 + 1 / (3 * P.σ)) * s ^ 3 := by
  have s0 : 0 < s := by linarith
  have cube : ∀ x : ℝ, x ≤ 3 → s ^ x ≤ s ^ 3 := fun x hx => by
    rw [← Real.rpow_natCast s 3]; exact rpow_anti hs (by exact_mod_cast hx)
  have hσ := hP.s0
  have a1 : s ^ (2 + 3 * P.σ) * Ha ≤ s ^ 3 := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [← Real.rpow_add s0]; exact cube _ (by linarith [hP.xi])
  have a2 : s ^ (2 + 3 * P.σ) * s ^ (4 * P.σ) ≤ s ^ 3 := by
    rw [← Real.rpow_add s0]; exact cube _ (by linarith [hP.s7])
  have a3 : s ^ (2 + 3 * P.σ) * Real.log s ≤ 1 / (3 * P.σ) * s ^ 3 := by
    have : Real.log s ≤ s ^ (3 * P.σ) / (3 * P.σ) := Real.log_le_rpow_div s0.le (by positivity)
    calc _ ≤ s ^ (2 + 3 * P.σ) * (s ^ (3 * P.σ) / (3 * P.σ)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / (3 * P.σ) * s ^ (2 + 3 * P.σ + 3 * P.σ) := by rw [Real.rpow_add s0 (2 + 3 * P.σ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cube _ (by linarith [hP.s7])) (by positivity)
  have a4 : s ^ (2 + P.σ) ≤ s ^ 3 := cube _ (by linarith [hP.s7])
  have a5 : (P.ε₀ + β) * s ^ 3 ≤ 2 * s ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold shellCost
  have : s ^ (2 + 3 * P.σ) * (Ha + s ^ (4 * P.σ) + Real.log s) =
    s ^ (2 + 3 * P.σ) * Ha + s ^ (2 + 3 * P.σ) * s ^ (4 * P.σ) + s ^ (2 + 3 * P.σ) * Real.log s := by ring
  rw [this, add_mul]; linarith

/-- *Threshold* of B.13 (l. 919): `H ≤ c_* D^{ξ₁}` with `c_* = (4K²+8)^{-ξ₁}` gives (B25) for all `r ≥ D/(2K²)`. -/
theorem B_13_threshold {P : Params} (hP : ExpOk P) {K D r H : ℝ} (hK : 0 < K) (hD : 0 < D) (hr : D / (2 * K ^ 2) ≤ r)
    (h : H ≤ (4 * K ^ 2 + 8) ^ (-P.ξ₁) * D ^ P.ξ₁) : H ≤ r ^ P.ξ₁ := by
  have hx : 0 ≤ P.ξ₁ := div_nonneg hP.th.1.le hP.p0.le
  refine h.trans ?_
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) hD.le]
  refine Real.rpow_le_rpow (by positivity) ?_ hx
  refine le_trans ?_ hr
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hD.le (by positivity) (by nlinarith [sq_nonneg K])

/-- `R > (log(2+s))^M`, `Mν ≥ 4`, `s ≥ 1` give `R^ν ≥ (log(2+s))^4` (B.D5, *Tails*, and the end of C.6). -/
theorem tail_exp {s R M ν : ℝ} (hs : 1 ≤ s) (hν : 0 < ν) (hM : 4 ≤ M * ν) (hR : (Real.log (2 + s)) ^ M < R) :
    (Real.log (2 + s)) ^ (4 : ℕ) ≤ R ^ ν := by
  have h1 : 1 ≤ Real.log (2 + s) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h0 : 0 < Real.log (2 + s) := by linarith
  calc (Real.log (2 + s)) ^ (4 : ℕ) = (Real.log (2 + s)) ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    _ ≤ (Real.log (2 + s)) ^ (M * ν) := Real.rpow_le_rpow_of_exponent_le h1 hM
    _ = ((Real.log (2 + s)) ^ M) ^ ν := Real.rpow_mul h0.le _ _
    _ ≤ R ^ ν := Real.rpow_le_rpow (by positivity) hR.le hν.le

/-! ## Lemma B.15 (l. 940) -/

/-- half-open dyadic interval of length `2^{-m}` that contains `t` -/
def dyad (m : ℤ) (t : ℝ) : Set ℝ := Set.Ico (⌊t * 2 ^ m⌋ / 2 ^ m) ((⌊t * 2 ^ m⌋ + 1) / 2 ^ m)

theorem dyad_mem (m : ℤ) (t : ℝ) : t ∈ dyad m t := by
  have : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · rw [div_le_iff₀ this]; exact Int.floor_le _
  · rw [lt_div_iff₀ this]; exact Int.lt_floor_add_one _
theorem dyad_dist {m : ℤ} {t y : ℝ} (h : y ∈ dyad m t) : |y - t| < (2 ^ m)⁻¹ := by
  have h1 := dyad_mem m t
  have : ((⌊t * 2 ^ m⌋ : ℝ) + 1) / 2 ^ m = ⌊t * 2 ^ m⌋ / 2 ^ m + (2 ^ m)⁻¹ := by rw [add_div, one_div]
  unfold dyad at h h1; rw [this] at h h1
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, h1.1, h1.2]

/-- `m` is the choice of B.15 at bound `β = min(q',g₋,g₊)/100`: largest dyadic length at most `β` -/
def Largest (m : ℤ) (β : ℝ) : Prop := ((2 : ℝ) ^ m)⁻¹ ≤ β ∧ β < 2 * ((2 : ℝ) ^ m)⁻¹
/-- such a choice exists, and its length is at least `min(q',g₋,g₊)/200` (item 3) -/
theorem largest_exists {β : ℝ} (hβ : 0 < β) : ∃ m, Largest m β := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (y := (2 : ℝ)) hβ (by norm_num)
  refine ⟨-n, ?_, ?_⟩
  · rw [zpow_neg, inv_inv]; exact h1
  · rw [zpow_neg, inv_inv]; rwa [zpow_add_one₀ (by norm_num), mul_comm] at h2
theorem largest_lower {m : ℤ} {x : ℝ} (h : Largest m (x / 100)) : x / 200 ≤ ((2 : ℝ) ^ m)⁻¹ := by linarith [h.2]

/-- **B.15(1), (2)**: two neighbours `t < t'` with gap `g`. Any choice of new times keeps the order, the new gap is at least
`0.98 g`; with aperture `q ≤ q'/2`, `log⁺(q/g') ≤ log⁺(q'/g)`; a plane at distance `≥ q'` stays at distance `≥ q'/2`. -/
theorem B_15 {t t' q q' β β' : ℝ} {m m' : ℤ} (hg : t < t') (hq : 0 < q) (hq' : q ≤ q' / 2)
    (hm : Largest m β) (hm' : Largest m' β') (h1 : β ≤ (t' - t) / 100) (h2 : β' ≤ (t' - t) / 100)
    (h3 : β ≤ q' / 100) {y y' : ℝ} (hy : y ∈ dyad m t) (hy' : y' ∈ dyad m' t') :
    y < y' ∧ 0.98 * (t' - t) ≤ y' - y ∧ logp (q / (y' - y)) ≤ logp (q' / (t' - t)) ∧
    ∀ c, q' ≤ |t - c| → q' / 2 ≤ |y - c| := by
  have a := abs_lt.1 ((dyad_dist hy).trans_le (hm.1.trans h1))
  have b := abs_lt.1 ((dyad_dist hy').trans_le (hm'.1.trans h2))
  have c1 := (dyad_dist hy).trans_le (hm.1.trans h3)
  have g0 : 0 < t' - t := by linarith
  have k : 0.98 * (t' - t) ≤ y' - y := by linarith
  have k0 : 0 < y' - y := by linarith
  refine ⟨by linarith, k, ?_, fun c hc => ?_⟩
  · unfold logp
    refine max_le_max le_rfl (Real.log_le_log (by positivity) ?_)
    rw [div_le_div_iff₀ k0 g0]
    nlinarith
  · have := abs_sub_le t y c
    rw [abs_sub_comm t y] at this
    linarith

/-- B.15(1), disjointness of the intervals of neighbours -/
theorem B_15_disj {t t' β β' : ℝ} {m m' : ℤ} (hg : t < t') (hm : Largest m β) (hm' : Largest m' β')
    (h1 : β ≤ (t' - t) / 100) (h2 : β' ≤ (t' - t) / 100) : Disjoint (dyad m t) (dyad m' t') := by
  rw [Set.disjoint_left]
  intro y h h'
  have a := abs_lt.1 ((dyad_dist h).trans_le (hm.1.trans h1))
  have b := abs_lt.1 ((dyad_dist h').trans_le (hm'.1.trans h2))
  linarith

#print axioms B_1_1_holds
#print axioms B_2_count
#print axioms B21
#print axioms B22
#print axioms B_24_last
#print axioms B_15
end FH.B
