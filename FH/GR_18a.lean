/-
FH.GR_18a: tools for G.18-G.20: sides `D_j`, asymptotics, EReal forms of (G36), convergence of convex functions that converge at the rational points.
No axioms, no `sorry`.
-/
import FH.GR_Grid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-! ## the sides `D_j` -/
def DN (j : ℕ) (R : ℝ) : ℕ := b₀ * ⌊R / 2 ^ j / b₀⌋₊
theorem Dj_eq (j : ℕ) (R : ℝ) : Dj j R = DN j R := by unfold Dj DN; push_cast; rfl
theorem DN_dvd (j : ℕ) (R : ℝ) : b₀ ∣ DN j R := dvd_mul_right _ _
theorem DN_even (j : ℕ) (R : ℝ) : Even (DN j R) := by unfold DN b₀; exact ⟨128 * ⌊R / 2 ^ j / (256 : ℕ)⌋₊, by ring⟩
theorem DN_le {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : (DN j R : ℝ) ≤ R / 2 ^ j := by
  unfold DN; push_cast
  have : (⌊R / 2 ^ j / b₀⌋₊ : ℝ) ≤ R / 2 ^ j / b₀ := Nat.floor_le (by positivity)
  have b : (0 : ℝ) < b₀ := by norm_num [b₀]
  rw [le_div_iff₀ b] at this; linarith
theorem DN_ge {R : ℝ} (j : ℕ) : R / 2 ^ j - 256 ≤ (DN j R : ℝ) := by
  unfold DN; push_cast
  have := Nat.lt_floor_add_one (R / 2 ^ j / b₀)
  have b : (0 : ℝ) < b₀ := by norm_num [b₀]
  rw [div_lt_iff₀ b] at this
  have e : (b₀ : ℝ) = 256 := by norm_num [b₀]
  rw [e] at this ⊢; linarith
theorem DN_leR {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : (DN j R : ℝ) ≤ R := (DN_le hR j).trans (div_le_self hR (one_le_pow₀ (by norm_num)))
theorem DN_half {R : ℝ} (hR : 0 ≤ R) {j : ℕ} (hj : 1 ≤ j) : (DN j R : ℝ) ≤ R / 2 := by
  refine (DN_le hR j).trans (div_le_div_of_nonneg_left hR two_pos ?_)
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hj
theorem DN_low (j : ℕ) : ∀ᶠ R : ℝ in atTop, R / 2 ^ (j + 1) ≤ (DN j R : ℝ) := by
  filter_upwards [eventually_ge_atTop (256 * 2 ^ (j + 1))] with R h
  refine le_trans ?_ (DN_ge j)
  have e : R / 2 ^ j = 2 * (R / 2 ^ (j + 1)) := by rw [pow_succ]; field_simp
  have : 256 ≤ R / 2 ^ (j + 1) := by rw [le_div_iff₀ (by positivity)]; exact h
  rw [e]; linarith
theorem DN_two {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 2 * DN (j + 1) R ≤ DN j R ∧ DN j R ≤ 2 * DN (j + 1) R + 256 := by
  set x := R / 2 ^ (j + 1) / b₀ with hx
  have x0 : 0 ≤ x := by positivity
  have e : R / 2 ^ j / b₀ = 2 * x := by rw [hx, pow_succ]; field_simp
  unfold DN; rw [e, ← hx]
  have a : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le x0])
  have b : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith [Nat.lt_floor_add_one x])
  simp only [b₀]; omega

/-! ## asymptotics: `R^{2+σ} = o(a²R³)` -/
theorem dom0 (hF : F.Ok) (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ R : ℝ in atTop, K * R ^ (2 + F.σ) ≤ b * ((R ^ (-F.γ)) ^ 2 * R ^ 3) := by
  have g := hF.x.g11
  have g1 : 50 * F.σ < 1 - 2 * F.γ := g.2.1
  have s0 : 0 < F.σ := g.1
  filter_upwards [(tendsto_rpow_atTop (show 0 < 1 - 2 * F.γ - F.σ by linarith)).eventually_ge_atTop (K / b), eventually_gt_atTop 0] with R h1 h2
  rw [div_le_iff₀ hb] at h1
  have e : (R ^ (-F.γ)) ^ 2 * R ^ 3 = R ^ (1 - 2 * F.γ - F.σ) * R ^ (2 + F.σ) := by
    rw [← Real.rpow_natCast (R ^ (-F.γ)), ← Real.rpow_natCast R, ← Real.rpow_mul h2.le, ← Real.rpow_add h2, ← Real.rpow_add h2]; congr 1; push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ R ^ (2 + F.σ) by positivity)]
theorem dom (hF : F.Ok) (j : ℕ) (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ R : ℝ in atTop, K * R ^ (2 + F.σ) ≤ b * ((R ^ (-F.γ)) ^ 2 * (DN j R : ℝ) ^ 3) := by
  filter_upwards [dom0 hF K (b := b / (2 ^ (j + 1)) ^ 3) (by positivity), DN_low j, eventually_gt_atTop 0] with R h1 h2 h3
  refine h1.trans ?_
  have : (R / 2 ^ (j + 1)) ^ 3 ≤ (DN j R : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  calc b / (2 ^ (j + 1)) ^ 3 * ((R ^ (-F.γ)) ^ 2 * R ^ 3) = b * ((R ^ (-F.γ)) ^ 2 * (R / 2 ^ (j + 1)) ^ 3) := by field_simp
    _ ≤ _ := by gcongr
theorem sq_le_rpow {R σ : ℝ} (hR : 1 ≤ R) (hσ : 0 ≤ σ) : R ^ 2 ≤ R ^ (2 + σ) := by
  rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
theorem small (hF : F.Ok) (z : Fin 3 → ℝ) : ∀ᶠ R : ℝ in atTop, n3 (fun i => R ^ (-F.γ) * z i) ≤ 1 := by
  have h : Tendsto (fun R : ℝ => R ^ (-F.γ) * n3 z) atTop (𝓝 (0 * n3 z)) := (tendsto_rpow_neg_atTop hF.gpos).mul_const _
  rw [zero_mul] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop 0] with R h1 h2
  have : n3 (fun i => R ^ (-F.γ) * z i) = R ^ (-F.γ) * n3 z := by
    unfold n3; simp only [mul_pow]; rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [this]; exact h1
theorem sq3_smul (a : ℝ) (z : Fin 3 → ℝ) : sq3 (fun i => a * z i) = a ^ 2 * sq3 z := by rw [sq3_eq, sq3_eq]; ring
theorem sq3_nn (z : Fin 3 → ℝ) : 0 ≤ sq3 z := sq_nonneg _

/-! ## slopes and priors at smaller sides -/
theorem SPrAll.mono {t : Thr} {s₀ D D' : ℝ} (hF : F.Ok) (h : SPrAll rk M F q t s₀ D) (hD : D' ≤ D) : SPrAll rk M F q t s₀ D' :=
  ⟨h.1, fun s μ m a b => h.2.1 s μ m a (b.trans (mul_le_mul_of_nonneg_left hD (by
    have := hF.x.gap.2.trans (min_le_right _ _); linarith))), h.2.2⟩

/-! ## (G36) in `EReal` -/
theorem supL_le {μ m R s x : ℝ} {b : Fin 3 → ℝ} : supL M F q μ m R s b ≤ (x : EReal) ↔ ∀ (Q : Box) (lam : Record), Q.IsCube → Q.s = s → (Q.L1 : ℝ) = s →
    Unrestr Q lam → upper (Zu M F q μ m R 0 b .open_ Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + x) := by
  have e : ∀ (y : EReal) (u : ℝ), y - (u : EReal) ≤ (x : EReal) ↔ y ≤ ((u + x : ℝ) : EReal) := by
    intro y u
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_add, add_comm]
  unfold supL
  simp only [iSup_le_iff, e]
  exact ⟨fun h Q lam a b c d => h Q lam ⟨a, b, c, d⟩, fun h Q lam a => h Q lam a.1 a.2.1 a.2.2.1 a.2.2.2⟩
theorem rat_le {c : Mem} {j : ℕ} {z : Fin 3 → ℝ} {y : ℝ} (hR : 0 < c.R) (hD : 0 < DN j c.R) : rat M F c j z ≤ (y : EReal) ↔
    supL M F c.q c.μ c.m c.R (DN j c.R) (fun i => c.a F * z i) ≤ ((y * (c.a F ^ 2 * (DN j c.R : ℝ) ^ 3) : ℝ) : EReal) := by
  have D0 : (0 : ℝ) < DN j c.R := by exact_mod_cast hD
  have a0 : 0 < c.a F := Real.rpow_pos_of_pos hR _
  unfold rat; rw [Dj_eq]
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast (show 0 < c.a F ^ 2 * (DN j c.R : ℝ) ^ 3 by positivity)) (EReal.coe_ne_top _), ← EReal.coe_mul, mul_comm y]
theorem Q_vol {Q : Box} {s : ℝ} (h : Q.IsCube) (h1 : Q.s = s) (h2 : (Q.L1 : ℝ) = s) : Q.vol = s ^ 3 := by
  unfold Box.vol; rw [← h.2.1, h.2.2.2, h1, h2]; ring

/-! ## convex functions converging on a dense set -/
set_option maxHeartbeats 1000000 in
theorem dens {f : ℕ → (Fin 3 → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (cv : ∀ x y α β, 0 < α → 0 < β → α + β = 1 → ∀ et > 0, ∀ᶠ n in atTop, f n (fun i => α * x i + β * y i) ≤ α * f n x + β * f n y + et)
    (up : ∀ z, ∀ᶠ n in atTop, f n z ≤ C * sq3 z + 1) (lo : ∀ z, ∀ᶠ n in atTop, -1 ≤ f n z)
    (hr : ∀ r : Fin 3 → ℚ, ∃ l, Tendsto (fun n => f n fun i => (r i : ℝ)) atTop (𝓝 l)) (z : Fin 3 → ℝ) : ∃ l, Tendsto (fun n => f n z) atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun e he => ?_)
  set K := C * (3 * (n3 z + 3) ^ 2) + 2 with hK
  have K0 : 0 < K := by positivity
  set t := min (1 / 2) (e / (20 * K)) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 2 := min_le_left _ _
  have t2 : 20 * K * t ≤ e := by have := min_le_right (1 / 2) (e / (20 * K)); rw [← ht, le_div_iff₀ (by positivity)] at this; linarith
  have az : ∀ i, |z i| ≤ n3 z := fun i => by
    unfold n3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have hq : ∀ i, ∃ r : ℚ, |(r : ℝ) - z i| < t := fun i => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show z i - t < z i + t by linarith); exact ⟨r, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose r hr' using hq
  obtain ⟨l, hl⟩ := hr r
  have nz : 0 ≤ n3 z := Real.sqrt_nonneg _
  have bd : ∀ w : Fin 3 → ℝ, (∀ i, |w i - z i| ≤ 3) → C * sq3 w + 1 ≤ K := by
    intro w hw
    have : ∀ i, w i ^ 2 ≤ (n3 z + 3) ^ 2 := fun i => sq_le_sq' (by have := abs_le.1 (az i); have := abs_le.1 (hw i); linarith) (by have := abs_le.1 (az i); have := abs_le.1 (hw i); linarith)
    have : sq3 w ≤ 3 * (n3 z + 3) ^ 2 := by rw [sq3_eq]; linarith [this 0, this 1, this 2]
    have := mul_le_mul_of_nonneg_left this hC
    rw [hK]; linarith
  set w1 : Fin 3 → ℝ := fun i => (z i - (1 - t) * r i) / t with hw1
  set w2 : Fin 3 → ℝ := fun i => (r i - (1 - t) * z i) / t with hw2
  have e1 : z = fun i => (1 - t) * (r i : ℝ) + t * w1 i := by funext i; simp only [hw1]; field_simp; ring
  have e2 : (fun i => (r i : ℝ)) = fun i => (1 - t) * z i + t * w2 i := by funext i; simp only [hw2]; field_simp; ring
  have b1 : C * sq3 w1 + 1 ≤ K := bd w1 fun i => by
    have : w1 i - z i = (1 - t) * (z i - r i) / t := by simp only [hw1]; field_simp; ring
    rw [this, abs_div, abs_mul, abs_of_pos t0, abs_of_pos (show 0 < 1 - t by linarith), div_le_iff₀ t0, abs_sub_comm]
    nlinarith [hr' i, abs_nonneg ((r i : ℝ) - z i)]
  have b2 : C * sq3 w2 + 1 ≤ K := bd w2 fun i => by
    have : w2 i - z i = (r i - z i) / t := by simp only [hw2]; field_simp; ring
    rw [this, abs_div, abs_of_pos t0, div_le_iff₀ t0]
    linarith [hr' i]
  have b3 : C * sq3 z + 1 ≤ K := bd z fun i => by simp
  have Kt : 0 < K * t := by positivity
  have c1 := cv (fun i => (r i : ℝ)) w1 (1 - t) t (by linarith) t0 (by ring) (K * t) Kt
  have c2 := cv z w2 (1 - t) t (by linarith) t0 (by ring) (K * t) Kt
  rw [← e1] at c1; rw [← e2] at c2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((c1.and c2).and (((up w1).and (up w2)).and (((up z).and (lo z)).and ((lo fun i => (r i : ℝ)).and (Metric.tendsto_nhds.1 hl (K * t) Kt)))))
  have key : ∀ n ≥ N, |f n z - l| ≤ 9 * (K * t) := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := hN n hn
    rw [Real.dist_eq] at h8
    obtain ⟨h9, h10⟩ := abs_lt.1 h8
    set u := f n z; set v := f n fun i => (r i : ℝ)
    have K1 : 1 ≤ K := by have : 0 ≤ C * (3 * (n3 z + 3) ^ 2) := by positivity
                          linarith
    have p1 : t * f n w1 ≤ t * K := mul_le_mul_of_nonneg_left (h3.trans b1) t0.le
    have p2 : t * f n w2 ≤ t * K := mul_le_mul_of_nonneg_left (h4.trans b2) t0.le
    have p3 : t * u ≤ t * K := mul_le_mul_of_nonneg_left (h5.trans b3) t0.le
    have p4 : t * (-1) ≤ t * v := mul_le_mul_of_nonneg_left h7 t0.le
    have p5 : t * (-1) ≤ t * u := mul_le_mul_of_nonneg_left h6 t0.le
    have p6 : t ≤ K * t := by nlinarith
    have q1 : (1 - t) * v = v - t * v := by ring
    have q2 : (1 - t) * u = u - t * u := by ring
    rw [q1] at h1; rw [q2] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have a := abs_le.1 (key n hn); have b := abs_le.1 (key N le_rfl)
  have t3 : 20 * (K * t) ≤ e := by linarith
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end FHGR
#print axioms FHGR.DN_two
#print axioms FHGR.dom
#print axioms FHGR.rat_le
#print axioms FHGR.dens
