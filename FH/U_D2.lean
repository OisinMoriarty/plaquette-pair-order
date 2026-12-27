/-
FH.U_D2: (1) `lift17/19/20`: the repaired `FH.U.Need_D_17/19/20` (all exteriors that can occur, exact pressure `p`) from the statements of FH.U_D1 for the state
with the pressure `p'` of the prefix, `|p'-p| ≤ C_p/D`, and marker-free exteriors; losses `O(D²) = o(T)`.
(2) `densC_of`: the density of Part G (`FHGR.QLim`: all cubes of side `D_j`, exact `p`) is a density of Part D (`DR.DensC`: one cube, strip of width `str`, `p'`).
The comparison of the two suprema is Lemma B.7 (`CmpDens`, named).
No axioms, no `sorry`.
-/
import FH.U_D1
import FH.GR_Stmt
import FH.T_Transl
import FH.T_F19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FH.DR

theorem amp_ge (P : Params) (H : ℝ≥0∞) (s : ℝ) : s ^ (-P.γ) ≤ amp P H s := le_max_left _ _
theorem tt_ge {P : Params} (H : ℝ≥0∞) {s : ℝ} (hs : 1 ≤ s) : s ^ (3 - 2 * P.γ) ≤ TT P H s := by
  have s0 : 0 < s := by linarith
  have h := pow_le_pow_left₀ (Real.rpow_nonneg s0.le _) (amp_ge P H s) 2
  have e : s ^ (3 - 2 * P.γ) = (s ^ (-P.γ)) ^ 2 * s ^ 3 := by
    rw [← Real.rpow_natCast (s ^ (-P.γ)) 2, ← Real.rpow_mul s0.le, ← Real.rpow_natCast s 3, ← Real.rpow_add s0]; congr 1; push_cast; ring
  rw [e]; unfold TT; exact mul_le_mul_of_nonneg_right h (by positivity)

/-- the two losses are `o(T)` -/
theorem loss_ev {X : Fixd} (hX : FixOk X) {c : ℕ → Case} (top : Tendsto (fun n => (c n).D) atTop atTop) (hsame : ∀ n, SameP X.P₀ (c n).P)
    (Cp : ℝ) (hCp : 0 ≤ Cp) (k : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ n in atTop, ∀ (Q : Box) (H : ℝ≥0∞), Q.s = (c n).D → Q.IsNearCube k →
      1 ≤ Q.len ∧ 0 ≤ B.bArea Q ∧ 0 ≤ Q.vol ∧ Cp / (c n).D * Q.vol + 6 * B.bArea Q ≤ e * TT (c n).P H (c n).D := by
  filter_upwards [top.eventually (small_pow (show (2 : ℝ) < 3 - 2 * X.P₀.γ by linarith [hX.g2]) (8 * Cp + 144) he), top.eventually_ge_atTop (max 2 (2 * |k|))] with n h1 h2 Q H hs hQ
  have d2 : 2 ≤ (c n).D := (le_max_left _ _).trans h2
  have dk : 2 * |k| ≤ (c n).D := (le_max_right _ _).trans h2
  have kk := le_abs_self k
  obtain ⟨-, a1, a2, a3⟩ := hQ
  rw [hs] at a1 a2 a3
  have b1 := (abs_le.1 a1).2; have b2 := (abs_le.1 a2).2; have b3 := (abs_le.1 a3).2; have b4 := (abs_le.1 a3).1
  set D := (c n).D
  have D0 : 0 < D := by linarith
  have l1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have l2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have l3 : (0 : ℝ) ≤ Q.len := Q.hlen.le
  have c1 : (Q.L1 : ℝ) ≤ 2 * D := by linarith
  have c2 : (Q.L2 : ℝ) ≤ 2 * D := by linarith
  have c3 : Q.len ≤ 2 * D := by linarith
  have m1 : (Q.L1 : ℝ) * Q.L2 ≤ 4 * D ^ 2 := by nlinarith
  have m2 : ((Q.L1 : ℝ) + Q.L2) * Q.len ≤ 8 * D ^ 2 := by nlinarith
  have m3 : Q.vol ≤ 8 * D ^ 3 := by
    unfold Box.vol; have := mul_le_mul m1 c3 l3 (by positivity); nlinarith
  have hv : 0 ≤ Q.vol := by unfold Box.vol; positivity
  have ha : 0 ≤ B.bArea Q := by unfold B.bArea; positivity
  refine ⟨by linarith, ha, hv, ?_⟩
  have hγ : (c n).P.γ = X.P₀.γ := (hsame n).2.1
  have t := tt_ge (P := (c n).P) H (show 1 ≤ D by linarith)
  rw [hγ] at t
  have h1' : (8 * Cp + 144) * D ^ 2 ≤ e * D ^ (3 - 2 * X.P₀.γ) := by have := h1; rwa [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have v1 : Cp / D * Q.vol ≤ 8 * Cp * D ^ 2 := by
    calc _ ≤ Cp / D * (8 * D ^ 3) := mul_le_mul_of_nonneg_left m3 (by positivity)
      _ = _ := by field_simp
  have v2 : B.bArea Q ≤ 24 * D ^ 2 := by unfold B.bArea; linarith
  exact (add_le_add v1 (mul_le_mul_of_nonneg_left v2 (by norm_num : (0 : ℝ) ≤ 6))).trans
    ((le_of_eq (by ring)).trans (h1'.trans (mul_le_mul_of_nonneg_left t he.le)))

section
variable {rk : RankRule} {X : Fixd} {Df1 Cp : ℝ} {c : ℕ → Case} {p : ℕ → ℝ}
theorem sqD_of (top : Tendsto (fun n => (c n).D) atTop atTop) (pri : ∀ n, FH.U.SPriorv rk X Df1 (c n)) (rate : ∀ n, B9 (c n).P (c n).D (c n).H (c n).Hact)
    (pos : ∀ n, (c n).H ≠ 0) (hp : ∀ n, |p n - (c n).P.p| ≤ Cp / (c n).D) : SqD rk X Df1 Cp fun n => setP (c n) (p n) :=
  ⟨top, fun n => ⟨(c n).P.p, hp n, pri n⟩, rate, pos⟩

variable (hX : FixOk X) (hCp : 0 ≤ Cp) (top : Tendsto (fun n => (c n).D) atTop atTop) (pri : ∀ n, FH.U.SPriorv rk X Df1 (c n)) (hp : ∀ n, |p n - (c n).P.p| ≤ Cp / (c n).D)
include hX hCp top pri hp
theorem lift_low {e : ℝ} (he : 0 < e) (k : ℝ) : ∀ᶠ n in atTop, ∀ (Q : Box) (H : ℝ≥0∞) (lam : Record) (ext : ExtM) (g y y' : ℝ) (z : EReal), Q.s = (c n).D → Q.IsNearCube k →
    FH.U.ExtOk ext Q lam → y' + e ≤ y → ((p n * Q.vol - y' * TT (c n).P H (c n).D : ℝ) : EReal) ≤ logZ (Zo (c n).P g 0 (c n).Φ (plx ext) Q lam) + z →
      (((c n).P.p * Q.vol - y * TT (c n).P H (c n).D : ℝ) : EReal) ≤ logZ (Zo (c n).P g 0 (c n).Φ ext Q lam) + z := by
  filter_upwards [loss_ev hX top (fun n => (pri n).old.same) Cp hCp k he, top.eventually_ge_atTop 1] with n h1 hD Q H lam ext g y y' z hs hQ hext hy hl
  obtain ⟨l1, l2, l3, l4⟩ := h1 Q H hs hQ
  have hΦ := (pri n).old.c11
  have e0 : 0 ≤ (c n).P.ε₀ := (pri n).old.par.2.2.2.1
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (low_tail (mk_kernel hΦ e0 l1 hext (c n).P g 0) hl)
  have T0 : 0 ≤ TT (c n).P H (c n).D := (Real.rpow_nonneg (by linarith) _).trans (tt_ge (P := (c n).P) H hD)
  have a1 : (c n).P.p * Q.vol - p n * Q.vol ≤ Cp / (c n).D * Q.vol := by
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hp n)).1]) l3
  have a2 : 6 * (c n).P.ε₀ * B.bArea Q ≤ 6 * B.bArea Q := by nlinarith [mul_le_of_le_one_left l2 hΦ.small]
  have a3 := mul_le_mul_of_nonneg_right hy T0
  linarith

theorem lift17 {kmax : ℝ} {q : (Fin 3 → ℝ) → ℝ} (h : Need17k kmax (fun n => setP (c n) (p n)) q) : FH.U.Need_D_17 kmax c q := by
  intro A₅ Csep k₀ Q w ext l hk hQ hfl hadd h14 htot y hy
  obtain ⟨y', y0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have hyy : y' < y := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg y0).1 h2
  have key := h A₅ Csep k₀ Q w (fun n => plx (ext n)) l hk (fun n => plx_plain _) (fun n => (plx_ok (hQ n).2.2.2.2).1)
    (fun n => ⟨(hQ n).1, (hQ n).2.1, ⟨(hQ n).2.2.1.wf, (hQ n).2.2.1.tests, by obtain ⟨-, -, h⟩ := (hQ n).2.2.1; cases h; constructor <;> assumption⟩, (hQ n).2.2.2.1, (plx_ok (hQ n).2.2.2.2).2⟩) hfl hadd h14 htot y' h1
  filter_upwards [key, lift_low hX hCp top pri hp (sub_pos.2 hyy) k₀] with n a b
  have := b (Q n) ⊤ (w n) (ext n) 0 y y' 0 (hQ n).2.1 (hQ n).1 (hQ n).2.2.2.2 (by linarith) (by rw [add_zero]; exact a)
  rwa [add_zero] at this
omit hX hCp top pri hp in
theorem cube_near {Q : Box} (h : Q.IsCube) : Q.IsNearCube (b₀ / 2) :=
  ⟨h.1, h.2.2.1, by rw [← h.2.1]; exact h.2.2.1, by rw [h.2.2.2, sub_self, abs_zero]; norm_num [b₀]⟩
theorem lift19 {q : (Fin 3 → ℝ) → ℝ} (h : Need19k (fun n => setP (c n) (p n)) q) : FH.U.Need_D_19 c q := by
  intro ℓ Q w ext l hℓ hlam hQ hfl hadd h14 y hy
  obtain ⟨y', y0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have hyy : y' < y := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg y0).1 h2
  have key := h ℓ Q w (fun n => plx (ext n)) l (fun n => plx_plain _) (fun n => (plx_ok (hQ n).2.2.2.2.2).1) hℓ hlam
    (fun n => ⟨(hQ n).1, (hQ n).2.1, (hQ n).2.2.1, (hQ n).2.2.2.1, (hQ n).2.2.2.2.1, (plx_ok (hQ n).2.2.2.2.2).2⟩) hfl hadd h14 y' h1
  filter_upwards [key, lift_low hX hCp top pri hp (sub_pos.2 hyy) (b₀ / 2)] with n a b
  exact b (Q n) (c n).H (w n) (ext n) (c n).g y y' _ (hQ n).2.2.2.1 (cube_near (hQ n).2.2.1) (hQ n).2.2.2.2.2 (by linarith) a
theorem lift20 (h : Need20k (fun n => setP (c n) (p n))) : FH.U.Need_D_20 c := by
  intro hlam Q w ext hQ y hy
  have key := h hlam Q w (fun n => plx (ext n)) (fun n => plx_plain _) (fun n => (plx_ok (hQ n).2.2.2.2.2).1)
    (fun n => ⟨(hQ n).1, (hQ n).2.1, (hQ n).2.2.1, (hQ n).2.2.2.1, (hQ n).2.2.2.2.1, (plx_ok (hQ n).2.2.2.2.2).2⟩) (y / 2) (by linarith)
  filter_upwards [key, lift_low hX hCp top pri hp (half_pos hy) (b₀ / 2)] with n a b
  exact b (Q n) (c n).H (w n) (ext n) (c n).g y (y / 2) _ (hQ n).2.2.2.1 (cube_near (hQ n).2.2.1) (hQ n).2.2.2.2.2 (by linarith) a
end

/-! ## Density -/
/-- NAMED (Lemma B.7: cut or add slabs of bounded width; words and half-actions there cost `e^{CD²}`): the supremum over all cubes of side `b₀m`, any position and
phase, strip of width 16, and the supremum over the cube at the origin, strip of width `str`, differ by at most `C(b₀m)²`. -/
def CmpDens (P₀ : Params) (dc : DConst) : Prop := ∃ C, 0 ≤ C ∧ ∀ (S : State) (Φ : MPot) (b : Fin 3 → ℝ) (m : ℕ), 1 ≤ m → StateOk P₀ dc S →
  FH.U.PotOkM S.P.ε₀ Φ → S.Φ = (fun Y h => Φ Y h []) → n3 b ≤ 1 →
  (∀ Q lam, Q.IsCube → Q.s = (b₀ : ℝ) * m → (Q.L1 : ℝ) = Q.s → Unrestr Q lam →
    logZ (Zo S.P 0 b Φ .open_ Q lam) ≤ openSup S dc.str (cubeBox m) b + ((C * ((b₀ : ℝ) * m) ^ 2 : ℝ) : EReal)) ∧
  ∀ lam, Unrestricted dc.str (cubeBox m) lam → ∃ Q lam', Q.IsCube ∧ Q.s = (b₀ : ℝ) * m ∧ (Q.L1 : ℝ) = Q.s ∧ Unrestr Q lam' ∧
    logZ (Zfree S b .open_ (cubeBox m) lam) ≤ logZ (Zo S.P 0 b Φ .open_ Q lam') + ((C * ((b₀ : ℝ) * m) ^ 2 : ℝ) : EReal)

theorem side_ev {γ K e : ℝ} (hγ : γ < 1 / 2) (he : 0 < e) (j : ℕ) (z : Fin 3 → ℝ) (g0 : 0 < γ) : ∀ᶠ D : ℝ in atTop, 1 ≤ D ∧ 1 ≤ dIdx D j ∧
    (b₀ : ℝ) * dIdx D j ≤ D ∧ K * ((b₀ : ℝ) * dIdx D j) ^ 2 ≤ e * ((D ^ (-γ)) ^ 2 * ((b₀ : ℝ) * dIdx D j) ^ 3) ∧ n3 (fun i => D ^ (-γ) * z i) ≤ 1 := by
  have t1 : Tendsto (fun D : ℝ => n3 (fun i => D ^ (-γ) * z i)) atTop (𝓝 0) := by
    have a := tendsto_rpow_neg_atTop g0
    have : (fun D : ℝ => n3 (fun i => D ^ (-γ) * z i)) = fun D : ℝ => |D ^ (-γ)| * n3 z := by
      funext D; unfold n3
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]; congr 1
      first | (unfold sq3; ring) | (simp only [Fin.sum_univ_three]; ring) | ring
    rw [this]
    simpa using (a.abs).mul_const (n3 z)
  filter_upwards [(tendsto_rpow_atTop (show 0 < 1 - 2 * γ by linarith)).eventually_ge_atTop (|K| * 2 ^ (j + 1) / e), eventually_ge_atTop (2 ^ (j + 1) * (b₀ : ℝ)),
    eventually_ge_atTop 1, t1.eventually (ge_mem_nhds one_pos)] with D h1 h2 h3 h4
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have D0 : 0 < D := by linarith
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  have f1 : D / 2 ^ j / b₀ < (dIdx D j : ℝ) + 1 := Nat.lt_floor_add_one _
  have f2 : (dIdx D j : ℝ) ≤ D / 2 ^ j / b₀ := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ b0] at f1; rw [le_div_iff₀ b0] at f2
  have f3 : (b₀ : ℝ) ≤ D / 2 ^ j / 2 := by rw [le_div_iff₀ two_pos, le_div_iff₀ pj]; rw [pow_succ] at h2; linarith
  have f4 : D / 2 ^ j ≤ D := div_le_self D0.le (one_le_pow₀ (by norm_num))
  have s1 : D / 2 ^ j / 2 ≤ (b₀ : ℝ) * dIdx D j := by nlinarith
  have s0 : 0 < (b₀ : ℝ) * dIdx D j := lt_of_lt_of_le (by positivity) s1
  refine ⟨h3, ?_, by linarith, ?_, h4⟩
  · have : 0 < (dIdx D j : ℝ) := by by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · set s := (b₀ : ℝ) * dIdx D j
    have e1 : (D ^ (-γ)) ^ 2 * D = D ^ (1 - 2 * γ) := by
      rw [← Real.rpow_natCast (D ^ (-γ)) 2, ← Real.rpow_mul D0.le]
      nth_rewrite 2 [← Real.rpow_one D]
      rw [← Real.rpow_add D0]; congr 1; push_cast; ring
    rw [div_le_iff₀ he] at h1
    have a0 : 0 < (D ^ (-γ)) ^ 2 := by positivity
    have k1 : |K| ≤ e * ((D ^ (-γ)) ^ 2 * s) := by
      have : |K| * 2 ^ (j + 1) ≤ e * ((D ^ (-γ)) ^ 2 * D) := by rw [e1]; linarith
      have g : D ≤ s * 2 ^ (j + 1) := by rw [div_div, div_le_iff₀ (by positivity)] at s1; rw [pow_succ]; linarith
      have g2 : e * ((D ^ (-γ)) ^ 2 * D) ≤ e * ((D ^ (-γ)) ^ 2 * s) * 2 ^ (j + 1) := by
        have := mul_le_mul_of_nonneg_left g (mul_pos he a0).le; linarith
      exact le_of_mul_le_mul_right (this.trans g2) (by positivity)
    calc K * s ^ 2 ≤ |K| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ e * ((D ^ (-γ)) ^ 2 * s) * s ^ 2 := mul_le_mul_of_nonneg_right k1 (by positivity)
      _ = _ := by ring

/-- **the density of Part G is a density of Part D** -/
theorem densC_of {M : FHG.Model} {F : FHG.Fix3} {P₀ : Params} {dc : DConst} {cm : ℕ → FHGR.Mem} {c : ℕ → Case} {p : ℕ → ℝ} {Cp : ℝ} {qj qq} (hcmp : CmpDens P₀ dc)
    (hq : FHGR.QLim M F cm qj qq) (top : Tendsto (fun n => (cm n).R) atTop atTop) (hc : ∀ n, ∃ H Ha, c n = caseOf M F (cm n).q (cm n).μ (cm n).m (cm n).R H Ha)
    (hp : ∀ n, |p n - (c n).P.p| ≤ Cp / (c n).D) (hS : ∀ n, StateOk P₀ dc (st (setP (c n) (p n)))) (hΦ : ∀ n, FH.U.PotOkM (c n).P.ε₀ (c n).Φ) :
    DensC dc.str (fun n => setP (c n) (p n)) qj qq := by
  obtain ⟨C, C0, hcmp⟩ := hcmp
  refine ⟨⟨1, fun j hj z ε hε => ?_⟩, hq.2⟩
  have hγ : F.X.P₀.γ < 1 / 2 ∧ 0 < F.X.P₀.γ := by
    obtain ⟨H, Ha, h⟩ := hc 0
    have e := (hS 0).exp
    rw [h] at e
    exact ⟨e.γhalf, e.θpos.trans e.θγ⟩
  have lim := hq.1 j hj z
  have l1 := lim.eventually (lt_mem_nhds (show ((qj j z - ε / 2 : ℝ) : EReal) < (qj j z : ℝ) from EReal.coe_lt_coe_iff.2 (by linarith)))
  have l2 := lim.eventually (gt_mem_nhds (show ((qj j z : ℝ) : EReal) < (qj j z + ε / 2 : ℝ) from EReal.coe_lt_coe_iff.2 (by linarith)))
  filter_upwards [l1, l2, top.eventually (side_ev (K := C + |Cp|) hγ.1 (half_pos hε) j z hγ.2)] with n h1 h2 h3
  obtain ⟨H, Ha, hcn⟩ := hc n
  obtain ⟨d1, m1, sD, k1, k2⟩ := h3
  have hp := hp n
  have hS := hS n
  have hΦ := hΦ n
  rw [hcn] at hp hS hΦ ⊢
  set D := (cm n).R with hD
  set m := dIdx D j with hm
  set a := D ^ (-F.X.P₀.γ) with ha
  set s := (b₀ : ℝ) * m with hs
  set pe := (caseOf M F (cm n).q (cm n).μ (cm n).m D H Ha).P.p with hpe
  change |p n - pe| ≤ Cp / D at hp
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have D0 : 0 < D := by linarith
  have mm : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have s0 : 0 < s := by positivity
  have A0 : 0 < a ^ 2 * s ^ 3 := by have : 0 < a := by positivity
                                    positivity
  have vol : (cubeBox m).vol = s ^ 3 := by
    unfold Box.vol cubeBox; simp only [max_eq_left m1, hs]; push_cast; ring
  have sp : |p n - pe| * s ^ 3 ≤ |Cp| * s ^ 2 := by
    calc _ ≤ |Cp| / D * s ^ 3 := mul_le_mul_of_nonneg_right (hp.trans (div_le_div_of_nonneg_right (le_abs_self _) D0.le)) (by positivity)
      _ = |Cp| * s ^ 2 * (s / D) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one D0).2 sD)
  have sp1 := abs_le.1 (show |(p n - pe) * s ^ 3| ≤ |Cp| * s ^ 2 by rwa [abs_mul, abs_of_pos (show 0 < s ^ 3 by positivity)])
  obtain ⟨u1, u2⟩ := hcmp (st (setP (caseOf M F (cm n).q (cm n).μ (cm n).m D H Ha) (p n))) (FHG.Pref M F (cm n).q (cm n).μ D) (fun i => a * z i) m m1 hS hΦ rfl k2
  have hDj : FHGR.Dj j D = s := by unfold FHGR.Dj; rfl
  unfold FHGR.rat at h1 h2
  have ea : (cm n).a F = a := rfl
  rw [hDj, ea] at h1 h2
  have h1' := (EReal.le_div_iff_mul_le (by exact_mod_cast A0) (EReal.coe_ne_top _)).1 h1.le
  have h2' := (EReal.div_le_iff_le_mul (by exact_mod_cast A0) (EReal.coe_ne_top _)).1 h2.le
  rw [← EReal.coe_mul] at h1' h2'
  set T := FHGR.supL M F (cm n).q (cm n).μ (cm n).m (cm n).R s (fun i => a * z i) with hT
  have vol2 : ∀ Q : Box, Q.IsCube → Q.s = s → (Q.L1 : ℝ) = s → Q.vol = s ^ 3 := fun Q q1 q2 q3 => by
    unfold Box.vol; rw [← q1.2.1, q1.2.2.2, q2, q3]; ring
  have hb : (fun i => a * z i) = a • z := rfl
  show ((p n * (cubeBox m).vol + a ^ 2 * (cubeBox m).vol * (qj j z - ε) : ℝ) : EReal) ≤ openSup _ dc.str (cubeBox m) (a • z) ∧
    openSup _ dc.str (cubeBox m) (a • z) ≤ ((p n * (cubeBox m).vol + a ^ 2 * (cubeBox m).vol * (qj j z + ε) : ℝ) : EReal)
  rw [vol, ← hb]
  constructor
  · have t : T ≤ openSup (st (setP (caseOf M F (cm n).q (cm n).μ (cm n).m D H Ha) (p n))) dc.str (cubeBox m) (fun i => a * z i) + ((C * s ^ 2 - pe * s ^ 3 : ℝ) : EReal) := by
      refine iSup_le fun Q => iSup_le fun lam => iSup_le fun hh => ?_
      obtain ⟨q1, q2, q3, q4⟩ := hh
      have := u1 Q lam q1 q2 (q3.trans q2.symm) q4
      unfold FHGR.Zu
      rw [vol2 Q q1 q2 q3]
      have e : FHG.ZoF (FHG.prm M F (cm n).q (cm n).μ (cm n).m) 0 (fun i => a * z i) (FHG.Pref M F (cm n).q (cm n).μ (cm n).R) .open_ Q lam (fun _ => 1) =
        Zo (st (setP (caseOf M F (cm n).q (cm n).μ (cm n).m D H Ha) (p n))).P 0 (fun i => a * z i) (FHG.Pref M F (cm n).q (cm n).μ D) .open_ Q lam := by
        rw [← zoF_eq]; rfl
      rw [e]
      change _ - ((pe * s ^ 3 : ℝ) : EReal) ≤ _
      rw [sub_eq_add_neg, ← EReal.coe_neg, show (C * s ^ 2 - pe * s ^ 3 : ℝ) = C * s ^ 2 + -(pe * s ^ 3) by ring, EReal.coe_add, ← add_assoc]
      exact add_le_add_right this _
    have := EReal.sub_le_of_le_add (h1'.trans t)
    rw [← EReal.coe_sub] at this
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) this
    nlinarith
  · refine iSup_le fun lam => iSup_le fun hl => ?_
    obtain ⟨Q, lam', q1, q2, q3, q4, q5⟩ := u2 lam hl
    have q3' := q3.trans q2
    have l : logZ (Zo (st (setP (caseOf M F (cm n).q (cm n).μ (cm n).m D H Ha) (p n))).P 0 (fun i => a * z i) (FHG.Pref M F (cm n).q (cm n).μ D) .open_ Q lam') - ((pe * s ^ 3 : ℝ) : EReal) ≤ T := by
      have := le_iSup_of_le (f := fun Q => ⨆ (lam : Record) (_ : Q.IsCube ∧ Q.s = s ∧ (Q.L1 : ℝ) = s ∧ FHG.Unrestr Q lam),
        logZ (FHGR.Zu M F (cm n).q (cm n).μ (cm n).m (cm n).R 0 (fun i => a * z i) .open_ Q lam fun _ => 1) - ((FHG.prm M F (cm n).q (cm n).μ (cm n).m).p * Q.vol : ℝ)) Q
        (le_iSup₂_of_le lam' ⟨q1, q2, q3', q4⟩ le_rfl)
      refine le_trans (le_of_eq ?_) this
      rw [vol2 Q q1 q2 q3']
      unfold FHGR.Zu
      rw [← zoF_eq]; rfl
    have l' := EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)) |>.1 (l.trans h2')
    refine q5.trans ((add_le_add_right l' _).trans ?_)
    rw [← EReal.coe_add, ← EReal.coe_add]
    refine EReal.coe_le_coe_iff.2 ?_
    nlinarith
end FH.T.U
#print axioms FH.T.U.lift17
#print axioms FH.T.U.lift19
#print axioms FH.T.U.lift20
#print axioms FH.T.U.densC_of
