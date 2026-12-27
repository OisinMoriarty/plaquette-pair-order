/-
FH.GR_13: **Lemma G.12** from Theorem G.5 and the eigenvalue bound (`Eig12`), **Lemma G.13** from Theorem G.9(b), the two Jensen inequalities for the positive
integrals (`Jen13`) and the transposition symmetry of the true trace (`Trans13`). No axioms, no `sorry`.
-/
import FH.GR_9b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- NAMED. Eigenvalue bound in the proof of G.12 (Remark (c) after Lemma A.5, Lemma H.3, entropy): the horizontal and skew fields and the pin
cost at most `C(|b|²+s²+g)`; the vertical field stays in the trace -/
def Eig12 (M : Model) : Prop := ∃ c1 > 0, ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), 4 ≤ d → d0 ≤ d → TorOk F d J → InI M F q d μ →
  ∀ (y : Fld) (g : ℝ), 0 ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → |y.v| ≤ Cy * (d : ℝ) ^ (-F.γ) →
    Pd M q μ m d J y g ≤ Pd M q μ m d J { v := y.v } 0 + C * (y.b1 ^ 2 + y.b2 ^ 2 + y.s ^ 2 + g) + C / d
/-- NAMED. Jensen, Taylor's formula and (C23) in the proof of G.13, for the positive integrals -/
def Jen13 (rk : RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d →
  Hyp9 rk M F q s₀ CK μ m d J → ∀ e2, Eps2 M F q μ d J e2 → ∀ e hor b g s, UE e hor → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
    let P := fun b s => PPhi M F q μ m d J (fe e hor b s) g
    P 0 0 ≤ (P b 0 + P (-b) 0) / 2 + C * e2 * b ^ 2 ∧
    P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C * s ^ 2 + C * e2 * (b ^ 2 + s ^ 2)
/-- NAMED. `P(-𝖻,g,0) = P(𝖻,g,0)` by transposition of the true trace -/
def Trans13 (M : Model) : Prop := ∀ (q : Par) μ m d J b1 b2 hor g, Pd M q μ m d J ⟨-b1, -b2, 0, 0, hor⟩ g = Pd M q μ m d J ⟨b1, b2, 0, 0, hor⟩ g

theorem G12_of (hM : 0 < M.τ) (h5 : G_5 M) (h : Eig12 M) : G_12 M := by
  intro hc
  obtain ⟨c5, hc5, C5, hC5, v0, hv0, h5⟩ := h5 hc
  obtain ⟨c1, hc1, C, hC, h⟩ := h
  refine ⟨c1, hc1, C5 + C, by positivity, fun θ h1 h2 => ?_⟩
  obtain ⟨Cθ, hCθ, h5⟩ := h5 θ h1 h2
  refine ⟨Cθ + C, by positivity, fun F hF hθ hτ => ?_⟩
  obtain ⟨t5, h5⟩ := h5 F hF hθ hτ
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t5.sup t, fun Cy hCy => ?_⟩
  obtain ⟨d5, h5⟩ := h5 (Cy / M.τ) (by positivity)
  obtain ⟨d1, h⟩ := h Cy hCy
  have ev : ∀ᶠ d : ℝ in atTop, d ^ (-F.γ) < v0 * M.τ / Cy := (tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (by positivity))
  obtain ⟨d2, h2'⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop (max d5 4)))
  refine ⟨max d1 ⌈d2⌉₊, fun q hq L₁ g7 μ m d J R hd T I S A y g hg g1 hb hs hv => ?_⟩
  obtain ⟨a1, a2⟩ := h2' d ((Nat.le_ceil d2).trans (by exact_mod_cast (le_max_right _ _).trans hd))
  have d4 : 4 ≤ d := by exact_mod_cast (le_max_right _ _).trans a2
  have dp : (0 : ℝ) < d := by have : (4 : ℝ) ≤ d := by exact_mod_cast d4
                              linarith
  have k := h q hq.right μ m d J d4 ((le_max_left _ _).trans hd) T I y g ((Real.exp_pos _).le.trans hg) g1 hb hs hv
  have va : |y.v / M.τ| ≤ Cy / M.τ * (d : ℝ) ^ (-F.γ) := by
    rw [abs_div, abs_of_pos hM, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hv hM.le
  have vk : VOk F q L₁ v0 (Cy / M.τ) d5 d (y.v / M.τ) := by
    unfold VOk; split_ifs
    · refine va.trans ((mul_le_mul_of_nonneg_left a1.le (by positivity)).trans_eq ?_); field_simp
    · exact ⟨va, (le_max_left _ _).trans a2⟩
  have l := (h5 q hq.left L₁ g7 μ m d J R d4 T I S A).2 y.v vk |>.2
  have b0 : 0 ≤ brk F q L₁ d := by unfold brk; split_ifs; exacts [hq.e.1.le, le_rfl]
  have g0 : 0 ≤ g := (Real.exp_pos _).le.trans hg
  have e : (Cθ + C) / d = Cθ / d + C / d := by ring
  rw [e]
  nlinarith [mul_nonneg hC5.le (show 0 ≤ y.b1 ^ 2 + y.b2 ^ 2 + y.s ^ 2 + g by positivity), mul_nonneg hC.le (sq_nonneg y.v), mul_nonneg hC.le b0]

set_option maxHeartbeats 1000000 in
theorem G13_of (h9 : G_9 rk M) (hj : Jen13 rk M) (htr : Trans13 M) : G_13 rk M := by
  obtain ⟨C9, hC9, h9⟩ := h9
  obtain ⟨C, hC, hj⟩ := hj
  refine ⟨C, hC, fun F hF hτ s₀ => ?_⟩
  obtain ⟨CK, hCK, t9, h9⟩ := h9 F hF hτ s₀
  obtain ⟨CK', hCK', tj, hj⟩ := hj F hF hτ s₀
  refine ⟨max CK CK', lt_max_of_lt_left hCK, t9.sup tj, fun Cy hCy n => ?_⟩
  obtain ⟨d9, h9⟩ := h9 (2 * Cy) (by positivity) (n + 1)
  obtain ⟨dj, hj⟩ := hj Cy hCy
  obtain ⟨d1, hd1⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (show 0 < 1 / Cy by positivity)))
  refine ⟨max (max d9 dj) (max ⌈d1⌉₊ 8), fun q hq μ m d J hd H e2 E e hor b g s ue hbs hg => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨dd9, ddj⟩, dd1, dd8⟩ := hd
  have H' : ∀ c, c ≤ max CK CK' → Hyp9 rk M F q s₀ c μ m d J := fun c hc =>
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.mono (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  have J9 := (h9 q hq.left μ m d J dd9 (H' _ (le_max_left _ _))).1
  obtain ⟨j1, j2⟩ := hj q hq.right μ m d J ddj (H' _ (le_max_right _ _)) e2 E e hor b g s ue hbs hg
  have d8 : (8 : ℝ) ≤ d := by exact_mod_cast dd8
  have dp : (0 : ℝ) < d := by linarith
  have x0 : (0 : ℝ) < (d : ℝ) ^ (-F.γ) := by positivity
  have s1 : |s| ≤ 1 := by
    have a := hd1 d ((Nat.le_ceil _).trans (by exact_mod_cast dd1))
    have : |s| ≤ Real.sqrt (b ^ 2 + s ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    refine this.trans (hbs.trans ((mul_le_mul_of_nonneg_left a.le hCy.le).trans_eq ?_)); field_simp
  have nf : ∀ b' s', b' ^ 2 + s' ^ 2 ≤ 4 * (b ^ 2 + s ^ 2) → (fe e hor b' s').nm ≤ 2 * Cy * (d : ℝ) ^ (-F.γ) := fun b' s' h => by
    have e1 : (fe e hor b' s').nm = Real.sqrt (b' ^ 2 + s' ^ 2) := by
      unfold Fld.nm fe; congr 1; have := ue.1; simp only; linear_combination b' ^ 2 * this
    have e3 : Real.sqrt (4 * (b ^ 2 + s ^ 2)) = 2 * Real.sqrt (b ^ 2 + s ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e1]; refine (Real.sqrt_le_sqrt h).trans ?_
    rw [e3, mul_assoc]; exact mul_le_mul_of_nonneg_left hbs (by norm_num)
  set δ := (d : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) with hδ
  have δ0 : 0 < δ := by positivity
  have dl : 8 * δ ≤ (d : ℝ) ^ (-(n : ℝ)) := by
    have : (d : ℝ) ^ (-(n : ℝ)) = δ * d := by
      rw [hδ]; nth_rw 3 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add dp]; push_cast; ring_nf
    rw [this]; nlinarith
  have pn1 : (d : ℝ) ^ (-(n : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg dp.le, Real.rpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have J1 : (d : ℝ) ≤ J := by exact_mod_cast H.1.2.2.1
  have V1 : 1 ≤ tvol d J := by unfold tvol; nlinarith
  have cmp : ∀ b' s', b' ^ 2 + s' ^ 2 ≤ 4 * (b ^ 2 + s ^ 2) → |Pd M q μ m d J (fe e hor b' s') g - PPhi M F q μ m d J (fe e hor b' s') g| ≤ 2 * δ := fun b' s' h => by
    obtain ⟨-, x1, x2, x3, x4, -⟩ := J9 g _ hg (nf b' s' h)
    have l := log_near x1 (ENNReal.toReal_pos x2 x3) x4 (by linarith)
    unfold Pd PPhi
    rw [← sub_div, abs_div, abs_of_pos (show 0 < tvol d J by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have bs := add_nonneg (sq_nonneg b) (sq_nonneg s)
  have c1 := abs_le.1 (cmp 0 0 (by linarith)); have c2 := abs_le.1 (cmp b 0 (by nlinarith [sq_nonneg s, sq_nonneg b]))
  have c3 := abs_le.1 (cmp (-b) 0 (by nlinarith [sq_nonneg s, sq_nonneg b])); have c4 := abs_le.1 (cmp (2 * b) 0 (by nlinarith [sq_nonneg s]))
  have c5 := abs_le.1 (cmp 0 (2 * s) (by nlinarith [sq_nonneg b]))
  have sy : Pd M q μ m d J (fe e hor (-b) 0) g = Pd M q μ m d J (fe e hor b 0) g := by
    have := htr q μ m d J (b * e.1) (b * e.2) hor g; unfold fe; rw [neg_mul, neg_mul]; exact this
  have D := ((J9 g _ hg (nf b 0 (by nlinarith [sq_nonneg s, sq_nonneg b]))).2.2.2.2.2 ⟨0, 0, 0, 1, hor⟩ (by unfold Fld.nm; simp) rfl).1
  have ea : ∀ x : ℝ, FHG.Fld.add (fe e hor b 0) ⟨0, 0, 0, 1, hor⟩ x = fe e hor b x := fun x => by unfold FHG.Fld.add fe; simp
  simp only [ea] at D
  have D2 : |s * deriv (fun x => Pd M q μ m d J (fe e hor b x) g) 0 - s * deriv (fun x => PPhi M F q μ m d J (fe e hor b x) g) 0| ≤ δ := by
    rw [← mul_sub, abs_mul]
    calc _ ≤ 1 * δ := mul_le_mul s1 D (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have D3 := abs_le.1 D2
  simp only at j1 j2 ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, D3.1, D3.2]

end FHGR
#print axioms FHGR.G12_of
#print axioms FHGR.G13_of
