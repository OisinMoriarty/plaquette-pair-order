/-
FH.GR_7: **Lemma G.7** (form `G_7v`) from the local inputs and named cores: `Scr7` (Range 1: Theorem B.13, Lemma B.12), `Cmp7` (Range 2, (i)-(v): Theorems C.12(a),
C.13, Lemmas B.8, F.3 and Jensen), `Term7` (terminal sides, Theorem D.4). Proved: the side `u` of Range 2 lies in the range of the local inputs with
`C_K = c_*^{-1/ξ₁}`; `H - C₁` is allowed in (B9); assertion F may be applied with the charges `Λ_e - 1`; the sum of (iii), (iv), (v) is (Fa); (La) from
Lemma F.1 with a microscopic constant. No axioms, no `sorry`.
-/
import FH.GR_8
import FH.GR_17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- `Λ_e - 1` on every edge -/
def lowG (G : Graph) : Graph := ⟨G.N, G.node, G.E, fun i => { G.edge i with charge := (G.edge i).charge - 1 }⟩

/-- NAMED (encoding only). The rank of a cap does not depend on the charges of the edges: `RankRule` may read the whole graph -/
def RkCh (rk : RankRule) : Prop := ∀ (Q : Box) (G : Graph) (e : Fin G.E), rk Q (lowG G) e = rk Q G e
theorem capsOf_low (h : RkCh rk) (Q : Box) (G : Graph) : capsOf rk Q (lowG G) = capsOf rk Q G := by
  have e : capOf rk Q (lowG G) = capOf rk Q G := by
    funext e; have := h Q G e; unfold capOf; rw [this]; rfl
  unfold capsOf; rw [e]; rfl
/-- standing data of Lemma G.7 -/
structure Dat7 (rk : RankRule) (M : Model) (F : Fix3) (q : Par) (s₀ C17c CK Clow Cy : ℝ) (μ m : ℝ) (d : ℕ) (g : ℝ) (y : Fld) (j : ℕ) (u : ℝ) : Prop where
  h_g11 : G11 F d g
  h_y : y.nm ≤ Cy * (d : ℝ) ^ (-F.γ)
  h_i : InI M F q d μ
  h_j : j ≤ Jd F q d
  h_s : s₀ ≤ u
  h_d : u ≤ d / 2
  h_uj : u ≤ 2 * Rj F q j ∨ j = Jd F q d
  h_lc : ∀ i < j, Rj F q i ≤ Real.log (2 + u) ^ F.M₀ → LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow
  h_c17 : ∀ i < j, Real.log (2 + u) ^ F.M₀ < Rj F q i → C17 M F q C17c μ i y g ∧ C17 M F q C17c μ i Fld.zero g
  h_inp : Inp rk M F q s₀ μ m (min u (CK * Real.log (1 / g) ^ (1 / F.ξ)))
/-- graph, flags and extra test of (Fa) -/
structure Tst7 (rk : RankRule) (M : Model) (F : Fix3) (q : Par) (μ m Λ u : ℝ) (Q : Box) (lam : Record) (G : Graph) (Fl : List Flag) (e : Flag) : Prop where
  caps : lam.caps.Perm (capsOf rk Q G)
  ok : GraphOk Q G
  base : CapBase G
  ch : ∀ i, Λ - u ^ (-F.X.P₀.δ) ≤ (G.edge i).charge
  fl : FlagsOk (prm M F q μ m) q.r₀ u Q Fl
  law : ∑' ph, e.law ph = 1
  deep : Q.gdeep e.x (F.X.d * u)
  B : (F.X.P₀.B : ℝ) ≤ e.r
  r1 : F.X.P₀.K * e.r ≤ u
  r2 : u ≤ 2 * F.X.P₀.K ^ 2 * e.r

/-- NAMED. Range 1, `H < c_* u^{ξ₁}`: Theorem B.13 and Lemma B.12 for the actual kernels; no local input. For `u ≥ 3D_f/2` the bracket in
(B24) is at most a microscopic multiple of `u³` (all other powers are below 3 and `D_f` is large); below, the constant depends on `𝖡` -/
def Scr7 (rk : RankRule) (M : Model) : Prop := ∃ Cs > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow : ℝ, ∃ C' > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ CK μ m d g y j u, d0 ≤ d →
  Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → Real.log (1 / g) < cstar F.X.P₀ * u ^ F.ξ → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u →
  Adm (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
  (3 / 2 * q.Df ≤ u → ∀ G Fl e, Tst7 rk M F q μ m (q.Λ + 1) u Q lam G Fl e →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk (prm M F q μ m) (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u))) * Zact M F q μ m j y g ext Q lam) ∧
  (3 / 2 * q.Df ≤ u → er (Real.exp (-(Cs * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam) ∧
  er (Real.exp (-(C' * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam
/-- NAMED. Range 2: (i)-(iv) for the numerator, (i), (v) for the denominator. `c1p ≤ 1` is the constant `C₁` of the pin term in (S2); reference at the parameter `H - c1p`. -/
def Cmp7 (rk : RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow CK : ℝ, ∃ t : Thr, ∃ c1p, 0 ≤ c1p ∧ c1p ≤ 1 ∧ ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
  ∀ μ m d g y j u, d0 ≤ d → Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → 3 / 2 * q.Df ≤ u → cstar F.X.P₀ * u ^ F.ξ ≤ Real.log (1 / g) →
  LocAt M F q rk μ m u → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
  let P := prm M F q μ m
  let g' := gOf (er (Real.log (1 / g) - c1p))
  let Zr := Zo P g' 0 (Pref M F q μ u) ext Q lam
  er (Real.exp (-(1 / 8 * (u ^ (-F.X.P₀.δ) * TT P (Hof g) u)))) * Zr ≤ Zact M F q μ m j y g ext Q lam ∧
  ∀ G Fl e, Tst7 rk M F q μ m (q.Λ + 1) u Q lam G Fl e →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk P (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (C * (u ^ 2 + 1))) * Zw rk P g' 0 (Pref M F q μ u) ext Q lam (lowG G) (Hof g) Fl (fun fl => e.prob rk P (Hof g) ⟨Q, lam, lowG G, fl, false⟩) +
      er (Real.exp (-(u ^ 3))) * Zr
/-- NAMED. Terminal sides: Theorem D.4 with zero potential and zero field, Jensen -/
def Term7 (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow : ℝ, ∃ C' > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ CK μ m d g y j u, d0 ≤ d →
  Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → u ≤ 3 * q.Df → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
  er (Real.exp (-(C' * q.Df ^ (3 + 7 * F.σ)))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam

/-! ## numbers -/

/-- `u^{-δ}T_u ≥ u^{2+49σ}` and `T_u ≤ u^{3-2θ₁}`, with the consequences used -/
theorem sizes7 (hX : FHG.FixOk F.X) (C : ℝ) : ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u → ∀ (H : ℝ≥0∞) (μ m : ℝ),
    C * (u ^ 2 + 1) ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u / 8 ∧ 8 ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u ∧
    u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u ≤ u ^ 3 ∧ F.X.Cadm * TT (prm M F q μ m) H u ≤ u ^ 3 ∧ 1 ≤ cstar F.X.P₀ * u ^ F.ξ * u ^ (-F.X.P₀.δ) := by
  have g := hX.g11
  have σ0 := g.1
  have δe : F.X.P₀.δ = F.X.P₀.σ / 8 := rfl
  have ex : (2 : ℝ) < 3 - 2 * F.X.P₀.γ - F.X.P₀.δ := by rw [δe]; linarith [g.2.1]
  have θ0 : 0 < F.X.P₀.θ₁ := by linarith [g.2.2.2.2.1]
  have θγ := hX.g12.2.2
  have pow := fun (c : ℝ) => (tendsto_rpow_atTop (show 0 < 3 - 2 * F.X.P₀.γ - F.X.P₀.δ - 2 by linarith)).eventually_ge_atTop c
  have e4 := (tendsto_rpow_atTop (show 0 < 2 * F.X.P₀.θ₁ by linarith)).eventually_ge_atTop F.X.Cadm
  have cs : 0 < cstar F.X.P₀ := by unfold cstar; have : 0 < 4 * (F.X.P₀.K : ℝ) ^ 2 + 8 := by positivity
                                   exact Real.rpow_pos_of_pos this _
  have e5 := (tendsto_rpow_atTop (show 0 < F.ξ - F.X.P₀.δ by rw [δe]; unfold Fix3.ξ; linarith [g.2.2.2.2.2.1])).eventually_ge_atTop (1 / cstar F.X.P₀)
  obtain ⟨U, hU⟩ := eventually_atTop.1 ((((pow (16 * |C| + 8)).and e4).and e5).and (eventually_ge_atTop 1))
  refine ⟨max U 1, le_max_right _ _, fun u hu H μ m => ?_⟩
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, u1⟩ := hU u ((le_max_left _ _).trans hu)
  have u0 : 0 < u := by linarith
  have am1 : u ^ (-F.X.P₀.γ) ≤ amp (prm M F q μ m) H u := le_max_left _ _
  have am2 : amp (prm M F q μ m) H u ≤ u ^ (-F.X.P₀.θ₁) :=
    max_le (Real.rpow_le_rpow_of_exponent_le u1 (neg_le_neg θγ.le)) (min_le_left _ _)
  have x0 : 0 < u ^ (-F.X.P₀.γ) := by positivity
  have δ1 : u ^ (-F.X.P₀.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos u1 (by rw [δe]; linarith)
  have T1 : u ^ (3 - 2 * F.X.P₀.γ) ≤ TT (prm M F q μ m) H u := by
    have : u ^ (3 - 2 * F.X.P₀.γ) = (u ^ (-F.X.P₀.γ)) ^ 2 * u ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul u0.le, ← Real.rpow_add u0]; congr 1; push_cast; ring
    rw [this]; unfold TT; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0.le am1 2) (by positivity)
  have T2 : TT (prm M F q μ m) H u * u ^ (2 * F.X.P₀.θ₁) ≤ u ^ 3 := by
    have : (u ^ (-F.X.P₀.θ₁)) ^ 2 * u ^ (2 * F.X.P₀.θ₁) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul u0.le, ← Real.rpow_add u0]; push_cast; rw [show -F.X.P₀.θ₁ * 2 + 2 * F.X.P₀.θ₁ = 0 by ring, Real.rpow_zero]
    calc _ ≤ (u ^ (-F.X.P₀.θ₁)) ^ 2 * u ^ 3 * u ^ (2 * F.X.P₀.θ₁) := by
          unfold TT; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (x0.le.trans am1) am2 2) (by positivity)) (by positivity)
      _ = ((u ^ (-F.X.P₀.θ₁)) ^ 2 * u ^ (2 * F.X.P₀.θ₁)) * u ^ 3 := by ring
      _ = _ := by rw [this, one_mul]
  have T0 : 0 ≤ TT (prm M F q μ m) H u := by unfold TT; positivity
  have T3 : TT (prm M F q μ m) H u ≤ u ^ 3 := by
    have := Real.one_le_rpow u1 (show 0 ≤ 2 * F.X.P₀.θ₁ by linarith); nlinarith
  have X1 : (16 * |C| + 8) * u ^ 2 ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u := by
    have e : u ^ (-F.X.P₀.δ) * u ^ (3 - 2 * F.X.P₀.γ) = u ^ (3 - 2 * F.X.P₀.γ - F.X.P₀.δ - 2) * u ^ 2 := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add u0, ← Real.rpow_add u0]; congr 1; push_cast; ring
    calc _ ≤ u ^ (3 - 2 * F.X.P₀.γ - F.X.P₀.δ - 2) * u ^ 2 := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ = _ := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left T1 (by positivity)
  have u2 : 1 ≤ u ^ 2 := one_le_pow₀ u1
  have c0 := abs_nonneg C
  refine ⟨?_, by nlinarith, by nlinarith [show 0 < u ^ (-F.X.P₀.δ) by positivity], by nlinarith, ?_⟩
  · have : C * (u ^ 2 + 1) ≤ |C| * (u ^ 2 + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    nlinarith
  · have : u ^ F.ξ * u ^ (-F.X.P₀.δ) = u ^ (F.ξ - F.X.P₀.δ) := by rw [← Real.rpow_add u0]; rfl
    rw [mul_assoc, this]; rw [div_le_iff₀ cs] at a3; linarith

/-- Lemma F.1 as a lower bound of the integral -/
theorem low_er {x h : ℝ} (h0 : 0 ≤ h) {Z : ℝ≥0∞} {k : ℤ} (H : (x : EReal) ≤ logZ Z + (Hm (er h) k : EReal)) : er (Real.exp (x - h * k.natAbs)) ≤ Z := by
  have e : (Hm (er h) k : EReal) = ((h * k.natAbs : ℝ) : EReal) := by
    have : Hm (er h) k = ENNReal.ofReal (h * k.natAbs) := by
      unfold Hm; rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_natCast]
    rw [this, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  rw [e] at H
  unfold logZ at H
  split_ifs at H with a b
  · rw [EReal.bot_add] at H; exact absurd H (not_le.2 (EReal.bot_lt_coe _))
  · rw [b]; exact le_top
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff] at H
    have p := ENNReal.toReal_pos a b
    refine (ENNReal.ofReal_le_iff_le_toReal b).2 ?_
    rw [← Real.exp_log p]; exact Real.exp_le_exp.2 (by linarith)

theorem erg {g : ℝ} (g0 : 0 < g) (k : ℕ) : er g ^ k = er (Real.exp (-(Real.log (1 / g) * k))) := by
  have : g = Real.exp (-Real.log (1 / g)) := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log g0]
  conv_lhs => rw [this]
  unfold er; rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; ring_nf

set_option maxHeartbeats 2000000 in
/-- **Lemma G.7** -/
theorem G7v_of (hrk : RkCh rk) (hP : Pbd M) (h1 : Scr7 rk M) (h2 : Cmp7 rk M) (h3 : Term7 rk M) : G_7v rk M := by
  obtain ⟨Cp, hCp, hP⟩ := hP
  obtain ⟨Cs, hCs, h1⟩ := h1
  obtain ⟨C, hC, h2⟩ := h2
  refine ⟨Cs + 4 * Cp + 2, by positivity, fun Clow hCl F hF hτ s₀ C17c => ?_⟩
  have ξ0 : 0 < F.ξ := by have a := hF.x.g11; unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]
  have cs : 0 < cstar F.X.P₀ := by unfold cstar; exact Real.rpow_pos_of_pos (by positivity) _
  set CK := (1 / cstar F.X.P₀) ^ (1 / F.ξ) with hCK
  obtain ⟨tp, hP⟩ := hP F hF hτ
  obtain ⟨C'', hC'', t1, h1⟩ := h1 F hF hτ s₀ C17c Clow
  obtain ⟨t2, c1, c10, c11, h2⟩ := h2 F hF hτ s₀ C17c Clow CK
  obtain ⟨C', hC', t3, h3⟩ := h3 F hF hτ s₀ C17c Clow
  obtain ⟨U, U1, hU⟩ := sizes7 (M := M) (F := F) (q := ⟨1, 1, 1, 1, 1, 1⟩) hF.x C
  have hU' : ∀ q : Par, ∀ u : ℝ, U ≤ u → ∀ (H : ℝ≥0∞) (μ m : ℝ), C * (u ^ 2 + 1) ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u / 8 ∧ 8 ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u ∧
    u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u ≤ u ^ 3 ∧ F.X.Cadm * TT (prm M F q μ m) H u ≤ u ^ 3 ∧ 1 ≤ cstar F.X.P₀ * u ^ F.ξ * u ^ (-F.X.P₀.δ) := fun q => hU
  refine ⟨max C' C'', lt_max_of_lt_left hC', CK, by positivity, ((tp.sup t1).sup (t2.sup t3)).sup ⟨U + b₀, fun _ _ _ _ => 0, 1, one_pos⟩, fun Cy hCy => ?_⟩
  obtain ⟨d1, h1⟩ := h1 Cy hCy
  obtain ⟨d2, h2⟩ := h2 Cy hCy
  obtain ⟨d3, h3⟩ := h3 Cy hCy
  obtain ⟨d4, hd4⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max (max d1 d2) (max d3 (max ⌈d4⌉₊ 1)), fun q hq μ m d g y j u hd hg hy hi hj us ud uj lc c17 N Q lam ext Qc Qs ad fi => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨dd1, dd2⟩, dd3, dd4, dd5⟩ := hd
  have D : Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u := ⟨hg, hy, hi, hj, us, ud, uj, lc, c17, N⟩
  have g0 : 0 < g := (Real.exp_pos _).trans_le hg.1
  have g1 : g < 1 := by have := hd4 d ((Nat.le_ceil _).trans (by exact_mod_cast dd4)); linarith [hg.2]
  have qdf : U + b₀ ≤ q.Df ∧ 1 ≤ q.Df := hq.right.Df
  have b0p : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have Ta : u ≤ 3 * q.Df → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
      er (Real.exp (-(max C' C'' * q.Df ^ (3 + 7 * F.σ)))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam := fun a Q lam ext b1 b2 b3 b4 =>
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith [qdf.2]) _))))) _).trans (h3 q hq.left.right.right CK μ m d g y j u dd3 D a Q lam ext b1 b2 b3 b4)
  have weak : ∀ c C, c ≤ C → 0 ≤ u → er (Real.exp (-(C * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ er (Real.exp (-(c * u ^ 3))) * er g ^ (netCount Q lam).natAbs := fun c C hc u0 =>
    mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))))) _
  have u0 : 0 ≤ u := by
    have := Qc; rw [← Qs]; (obtain ⟨-, -, -, h⟩ := this; rw [← h]; exact Q.hlen.le)
  rcases lt_or_ge (Real.log (1 / g)) (cstar F.X.P₀ * u ^ F.ξ) with r | r
  · obtain ⟨a, b, b'⟩ := h1 q hq.left.left.right CK μ m d g y j u dd1 D r Q lam ext Qc Qs ad fi
    exact ⟨fun hu G Fl e b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 => a hu G Fl e ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, ⟨fun hu => (weak Cs _ (by linarith) u0).trans (b hu), fun _ => (weak C'' _ (le_max_right _ _) u0).trans b'⟩,
      fun hu => Ta hu Q lam ext Qc Qs ad fi⟩
  · set L := Real.log (1 / g) with hL
    have L0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ g0]; linarith)
    have He : Hof g = er L := by unfold Hof; rw [if_neg g0.ne']
    -- `u` is in the range of the local inputs
    have uK : u ≤ CK * L ^ (1 / F.ξ) := by
      have : u ^ F.ξ ≤ 1 / cstar F.X.P₀ * L := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ cs]; linarith
      have h := Real.rpow_le_rpow (by positivity) this (show 0 ≤ 1 / F.ξ by positivity)
      rwa [← Real.rpow_mul u0, mul_one_div_cancel ξ0.ne', Real.rpow_one, Real.mul_rpow (by positivity) L0.le] at h
    have key : 3 / 2 * q.Df ≤ u → (∀ G Fl e, Tst7 rk M F q μ m (q.Λ + 1) u Q lam G Fl e →
        Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk (prm M F q μ m) (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
          er (Real.exp (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u))) * Zact M F q μ m j y g ext Q lam) ∧
        er (Real.exp (-(Clow * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam := by
      intro hu
      have Uu : U ≤ u := by linarith [qdf.1, qdf.2]
      have u1 : 1 ≤ u := by linarith
      have LA := N.1 u hu (le_min le_rfl uK)
      obtain ⟨s1, s2, s3, s4, s5⟩ := hU' q u Uu (Hof g) μ m
      obtain ⟨den, num⟩ := h2 q hq.left.right.left μ m d g y j u dd2 D hu r LA Q lam ext Qc Qs ad fi
      set X := u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u with hX
      set Zr := Zo (prm M F q μ m) (gOf (er (L - c1))) 0 (Pref M F q μ u) ext Q lam with hZr
      have δ0 : 0 < u ^ (-F.X.P₀.δ) := by positivity
      have cH : c1 ≤ u ^ (-F.X.P₀.δ) * L := by nlinarith
      have L1 : 0 ≤ L - c1 := by
        have : u ^ (-F.X.P₀.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos u1 (neg_nonpos.2 (by have := hF.x.g11.1; show 0 ≤ F.X.P₀.σ / 8; linarith))
        nlinarith
      have b9 : FHG.B9 (prm M F q μ m) u (Hof g) (er (L - c1)) := by
        rw [He]
        refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith)⟩
        have : er (1 - u ^ (-(prm M F q μ m).δ)) * er L = er ((1 - u ^ (-F.X.P₀.δ)) * L) := (ENNReal.ofReal_mul' L0.le).symm
        rw [this]; exact ENNReal.ofReal_le_ofReal (by linarith)
      have Hn : Hof g ≠ 0 := by rw [He]; exact (ENNReal.ofReal_pos.2 L0).ne'
      refine ⟨fun G Fl e T => ?_, ?_⟩
      · have bb : FHG.B10 (prm M F q μ m) u (Hof g) 0 := by
          unfold FHG.B10
          have : n3 (0 : Fin 3 → ℝ) = 0 := by unfold n3; simp
          rw [this]; exact le_min (by positivity) (mul_nonneg (by positivity) (le_trans (by positivity) (le_max_left (u ^ (-(prm M F q μ m).γ)) _)))
        have gl : GraphOk Q (lowG G) := ⟨T.ok.1, T.ok.2, T.ok.3, T.ok.4, T.ok.5, T.ok.6, T.ok.7, T.ok.8⟩
        have f := LA.asF Q (Hof g) (er (L - c1)) 0 lam ext (lowG G) Fl e Qc Qs Hn b9 bb ad.1 (by rw [capsOf_low hrk]; exact T.caps) fi gl T.base
          (fun i => by have := T.ch i; show _ ≤ (G.edge i).charge - 1; have e : (prm M F q μ m).δ = F.X.P₀.δ := rfl
                       rw [e]; linarith) T.fl T.law T.deep T.B T.r1 T.r2
        have n := num G Fl e T
        have E1 : er (Real.exp (C * (u ^ 2 + 1))) * er (Real.exp (-X)) * Zr + er (Real.exp (-(u ^ 3))) * Zr ≤ er (Real.exp (-(5 / 8 * X))) * Zr := by
          rw [er_exp_add, ← add_mul]
          refine mul_le_mul_right' ?_ _
          have : er (Real.exp (C * (u ^ 2 + 1) + -X)) + er (Real.exp (-(u ^ 3))) = er (Real.exp (C * (u ^ 2 + 1) + -X) + Real.exp (-(u ^ 3))) :=
            (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).symm
          rw [this]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 : Real.exp (C * (u ^ 2 + 1) + -X) ≤ Real.exp (-(5 / 8 * X) - 1) := Real.exp_le_exp.2 (by linarith)
          have a2 : Real.exp (-(u ^ 3)) ≤ Real.exp (-(5 / 8 * X) - 1) := Real.exp_le_exp.2 (by linarith)
          have a3 : Real.exp (-(5 / 8 * X)) = Real.exp (-(5 / 8 * X) - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
          have a4 := Real.add_one_le_exp (1 : ℝ)
          rw [a3]; nlinarith [Real.exp_pos (-(5 / 8 * X) - 1)]
        have e58 : er (Real.exp (-(5 / 8 * X))) = er (Real.exp (-(1 / 2 * X))) * er (Real.exp (-(1 / 8 * X))) := by
          rw [er_exp_add]; congr 2; ring
        calc _ ≤ _ := n
          _ ≤ er (Real.exp (C * (u ^ 2 + 1))) * (er (Real.exp (-X)) * Zr) + er (Real.exp (-(u ^ 3))) * Zr := add_le_add_right (mul_le_mul_left' f _) _
          _ = er (Real.exp (C * (u ^ 2 + 1))) * er (Real.exp (-X)) * Zr + er (Real.exp (-(u ^ 3))) * Zr := by rw [mul_assoc]
          _ ≤ er (Real.exp (-(5 / 8 * X))) * Zr := E1
          _ = er (Real.exp (-(1 / 2 * X))) * (er (Real.exp (-(1 / 8 * X))) * Zr) := by rw [e58, mul_assoc]
          _ ≤ er (Real.exp (-(1 / 2 * X))) * Zact M F q μ m j y g ext Q lam := mul_le_mul_left' den _
          _ = _ := by rw [hX, ← mul_assoc (1 / 2 : ℝ)]
      · have cc : er (cstar (prm M F q μ m) * u ^ (prm M F q μ m).ξ₁) ≤ Hof g := by rw [He]; exact ENNReal.ofReal_le_ofReal r
        have lo := low_er L1 (LA.low Q (Hof g) (er (L - c1)) lam ext Qc Qs cc b9 ad fi)
        have pb := hP q hq.left.left.left d μ m (by exact_mod_cast dd5) hi
        have vol : 0 ≤ Q.vol ∧ Q.vol ≤ 4 * u ^ 3 := by
          obtain ⟨-, c1', c2', c3'⟩ := Qc
          have l0 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
          have l2 : (Q.L1 : ℝ) ≤ 2 * u := by have := (abs_le.1 c2').2; rw [Qs] at this; linarith [qdf.1]
          have : Q.vol = (Q.L1 : ℝ) ^ 2 * u := by unfold Box.vol; rw [← c1', c3', Qs]; ring
          rw [this]
          exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0 l2 2) u0]⟩
        rw [erg g0, er_exp_add]
        refine le_trans ?_ den
        refine le_trans ?_ (mul_le_mul_left' lo _)
        rw [er_exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have p1 := (abs_le.1 pb).1
        have u3 : 0 ≤ u ^ 3 := by positivity
        have k0 : (0 : ℝ) ≤ (netCount Q lam).natAbs := Nat.cast_nonneg _
        have v1 := mul_le_mul_of_nonneg_right p1 vol.1
        have v2 := mul_le_mul_of_nonneg_left vol.2 hCp.le
        have v3 := mul_le_mul_of_nonneg_right hCl u3
        have v4 := mul_nonneg c10 k0
        have v5 := mul_nonneg hCs.le u3
        linarith [sub_mul L c1 ((netCount Q lam).natAbs : ℝ)]
    refine ⟨fun hu G Fl e b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 => (key hu).1 G Fl e ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, ⟨fun hu => (key hu).2, fun h => absurd h (not_lt.2 r)⟩, fun hu => Ta hu Q lam ext Qc Qs ad fi⟩

end FHGR
#print axioms FHGR.sizes7
#print axioms FHGR.G7v_of
