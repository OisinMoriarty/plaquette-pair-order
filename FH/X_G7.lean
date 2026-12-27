/-
FH.X_G7: Lemma G.7, Theorems G.8, G.9 with `m ∈ ∂p_∞(μ)` among the standing data of Lemma G.7 (`Dat7`). The proofs are those of FH.U_G7, FH.W_G8, FH.W_G9.
No axioms, no `sorry`.
-/
import FH.W_G9
import FH.U_G7
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.X
open FHG FHGR.U.W
open FH hiding RankRule MPot Marks PotOkM Graph Flag cstar ExtM Adm er n3
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- `FHGR.U.G7c` for `m ∈ ∂p_∞(μ)` -/
def G7c (rk : RankRule) (M : Model) (Clow : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ C17c : ℝ, ∃ C' > 0, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0,
  ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (g : ℝ) (y : Fld) (j : ℕ) (u : ℝ), d0 ≤ d → G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
  InI M F q d μ → Sub M q.ε μ m → j ≤ Jd F q d → s₀ ≤ u → u ≤ d / 2 → (u ≤ 2 * Rj F q j ∨ j = Jd F q d) →
  (∀ i < j, Rj F q i ≤ Real.log (2 + u) ^ F.M₀ → LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) →
  (∀ i < j, Real.log (2 + u) ^ F.M₀ < Rj F q i → C17 M F q C17c μ i y g ∧ C17 M F q C17c μ i Fld.zero g) →
  Inp rk M F q s₀ μ m (min u (CK * Real.log (1 / g) ^ (1 / F.ξ))) → Loc7 rk M F q Clow C' μ m j y g u
def G_7v (rk : RankRule) (M : Model) : Prop := ∃ Cs > 0, ∀ Clow, Cs ≤ Clow → G7c rk M Clow
/-- standing data of Lemma G.7 -/
structure Dat7 (rk : RankRule) (M : Model) (F : Fix3) (q : Par) (s₀ C17c CK Clow Cy : ℝ) (μ m : ℝ) (d : ℕ) (g : ℝ) (y : Fld) (j : ℕ) (u : ℝ) : Prop where
  h_g11 : G11 F d g
  h_y : y.nm ≤ Cy * (d : ℝ) ^ (-F.γ)
  h_i : InI M F q d μ
  /-- NEW: `m ∈ ∂p_∞(μ)` (standing in Part G); without it the slope factor breaks the lower bounds -/
  h_sub : Sub M q.ε μ m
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
def Scr7 (rk : RankRule) (M : Model) : Prop := ∃ Cs > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow : ℝ, ∃ C' > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ CK μ m d g y j u, d0 ≤ d →
  Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → Real.log (1 / g) < cstar F.X.P₀ * u ^ F.ξ → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u →
  Adm (prm M F q μ m) (Hof g) Q lam → ExtOk ext Q lam →
  (3 / 2 * q.Df ≤ u → ∀ G Fl e, Tst7 rk M F q μ m (q.Λ + 1) u Q lam G Fl e →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk (prm M F q μ m) (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u))) * Zact M F q μ m j y g ext Q lam) ∧
  (3 / 2 * q.Df ≤ u → er (Real.exp (-(Cs * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam) ∧
  er (Real.exp (-(C' * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam
/-- NAMED. Range 2: (i)-(iv) for the numerator, (i), (v) for the denominator. `c1p ≤ 1` is the constant `C₁` of the pin term in (S2); reference at the parameter `H - c1p`. R5: `CK ≥ (1/c_*)^{1/ξ₁}`, the value for which `G7v_of` uses it (then the reference is in the range of the local inputs) -/
def Cmp7 (rk : RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow CK : ℝ, (1 / cstar F.X.P₀) ^ (1 / F.ξ) ≤ CK → ∃ t : Thr, ∃ c1p, 0 ≤ c1p ∧ c1p ≤ 1 ∧ ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
  ∀ μ m d g y j u, d0 ≤ d → Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → 3 / 2 * q.Df ≤ u → cstar F.X.P₀ * u ^ F.ξ ≤ Real.log (1 / g) →
  LocAt M F q rk μ m u → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ExtOk ext Q lam →
  let P := prm M F q μ m
  let g' := gOf (er (Real.log (1 / g) - c1p))
  let Zr := Zo P g' 0 (Pref M F q μ u) ext Q lam
  er (Real.exp (-(1 / 8 * (u ^ (-F.X.P₀.δ) * TT P (Hof g) u)))) * Zr ≤ Zact M F q μ m j y g ext Q lam ∧
  ∀ G Fl e, Tst7 rk M F q μ m (q.Λ + 1) u Q lam G Fl e →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk P (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (C * (u ^ 2 + 1))) * Zw rk P g' 0 (Pref M F q μ u) ext Q lam (lowG G) (Hof g) Fl (fun fl => e.prob rk P (Hof g) ⟨Q, lam, lowG G, fl, false⟩) +
      er (Real.exp (-(u ^ 3))) * Zr
/-- NAMED. Terminal sides: Theorem D.4 with zero potential and zero field, Jensen -/
def Term7 (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow : ℝ, ∃ C' > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ CK μ m d g y j u, d0 ≤ d →
  Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → u ≤ 3 * q.Df → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ExtOk ext Q lam →
  er (Real.exp (-(C' * q.Df ^ (3 + 7 * F.σ)))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam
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
  obtain ⟨t2, c1, c10, c11, h2⟩ := h2 F hF hτ s₀ C17c Clow CK le_rfl
  obtain ⟨C', hC', t3, h3⟩ := h3 F hF hτ s₀ C17c Clow
  obtain ⟨U, U1, hU⟩ := sizes7 (M := M) (F := F) (q := ⟨1, 1, 1, 1, 1, 1⟩) hF.x C
  have hU' : ∀ q : Par, ∀ u : ℝ, U ≤ u → ∀ (H : ℝ≥0∞) (μ m : ℝ), C * (u ^ 2 + 1) ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u / 8 ∧ 8 ≤ u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u ∧
    u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) H u ≤ u ^ 3 ∧ F.X.Cadm * TT (prm M F q μ m) H u ≤ u ^ 3 ∧ 1 ≤ cstar F.X.P₀ * u ^ F.ξ * u ^ (-F.X.P₀.δ) := fun q => hU
  refine ⟨max C' C'', lt_max_of_lt_left hC', CK, by positivity, ((tp.sup t1).sup (t2.sup t3)).sup ⟨U + b₀, fun _ _ _ _ => 0, 1, one_pos⟩, fun Cy hCy => ?_⟩
  obtain ⟨d1, h1⟩ := h1 Cy hCy
  obtain ⟨d2, h2⟩ := h2 Cy hCy
  obtain ⟨d3, h3⟩ := h3 Cy hCy
  obtain ⟨d4, hd4⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max (max d1 d2) (max d3 (max ⌈d4⌉₊ 1)), fun q hq μ m d g y j u hd hg hy hi hsu hj us ud uj lc c17 N Q lam ext Qc Qs ad fi => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨dd1, dd2⟩, dd3, dd4, dd5⟩ := hd
  have D : Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u := ⟨hg, hy, hi, hsu, hj, us, ud, uj, lc, c17, N⟩
  have g0 : 0 < g := (Real.exp_pos _).trans_le hg.1
  have g1 : g < 1 := by have := hd4 d ((Nat.le_ceil _).trans (by exact_mod_cast dd4)); linarith [hg.2]
  have qdf : U + b₀ ≤ q.Df ∧ 1 ≤ q.Df := hq.right.Df
  have b0p : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have Ta : u ≤ 3 * q.Df → ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ExtOk ext Q lam →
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
        have gl : GraphOk Q (lowG G) := ⟨⟨T.ok.lab, T.ok.kind, T.ok.ends, T.ok.src, T.ok.inc, T.ok.cap, T.ok.dist, T.ok.rule⟩, T.ok.noiso, T.ok.base, T.ok.hist⟩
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

set_option maxHeartbeats 3000000 in
/-- **Theorem G.8** -/
theorem G8_of (h7 : G_7v rk M) (h10 : C10zS rk M) (h0 : LC0S rk M) (hc : ClearS rk M) : G_8S rk M := by
  obtain ⟨Cs, hCs, h7⟩ := h7
  obtain ⟨C0, hC0, h0⟩ := h0
  set Clow := max Cs C0 with hCl
  refine ⟨Clow, lt_max_of_lt_left hCs, fun F hF hτ s₀ => ?_⟩
  obtain ⟨C17c, t1, h10⟩ := h10 Clow (lt_max_of_lt_left hCs) F hF hτ
  obtain ⟨t2, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C', -, CK, -, t3, h7⟩ := h7 Clow (le_max_left _ _) F hF hτ s₀ C17c
  obtain ⟨d0, h7⟩ := h7 1 one_pos
  obtain ⟨t4, hc⟩ := hc F hF hτ s₀ Clow C'
  obtain ⟨d1, hd1⟩ := log_small F.M
  -- threshold on `R₀` that makes `d` large
  set K : ℝ := Real.log (2 + max (max (d0 : ℝ) d1) (max 1 (2 ^ (1 / F.γ)))) ^ F.M + 1 with hK
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ⟨0, fun Df _ _ _ => max (3 / 2 * Df) (max s₀ K), 1, one_pos⟩, fun q hq μ m d g hi hs hg hin => ?_⟩
  have q1 := hq.left.left.left; have q2 := hq.left.left.right; have q3 := hq.left.right.left; have q4 := hq.left.right.right
  have r := hq.right.R.2
  simp only [max_le_iff] at r
  obtain ⟨r1, r2, r3⟩ := r
  have Df := hq.Df.2
  have R0 : 0 ≤ q.R₀ := by linarith
  have big : ∀ j < Jd F q d, max (max (d0 : ℝ) d1) (max 1 (2 ^ (1 / F.γ))) < d := fun j hj => by
    by_contra h
    have a := (Rj_ge hF.ok R0 j).trans (Rj_lt hj)
    have M0 : 0 ≤ F.M := by have := hF.s; nlinarith [this.1, this.2.2.2.1]
    have b : Real.log (2 + d) ^ F.M ≤ Real.log (2 + max (max (d0 : ℝ) d1) (max 1 (2 ^ (1 / F.γ)))) ^ F.M :=
      Real.rpow_le_rpow (Real.log_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith)) (Real.log_le_log (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith) (by linarith [not_lt.1 h])) M0
    linarith
  have zero : ∀ i < Jd F q d, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow := fun i hj =>
    LC.mono (R0.trans (Rj_ge hF.ok R0 i)) (h0 q q2 μ m d i (((le_max_left _ _).trans (le_max_right _ _)).trans (big i hj).le) hi hs hj (hin.mono (by linarith [Rj_lt hj]))) (le_max_right _ _)
  rcases hg with hg | rfl
  swap
  · exact zero
  have g0 : 0 < g := lt_of_lt_of_le (Real.exp_pos _) hg.1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have B := big j hj
    simp only [max_lt_iff] at B
    obtain ⟨⟨B1, B2⟩, B3, B4⟩ := B
    have g1 : g ≤ 1 := by
      have γ0 := hF.gpos
      have a : (2 : ℝ) ≤ (d : ℝ) ^ F.γ := by
        have := Real.rpow_le_rpow (by positivity) B4.le γ0.le
        rwa [← Real.rpow_mul zero_le_two, one_div, inv_mul_cancel₀ γ0.ne', Real.rpow_one] at this
      have b : (d : ℝ) ^ (-F.γ) ≤ 2⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]; exact inv_anti₀ two_pos a
      linarith [hg.2]
    have J2 : 2 * Rj F q j ≤ d / 2 := by linarith [Rj_lt hj, hd1 d B2.le]
    have loc : ∀ u, s₀ ≤ u → u ≤ 2 * Rj F q j → Loc7 rk M F q Clow C' μ m j Fld.zero g u := fun u u1 u2 =>
      h7 q q3 μ m d g Fld.zero j u (by exact_mod_cast B1.le) hg (by rw [zero_nm]; positivity) hi hs hj.le u1 (u2.trans J2) (Or.inl u2)
        (fun i hij _ => ⟨ih i hij (hij.trans hj), zero i (hij.trans hj)⟩)
        (fun i hij _ => by
          have := h10 q q1 μ m d i g (by exact_mod_cast B3.le) hi hs g0.le g1 fun k hk => ih k (lt_of_le_of_lt hk hij) ((lt_of_le_of_lt hk hij).trans hj)
          exact ⟨this, this⟩)
        (hin.mono ((min_le_left _ _).trans (by linarith [Rj_lt hj])))
    have cl := hc q q4 μ m d j g hi hs hg hj (fun i hij => ⟨ih i hij (hij.trans hj), zero i (hij.trans hj)⟩) loc
    refine fun Q lam ext h1 h2 h3 h4 h5 h6 => ⟨cl Q lam ext h1 h2 h3 h4 h5 h6, ?_⟩
    have R := Rj_ge hF.ok R0 j
    have := (loc Q.s (by linarith) h3 Q lam ext h1 rfl ⟨h4, fun a ha hk => absurd (h5 a ha) (by rw [hk]; decide)⟩ h6).2.1.1 (by linarith)
    rwa [Zact_zero] at this
set_option maxHeartbeats 3000000 in
/-- **Theorem G.9** -/
theorem G9_of (hM : 0 < M.τ) (h7 : G_7v rk M) (h8 : G_8S rk M) (hy : C10yS rk M) (ha : TopStepS rk M) (hb : TraceB rk M) (hi : Id19 M) (hp : PinOffS rk M)
    (h1 : G1per M) : G_9 rk M := by
  obtain ⟨Cs, hCs, h7⟩ := h7
  obtain ⟨C8, hC8, h8⟩ := h8
  obtain ⟨CB, hCB, hb⟩ := hb
  obtain ⟨CI, hCI, hi⟩ := hi
  obtain ⟨C1, hC1, h1⟩ := h1
  set Clow := max Cs C8 with hCl
  have Cl0 : 0 < Clow := lt_max_of_lt_left hCs
  refine ⟨CB + C1 + 5, by positivity, fun F hF hτ s₀ => ?_⟩
  have Cp1 := hF.cp
  obtain ⟨κ0, ξ0, γ0⟩ := exps9 hF.ok
  obtain ⟨t8, h8⟩ := h8 F hF hτ s₀
  obtain ⟨C17c, ty, hy⟩ := hy Clow Cl0 F hF hτ
  obtain ⟨C', -, CK, hCK, t7, h7⟩ := h7 Clow (le_max_left _ _) F hF hτ s₀ C17c
  obtain ⟨ta, ha⟩ := ha F hF hτ s₀ Clow C'
  obtain ⟨tb, hb⟩ := hb F hF hτ Clow Cl0
  obtain ⟨tp, hp⟩ := hp F hF hτ Clow Cl0
  obtain ⟨tg, h1⟩ := h1 F hF hτ
  refine ⟨CK, hCK, ((t8.sup ty).sup (t7.sup ta)).sup (tb.sup (tp.sup tg)), fun Cy hCy n => ?_⟩
  obtain ⟨dy, hy⟩ := hy Cy hCy
  obtain ⟨d7, h7⟩ := h7 Cy hCy
  obtain ⟨da, ha⟩ := ha Cy hCy
  obtain ⟨n', dp, hp⟩ := hp Cy hCy n
  obtain ⟨db, hbn⟩ := hb Cy hCy n
  obtain ⟨db', hbm⟩ := hb Cy hCy (n + n' + 2)
  set CC := CB * F.Cp with hCC
  have CC0 : 0 < CC := by positivity
  set B := F.Cp * (8 * M.τ * CC + 1 + CI + 2 * CC) with hB
  have B0 : 0 < B := by positivity
  obtain ⟨d2, hd2⟩ := big_ev hF.ok hCK B0 (n + n')
  refine ⟨max (max (max dy d7) (max da dp)) (max (max db db') (max d2 8)), fun q hq μ m d J hd H => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨ddy, dd7⟩, dda, ddp⟩, ⟨ddb, ddb'⟩, dd2, dd8⟩ := hd
  obtain ⟨T, I, SB, N⟩ := H
  have b := hd2 d dd2
  have q8 := hq.left.left.left; have qy := hq.left.left.right; have q7 := hq.left.right.left; have qa := hq.left.right.right
  have qb := hq.right.left; have qp := hq.right.right.left
  have R0 : 0 ≤ q.R₀ := (Real.exp_pos _).le.trans (hq.r.trans hq.R.1)
  have d8 : (8 : ℝ) ≤ d := by exact_mod_cast dd8
  have dpos : (0 : ℝ) < d := by linarith
  have w0 : 0 < wd F d := Real.exp_pos _
  have w1 : 2 * wd F d ≤ 1 := by linarith [b.w2, b.g1]
  have Gw : G11 F d (wd F d) := ⟨le_rfl, by linarith [b.w2]⟩
  have G2w : G11 F d (2 * wd F d) := ⟨by linarith, by linarith [b.w2]⟩
  have LCall : ∀ g, (G11 F d g ∨ g = 0) → ∀ j < Jd F q d, LC rk M F q μ m j g (q.Λ + 1) 1 Clow := fun g hg j hj =>
    LC.mono (R0.trans (Rj_ge hF.ok R0 j)) (h8 q q8 μ m d g I SB hg (N.mono b.lg) j hj) (le_max_right _ _)
  have z0 : (Fld.zero).nm ≤ Cy * (d : ℝ) ^ (-F.γ) := by rw [zero_nm]; positivity
  -- (a)
  have A : ∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
      C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J := by
    intro g y hg hyn
    have g0 : 0 < g := w0.trans_le hg.1
    have lg1 : Real.log (1 / g) ≤ (d : ℝ) ^ F.κs := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log w0 hg.1
      unfold wd at this; rw [Real.log_exp] at this; linarith
    have lg0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ g0]; linarith [hg.2, b.g1])
    have lg : CK * Real.log (1 / g) ^ (1 / F.ξ) ≤ CK * (d : ℝ) ^ (F.κs / F.ξ) := by
      refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow lg0 lg1 (by positivity)).trans_eq ?_) hCK.le
      rw [← Real.rpow_mul dpos.le]; ring_nf
    have c17 : ∀ y' : Fld, y'.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → ∀ i < Jd F q d, C17 M F q C17c μ i y' g := fun y' hy' i hi' =>
      hy q qy μ m d i g y' ddy I SB hg hi' hy' fun k hk => LCall g (Or.inl hg) k (hk.trans_lt hi')
    refine ha q qa μ m d J g y dda T I SB hg hyn (fun i hi' => ⟨LCall g (Or.inl hg) i hi', LCall 0 (Or.inr rfl) i hi'⟩) fun u u1 u2 => h7 q q7 μ m d g y (Jd F q d) u dd7 hg hyn I SB le_rfl u1 u2 (Or.inr rfl)
      (fun i hi' _ => ⟨LCall g (Or.inl hg) i hi', LCall 0 (Or.inr rfl) i hi'⟩) (fun i hi' _ => ⟨c17 y hyn i hi', c17 _ z0 i hi'⟩)
      (N.mono ((min_le_right _ _).trans lg))
  have Bn := hbn q qb μ m d J ddb T I SB LCall A
  have Bm := hbm q qb μ m d J ddb' T I SB LCall A
  obtain ⟨i1, i2, i3⟩ := hi F q hF hτ hq.e.1 μ m d J (by omega) T
  -- volume
  have J1 : (d : ℝ) ≤ J := by exact_mod_cast T.2.2.1
  set V := tvol d J with hV
  have V1 : (d : ℝ) ^ 3 ≤ V := by
    rw [hV]; unfold tvol; calc (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left J1 (by positivity)
  have V2 : V ≤ F.Cp * (d : ℝ) ^ 3 := by
    rw [hV]; unfold tvol; calc (d : ℝ) ^ 2 * J ≤ (d : ℝ) ^ 2 * (F.Cp * d) := mul_le_mul_of_nonneg_left T.2.2.2 (by positivity)
      _ = _ := by ring
  have V8 : 8 ≤ V := by
    have : (8 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) d8 3
    norm_num at this; linarith
  have V0 : 0 < V := by linarith
  have lP : ∀ y g, V * Pd M q μ m d J y g = Real.log (M.Zex q.ε μ (2 * m) d J y g) := fun y g => by unfold Pd; rw [← hV]; field_simp
  -- powers
  set δ := (d : ℝ) ^ (-((n + n' + 2 : ℕ) : ℝ)) with hδ
  have pw : ∀ k : ℕ, (d : ℝ) ^ (-(k : ℝ)) = ((d : ℝ) ^ k)⁻¹ := fun k => by rw [Real.rpow_neg dpos.le, Real.rpow_natCast]
  have δa : ∀ k : ℕ, k ≤ n + n' → δ ≤ (d : ℝ) ^ (-(k : ℝ)) / 64 := fun k hk => by
    rw [hδ, pw, pw]
    have e : (d : ℝ) ^ (n + n' + 2) = (d : ℝ) ^ (n + n') * (d : ℝ) ^ 2 := by rw [← pow_add]
    have a1 : (d : ℝ) ^ k ≤ (d : ℝ) ^ (n + n') := pow_le_pow_right₀ (by linarith) hk
    have a2 : (64 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have a3 : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    rw [e, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul a1 a2 (by norm_num) (by positivity))
  have one : ∀ k : ℕ, (d : ℝ) ^ (-(k : ℝ)) ≤ 1 := fun k => by
    rw [pw]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have δh : δ ≤ 1 / 2 := by
    refine (δa 0 (by omega)).trans ((div_le_div_of_nonneg_right (one 0) (by norm_num)).trans (by norm_num))
  -- (c), in the strong form for `log Z`
  have C : ∀ z, FHG.n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) → |Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (wd F d)) - Real.log (Zp M F q μ m d J z).toReal| ≤ 2 * (d : ℝ) ^ (-(n : ℝ)) := by
    intro z hz
    have hz' : (Fld.of z).nm ≤ Cy * (d : ℝ) ^ (-F.γ) := by rw [of_nm]; exact hz
    obtain ⟨x1, x2, x3, x4, -⟩ := Bm _ _ Gw hz'
    obtain ⟨y1, y2, y3, y4, -⟩ := Bm _ _ G2w hz'
    have n1 := log_near x1 (ENNReal.toReal_pos x2 x3) x4 δh
    have n2 := log_near y1 (ENNReal.toReal_pos y2 y3) y4 δh
    have zn : FHG.n3 z = Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by unfold FHG.n3; rw [Fin.sum_univ_three]
    have rng : ∀ g ∈ Set.Icc (wd F d) (2 * wd F d), G11 F d g := fun g hg => ⟨hg.1, hg.2.trans (by linarith [b.w2])⟩
    have nmz : ∀ a c hor, a ^ 2 + c ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 → (⟨a, c, z 2, 0, hor⟩ : Fld).nm ≤ Cy * (d : ℝ) ^ (-F.γ) := fun a c hor h => by
      rw [fld_nm]; refine le_trans (Real.sqrt_le_sqrt ?_) (zn ▸ hz); linarith
    have key := three_cases (P := fun a c g => Pd M q μ m d J ⟨a, c, z 2, 0, true⟩ g) (τ := M.τ) (C1 := CC) (C2 := CI) (w := wd F d) (b1 := z 0) (b2 := z 1) hM CC0 hCI w0
      (by linarith)
      (fun g hg => (i1 _ _ _ _ g (w0.trans_le hg.1) (Bm g _ (rng g hg) (nmz _ _ true le_rfl)).1).1)
      (fun g hg => by
        have gp : 0 < g := w0.trans_le hg.1
        have sk : ∀ hor : Bool, |deriv (fun x => Pd M q μ m d J ⟨z 0, z 1, z 2, x, hor⟩ g) 0| ≤ CC := fun hor => by
          have := ((Bm g ⟨z 0, z 1, z 2, 0, hor⟩ (rng g hg) (nmz _ _ hor le_rfl)).2.2.2.2 ⟨0, 0, 0, 1, hor⟩ (by unfold Fld.nm; simp) rfl).2
          have e : (fun x : ℝ => Pd M q μ m d J (FHG.Fld.add ⟨z 0, z 1, z 2, 0, hor⟩ ⟨0, 0, 0, 1, hor⟩ x) g) = fun x => Pd M q μ m d J ⟨z 0, z 1, z 2, x, hor⟩ g := by
            funext x; simp only [FHG.Fld.add, mul_zero, add_zero, mul_one, zero_add]
          rw [e] at this; exact this
        have eq : ∀ hor : Bool, (fun g => Pd M q μ m d J ⟨z 0, z 1, z 2, 0, hor⟩ g) = fun g => Pd M q μ m d J ⟨z 0, z 1, z 2, 0, true⟩ g := fun hor => by
          funext g; cases hor
          · exact (i2 _ _ _ g).symm
          · rfl
        have use : ∀ hor : Bool, |Real.sinh (if hor then z 0 else z 1)| / (4 * M.τ) * deriv (fun g => Pd M q μ m d J ⟨z 0, z 1, z 2, 0, true⟩ g) g ^ 2 ≤ CC := fun hor => by
          have a := sk hor
          rw [(i1 _ _ _ hor g gp (Bm g _ (rng g hg) (nmz _ _ hor le_rfl)).1).2.2, eq hor, abs_mul, abs_div, abs_of_pos (show 0 < 4 * M.τ by positivity), abs_pow, sq_abs] at a
          exact a
        exact ⟨by simpa using use true, by simpa using use false⟩)
      (fun g hg h1 h2 hh l l0 l2 => by
        have gp : 0 < g := w0.trans_le hg.1
        have ny := nmz (l * h1) (l * h2) true (by nlinarith)
        have BB := Bm g _ (rng g hg) ny
        have D1 := (i1 _ _ _ _ g gp BB.1).2.1 h1 h2
        have D2 := (BB.2.2.2.2 ⟨h1, h2, 0, 0, true⟩ (by rw [fld_nm]; simp [hh]) rfl).2
        obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => Pd M q μ m d J ⟨x * h1, x * h2, z 2, 0, true⟩ g := ⟨_, rfl⟩
        have e : (fun x : ℝ => Pd M q μ m d J ⟨l * h1 + x * h1, l * h2 + x * h2, z 2, 0, true⟩ g) = fun x => G (l + x) := by
          funext x; rw [hG]; simp only [add_mul]
        have e' : (fun x : ℝ => Pd M q μ m d J (FHG.Fld.add ⟨l * h1, l * h2, z 2, 0, true⟩ ⟨h1, h2, 0, 0, true⟩ x) g) = fun x => G (l + x) := by
          funext x; rw [hG]; simp only [FHG.Fld.add, add_mul, mul_zero, add_zero]
        rw [e'] at D2; rw [e] at D1
        have e2 : deriv (fun x => G (l + x)) 0 = deriv G l := by rw [deriv_comp_const_add, add_zero]
        rw [e2] at D2
        have D3 : DifferentiableAt ℝ G l := by
          have h := DifferentiableAt.comp (x := l) (g := fun x => G (l + x)) (f := fun x => x - l) (by simpa using D1) (by fun_prop)
          have : (fun x => G (l + x)) ∘ (fun x => x - l) = G := by funext x; simp
          rwa [this] at h
        rw [hG] at D2 D3
        exact ⟨D3, D2⟩)
      (by
        have := i3 (z 2) (2 * wd F d) (wd F d) (by positivity) w1 w0.le (by linarith)
        rwa [show 2 * wd F d - wd F d = wd F d by ring, abs_of_pos w0] at this)
    have eof : (Fld.of z) = ⟨z 0, z 1, z 2, 0, true⟩ := rfl
    have K : |Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (2 * wd F d)) - Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (wd F d))| ≤ (d : ℝ) ^ (-((n + n' : ℕ) : ℝ)) / 2 := by
      rw [← lP, ← lP, ← mul_sub, abs_mul, abs_of_pos V0, eof]
      refine le_trans (mul_le_mul V2 key (abs_nonneg _) (by positivity)) (le_trans (le_of_eq ?_) b.ex)
      rw [hB]; ring
    have n'le : (d : ℝ) ^ (-((n + n' : ℕ) : ℝ)) ≤ (d : ℝ) ^ (-(n' : ℝ)) := by
      rw [pw, pw]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have d1 := δa n' (by omega)
    have pn' : 0 < (d : ℝ) ^ (-(n' : ℝ)) := by positivity
    have P := hp q qp μ m d J z ddp T I SB hz (fun g hg => LCall g (by rcases hg with rfl | rfl | rfl; exacts [Or.inl Gw, Or.inl G2w, Or.inr rfl])) x2 x3 (by
      obtain ⟨a1, a2⟩ := abs_le.1 n1; obtain ⟨a3, a4⟩ := abs_le.1 n2; obtain ⟨a5, a6⟩ := abs_le.1 K
      rw [abs_le]; constructor <;> linarith)
    have d3 := δa n (by omega)
    have pn : 0 < (d : ℝ) ^ (-(n : ℝ)) := by positivity
    obtain ⟨a1, a2⟩ := abs_le.1 n1; obtain ⟨a3, a4⟩ := abs_le.1 P
    rw [abs_le]; constructor <;> linarith
  refine ⟨fun g y hg hyn => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨x1, x2, x3, x4, x5⟩ := Bn g y hg hyn
    refine ⟨A g y hg hyn, x1, x2, x3, x4, fun h h1' h2 => ⟨(x5 h h1' h2).1, (x5 h h1' h2).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have c := C z hz
    have : Pd M q μ m d J (Fld.of z) (wd F d) - Pp M F q μ m d J z = (Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (wd F d)) - Real.log (Zp M F q μ m d J z).toReal) / V := by
      unfold Pd Pp; rw [← hV]; ring
    rw [this, abs_div, abs_of_pos V0, div_le_iff₀ V0]
    have pn : 0 < (d : ℝ) ^ (-(n : ℝ)) := by positivity
    nlinarith
  · have nz : FHG.n3 (0 : Fin 3 → ℝ) ≤ Cy * (d : ℝ) ^ (-F.γ) := by
      have : FHG.n3 (0 : Fin 3 → ℝ) = 0 := by unfold FHG.n3; simp
      rw [this]; positivity
    have c := C 0 nz
    have ez : Fld.of (0 : Fin 3 → ℝ) = Fld.zero := rfl
    have ez' : Fld.zero = ⟨0, 0, 0, 0, true⟩ := rfl
    have h3 := i3 0 (wd F d) 0 w0.le (by linarith) le_rfl zero_le_one
    rw [sub_zero, abs_of_pos w0, ← ez'] at h3
    have sq : 0 < wd F d ^ (1 / 2 : ℝ) := by positivity
    have ws : wd F d ≤ wd F d ^ (1 / 2 : ℝ) := by
      calc wd F d = wd F d ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge w0 (by linarith) (by norm_num)
    have h4 : V * |Pd M q μ m d J Fld.zero (wd F d) - Pd M q μ m d J Fld.zero 0| ≤ 1 := by
      have a1 : V * |Pd M q μ m d J Fld.zero (wd F d) - Pd M q μ m d J Fld.zero 0| ≤ (F.Cp * (d : ℝ) ^ 3) * (CI * wd F d ^ (1 / 2 : ℝ)) :=
        mul_le_mul V2 (h3.trans (mul_le_mul_of_nonneg_left ws hCI.le)) (abs_nonneg _) (by positivity)
      have a2 : (F.Cp * (d : ℝ) ^ 3) * (CI * wd F d ^ (1 / 2 : ℝ)) ≤ B * (d : ℝ) ^ 3 * wd F d ^ (1 / 2 : ℝ) := by
        have : F.Cp * CI ≤ B := by
          rw [hB]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have : 0 < M.τ * CC := by positivity
          linarith
        calc _ = (F.Cp * CI) * ((d : ℝ) ^ 3 * wd F d ^ (1 / 2 : ℝ)) := by ring
          _ ≤ B * ((d : ℝ) ^ 3 * wd F d ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
      linarith [b.ex, one (n + n')]
    have h5 := h1 q hq.right.right.right μ m d J (by omega) T I
    rw [ez, ← lP] at c
    rw [← abs_of_pos V0, ← abs_mul, mul_sub] at h4
    have o := one n
    have big : 1 ≤ F.Cp * (d : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le Cp1 (one_le_pow₀ (by linarith))
    have : (CB + C1 + 5) * F.Cp * (d : ℝ) ^ 2 = CB * (F.Cp * (d : ℝ) ^ 2) + C1 * F.Cp * (d : ℝ) ^ 2 + 5 * (F.Cp * (d : ℝ) ^ 2) := by ring
    have p : 0 ≤ CB * (F.Cp * (d : ℝ) ^ 2) := by positivity
    rw [← hV] at h5
    rw [this]
    obtain ⟨a1, a2⟩ := abs_le.1 c; obtain ⟨a3, a4⟩ := abs_le.1 h4; obtain ⟨a5, a6⟩ := abs_le.1 h5
    rw [abs_le]; constructor <;> linarith


#print axioms G7v_of
#print axioms G8_of
#print axioms G9_of
end FHGR.U.X
