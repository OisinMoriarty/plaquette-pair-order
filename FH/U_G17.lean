/-
FH.U_G17: the derivations of FH.GR_17, FH.GR_17b for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_GCite
import FH.GR_17b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- (G29) with given constants: second half of `G_14` -/
def G29 (rk : RankRule) (M : Model) (h : HC) (Cper e2s : ℝ) : Prop := ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0, ∀ F : Fix3, Adm3 F → F.θ = θ →
  F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d →
    Set14 rk M F q h s₀ CK L₁ μ m d J R → (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d
/-- (G28) at `a = a₀d^{-γ}` with given constants -/
def G28 (rk : RankRule) (M : Model) (h : HC) (cper Cper e2s : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr,
  ∀ a0 > 0, ∀ z : Fin 3 → ℝ, ∀ et > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) →
      cper * sq3 z - et ≤ ((a0 * (d : ℝ) ^ (-F.γ)) ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a0 * (d : ℝ) ^ (-F.γ) * z i) - (prm M F q μ m).p) ∧
      ((a0 * (d : ℝ) ^ (-F.γ)) ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a0 * (d : ℝ) ^ (-F.γ) * z i) - (prm M F q μ m).p) ≤ Cper * sq3 z + et
theorem G14_split (h14 : G_14 rk M) (h : HC) : ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, G28 rk M h cper Cper e2s ∧ G29 rk M h Cper e2s := by
  obtain ⟨cp, hc, Cp, hC, e2, he, H⟩ := h14 h
  refine ⟨cp, hc, Cp, hC, e2, he, fun F hF hτ s₀ => ?_, fun θ h0 h1 => ?_⟩
  · obtain ⟨Cθ, -, H⟩ := H F.θ hF.θ.1 hF.θ.2
    obtain ⟨CK, hK, t, H, -⟩ := H F hF rfl hτ s₀
    refine ⟨CK, hK, t, fun a0 ha z et het => ?_⟩
    obtain ⟨d0, H⟩ := H a0 ha z et het
    exact ⟨d0, fun q hq L₁ μ m d J R hd hs hE => (H q hq L₁ μ m d J R hd hs hE _ (Or.inl rfl))⟩
  · obtain ⟨Cθ, hθ, H⟩ := H θ h0 h1
    refine ⟨Cθ, hθ, fun F hF ht hτ s₀ => ?_⟩
    obtain ⟨CK, hK, t, -, H⟩ := H F hF ht hτ s₀
    refine ⟨CK, hK, t, fun Cy hy => ?_⟩
    obtain ⟨d0, H⟩ := H Cy hy
    exact ⟨d0, fun q hq L₁ μ m d J R hd hs hE z hz => (H q hq L₁ μ m d J R hd hs hE z hz).1⟩
/-- NAMED. Theorem C.11 at the side `D` itself: the reference prefix exists and obeys (A1). It follows from S-prior(`D`), as the sides needed are
`≤ 2(log(2+D))^M`. The proof of G.17 uses it without a citation. -/
def C11D (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ d0 : ℝ, ∀ q : Par, ∀ D, d0 ≤ D →
  SPrAll rk M F q t s₀ D → ∀ μ m, InI M F q D μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ D)
/-- NAMED. Exact cutting: fix the words and crossing moves at `∂Q'` (event `𝓔` reads only these), cut the rest along the 26 boxes (B.7(2)). Seam area
at most `C D²`; the crossing moves of `∂Q'` are integrated once, in `coreInt`. -/
def Cut27 (M : Model) : Prop := ∃ Cc > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (Q Q' : Box) (e w Cq Ce : ℝ)
  (lam : Record) (ext : ExtM) (b : Fin 3 → ℝ) (z0 : ℝ), 0 < e → e ≤ 1 / 20 → 64 ≤ e * Q.s → Q.IsCube → InnerOk Q Q' e → WallOk Q lam ext → n3 b ≤ 1 →
  0 ≤ z0 → z0 ≤ 1 → InI M F q Q.s μ → PotOkM q.ε₀ (Pref M F q μ Q.s) →
  Zu M F q μ m Q.s z0 b ext Q lam (fun fl => @ite _ (EvE Q' Q.s Cq Ce fl) (Classical.propDecidable _) 1 0) ≤
    er (Real.exp (Cc * Q.s ^ 2)) * coreInt M F q μ m Q.s z0 b Q' (EvE Q' Q.s Cq Ce) *
      ∏ i ∈ frI, ⨆ (lam' : Record) (_ : Unrestr (fbox Q Q' w i) lam'), Zu M F q μ m Q.s z0 b .open_ (fbox Q Q' w i) lam' (fun _ => 1)
/-- NAMED. The proof of Lemma F.4 for one box `R` with all sides at least `w` and one constant field in the range (B10) at `w`, constants shown: cubes of width at
most `w`, graded towards the faces; P on widths `≥ 3D_f/2` (`C₁|b|²`, `C₂w^{2+σ}`), (F8) below (`C_bare|b|²`, area), seams (area). P at side `s` is for the
prefix at `s`, the kernel carries the prefix at `D` (tails, B.D5). -/
def F4b (rk : RankRule) (M : Model) : Prop := ∃ Cf > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∃ Csf > 0, ∀ q : Par, q.Ok F t →
  ∀ μ m (D w : ℝ) (R : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), InI M F q D μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ D) →
  (∀ s, 3 / 2 * q.Df ≤ s → s ≤ w → AssertP rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s) → 1 ≤ w → R.OnLattice →
  (w ≤ R.L1 ∧ w ≤ R.L2 ∧ w ≤ R.len) → ((R.L1 : ℝ) ≤ 2 * D ∧ (R.L2 : ℝ) ≤ 2 * D ∧ R.len ≤ 2 * D) →
  er (cstar F.X.P₀ * w ^ F.ξ) ≤ H → B9 (prm M F q μ m) w H Hact → B10 (prm M F q μ m) w H b → WallOk R lam ext →
  upper (Zu M F q μ m D (gOf Hact) b ext R lam fun _ => 1) ((prm M F q μ m).p * R.vol + Cf * (1 + F.X.C₁) * sq3 b * R.vol +
    Csf * (1 + F.X.C₂) * (R.vol * w ^ (-1 + F.σ)))
theorem SPrAll.left {t t' : Thr} {s₀ D : ℝ} (h : SPrAll rk M F q (t.sup t') s₀ D) : SPrAll rk M F q t s₀ D := ⟨h.1.left, h.2⟩
theorem SPrAll.right {t t' : Thr} {s₀ D : ℝ} (h : SPrAll rk M F q (t.sup t') s₀ D) : SPrAll rk M F q t' s₀ D := ⟨h.1.right, h.2⟩
/-- local inputs of G.9 for **every** torus of side `d ≤ D`, also between `(1-c_gap)D` and `D`: only sides `≤ C_K d^{κ_s/ξ₁} ≤ d/2` are used -/
theorem hyp9v (hF : Adm3 F) (hM : M.Ok) {t : Thr} {s₀ : ℝ} (CK : ℝ) : ∃ d0 : ℝ, ∀ q : Par, q.Ok F t → ∀ D, SPrAll rk M F q t s₀ D →
    ∀ (d J : ℕ), d0 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → Hyp9 rk M F q s₀ CK μ m d J := by
  obtain ⟨-, -, xi, kx, ks, -⟩ := exps hF.ok
  have ex : F.κs / F.ξ < 1 := (div_lt_one xi).2 kx
  have T : ∀ᶠ d : ℝ in atTop, CK * d ^ (F.κs / F.ξ) ≤ d / 2 := by
    filter_upwards [(tendsto_rpow_atTop (show 0 < 1 - F.κs / F.ξ by linarith)).eventually_ge_atTop (2 * CK), eventually_gt_atTop 0] with d h1 h2
    have : 2 * CK * d ^ (F.κs / F.ξ) ≤ d := by
      calc 2 * CK * d ^ (F.κs / F.ξ) ≤ d ^ (1 - F.κs / F.ξ) * d ^ (F.κs / F.ξ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = d := by rw [← Real.rpow_add h2]; simp
    linarith
  obtain ⟨d0, h0⟩ := eventually_atTop.1 T
  refine ⟨max d0 1, fun q hq D hD d J hd hdD hT μ m hμ hs => ⟨hT, hμ, hs, fun s s1 s2 => ?_, hD.2.2 d μ m ?_ hμ hs⟩⟩
  · have a := h0 d ((le_max_left _ _).trans hd)
    have d1 := (le_max_right _ _).trans hd
    have s0 : 0 < s := by have := hq.Df.2; linarith
    have g := hF.x.gap.2.trans (min_le_right _ _)
    exact hD.2.1 s μ m s1 (by nlinarith) (InI.mono hF hM hq.e0.1 s0 (by linarith) hμ) hs
  · have := (le_max_right _ _).trans hd; linarith
set_option maxHeartbeats 3000000 in
/-- **Theorem G.17, first half, as an application.** `C_per` is the constant of (G29). -/
theorem G17a_of (hM : M.Ok) {h : HC} {Cper e2s : ℝ} (hCper : 0 < Cper) (g29 : G29 rk M h Cper e2s) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M)
    (f4 : F4b rk M) (pb : Pbd M) (c11 : C11D rk M) :
    ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0, G17a rk M h Cper e2s C Cs F s₀ t := by
  obtain ⟨Cq, hCq, h15⟩ := h15
  obtain ⟨Cc, hCc, cut⟩ := cut
  obtain ⟨Cf, hCf, f4⟩ := f4
  obtain ⟨Cp, hCp, pb⟩ := pb
  refine ⟨40 * (Cf + 1), by positivity, fun F hF hτ s₀ => ?_⟩
  obtain ⟨Cθ, hθ, g29⟩ := g29 F.θ hF.θ.1 hF.θ.2
  obtain ⟨CK1, hK1, t1, g29⟩ := g29 F hF rfl hτ s₀
  obtain ⟨t2, h15⟩ := h15 F hF hτ
  obtain ⟨CK2, hK2, t3, k0, h16⟩ := h16 Cq hCq F hF hτ s₀
  obtain ⟨t4, cut⟩ := cut F hF hτ
  obtain ⟨t5, Csf, hCsf, f4⟩ := f4 F hF hτ
  obtain ⟨t6, pb⟩ := pb F hF hτ
  obtain ⟨t7, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ((t5.sup t6).sup t7), 40 * Csf, by positivity, fun e e0 e1 eξ => ?_⟩
  obtain ⟨Ce, hCe, D15, h15⟩ := h15 e e0 e1 (4 * Cp)
  obtain ⟨κ', hκ', Dg, g30⟩ := g30 hF.ok
  obtain ⟨Ce', hCe', D16, h16⟩ := h16 κ' hκ' 1 one_pos e e0 e1 Ce hCe
  obtain ⟨d29, g29⟩ := g29 1 one_pos
  obtain ⟨d9, h9⟩ := hyp9v (rk := rk) (t := ((t1.sup t2).sup (t3.sup t4)).sup ((t5.sup t6).sup t7)) (s₀ := s₀) hF hM (max CK1 CK2)
  obtain ⟨σ0, σ1, ξ0, κξ, κ0, κσ⟩ := exps hF.ok
  have γ0 := hF.gpos
  set k : ℝ := 2 * k0 * b₀ with dk
  have kk : 0 ≤ k := by positivity
  refine ⟨Cc + Cθ + Cper + 3 * k * Cp + 2 + |Ce'|, by positivity, max (max (max D15 Dg) (max D16 dc)) (max ((512 + k) / e) (max (2 * d29) (max (2 * d9) 8))),
    fun q L₁ μ m Q lam ext H Hact b hD hs hi hsub hd hQ hw hb hH hH' => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨⟨D1, D2⟩, D3, D4⟩, D5, D6, D7, D8⟩ := hD
  have s15 := hs.left.left.right; have s16 := hs.left.right.left; have s29 := hs.left.left.left
  have hP := c11 q Q.s D4 hs.right.right μ m hi hsub
  have hp := pb q hs.right.left.right.1 Q.s μ m (by linarith) hi
  have δ0 : 0 ≤ (prm M F q μ m).δ := by show 0 ≤ F.X.P₀.σ / 8; have : 0 < F.X.P₀.σ := σ0; linarith
  have γ0' : 0 ≤ (prm M F q μ m).γ := γ0.le
  have θ0' : 0 ≤ (prm M F q μ m).θ₁ := by have a := hF.x.g11; show 0 ≤ F.X.P₀.θ₁; linarith [a.1, a.2.2.2.2.1]
  obtain ⟨z00, z01⟩ := gOf_mem Hact
  set D := Q.s
  have Dp : 0 < D := by linarith
  have D1' : 1 ≤ D := by linarith
  have bγ : n3 b ≤ D ^ (-F.γ) := hb.trans (min_le_left _ _)
  have b1 : n3 b ≤ 1 := bγ.trans (Real.rpow_le_one_of_one_le_of_nonpos D1' (by linarith))
  have Vq : Q.vol = (Q.L1 : ℝ) ^ 2 * D := by unfold Box.vol; rw [← hQ.2.1, hQ.2.2.2]; ring
  have hL : |(Q.L1 : ℝ) - D| ≤ 128 := by have := hQ.2.2.1; norm_num [b₀] at this; exact this
  have B0 : 0 ≤ sq3 b := sq_nonneg _
  have C10 := hF.x.pos.2.2.2.1; have C21 := hF.x.pos.2.2.2.2.1
  have W2 : D ^ 2 ≤ D ^ (2 + F.κs) * Real.log (2 * D) := by
    have a : 1 ≤ Real.log (2 * D) := by
      have a1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      have a2 := Real.log_le_log (show (0 : ℝ) < 2 ^ 2 by norm_num) (show (2 : ℝ) ^ 2 ≤ 2 * D by linarith)
      rw [Real.log_pow] at a2; push_cast at a2; norm_num at a1 a2 ⊢; linarith
    have c : D ^ 2 ≤ D ^ (2 + F.κs) := by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le D1' (by linarith)
    calc D ^ 2 = D ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul c a zero_le_one (by positivity)
  by_cases triv : er (Real.exp (-(4 * Cp * D ^ 3))) ≤ Zu M F q μ m D (gOf Hact) b ext Q lam (fun _ => 1)
  swap
  · -- the trivial case
    have vv : Q.vol ≤ 4 * D ^ 3 ∧ 0 ≤ Q.vol := by
      rw [Vq]
      have a := (abs_le.1 hL).2
      have b : (128 : ℝ) ≤ D := by have := (div_le_iff₀ e0).1 D5; nlinarith
      have c : (Q.L1 : ℝ) ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
      exact ⟨by nlinarith, by positivity⟩
    refine upper.mono (upper_of_le (not_le.1 triv).le) ?_
    have a1 : -(4 * Cp * D ^ 3) ≤ (prm M F q μ m).p * Q.vol := by
      have := mul_le_mul hp vv.1 vv.2 hCp.le
      have := neg_abs_le ((prm M F q μ m).p * Q.vol)
      rw [abs_mul, abs_of_nonneg vv.2] at this
      linarith
    have a2 : 0 ≤ (Cper + 40 * (Cf + 1) * e * (1 + F.X.C₁)) * sq3 b * Q.vol := mul_nonneg (by positivity) vv.2
    have a3 : 0 ≤ 40 * Csf * (1 + F.X.C₂) * e ^ F.σ * D ^ (2 + F.σ) := by positivity
    have a4 : 0 ≤ (Cc + Cθ + Cper + 3 * k * Cp + 2 + |Ce'|) * D ^ (2 + F.κs) * Real.log (2 * D) := by
      rw [mul_assoc]; exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg D])
    linarith
  -- the good cut
  obtain ⟨Q', hin, hz⟩ := h15 q s15.1 μ m Q lam ext b (gOf Hact) D1 hQ hw b1 z00 z01 hi hsub hP triv
  have inb := hin.inB e0 e1 Dp
  obtain ⟨c', l1, l2, l3, tz, -, -, -, c1, c2⟩ := id hin
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, -, D128⟩ := vols e0 e1 kk hL l2 l3 D5
  have Vq' : Q'.vol = Q'.s ^ 3 := by unfold Box.vol; rw [← c'.2.1, c'.2.2.2, l1]; ring
  -- the torus
  set d : ℕ := Q'.L1 + 2 * k0 * b₀ with dd
  have dr : (d : ℝ) = Q'.s + k := by rw [dd, dk, ← l1]; push_cast; ring
  have ev : Even d := by
    obtain ⟨r, hr⟩ := c'.1.2.2.1
    exact ⟨128 * r + k0 * 256, by rw [dd, hr]; simp only [b₀]; ring⟩
  have d2 : D / 2 ≤ d := by rw [dr]; linarith
  have dD : (d : ℝ) ≤ D := by rw [dr]; nlinarith
  have tor : TorOk F d d := ⟨ev, ev, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hF.cp⟩
  have H9 := h9 q hs.1 D hs d d (by linarith) dD tor μ m (InI.mono hF hM hs.1.e0.1 (by linarith) dD hi) hsub
  obtain ⟨g7, ⟨R, hR⟩, hE⟩ := hd d ev (by rw [dr]; nlinarith) (by rw [dr]; exact v6)
  have d4 : 4 ≤ d := by have : (4 : ℝ) ≤ d := by linarith
                        exact_mod_cast this
  have bd : n3 b ≤ 1 * (d : ℝ) ^ (-F.γ) := by
    rw [one_mul]; exact bγ.trans (Real.rpow_le_rpow_of_nonpos (by linarith) dD (by linarith))
  have P1 := g29 q s29.1 L₁ μ m d d R (by exact_mod_cast (show (d29 : ℝ) ≤ d by linarith)) ⟨d4, g7, H9.mono (le_max_left _ _), hR⟩ hE b bd
  have P2 := (h16 q s16.1 μ m Q' D (gOf Hact) b d D3 c' l1 l2 l3 tz rfl (by rw [one_mul]; exact bγ) (g30 D D2 (prm M F q μ m) rfl H Hact hH hH')
    (H9.mono (le_max_right _ _))).2
  -- the frame
  set w := e * D / 4 with hwd
  have Ds : (512 + k) ≤ e * D := by have := (div_le_iff₀ e0).1 D5; linarith
  have w1 : 1 ≤ w := by rw [hwd]; linarith
  have wD : w ≤ D := by rw [hwd]; nlinarith
  have w2 : w ≤ e * D / 2 := by rw [hwd]; linarith
  have hHw : er (cstar F.X.P₀ * w ^ F.ξ) ≤ H := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hH
    have cs : 0 < cstar F.X.P₀ := by unfold cstar; positivity
    have a : w ^ F.ξ ≤ (40 * (Cf + 1) * e) ^ F.ξ * D ^ F.ξ := by
      rw [← Real.mul_rpow (by positivity) Dp.le]
      exact Real.rpow_le_rpow (by linarith) (by rw [hwd]; nlinarith [mul_pos e0 Dp, mul_pos hCf (mul_pos e0 Dp)]) ξ0.le
    have c := mul_le_mul_of_nonneg_right eξ (show 0 ≤ D ^ F.ξ by positivity)
    calc cstar F.X.P₀ * w ^ F.ξ ≤ cstar F.X.P₀ * (1 / 2 * D ^ F.ξ) := mul_le_mul_of_nonneg_left (a.trans c) cs.le
      _ = _ := by ring
  have gp := hF.x.gap.2.trans (min_le_right _ _)
  have fr : ∀ i ∈ frI, (⨆ (lam' : Record) (_ : Unrestr (fbox Q Q' w i) lam'), Zu M F q μ m D (gOf Hact) b .open_ (fbox Q Q' w i) lam' (fun _ => 1)) ≤
      er (Real.exp ((prm M F q μ m).p * (fbox Q Q' w i).vol + Cf * (1 + F.X.C₁) * sq3 b * (fbox Q Q' w i).vol +
        Csf * (1 + F.X.C₂) * ((fbox Q Q' w i).vol * w ^ (-1 + F.σ)))) := by
    intro i _
    refine iSup₂_le fun lam' hl => le_of_upper ?_
    obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := fbox_sides (w := w) inb i
    have lq := (abs_le.1 hL).2
    refine f4 q hs.right.left.left.1 μ m D w _ lam' .open_ H Hact b hi hsub hP (fun s s1 s2 => (hs.2.1 s μ m s1 ?_ ?_ hsub).asP) w1
      (fbox_lat inb hQ.1 c'.1 c1 c2 i) ⟨w2.trans x1, w2.trans x2, w2.trans x3⟩ ⟨by linarith, by rw [← hQ.2.1] at x5; linarith, by rw [hQ.2.2.2] at x6; linarith⟩ hHw
      (B9.anti δ0 (by linarith) wD hH') (B10.anti γ0' θ0' δ0 (by linarith) wD hb) ⟨hl, trivial⟩
    · refine s2.trans ?_; rw [hwd]; nlinarith
    · exact InI.mono hF hM hs.1.e0.1 (by have := hs.1.Df.2; linarith) (s2.trans wD) hi
  -- assembling
  have cu := cut q hs.left.right.right.1 μ m Q Q' e w Cq Ce lam ext b (gOf Hact) e0 e1 (by linarith) hQ hin hw b1 z00 z01 hi hP
  have tot := hz.trans (mul_le_mul_left' (cu.trans (mul_le_mul' (mul_le_mul_left' (le_of_upper P2) _) (Finset.prod_le_prod' fr))) 2)
  have two : (2 : ℝ≥0∞) = er (Real.exp (Real.log 2)) := by rw [Real.exp_log two_pos]; simp [er]
  rw [er_exp_sum, er_exp_add, er_exp_add, two, er_exp_add] at tot
  refine upper.mono (upper_of_le tot) ?_
  -- the sum over the frame as a sum over `Fin 26`
  have nV : ∑ i ∈ frI, (fbox Q Q' w i).vol = Q.vol - Q'.s ^ 3 := by rw [fbox_vol inb, Vq']
  set eq := frI.equivFin
  have re : ∀ f : Fin 3 × Fin 3 × Fin 3 → ℝ, ∑ i ∈ frI, f i = ∑ j : Fin frI.card, f (eq.symm j).1 := by
    intro f; rw [← Finset.sum_coe_sort frI f]; exact (Equiv.sum_comp eq.symm fun x : frI => f x.1).symm
  rw [re] at nV ⊢
  have l00 : 0 ≤ Q'.s := by linarith
  have brk1 : brk F q L₁ d ≤ (d : ℝ)⁻¹ := brk_inv (by omega) g7
  have tv : tvol d d = (d : ℝ) ^ 3 := by unfold tvol; ring
  have P1' : tvol d d * Pp M F q μ m d d b ≤ (d : ℝ) ^ 3 * ((prm M F q μ m).p + Cper * sq3 b + Cθ / d + Cper * brk F q L₁ d) := by
    rw [tv]; exact mul_le_mul_of_nonneg_left P1 (by positivity)
  have fin := sum17 (p := (prm M F q μ m).p) (B := sq3 b) (D := D) (V := Q.vol) (l := Q'.s) (k := k) (d := d) (br := brk F q L₁ d) (e := e) (σ := F.σ)
    (W := D ^ (2 + F.κs) * Real.log (2 * D)) (w := w) (Ce' := Ce') (v := fun j => (fbox Q Q' w (eq.symm j).1).vol) hp hCper hθ hCf hCsf hCc C10 C21 B0 e0 kk D1' dr
    (by linarith) dD (by rw [Vq]; exact v1) (by rw [Vq]; exact v3)
    (by rw [Vq]; have : Q'.s ^ 3 ≤ (Q'.s + k) ^ 3 := pow_le_pow_left₀ l00 (by linarith) 3
        linarith) (by rw [Vq, dr]; exact v4) (by rw [dr]; exact v5)
    (by rw [dr]; have : Q'.s ^ 3 ≤ (Q'.s + k) ^ 3 := pow_le_pow_left₀ l00 (by linarith) 3
        linarith) brk1 W2 σ0 hwd nV
  refine le_trans ?_ (fin.trans (le_of_eq (by ring)))
  linarith
/-- **Theorem G.17** with the constants of G.14 -/
theorem G17_full (hM : M.Ok) (h14 : G_14 rk M) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M) (f4 : F4b rk M) (pb : Pbd M) (c11 : C11D rk M) (h : HC) :
    ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, G28 rk M h cper Cper e2s ∧ G29 rk M h Cper e2s ∧ G_17 rk M h Cper e2s := by
  obtain ⟨cp, h1, Cp, h2, e2, h3, h4, h5⟩ := G14_split h14 h
  exact ⟨cp, h1, Cp, h2, e2, h3, h4, h5, G17_of h2 (G17a_of hM h2 h5 h15 h16 cut f4 pb c11)⟩

end FHGR.U
#print axioms FHGR.U.SPrAll.right
#print axioms FHGR.U.hyp9v
#print axioms FHGR.U.G17a_of
#print axioms FHGR.U.G17_full
