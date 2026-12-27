/-
FH.GR_17b: the derivation of Theorem G.17 (see GR_17). Result: for every `h` (constants of Part H) there are `c_per, C_per, ε₂^*` with (G28), (G29)
and `G_17` for the same `C_per`. No axioms, no `sorry`.
-/
import FH.GR_17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

set_option maxHeartbeats 1000000 in
/-- one real inequality: all errors of G.17 -/
theorem sum17 {p Cp Cper Cθ Cf Csf Cc Ce' C1 C2 B D V l k d br e σ W w : ℝ} {n : ℕ} {v : Fin n → ℝ} (hp : |p| ≤ Cp) (hCper : 0 < Cper) (hθ : 0 < Cθ) (hCf : 0 < Cf)
    (hs : 0 < Csf) (hCc : 0 < Cc) (hC1 : 0 < C1) (hC2 : 1 ≤ C2) (hB : 0 ≤ B) (e0 : 0 < e) (k0 : 0 ≤ k) (hD : 1 ≤ D) (hd : d = l + k) (d1 : 1 ≤ d) (dD : d ≤ D)
    (v1 : D ^ 3 / 4 ≤ V) (v3 : V - l ^ 3 ≤ 10 * e * D ^ 3) (v3' : 0 ≤ V - l ^ 3) (v4 : d ^ 3 ≤ V) (v5 : d ^ 3 - l ^ 3 ≤ 3 * k * D ^ 2) (v5' : 0 ≤ d ^ 3 - l ^ 3)
    (hbr : br ≤ d⁻¹) (hW : D ^ 2 ≤ W) (hσ : 0 < σ) (hw : w = e * D / 4) (hv : ∑ i, v i = V - l ^ 3) :
    Real.log 2 + (Cc * D ^ 2 + (d ^ 3 * (p + Cper * B + Cθ / d + Cper * br) + Ce' * W + 1) + ∑ i, (p * v i + Cf * (1 + C1) * B * v i + Csf * (1 + C2) * (v i * w ^ (-1 + σ)))) ≤
      p * V + (Cper + 40 * (Cf + 1) * e * (1 + C1)) * B * V + 40 * Csf * (1 + C2) * e ^ σ * D ^ (2 + σ) + (Cc + Cθ + Cper + 3 * k * Cp + 2 + |Ce'|) * W := by
  have D0 : 0 < D := by linarith
  have dp : 0 < d := by linarith
  have D2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have s : ∑ i, (p * v i + Cf * (1 + C1) * B * v i + Csf * (1 + C2) * (v i * w ^ (-1 + σ))) = p * (V - l ^ 3) + Cf * (1 + C1) * B * (V - l ^ 3) + Csf * (1 + C2) * ((V - l ^ 3) * w ^ (-1 + σ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hv]
  rw [s]
  have w0 : 0 < w := by rw [hw]; positivity
  have a1 : (V - l ^ 3) * w ^ (-1 + σ) ≤ 40 * e ^ σ * D ^ (2 + σ) := by
    have h1 := mul_le_mul_of_nonneg_right v3 (show 0 ≤ w ^ (-1 + σ) by positivity)
    refine h1.trans ?_
    have h2 : w ^ (-1 + σ) = (e * D / 4)⁻¹ * w ^ σ := by rw [Real.rpow_add w0, Real.rpow_neg_one, hw]
    have h3 : w ^ σ ≤ e ^ σ * D ^ σ := by
      rw [← Real.mul_rpow e0.le D0.le]; exact Real.rpow_le_rpow w0.le (by rw [hw]; nlinarith [mul_pos e0 D0]) hσ.le
    have h4 : D ^ (2 + σ) = D ^ 2 * D ^ σ := by rw [Real.rpow_add D0, Real.rpow_two]
    rw [h2, h4]
    calc 10 * e * D ^ 3 * ((e * D / 4)⁻¹ * w ^ σ) = 40 * D ^ 2 * w ^ σ := by field_simp; ring
      _ ≤ 40 * D ^ 2 * (e ^ σ * D ^ σ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ Csf * (1 + C2) by nlinarith)
  have a3 : Cf * (1 + C1) * B * (V - l ^ 3) ≤ 40 * Cf * e * (1 + C1) * B * V := by
    have h1 : V - l ^ 3 ≤ 40 * e * V := by nlinarith
    calc _ ≤ Cf * (1 + C1) * B * (40 * e * V) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have a4 : d ^ 3 * (Cper * B) ≤ Cper * B * V := by
    calc d ^ 3 * (Cper * B) ≤ V * (Cper * B) := mul_le_mul_of_nonneg_right v4 (by positivity)
      _ = _ := by ring
  have d2 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dp.le dD 2
  have a5 : d ^ 3 * (Cθ / d) ≤ Cθ * D ^ 2 := by
    calc d ^ 3 * (Cθ / d) = Cθ * d ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left d2 hθ.le
  have a6 : d ^ 3 * (Cper * br) ≤ Cper * D ^ 2 := by
    calc d ^ 3 * (Cper * br) ≤ d ^ 3 * (Cper * d⁻¹) := by gcongr
      _ = Cper * d ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left d2 hCper.le
  have a7 : p * (d ^ 3 - l ^ 3) ≤ 3 * k * Cp * D ^ 2 := by
    calc p * (d ^ 3 - l ^ 3) ≤ |p| * (d ^ 3 - l ^ 3) := mul_le_mul_of_nonneg_right (le_abs_self p) v5'
      _ ≤ Cp * (3 * k * D ^ 2) := mul_le_mul hp v5 v5' ((abs_nonneg p).trans hp)
      _ = _ := by ring
  have cp0 : 0 ≤ Cp := (abs_nonneg p).trans hp
  have a8 : (Cc + Cθ + Cper + 3 * k * Cp + 2) * D ^ 2 ≤ (Cc + Cθ + Cper + 3 * k * Cp + 2) * W := mul_le_mul_of_nonneg_left hW (by positivity)
  have a9 : Ce' * W ≤ |Ce'| * W := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have V0 : 0 ≤ V := le_trans (by positivity) v1
  have a10 : 0 ≤ 40 * e * (1 + C1) * B * V := by positivity
  have e1 : d ^ 3 * (p + Cper * B + Cθ / d + Cper * br) = p * d ^ 3 + d ^ 3 * (Cper * B) + d ^ 3 * (Cθ / d) + d ^ 3 * (Cper * br) := by ring
  have e2 : p * (V - l ^ 3) + p * d ^ 3 = p * V + p * (d ^ 3 - l ^ 3) := by ring
  have e3 : (Cper + 40 * (Cf + 1) * e * (1 + C1)) * B * V = Cper * B * V + 40 * Cf * e * (1 + C1) * B * V + 40 * e * (1 + C1) * B * V := by ring
  have e4 : 40 * Csf * (1 + C2) * e ^ σ * D ^ (2 + σ) = Csf * (1 + C2) * (40 * e ^ σ * D ^ (2 + σ)) := by ring
  have e5 : (Cc + Cθ + Cper + 3 * k * Cp + 2) * D ^ 2 = Cc * D ^ 2 + Cθ * D ^ 2 + Cper * D ^ 2 + 3 * k * Cp * D ^ 2 + 2 * D ^ 2 := by ring
  have e6 : (Cc + Cθ + Cper + 3 * k * Cp + 2 + |Ce'|) * W = (Cc + Cθ + Cper + 3 * k * Cp + 2) * W + |Ce'| * W := by ring
  rw [e1, e3, e4, e6]
  linarith only [e2, e5, a2, a3, a4, a5, a6, a7, a8, a9, a10, l2, D2]

set_option maxHeartbeats 3000000 in
/-- **Theorem G.17, first half, as an application.** `C_per` is the constant of (G29). -/
theorem G17a_of (hM : M.Ok) {h : HC} {Cper e2s : ℝ} (hCper : 0 < Cper) (g29 : G29 rk M h Cper e2s) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M)
    (f4 : F4b rk M) (pb : Pbd M) (c11 : C11D rk M) :
    ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0, G17a rk M h Cper e2s C Cs F s₀ t := by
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
  obtain ⟨κ', hκ', Dg, g30⟩ := g30 hF
  obtain ⟨Ce', hCe', D16, h16⟩ := h16 κ' hκ' 1 one_pos e e0 e1 Ce hCe
  obtain ⟨d29, g29⟩ := g29 1 one_pos
  obtain ⟨d9, h9⟩ := hyp9v (rk := rk) (t := ((t1.sup t2).sup (t3.sup t4)).sup ((t5.sup t6).sup t7)) (s₀ := s₀) hF hM (max CK1 CK2)
  obtain ⟨σ0, σ1, ξ0, κξ, κ0, κσ⟩ := exps hF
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
  obtain ⟨Q', hin, hz⟩ := h15 q s15.1 μ m Q lam ext b (gOf Hact) D1 hQ hw b1 z00 z01 hi hP triv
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

end FHGR
#print axioms FHGR.sum17
#print axioms FHGR.G17_full
