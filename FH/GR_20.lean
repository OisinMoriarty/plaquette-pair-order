/-
FH.GR_20: **Theorem G.20** from G.14 (through G.18, G.19), G.15, G.16, F.4, B.7(2), C.11, C.12(d). One new named step: `PreCh`, passing from the
prefix at `R` to the one at `D_j` (G.15, G.16 are stated for the reference potential at the side of the cube). No axioms, no `sorry`.
-/
import FH.GR_19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- NAMED. Theorem C.12(d) with (A1): the kernels with the prefixes at `R` and at `D ∈ [fR, R]` differ by a factor `e^{CR²}` at most -/
def PreCh (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cr > 0, ∀ f > 0, ∃ R0, ∀ q : Par, ∀ μ m (R D z0 : ℝ)
  (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (ext : ExtM), R0 ≤ R → f * R ≤ D → D ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → WallOk Q lam ext →
  (Q.L1 : ℝ) ≤ R → (Q.L2 : ℝ) ≤ R → Q.len ≤ R →
  Zu M F q μ m R z0 b ext Q lam (fun _ => 1) ≤ er (Real.exp (Cr * R ^ 2)) * Zu M F q μ m D z0 b ext Q lam fun _ => 1

/-- all errors of one cube, one real inequality -/
theorem sum20 {p Cp qq C3 C4 Cc Cr Ce' D R V l k d PP a2 S e σ W et : ℝ} {n : ℕ} {v : Fin n → ℝ} (hp : |p| ≤ Cp) (hq : 0 ≤ qq + et) (hC3 : 0 < C3) (hC4 : 0 < C4) (hCc : 0 < Cc)
    (hS : 0 ≤ S) (ha : 0 ≤ a2) (e0 : 0 < e) (k0 : 0 ≤ k) (hD : 1 ≤ D) (hDR : D ≤ R) (hR2 : R ^ 2 ≤ R ^ (2 + σ)) (h0 : 0 < σ) (hV : V = D ^ 3)
    (v3 : V - l ^ 3 ≤ 10 * e * D ^ 3) (v4 : d ^ 3 ≤ V) (v5 : d ^ 3 - l ^ 3 ≤ 3 * k * D ^ 2) (v5' : 0 ≤ d ^ 3 - l ^ 3) (d0 : 0 < d)
    (hPP : PP ≤ p + a2 * (qq + et)) (hW : Ce' * W ≤ D ^ (2 + σ)) (hv : ∑ i, v i = V - l ^ 3) (he : 10 * C3 * S * e ≤ et) :
    Cr * R ^ 2 + (Real.log 2 + (Cc * D ^ 2 + (d ^ 3 * PP + Ce' * W + 1) + ∑ i, (p * v i + C3 * (a2 * S) * v i + C4 * (v i * (e * D / 2) ^ (-1 + σ))))) ≤
      p * V + a2 * V * (qq + 2 * et) + (|Cr| + 3 + Cc + 3 * k * Cp + 1 + 10 * C4 * e * (e / 2) ^ (-1 + σ)) * R ^ (2 + σ) := by
  have D0 : 0 < D := by linarith
  have R0 : 0 < R := by linarith
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have s : ∑ i, (p * v i + C3 * (a2 * S) * v i + C4 * (v i * (e * D / 2) ^ (-1 + σ))) = p * (V - l ^ 3) + C3 * (a2 * S) * (V - l ^ 3) + C4 * ((V - l ^ 3) * (e * D / 2) ^ (-1 + σ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hv]
  rw [s]
  set X := R ^ (2 + σ)
  have R1 : 1 ≤ R ^ 2 := one_le_pow₀ (by linarith)
  have D2 : D ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ D0.le hDR 2
  have DX : D ^ (2 + σ) ≤ X := Real.rpow_le_rpow D0.le hDR (by linarith)
  have cp0 : 0 ≤ Cp := (abs_nonneg p).trans hp
  have a0 : d ^ 3 * PP ≤ p * d ^ 3 + a2 * V * (qq + et) := by
    have := mul_le_mul_of_nonneg_left hPP (pow_pos d0 3).le
    have := mul_le_mul_of_nonneg_right v4 (mul_nonneg ha hq)
    linarith
  have a1 : C3 * (a2 * S) * (V - l ^ 3) ≤ a2 * V * et := by
    have h1 := mul_le_mul_of_nonneg_left v3 (show 0 ≤ C3 * (a2 * S) by positivity)
    have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ a2 * D ^ 3 by positivity)
    rw [hV] at h1 ⊢; linarith
  have a3 : p * (d ^ 3 - l ^ 3) ≤ 3 * k * Cp * X := by
    calc p * (d ^ 3 - l ^ 3) ≤ |p| * (d ^ 3 - l ^ 3) := mul_le_mul_of_nonneg_right (le_abs_self p) v5'
      _ ≤ Cp * (3 * k * D ^ 2) := mul_le_mul hp v5 v5' cp0
      _ = 3 * k * Cp * D ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (D2.trans hR2) (by positivity)
  have a4 : (V - l ^ 3) * (e * D / 2) ^ (-1 + σ) ≤ 10 * e * (e / 2) ^ (-1 + σ) * X := by
    have e1 : (e * D / 2) ^ (-1 + σ) = (e / 2) ^ (-1 + σ) * D ^ (-1 + σ) := by rw [← Real.mul_rpow (by positivity) D0.le]; congr 1; ring
    have e2 : D ^ 3 * D ^ (-1 + σ) = D ^ (2 + σ) := by rw [← Real.rpow_natCast, ← Real.rpow_add D0]; congr 1; push_cast; ring
    calc (V - l ^ 3) * (e * D / 2) ^ (-1 + σ) ≤ 10 * e * D ^ 3 * (e * D / 2) ^ (-1 + σ) := mul_le_mul_of_nonneg_right v3 (by positivity)
      _ = 10 * e * (e / 2) ^ (-1 + σ) * (D ^ 3 * D ^ (-1 + σ)) := by rw [e1]; ring
      _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_left DX (by positivity)
  have a5 := mul_le_mul_of_nonneg_left a4 hC4.le
  have a6 : Cr * R ^ 2 ≤ |Cr| * X := mul_le_mul (le_abs_self _) hR2 (by positivity) (abs_nonneg _)
  have a7 : Cc * D ^ 2 ≤ Cc * X := mul_le_mul_of_nonneg_left (D2.trans hR2) hCc.le
  have X1 : 1 ≤ X := R1.trans hR2
  have e1 : (|Cr| + 3 + Cc + 3 * k * Cp + 1 + 10 * C4 * e * (e / 2) ^ (-1 + σ)) * X = |Cr| * X + 3 * X + Cc * X + 3 * k * Cp * X + X + C4 * (10 * e * (e / 2) ^ (-1 + σ) * X) := by ring
  rw [e1]
  have W1 := hW.trans DX
  have e2 : p * (d ^ 3 - l ^ 3) = p * d ^ 3 - p * l ^ 3 := by ring
  have e3 : p * (V - l ^ 3) = p * V - p * l ^ 3 := by ring
  have e4 : a2 * V * (qq + 2 * et) = a2 * V * (qq + et) + a2 * V * et := by ring
  rw [e2] at a3; rw [e3, e4]
  linarith only [a0, a1, a3, a5, a6, a7, W1, l2, X1]

set_option maxHeartbeats 3000000 in
/-- *One cube*: for every `j ≥ 1`, all open kernels of cubes of side `D_j` with pins at rate `≤ e^{-R^{κ₁}}`, all walls -/
theorem cube20 (hF : F.Ok) (hM : M.Ok) (hτ : F.X.P₀.τ = M.τ) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M) (pb : Pbd M) (c11 : C11D rk M) (pc : PreCh rk M) (s₀ : ℝ) :
    ∃ t : Thr, ∀ t0 : Thr, ∀ C3 C4 R0 : ℝ, 0 < C3 → 0 < C4 → F4c rk M F (t.sup t0) s₀ C3 C4 R0 → ∀ (h : HC) (e2s : ℝ) (c : ℕ → Mem), SeqG rk M F (t.sup t0) h e2s s₀ c →
    ∀ (qq : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ), 0 ≤ qq z →
    (∀ κ > 0, ∀ et > 0, ∀ᶠ n in atTop, ∀ d : ℕ, Even d → κ * (c n).R ≤ d → (d : ℝ) ≤ (c n).R →
      Pp M F (c n).q (c n).μ (c n).m d d (fun i => (c n).a F * z i) ≤ (prm M F (c n).q (c n).μ (c n).m).p + (c n).a F ^ 2 * (qq z + et)) →
    ∀ j, ∀ et > 0, ∀ᶠ n in atTop, ∀ (B : Box) (z0 : ℝ), 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) → B.IsCube → B.s = DN j (c n).R → (B.L1 : ℝ) = DN j (c n).R →
      So M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) B ≤
        er (Real.exp ((prm M F (c n).q (c n).μ (c n).m).p * (DN j (c n).R : ℝ) ^ 3 + (qq z + et) * ((c n).a F ^ 2 * (DN j (c n).R : ℝ) ^ 3))) := by
  obtain ⟨Cq, hCq, h15⟩ := h15
  obtain ⟨Cc, hCc, cut⟩ := cut
  obtain ⟨Cp, hCp, pb⟩ := pb
  obtain ⟨t1, h15⟩ := h15 F hF hτ
  obtain ⟨CK, hK, t2, k0, h16⟩ := h16 Cq hCq F hF hτ s₀
  obtain ⟨t3, cut⟩ := cut F hF hτ
  obtain ⟨t4, pb⟩ := pb F hF hτ
  obtain ⟨t5, dc, c11⟩ := c11 F hF hτ s₀
  obtain ⟨t6, Cr, -, pc⟩ := pc F hF hτ s₀
  obtain ⟨σ0, σ1, ξ0, κξ, κ0, κσ⟩ := exps hF
  have γ0 := hF.gpos
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup (t5.sup t6), fun t0 C3 C4 R0 hC3 hC4 f4 h e2s c hc qq z q0 tori j et het => ?_⟩
  have zz := sq3_nn z
  -- `e`
  obtain ⟨e, e0, e1, he⟩ : ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ 10 * C3 * sq3 z * e ≤ et / 4 := by
    refine ⟨min (1 / 20) (et / 4 / (10 * C3 * sq3 z + 1)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1 / 20) (et / 4 / (10 * C3 * sq3 z + 1))
    rw [le_div_iff₀ (by positivity)] at this
    have k : 0 ≤ min (1 / 20) (et / 4 / (10 * C3 * sq3 z + 1)) := by positivity
    linarith
  obtain ⟨Ce, hCe, D15, h15⟩ := h15 e e0 e1 Cp
  have κκ : F.κs < F.X.κ₁ := κξ.trans hF.x.g5.1
  obtain ⟨Ce', hCe', D16, h16⟩ := h16 F.X.κ₁ κκ (n3 z + 1) (by have : 0 ≤ n3 z := Real.sqrt_nonneg _; linarith) e e0 e1 Ce hCe
  obtain ⟨d9, h9⟩ := hyp9v (rk := rk) (t := (((t1.sup t2).sup (t3.sup t4)).sup (t5.sup t6)).sup t0) (s₀ := s₀) hF hM CK
  obtain ⟨Rp0, pc⟩ := pc (1 / 2 ^ (j + 1)) (by positivity)
  set k : ℝ := 2 * k0 * b₀ with dk
  have kk : 0 ≤ k := by positivity
  set K : ℝ := |Cr| + 3 + Cc + 3 * k * Cp + 1 + 10 * C4 * e * (e / 2) ^ (-1 + F.σ) with hK'
  have K0 : 0 ≤ K := by positivity
  have DT : Tendsto (fun R : ℝ => (DN j R : ℝ)) atTop atTop := tendsto_atTop_mono' _ (DN_low j) (tendsto_id.atTop_div_const (by positivity))
  have sh := DT.eventually (Fin.shell (Ce := Ce') (κ := F.κs) (σ := F.σ) (b := 1) κσ one_pos)
  filter_upwards [evR hc sh, tori (1 / 2 ^ (j + 2)) (by positivity) (et / 4) (by positivity), evR hc (small hF z), evR hc (dom hF j K (b := et / 4) (by positivity)),
    evR hc (DT.eventually (eventually_ge_atTop (max (max (max D15 D16) (max dc R0)) (max ((512 + k) / e) (2 * d9))))), evR hc (DN_low j), evR hc (eventually_ge_atTop (max 1 Rp0))]
    with n sh trs b1 dm hD Dl hR B z0 z00 z01 hB hBs hBl
  simp only [max_le_iff] at hD hR
  obtain ⟨⟨⟨D1, D2⟩, D3, D4⟩, D5, D6⟩ := hD
  obtain ⟨R1, Rpc⟩ := hR
  have Rp : 0 < (c n).R := by linarith
  have DR := DN_leR Rp.le j
  have pr := hc.pri n
  obtain ⟨sl, su⟩ := hc.slope n
  set D : ℝ := (DN j (c n).R : ℝ) with hDD
  have Ds : 512 + k ≤ e * D := by have := (div_le_iff₀ e0).1 D5; linarith
  have D128 : 128 ≤ D := by nlinarith
  have Dp : 0 < D := by linarith
  have prD := pr.mono hF DR
  have ok := prD.1
  have slD := InI.mono hF hM ok.e0.1 Dp DR sl
  have hP := c11 _ D D3 prD.left.right.left _ _ slD su
  have hp := pb _ ok.left.left.right.right D _ (c n).m (by linarith) slD
  have z1 : z0 ≤ 1 := z01.trans (Real.exp_le_one_iff.2 (by have := Real.rpow_nonneg Rp.le F.X.κ₁; linarith))
  have κ1p : 0 < F.X.κ₁ := by linarith
  have zD : z0 ≤ Real.exp (-(D ^ F.X.κ₁)) := z01.trans (Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow Dp.le DR κ1p.le)))
  have aa : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  refine iSup₂_le fun lam hl => ?_
  have hw : WallOk B lam .open_ := ⟨hl, trivial⟩
  have B2 : (B.L2 : ℝ) = D := by rw [← hB.2.1]; exact hBl
  have B3 : B.len = D := by rw [hB.2.2.2]; exact hBs
  have VB : B.vol = D ^ 3 := Q_vol hB hBs hBl
  have pc := pc _ _ _ _ D z0 B lam .open_ Rpc (by rw [one_div, inv_mul_eq_div]; exact Dl) DR pr.left.right.right sl su hw (hBl.le.trans DR) (B2.le.trans DR) (B3.le.trans DR) (b := fun i => (c n).a F * z i)
  have R2 := sq_le_rpow R1 σ0.le
  have ea : (c n).a F = (c n).R ^ (-F.γ) := rfl
  rw [← ea] at dm
  set p := (prm M F (c n).q (c n).μ (c n).m).p with hpp
  have D3p : 0 < (c n).a F ^ 2 * D ^ 3 := by positivity
  have Kr : |Cr| * (c n).R ^ (2 + F.σ) ≤ K * (c n).R ^ (2 + F.σ) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 3 + Cc + 3 * k * Cp + 1 + 10 * C4 * e * (e / 2) ^ (-1 + F.σ) := by positivity
    rw [hK']; linarith
  by_cases triv : er (Real.exp (-(Cp * B.s ^ 3))) ≤ Zu M F (c n).q (c n).μ (c n).m B.s z0 (fun i => (c n).a F * z i) .open_ B lam (fun _ => 1)
  swap
  · -- "discard the trivial case"
    rw [hBs] at triv
    refine (pc.trans (mul_le_mul_left' (not_le.1 triv).le _)).trans ?_
    rw [er_exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have a1 : -(Cp * D ^ 3) ≤ p * D ^ 3 := by have := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hp) (show 0 ≤ D ^ 3 by positivity); linarith
    have a2 : Cr * (c n).R ^ 2 ≤ |Cr| * (c n).R ^ (2 + F.σ) := mul_le_mul (le_abs_self _) R2 (by positivity) (abs_nonneg _)
    have a3 : 0 ≤ (qq z + 3 * et / 4) * ((c n).a F ^ 2 * D ^ 3) := by positivity
    nlinarith
  obtain ⟨Q', hin, hz⟩ := h15 _ ok.left.left.left.left (c n).μ (c n).m B lam .open_ _ z0 (by rw [hBs]; exact D1) hB hw b1 z00 z1 (by rw [hBs]; exact slD) (by rw [hBs]; exact hP) triv
  have sB : 0 < B.s := by rw [hBs]; exact Dp
  have inb := hin.inB e0 e1 sB
  have cu := cut _ ok.left.left.right.left (c n).μ (c n).m B Q' e (e * D / 2) Cq Ce lam .open_ (fun i => (c n).a F * z i) z0 e0 e1 (by rw [hBs]; linarith) hB hin hw b1 z00 z1
    (by rw [hBs]; exact slD) (by rw [hBs]; exact hP)
  obtain ⟨c', l1, l2, l3, tz, -⟩ := id hin
  rw [hBs] at inb hz cu l2 l3
  obtain ⟨-, -, v3, v4, v5, v6, v7, -, -⟩ := vols (L := D) e0 e1 kk (by simp) l2 l3 D5
  have eD : D ^ 2 * D = D ^ 3 := by ring
  rw [eD] at v3 v4
  have Vq' : Q'.vol = Q'.s ^ 3 := by unfold Box.vol; rw [← c'.2.1, c'.2.2.2, l1]; ring
  -- the torus
  set d : ℕ := Q'.L1 + 2 * k0 * b₀ with dd
  have dr : (d : ℝ) = Q'.s + k := by rw [dd, dk, ← l1]; push_cast; ring
  have ev : Even d := by
    obtain ⟨r, hr⟩ := c'.1.2.2.1
    exact ⟨128 * r + k0 * 256, by rw [dd, hr]; simp only [b₀]; ring⟩
  have d2 : D / 2 ≤ d := by rw [dr]; linarith
  have dD : (d : ℝ) ≤ D := by rw [dr]; nlinarith
  have dR := dD.trans DR
  have tor : TorOk F d d := ⟨ev, ev, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hF.cp⟩
  have H9 := h9 _ ok D prD d d (by linarith) dD tor _ _ (InI.mono hF hM ok.e0.1 (by linarith) dD slD) su
  have hb : n3 (fun i => (c n).a F * z i) ≤ (n3 z + 1) * D ^ (-F.γ) := by
    have e2 : n3 (fun i => (c n).a F * z i) = (c n).a F * n3 z := by
      unfold n3; simp only [mul_pow]; rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq aa.le]
    have nz : 0 ≤ n3 z := Real.sqrt_nonneg _
    have : (c n).a F ≤ D ^ (-F.γ) := Real.rpow_le_rpow_of_nonpos Dp DR (by linarith)
    rw [e2]; nlinarith
  have g30 : G30 D F.X.κ₁ z0 := by
    rcases z00.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr ⟨h0, zD⟩
  have P2 := (h16 _ ok.left.left.left.right (c n).μ (c n).m Q' D z0 _ d D2 c' l1 l2 l3 tz rfl hb g30 H9).2
  have PP := trs d ev (by
    refine le_trans ?_ d2
    have : 1 / 2 ^ (j + 2) * (c n).R = (c n).R / 2 ^ (j + 1) / 2 := by rw [pow_succ 2 (j + 1)]; field_simp
    rw [this]; linarith) dR
  -- the frame, by F.4 at side `D`
  have w1 : 1 ≤ e * D / 2 := by linarith
  have fr : ∀ i ∈ frI, (⨆ (lam' : Record) (_ : Unrestr (fbox B Q' (e * D / 2) i) lam'), Zu M F (c n).q (c n).μ (c n).m D z0 (fun i => (c n).a F * z i) .open_ (fbox B Q' (e * D / 2) i) lam' (fun _ => 1)) ≤
      er (Real.exp (p * (fbox B Q' (e * D / 2) i).vol + C3 * ((c n).a F ^ 2 * sq3 z) * (fbox B Q' (e * D / 2) i).vol +
        C4 * ((fbox B Q' (e * D / 2) i).vol * (e * D / 2) ^ (-1 + F.σ)))) := by
    intro i _
    refine iSup₂_le fun lam' hl => le_of_upper ?_
    obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := fbox_sides (w := e * D / 2) inb i
    have := f4 _ (c n).μ (c n).m D (e * D / 2) z0 _ _ lam' D4 prD slD su b1 z00 zD w1 x1 x2 x3 (x4.trans hBl.le) (x5.trans B2.le) (x6.trans B3.le) hl
    rwa [sq3_smul] at this
  have tot := pc.trans (mul_le_mul_left' (hz.trans (mul_le_mul_left' (cu.trans (mul_le_mul' (mul_le_mul_left' (le_of_upper P2) _) (Finset.prod_le_prod' fr))) 2)) _)
  have two : (2 : ℝ≥0∞) = er (Real.exp (Real.log 2)) := by rw [Real.exp_log two_pos]; simp [er]
  rw [er_exp_sum, er_exp_add, er_exp_add, two, er_exp_add, er_exp_add] at tot
  refine tot.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have nV : ∑ i ∈ frI, (fbox B Q' (e * D / 2) i).vol = D ^ 3 - Q'.s ^ 3 := by rw [fbox_vol inb, Vq', VB]
  set eq := frI.equivFin
  have re : ∀ f : Fin 3 × Fin 3 × Fin 3 → ℝ, ∑ i ∈ frI, f i = ∑ j : Fin frI.card, f (eq.symm j).1 := by
    intro f; rw [← Finset.sum_coe_sort frI f]; exact (Equiv.sum_comp eq.symm fun x : frI => f x.1).symm
  rw [re] at nV ⊢
  have l00 : 0 ≤ Q'.s := by linarith
  have tv : tvol d d = (d : ℝ) ^ 3 := by unfold tvol; ring
  rw [tv]
  have fin := sum20 (p := p) (Cp := Cp) (qq := qq z) (C3 := C3) (C4 := C4) (Cc := Cc) (Cr := Cr) (Ce' := Ce') (D := D) (R := (c n).R) (V := D ^ 3) (l := Q'.s) (k := k) (d := d)
    (PP := Pp M F (c n).q (c n).μ (c n).m d d fun i => (c n).a F * z i) (a2 := (c n).a F ^ 2) (S := sq3 z) (e := e) (σ := F.σ) (W := D ^ (2 + F.κs) * Real.log (2 * D)) (et := et / 4)
    (v := fun j => (fbox B Q' (e * D / 2) (eq.symm j).1).vol) hp (by linarith) hC3 hC4 hCc zz (by positivity) e0 kk (by linarith) DR R2 σ0 rfl v3 (by rw [dr]; exact v4) (by rw [dr]; exact v5)
    (by rw [dr]; have : Q'.s ^ 3 ≤ (Q'.s + k) ^ 3 := pow_le_pow_left₀ l00 (by linarith) 3
        linarith) (by linarith) PP (by rw [← mul_assoc]; linarith) nV he
  rw [← hK'] at fin
  have e4 : Ce' * D ^ (2 + F.κs) * Real.log (2 * D) = Ce' * (D ^ (2 + F.κs) * Real.log (2 * D)) := by ring
  rw [e4]
  refine fin.trans ?_
  have e5 : (qq z + et) * ((c n).a F ^ 2 * D ^ 3) = (c n).a F ^ 2 * D ^ 3 * (qq z + 2 * (et / 4)) + et / 4 * ((c n).a F ^ 2 * D ^ 3) + et / 4 * ((c n).a F ^ 2 * D ^ 3) := by ring
  rw [e5]
  have : 0 ≤ et / 4 * ((c n).a F ^ 2 * D ^ 3) := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- **Theorem G.20** -/
theorem G20_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (h15 : G_15 M) (h16 : G_16 rk M) (f4 : F4u rk M)
    (cutT : CutT rk M) (cut : CutN M) (c27 : Cut27 M) (cv : CvxT M) (hz : HolZ M) (pb : Pbd M) (c11 : C11D rk M) (pc : PreCh rk M) : G_20 rk M h e2s := by
  intro F hF hτ s₀
  obtain ⟨t1, C3', -, H⟩ := G18_of hM hcp hCp g28 f4 cutT cut cv hz c11 F hF hτ s₀
  obtain ⟨t2, C3, hC3, C4, hC4, R0, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t3, Cc, hCc, cutT⟩ := cutT F hF hτ s₀
  obtain ⟨t4, Cc', hCc', cut⟩ := cut F hF hτ
  obtain ⟨t5, dc, c11'⟩ := c11 F hF hτ s₀
  obtain ⟨t6, cube⟩ := cube20 hF hM hτ h15 h16 c27 pb c11 pc s₀
  refine ⟨t1.sup (t6.sup (t2.sup (t3.sup (t4.sup t5)))), fun c hc qj qq hq ρ hρ z et het => ?_⟩
  obtain ⟨φ, hφ, qj', qq', a1, a2, -, -, -, a6⟩ := H _ c hc
  have q0 := q_props hφ hq a1 fun j hj z => ⟨(mul_nonneg hcp.le (sq3_nn z)).trans (a2 j hj z).1, a6 j hj z⟩
  have qz : 0 ≤ qq z := (q0 1 le_rfl z).1.trans (q0 1 le_rfl z).2
  have c' : SeqG rk M F (t6.sup (t2.sup (t3.sup (t4.sup t5)))) h e2s s₀ c := ⟨hc.top, fun n => (hc.pri n).right, hc.slope, hc.h14⟩
  have f4' : F4c rk M F (t6.sup (t2.sup (t3.sup (t4.sup t5)))) s₀ C3 C4 R0 := fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.right.left
  have tor := fun κ (hκ : (0 : ℝ) < κ) et (he : (0 : ℝ) < et) => G19u hF hC3 hC4 hCc (t := t6.sup (t2.sup (t3.sup (t4.sup t5)))) f4'
    (fun f hf => by obtain ⟨R0, x⟩ := cutT f hf; exact ⟨R0, fun q μ m R d b h1 h2 => x q μ m R d b h1 h2.right.right.left⟩) c' hq q0 hκ z he
  obtain ⟨κ, hκ, k1, k2, k3⟩ : ∃ κ > 0, 2 * κ ≤ ρ 0 ∧ 2 * κ ≤ ρ 1 ∧ 2 * κ ≤ ρ 2 := by
    refine ⟨min (ρ 0) (min (ρ 1) (ρ 2)) / 2, by have := (hρ 0).1; have := (hρ 1).1; have := (hρ 2).1; positivity, ?_, ?_, ?_⟩
    · have := min_le_left (ρ 0) (min (ρ 1) (ρ 2)); linarith
    · have := (min_le_right (ρ 0) (min (ρ 1) (ρ 2))).trans (min_le_left _ _); linarith
    · have := (min_le_right (ρ 0) (min (ρ 1) (ρ 2))).trans (min_le_right _ _); linarith
  obtain ⟨j, -, hj, jκ⟩ := choose_j (6 * C3 * sq3 z) κ hκ (et := et / 3) (by positivity)
  filter_upwards [cube _ C3 C4 R0 hC3 hC4 f4' h e2s c c' qq z qz tor j (et / 3) (by positivity), evR hc (small hF z), evR hc (eventually_ge_atTop (max (max R0 dc) (max 1 (256 / κ)))),
    evR hc (DN_pos j), evR hc (DN_low j), evR hc (dom0 hF (3 * 2 ^ (j + 1) * Cc' + 6 * C4) (b := et / 3 * κ ^ 3) (by positivity))]
    with n h1 h2 h3 h4 h5 h6 S lam ext z0 _ s1 s2 s3 u3 u1 u2 hw z00 z01
  simp only [max_le_iff] at h3
  obtain ⟨⟨R0', Rc⟩, R1, Rk⟩ := h3
  have Rp : 0 < (c n).R := by linarith
  obtain ⟨sl, su⟩ := hc.slope n
  have pr := (hc.pri n).right
  have aa : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  rw [div_le_iff₀ hκ] at Rk
  have b2 : (b₀ : ℝ) = 256 := by norm_num [b₀]
  rw [b2] at s1 s2 s3
  have low : ∀ {x r : ℝ}, |x - r * (c n).R| ≤ 256 → 2 * κ ≤ r → κ * (c n).R ≤ x := fun h hr => by
    have := (abs_le.1 h).1; have := mul_le_mul_of_nonneg_right hr Rp.le; linarith
  have g1 := low s1 k1; have g2 := low s2 k2; have g3 := low s3 k3
  have Dκ : (DN j (c n).R : ℝ) ≤ κ * (c n).R := by
    refine (DN_le Rp.le j).trans ?_
    calc (c n).R / 2 ^ j = 1 / 2 ^ j * (c n).R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right jκ Rp.le
  have z1 : z0 ≤ 1 := z01.trans (Real.exp_le_one_iff.2 (by have := Real.rpow_nonneg Rp.le F.X.κ₁; linarith))
  have cu := fun n' a1 a2 a3 dv => cut _ pr.right.right.right.left.1 (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) S lam ext n' a1 a2 a3 R1 sl
    (c11' _ _ Rc pr.right.right.right.right _ _ sl su) h2 z00 z1 hw u1 u2 u3 dv
  have fb := fill_bound hF hC3 hC4 hCc' hκ f4' (c := c n) (j := j) (z0 := z0) (z := z) (y := qq z + et / 3) (Q := S) (L1 := S.L1) (L2 := S.L2) (L3 := S.len) R0' R1 pr sl su h2 z00 z01 h4 h5
    (by linarith) (by exact_mod_cast Dκ.trans g1) (by exact_mod_cast Dκ.trans g2) (Dκ.trans g3) u1 u2 u3 g1 g2 g3 cu (fun B b1 b2 b3 => h1 B z0 z00 z01 b1 b2 b3)
  refine upper.mono fb ?_
  have V : S.vol = (S.L1 : ℝ) * S.L2 * S.len := rfl
  rw [← V]
  have V3 : (κ * (c n).R) ^ 3 ≤ S.vol := by
    rw [V]; calc (κ * (c n).R) ^ 3 = (κ * (c n).R) * (κ * (c n).R) * (κ * (c n).R) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul g1 g2 (by positivity) (by positivity)) g3 (by positivity) (by positivity)
  have V0 : 0 ≤ S.vol := le_trans (by positivity) V3
  have h7 : et / 3 * κ ^ 3 * (((c n).R ^ (-F.γ)) ^ 2 * (c n).R ^ 3) ≤ (c n).a F ^ 2 * S.vol * (et / 3) := by
    have := mul_le_mul_of_nonneg_left V3 (show 0 ≤ et / 3 * (c n).a F ^ 2 by positivity)
    have ea : (c n).a F = (c n).R ^ (-F.γ) := rfl
    rw [← ea]; calc _ = et / 3 * (c n).a F ^ 2 * (κ * (c n).R) ^ 3 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h8 := mul_le_mul_of_nonneg_left (show qq z + et / 3 + 6 * C3 * sq3 z / (κ * 2 ^ j) ≤ qq z + et / 3 + et / 3 by linarith) (show 0 ≤ (c n).a F ^ 2 * S.vol by positivity)
  have e1 : (c n).a F ^ 2 * S.vol * (qq z + et) = (c n).a F ^ 2 * S.vol * (qq z + et / 3 + et / 3) + (c n).a F ^ 2 * S.vol * (et / 3) := by ring
  have e2 : ((c n).P F M).p = (prm M F (c n).q (c n).μ (c n).m).p := rfl
  rw [e1, e2]; linarith

end FHGR
#print axioms FHGR.cube20
#print axioms FHGR.G20_full
