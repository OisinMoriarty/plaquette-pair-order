/-
The users of FH.HY.TopBr with the local conditions below the top in its hypotheses (TopBrL).
The proofs are those of FH.HY_H1, FH.HY_S14 and FH.HY_All; only the argument hlc is added.
-/
import FH.CY_HFeed
import FH.HY_All
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.HR FH.HX FH.HX.Pe FH.T.U FH.T.U.X
set_option linter.all false
noncomputable section
namespace FH.HY.Local
open FH.PF
set_option maxHeartbeats 1600000 in
/-- **Theorem H.1 at one point** -/
theorem H1_at : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) → ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ (q : Par) (c Cβ : ℝ), 0 < c → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ m, |μ| ≤ 1 → InI (FH.P.modelP D (prefB D b cst)) F q L μ → FHG.Sub (FH.P.modelP D (prefB D b cst)) ε μ m →
    LCat rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m Clow L → FHGR.U.Top10 rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m L →
    ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, H1at D (CT1 D) ε μ β (hN L) L j := by
  obtain ⟨Cf, H⟩ := S1_B6
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 h5 Clow hCl F hF hτ => ?_⟩
  obtain ⟨t2, H⟩ := H hD h1 hLC h4 Clow hCl
  obtain ⟨t5, h5⟩ := h5 Clow hCl
  obtain ⟨Cv, hv8, h1⟩ := h1
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  refine ⟨((t1 F).sup (t2 F)).sup (t5 F), fun q c Cβ hc => ?_⟩
  have τ0 := hD.τpos
  by_cases hg : 1 ≤ q.R₀ ∧ 0 < (cq cst F q).cs
  swap
  · refine ⟨0, fun ε ok => absurd ?_ hg⟩
    obtain ⟨⟨⟨c1, -, -⟩, -⟩, -⟩ := h1 _ ok.left.left
    exact ⟨((Real.one_le_exp (by positivity)).trans ok.r).trans ok.R.1, c1.s.1⟩
  obtain ⟨L1, HL⟩ := thrL (Adm3.ok hF) hg.1 hg.2 (A := (32 * (2 + |Cβ|) + 24) / D.τ) 8
  refine ⟨max L1 4, fun ε ok L nz ev hL μ m hμ hi hs hlc htop β hA hr j => ?_⟩
  obtain ⟨J1, h200, hd1, hd2, hsm⟩ := HL L ((le_max_left _ _).trans hL)
  have L4 : 4 ≤ L := (le_max_right _ _).trans hL
  have L4' : (4:ℝ) ≤ L := by exact_mod_cast L4
  obtain ⟨⟨⟨c1, -, -⟩, e1, -⟩, -⟩ := h1 _ ok.left.left
  obtain ⟨k, k0, hβ⟩ := hA
  set J : ℕ := 2 * L * k with hJ
  haveI nJ : NeZero J := ⟨by positivity⟩
  have hβ : β = D.τ * J := by rw [hβ, hJ]; push_cast; ring
  have LJ : L ≤ J := by rw [hJ]; nlinarith
  have eJ : Even J := ⟨L * k, by rw [hJ]; ring⟩
  obtain ⟨i, hi1⟩ : ∃ i, Jd F q L = i + 1 := ⟨Jd F q L - 1, by omega⟩
  have hi2 : Jd F { q with ε := ε } L = i + 1 := hi1
  have h200' : 200 * FHG.Rj F { q with ε := ε } i ≤ L := by have := h200; rw [hi1, Nat.add_sub_cancel] at this; exact this
  set cc := cq cst F { q with ε := ε } with hcc
  have eR : cc.Rj q.R₀ i = FHG.Rj F q i := by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have hdel : hN L ≤ cc.del q.R₀ (i + 1) / 2 := by
    show hN L ≤ cc.cs / cc.Rj q.R₀ i ^ 10 / 2
    rw [eR]; rw [hi1, Nat.add_sub_cancel] at hd1; exact hd1
  have N0 : 0 < Nn L := by unfold Nn; positivity
  have hN0 : 0 < hN L := Real.rpow_pos_of_pos N0 _
  have hTop := h5 F hF hτ _ ok.right μ m L ev hi hs (by rw [hi2]; omega) (by rw [hi2, Nat.add_sub_cancel]; exact h200') hlc htop J ⟨k, rfl⟩ (!j)
  rw [hi2] at hTop
  obtain ⟨Z, Z0, z1, z2⟩ := H F hF hτ _ ok.left.right μ m L i (by linarith) hi hs hμ L J ev eJ h200' (h200'.trans (by exact_mod_cast LJ)) (fun k hk => hlc k (by rw [hi2]; omega)) (i + 1) le_rfl (!j) hTop (hN L) (by rw [abs_of_pos hN0]; exact hdel) (by nlinarith)
  have κ0 : 0 ≤ cc.κ := by have := c1.k; have := le_max_right cc.Ccl 0; linarith
  have T := fun h hh => trace_ih hD b ok.e.1 (Pm' D F { q with ε := ε } μ m) hτ (show |(Pm' D F { q with ε := ε } μ m).μ| ≤ 1 from hμ) j L J ev L4 κ0 (h := h) hh
  have T1 := T (hN L) (by rw [abs_of_pos hN0]; linarith)
  have T0 := T 0 (by norm_num)
  have pμ : (Pm' D F { q with ε := ε } μ m).μ = μ := rfl
  rw [Complex.ofReal_zero, mul_zero, e3_zero, zero_smul, sub_zero, FH.HX.Pe.pf_two (Hmu_herm D L ε _), pμ] at T0
  rw [pμ] at T1
  rw [T0] at z1; rw [T1, Complex.norm_real, Real.norm_eq_abs] at z2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at z1
  set V : ℝ := ((Fintype.card (RC L J) : ℕ) : ℝ) with hV
  have V1 : V = 4 * (Nn L * J) := by
    rw [hV]; show ((Fintype.card ((Pl L × Fin J) × Option (Fin 3)) : ℕ) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; unfold Nn; push_cast; ring
  have J0 : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero nJ.out
  have β0 : 0 < β := by rw [hβ]; positivity
  set E := Real.exp (-(2:ℝ) ^ (i + 1)) with hE
  have E0 : 0 < E := Real.exp_pos _
  set B : ℝ := V * Real.exp (-(cc.lam q.R₀ (i + 1) * 2 ^ (i + 1))) with hB
  have V0 : 0 < V := by rw [V1]; positivity
  have B0 : 0 ≤ B := by positivity
  have BE : B ≤ V * E := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) V0.le
    exact le_mul_of_one_le_left (by positivity) (lam1 c1 hg.1 _)
  have NL : Nn L = (L:ℝ) ^ 2 := by unfold Nn; ring
  have Vβ : V = 4 * Nn L * β / D.τ := by rw [V1, hβ]; field_simp
  rw [hi1] at hsm
  have N1 : 1 ≤ Nn L := by rw [NL]; nlinarith
  have βN : β ≤ (2 + |Cβ|) * (Nn L) ^ 3 := by
    have a := abs_nonneg Cβ
    have n3 : Nn L ≤ (Nn L) ^ 3 := le_self_pow₀ N1 (by norm_num)
    have n30 : 0 ≤ (Nn L) ^ 3 := by positivity
    rcases hr with h | h
    · have := h.2; nlinarith
    · have := h.2; have := mul_le_mul_of_nonneg_right (le_abs_self Cβ) n30; nlinarith
  have B1 : B ≤ 1 / 8 := by
    have a : V ≤ 4 * (2 + |Cβ|) / D.τ * (L:ℝ) ^ 8 := by
      rw [Vβ, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ τ0.le
      calc 4 * Nn L * β ≤ 4 * Nn L * ((2 + |Cβ|) * (Nn L) ^ 3) := by gcongr
        _ = _ := by rw [NL]; ring
    have b1 : 8 * (V * E) ≤ (32 * (2 + |Cβ|) + 24) / D.τ * (L:ℝ) ^ 8 * E := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ E0.le
      calc 8 * V ≤ 8 * (4 * (2 + |Cβ|) / D.τ * (L:ℝ) ^ 8) := by linarith
        _ = (32 * (2 + |Cβ|)) / D.τ * (L:ℝ) ^ 8 := by ring
        _ ≤ _ := by gcongr; linarith
    linarith
  have L0 : (0:ℝ) < L := by linarith
  have Nh : Nn L * (hN L) ^ 2 = (L:ℝ)⁻¹ := by
    unfold hN; rw [NL, ← Real.rpow_natCast (L:ℝ) 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul L0.le, ← Real.rpow_mul L0.le, ← Real.rpow_add L0, ← Real.rpow_neg_one]; congr 1; norm_num
  have B3 : 3 * B ≤ β * (Nn L * (hN L) ^ 2) := by
    rw [Nh]
    have a : 12 / D.τ * (L:ℝ) ^ 3 * E ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ E0.le) hsm
      have p : (L:ℝ) ^ 3 ≤ (L:ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have := abs_nonneg Cβ
      gcongr; linarith
    calc 3 * B ≤ 3 * (V * E) := by linarith
      _ = β * (12 / D.τ * (L:ℝ) ^ 3 * E) * (L:ℝ)⁻¹ := by rw [Vβ, NL]; field_simp; ring
      _ ≤ β * 1 * (L:ℝ)⁻¹ := by gcongr
      _ = _ := by ring
  set p0 := pf β (Hmu D L ε μ) with hp0
  have p00 : 0 < p0 := pf_pos (Hmu_herm D L ε μ) β
  rw [← hβ] at z1 z2
  have low : Z * Real.exp (-(2 * B)) ≤ p0 ^ 2 := by
    have a := (abs_le.1 z1).1
    have b := mul_le_mul_of_nonneg_left (ex3 B0 B1) Z0.le
    linarith
  unfold H1at
  set ph := pf β (two (Hmu D L ε μ) - ((hN L : ℝ):ℂ) • Jj D.bF j) with hph
  have rat : ph / p0 ^ 2 ≤ Real.exp ((1 / 2 + 2 * (Cm D.τ + 2)) * hN L ^ 2 * V + 3 * B) := by
    rw [div_le_iff₀ (by positivity)]
    refine (le_abs_self _).trans (z2.trans ?_)
    calc _ = Real.exp ((1 / 2 + 2 * (Cm D.τ + 2)) * hN L ^ 2 * V + 3 * B) * (Z * Real.exp (-(2 * B))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (Real.exp_pos _).le
  have Cm0 : 0 ≤ Cm D.τ := by unfold Cm; positivity
  have lg : Real.log (ph / p0 ^ 2) ≤ (1 / 2 + 2 * (Cm D.τ + 2)) * hN L ^ 2 * V + 3 * B := by
    by_cases h : 0 < ph / p0 ^ 2
    · rw [Real.log_le_iff_le_exp h]; exact rat
    · have : ph / p0 ^ 2 = 0 ∨ ph / p0 ^ 2 < 0 := (not_lt.1 h).eq_or_lt
      have hph0 : 0 < ph := by
        refine pf_pos ?_ β
        have t2 : Herm (two (Hmu D L ε μ)) := by
          have hHh : Herm (Hmu D L ε μ) := Hmu_herm D L ε μ
          unfold Herm two FH.HI.l1 FH.HI.l2; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hHh]
        have hJj : Herm (Jj D.bF j : Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ) := Jj_herm _ j
        unfold Herm at *; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, t2, hJj, Complex.star_def, Complex.conj_ofReal]
      exact absurd (div_pos hph0 (by positivity)) h
  rw [inv_mul_le_iff₀ β0]
  refine lg.trans ?_
  calc _ ≤ (1 / 2 + 2 * (Cm D.τ + 2)) * hN L ^ 2 * V + β * (Nn L * (hN L) ^ 2) := by linarith
    _ = _ := by rw [Vβ]; unfold CT1; field_simp
/-- **`H1p` for the definite prefix** -/
theorem H1p_of : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → H1p rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨Cf, H⟩ := H1_at
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 h5 Clow hCl hlc => ?_⟩
  have τ0 := hD.τpos
  refine ⟨CT1 D, by unfold CT1 Cm; positivity, fun F hF hτ => ?_⟩
  obtain ⟨t, H⟩ := H hD h1 hLC h4 h5 Clow hCl F hF hτ
  obtain ⟨t', hlc⟩ := hlc F hF hτ
  refine ⟨t.sup t', fun q c Cβ hc => ?_⟩
  obtain ⟨L1, H⟩ := H q c Cβ hc
  obtain ⟨L2, hlc⟩ := hlc q
  refine ⟨max L1 L2, fun ε ok L nz ev hL μ hS β hA hr j => ?_⟩
  obtain ⟨hμ, m, a, b', d, e⟩ := hS
  exact H ε ok.left L nz ev ((le_max_left _ _).trans hL) μ m hμ a b' (hlc ε ok.right L nz ev ((le_max_right _ _).trans hL) μ m hμ a b' d e) d.1 β hA hr j
set_option maxHeartbeats 1600000 in
/-- **Theorem H.14, the expansion statement, at one point** -/
theorem S14_at : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) → A11 D b → ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ (q : Par) (δ : ℝ), 0 < δ → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ m, |μ| ≤ 1 → InI (FH.P.modelP D (prefB D b cst)) F q L μ → FHG.Sub (FH.P.modelP D (prefB D b cst)) ε μ m →
    LCat rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m Clow L → FHGR.U.Top10 rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m L →
    ∀ β, Allowed D.τ L β → (Nn L ≤ β ∧ β ≤ (Nn L) ^ 4) → ∀ u, (u = uStar D ε ∨ u = -uStar D ε) → pf β (Hmu D L ε μ - (u:ℂ) • Sop L) ≤ (1 + δ) * pf β (Hmu D L ε μ) := by
  obtain ⟨Cf, H⟩ := S2_B6
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 h5 hA11 Clow hCl F hF hτ => ?_⟩
  obtain ⟨t2, H⟩ := H hD h1 hLC h4 Clow hCl
  obtain ⟨t5, h5⟩ := h5 Clow hCl
  obtain ⟨Cv, hv8, h1⟩ := h1
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  refine ⟨((t1 F).sup (t2 F)).sup (t5 F), fun q δ hδ => ?_⟩
  have τ0 := hD.τpos
  by_cases hg : 1 ≤ q.R₀ ∧ 0 < (cq cst F q).cs
  swap
  · refine ⟨0, fun ε ok => absurd ?_ hg⟩
    obtain ⟨⟨⟨c1, -, -⟩, -⟩, -⟩ := h1 _ ok.left.left
    exact ⟨((Real.one_le_exp (by positivity)).trans ok.r).trans ok.R.1, c1.s.1⟩
  obtain ⟨L1, HL⟩ := thrL (Adm3.ok hF) hg.1 hg.2 (A := (32 + 12 / δ) / D.τ) 10
  refine ⟨max L1 4, fun ε ok L nz ev hL μ m hμ hi hs hlc htop β hA hr u hu => ?_⟩
  obtain ⟨J1, h200, hd1, hd2, hsm⟩ := HL L ((le_max_left _ _).trans hL)
  have L4 : 4 ≤ L := (le_max_right _ _).trans hL
  have L4' : (4:ℝ) ≤ L := by exact_mod_cast L4
  obtain ⟨⟨⟨c1, -, -⟩, e1, -⟩, -⟩ := h1 _ ok.left.left
  obtain ⟨k, k0, hβ⟩ := hA
  set J : ℕ := 2 * L * k with hJ
  haveI nJ : NeZero J := ⟨by positivity⟩
  have hβ : β = D.τ * J := by rw [hβ, hJ]; push_cast; ring
  have LJ : L ≤ J := by rw [hJ]; nlinarith
  have eJ : Even J := ⟨L * k, by rw [hJ]; ring⟩
  obtain ⟨i, hi1⟩ : ∃ i, Jd F q L = i + 1 := ⟨Jd F q L - 1, by omega⟩
  have hi2 : Jd F { q with ε := ε } L = i + 1 := hi1
  have h200' : 200 * FHG.Rj F { q with ε := ε } i ≤ L := by have := h200; rw [hi1, Nat.add_sub_cancel] at this; exact this
  set cc := cq cst F { q with ε := ε } with hcc
  have eR : cc.Rj q.R₀ i = FHG.Rj F q i := by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have hdel : hN L ≤ cc.del q.R₀ (i + 1) / 2 := by
    show hN L ≤ cc.cs / cc.Rj q.R₀ i ^ 10 / 2
    rw [eR]; rw [hi1, Nat.add_sub_cancel] at hd1; exact hd1
  have N0 : 0 < Nn L := by unfold Nn; positivity
  have hN0 : 0 < hN L := Real.rpow_pos_of_pos N0 _
  have hTop := h5 F hF hτ _ ok.right μ m L ev hi hs (by rw [hi2]; omega) (by rw [hi2, Nat.add_sub_cancel]; exact h200') hlc htop J ⟨k, rfl⟩ true
  rw [hi2] at hTop
  have κ0 : 0 ≤ cc.κ := by have := c1.k; have := le_max_right cc.Ccl 0; linarith
  have us : |u| ≤ uStar D ε := by
    have : 0 ≤ uStar D ε := by unfold uStar; have := FH.HX.g_pos hD; positivity
    rcases hu with h | h <;> rw [h]
    · rw [abs_of_nonneg this]
    · rw [abs_neg, abs_of_nonneg this]
  obtain ⟨Θ, hΘ, hZu⟩ := hA11 ε ok.e.1 (Pm' D F { q with ε := ε } μ m) hτ hμ cc.κ κ0 L J ev L4 true u us
  have p2 : 2 ^ (i + 1) ≤ J := by
    have r1 := c1.r.2.2.1
    have a : (2:ℝ) ^ i ≤ cc.Rj q.R₀ i := by
      calc (2:ℝ) ^ i ≤ cc.ϱ ^ i := pow_le_pow_left₀ (by norm_num) (by linarith) _
        _ ≤ q.R₀ * cc.ϱ ^ i := le_mul_of_one_le_left (by positivity) hg.1
    rw [eR] at a
    have b : 200 * FHG.Rj F q i ≤ L := h200'
    have c : (2:ℝ) ^ (i + 1) ≤ L := by rw [pow_succ]; have : (0:ℝ) < 2 ^ i := by positivity
                                       linarith
    exact (show 2 ^ (i + 1) ≤ L by exact_mod_cast c).trans LJ
  obtain ⟨Z, Z0, z1, z2⟩ := H F hF hτ _ ok.left.right μ m L i (by linarith) hi hs hμ L J ev eJ h200' (h200'.trans (by exact_mod_cast LJ)) (fun k hk => hlc k (by rw [hi2]; omega)) (i + 1) le_rfl true hTop p2 Θ hΘ
  have T0 := trace_ih hD b ok.e.1 (Pm' D F { q with ε := ε } μ m) hτ (show |(Pm' D F { q with ε := ε } μ m).μ| ≤ 1 from hμ) false L J ev L4 κ0 (h := 0) (by norm_num)
  have pμ : (Pm' D F { q with ε := ε } μ m).μ = μ := rfl
  rw [Complex.ofReal_zero, mul_zero, e3_zero, zero_smul, sub_zero, FH.HX.Pe.pf_two (Hmu_herm D L ε _), pμ] at T0
  have T0 : Zrep (Pot.zero (pmC L J (Pm' D F { q with ε := ε } μ m) true)) (famC (F0B b ε (Pm' D F { q with ε := ε } μ m) true L J cc.κ 0)) 0 = _ := T0
  rw [pμ] at hZu
  rw [T0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at z1
  rw [hZu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at z2
  set V : ℝ := ((Fintype.card (RC L J) : ℕ) : ℝ) with hV
  have V1 : V = 4 * (Nn L * J) := by
    rw [hV]; show ((Fintype.card ((Pl L × Fin J) × Option (Fin 3)) : ℕ) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; unfold Nn; push_cast; ring
  have J0 : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero nJ.out
  have β0 : 0 < β := by rw [hβ]; positivity
  set E := Real.exp (-(2:ℝ) ^ (i + 1)) with hE
  have E0 : 0 < E := Real.exp_pos _
  set B : ℝ := V * Real.exp (-(cc.lam q.R₀ (i + 1) * 2 ^ (i + 1))) with hB
  have V0 : 0 < V := by rw [V1]; positivity
  have B0 : 0 ≤ B := by positivity
  have BE : B ≤ V * E := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) V0.le
    exact le_mul_of_one_le_left (by positivity) (lam1 c1 hg.1 _)
  have NL : Nn L = (L:ℝ) ^ 2 := by unfold Nn; ring
  have Vβ : V = 4 * Nn L * β / D.τ := by rw [V1, hβ]; field_simp
  rw [hi1] at hsm
  have N1 : 1 ≤ Nn L := by rw [NL]; nlinarith
  have δi : 0 ≤ 12 / δ := by positivity
  have VL : V ≤ 4 / D.τ * (L:ℝ) ^ 10 := by
    rw [Vβ, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ τ0.le
    calc 4 * Nn L * β ≤ 4 * Nn L * (Nn L) ^ 4 := by gcongr; exact hr.2
      _ = _ := by rw [NL]; ring
  have key : (8 + 3 / δ) * B ≤ 1 := by
    refine le_trans ?_ hsm
    calc (8 + 3 / δ) * B ≤ (8 + 3 / δ) * (4 / D.τ * (L:ℝ) ^ 10 * E) := mul_le_mul_of_nonneg_left (BE.trans (mul_le_mul_of_nonneg_right VL E0.le)) (by positivity)
      _ = _ := by ring
  have B1 : B ≤ 1 / 8 := by have : 0 ≤ 3 / δ * B := by positivity
                            linarith
  have B2 : B ≤ δ / 3 := by
    have : 3 / δ * B ≤ 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_one hδ] at this; linarith
  rw [← hβ] at z1 z2
  set p0 := pf β (Hmu D L ε μ) with hp0
  have p00 : 0 < p0 := pf_pos (Hmu_herm D L ε μ) β
  have low : Z * Real.exp (-(2 * B)) ≤ p0 ^ 2 := by
    have a := (abs_le.1 z1).1
    have b := mul_le_mul_of_nonneg_left (ex3 B0 B1) Z0.le
    linarith
  set pu := pf β (Hmu D L ε μ - (u:ℂ) • Sop L) with hpu
  have up : pu ^ 2 ≤ Z * Real.exp B := by have a := (abs_le.1 z2).2; linarith
  have e3 : Real.exp (3 * B) ≤ (1 + δ) ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 3 * B) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have := (abs_le.1 h).2
    nlinarith
  have fin : pu ^ 2 ≤ ((1 + δ) * p0) ^ 2 := by
    calc pu ^ 2 ≤ Z * Real.exp B := up
      _ = Real.exp (3 * B) * (Z * Real.exp (-(2 * B))) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 + δ) ^ 2 * p0 ^ 2 := mul_le_mul e3 low (by positivity) (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq fin (by positivity)
/-- **`S14x` for the definite prefix** -/
theorem S14x_of : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) → A11 D b → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → S14x rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨Cf, H⟩ := S14_at
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 h5 hA Clow hCl hlc F hF hτ => ?_⟩
  obtain ⟨t, H⟩ := H hD h1 hLC h4 h5 hA Clow hCl F hF hτ
  obtain ⟨t', hlc⟩ := hlc F hF hτ
  refine ⟨t.sup t', fun q δ hδ => ?_⟩
  obtain ⟨L1, H⟩ := H q δ hδ
  obtain ⟨L2, hlc⟩ := hlc q
  refine ⟨max L1 L2, fun ε ok L nz ev hL μ hS β hA hr u hu => ?_⟩
  obtain ⟨hμ, m, a, b', d, e⟩ := hS
  exact H ε ok.left L nz ev ((le_max_left _ _).trans hL) μ m hμ a b' (hlc ε ok.right L nz ev ((le_max_right _ _).trans hL) μ m hμ a b' d e) d.1 β hA hr u hu
theorem partH_prefB : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) → A11 D b → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → H13x rk D (FH.P.modelP D (prefB D b cst)) prof →
      H1hypU rk D (FH.P.modelP D (prefB D b cst)) ∧ H14x rk D (FH.P.modelP D (prefB D b cst)) ∧ H15x rk D (FH.P.modelP D (prefB D b cst)) ∧ H16x rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨C1, H1⟩ := H1p_of
  obtain ⟨C2, H2⟩ := S14x_of
  refine ⟨fun x => max (C1 x) (C2 x), fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 h5 hA Clow hCl hlc h13 => ?_⟩
  exact partH_modelP hD rk _ prof_ok (H1 hD (CstB6.mono h1 fun x => le_max_left _ _) hLC h4 h5 Clow hCl hlc) (H2 hD (CstB6.mono h1 fun x => le_max_right _ _) hLC h4 h5 hA Clow hCl hlc) h13
#print axioms partH_prefB
end FH.HY.Local
