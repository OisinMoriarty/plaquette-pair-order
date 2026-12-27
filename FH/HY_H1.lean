/-
FH.HY_H1: **Theorem H.1 for the definite prefix** `prefB D b cst`. `H1_at`: (H1) at one point, from the window, the subgradient, `|μ| ≤ 1`, (LC_k) for `k < J(L)`, Theorem G.10 at `L`;
`H1p_of`: the statement `H1p` of FH.HX_XZA for `modelP D (prefB D b cst)`.
NAMED: `CstB6` (exists: `cstB6_ex`), `CstLC`, `LCbrS` (Lemma B.2, bridge of (LC)), `TopBr` (the same bridge for (C25)), and for `H1p_of` also `LCin` ((LC_k), `k < J(L)`: retained from the earlier sides in J.1). No axioms, no `sorry`.
-/
import FH.HY_S1B
import FH.HY_TraceB
import FH.HY_Ar
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.HX.Pe (H1p)
open FH.HX (SupH)
set_option linter.all false
noncomputable section
namespace FH.HY
open FH.PF
/-- NAMED: (C25) of Theorem G.10 at `L`, for the graphs of B.D3 and the prefix `prefB`, gives (C25) of the path model at stage `J(L)` for the mark lists of primitives (Lemma B.2(1), as `CstLC`, `LCbrS` for (LC)) -/
def TopBr [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  ∀ (μ m : ℝ) (L : ℕ) [NeZero L], Even L → InI (FH.P.modelP0 D) F q L μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 1 ≤ Jd F q L → 200 * FHG.Rj F q (Jd F q L - 1) ≤ L →
  FHGR.U.Top10 rk (FH.P.modelP D (prefB D b cst)) F q μ m L → ∀ (J : ℕ) [NeZero J], 2 * L ∣ J → ∀ hor : Bool,
    TopR (pmC L J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor L J (cq cst F q).κ 0))) 0 (stB D b cst F q μ m L J hor 0 (Jd F q L)).1 (cq cst F q).r₀ ((cq cst F q).Rj q.R₀ (Jd F q L - 1)) (cq cst F q).Ccl (cq cst F q).ccl
/-- (LC_k) for all `k < J(L)`, at `g = 0` -/
def LCat [FHGR.U.Item3] (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par) (μ m Clow : ℝ) (L : ℕ) : Prop := ∀ k < Jd F q L, LC2 rk M F q μ m k 0 (q.Λ + 1) 1 Clow
/-- the constant `C_T1` -/
def CT1 (D : Local) : ℝ := 4 * (1 / 2 + 2 * (Cm D.τ + 2)) / D.τ + 1
lemma ex3 {b : ℝ} (b0 : 0 ≤ b) (h : b ≤ 1 / 8) : Real.exp (-(2 * b)) ≤ 2 - Real.exp b := by
  have a : Real.exp b ≤ 1 + b + b ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := b) (by rw [abs_of_nonneg b0]; linarith)
    have := (abs_le.1 this).2; linarith
  have c : Real.exp (-(2 * b)) ≤ 1 + (-(2 * b)) + (-(2 * b)) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -(2 * b)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
    have := (abs_le.1 this).2; linarith
  nlinarith
lemma lam1 {c : FH.C.Cst} {R₀ : ℝ} (hc : c.Ok) (h1 : 1 ≤ R₀) (i : ℕ) : 1 ≤ c.lam R₀ i := by
  have r := Rj1 hc h1 i
  rw [FH.R6.lam_eq hc h1 i]
  have a : 0 ≤ R₀ ^ c.ν := Real.rpow_nonneg (by linarith) _
  have p := hc.P
  have ϱ := hc.r.1
  have l1 : 0 ≤ Real.log (2 * c.Rj R₀ i) := Real.log_nonneg (by linarith)
  have l2 : 0 ≤ Real.log c.ϱ := Real.log_nonneg (by linarith)
  have : 0 ≤ c.CP * (2 * Real.log (2 * c.Rj R₀ i) + 2 * Real.log c.ϱ) / 2 ^ i := by positivity
  linarith
set_option maxHeartbeats 1600000 in
/-- **Theorem H.1 at one point** -/
theorem H1_at : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → TopBr D b cst rk t5 → ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ (q : Par) (c Cβ : ℝ), 0 < c → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ m, |μ| ≤ 1 → InI (FH.P.modelP D (prefB D b cst)) F q L μ → FHG.Sub (FH.P.modelP D (prefB D b cst)) ε μ m →
    LCat rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m Clow L → FHGR.U.Top10 rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m L →
    ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, H1at D (CT1 D) ε μ β (hN L) L j := by
  obtain ⟨Cf, H⟩ := S1_B6
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 Clow hCl F hF hτ => ?_⟩
  obtain ⟨t2, H⟩ := H hD h1 hLC h4 Clow hCl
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
  have hTop := h5 F hF hτ _ ok.right μ m L ev hi hs (by rw [hi2]; omega) (by rw [hi2, Nat.add_sub_cancel]; exact h200') htop J ⟨k, rfl⟩ (!j)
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
/-- local conditions retained in `SupH`: (LC_k), `k < J(L)`, at every slope of `SupH` -/
def LCin [FHGR.U.Item3] (rk : FHG.RankRule) (M : Model) (Clow : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
  ∀ μ m, |μ| ≤ 1 → InI M F q L μ → FHG.Sub M ε μ m → FH.T.U.TopWithLC rk M F { q with ε := ε } μ m L → FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ L) → LCat rk M F { q with ε := ε } μ m Clow L
/-- **`H1p` for the definite prefix** -/
theorem H1p_of : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → TopBr D b cst rk t5 → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → H1p rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨Cf, H⟩ := H1_at
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 Clow hCl hlc => ?_⟩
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
end FH.HY
#print axioms FH.HY.H1_at
#print axioms FH.HY.H1p_of
