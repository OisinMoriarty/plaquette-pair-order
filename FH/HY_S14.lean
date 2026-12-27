/-
FH.HY_S14: **Theorem H.14 (its expansion statement `S14x`) for the definite prefix**. `S14_at`: `Z(±u_*) ≤ (1+δ) Z(0)` at one point; `S14x_of`: the statement `S14x` of FH.HX_XZA for `modelP D (prefB D b cst)`.
NAMED: `A11` (Lemma A.11 with the exact trace in the spin field; proved in PH_A11), and as in FH.HY_H1: `CstB6`, `CstLC`, `LCbrS`, `TopBr`, `LCin`. "The potentials do not change" is PROVED (FH.HY_Sim). No axioms, no `sorry`.
-/
import FH.HY_S2B
import FH.HY_H1
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.HX.Pe (S14x)
open FH.HX (SupH)
set_option linter.all false
noncomputable section
namespace FH.HY
open FH.PF
/-- NAMED: **Lemma A.11 with (A20) in the spin field**, for the definite starting family at `g = 0`, `y = 0`: a factor `Θ_u` with the properties of the lemma (1 for labels with fewer than `β/τ = J` cells, (C3) with the same `Γ_Z`),
and the family with this factor represents `(Tr e^{-β(H_μ - uS)})²` -/
def A11 (D : Local) (b : SBas D) : Prop := ∀ ε : ℝ, 0 < ε → ∀ P : FH.Params, P.τ = D.τ → |P.μ| ≤ 1 → ∀ κ : ℝ, 0 ≤ κ → ∀ (L J : ℕ) [NeZero L] [NeZero J], Even L → 4 ≤ L → ∀ (hor : Bool) (u : ℝ), |u| ≤ uStar D ε →
  ∃ Θ, SpinFac (famC (F0B b ε P hor L J κ 0)) κ J Θ ∧ Zrep (Pot.zero (pmC L J P hor)) (mulF (famC (F0B b ε P hor L J κ 0)) Θ) 0 = (((pf (D.τ * J) (Hmu D L ε P.μ - (u:ℂ) • Sop L)) ^ 2 : ℝ) : ℂ)
set_option maxHeartbeats 1600000 in
/-- **Theorem H.14, the expansion statement, at one point** -/
theorem S14_at : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → TopBr D b cst rk t5 → A11 D b → ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ (q : Par) (δ : ℝ), 0 < δ → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ m, |μ| ≤ 1 → InI (FH.P.modelP D (prefB D b cst)) F q L μ → FHG.Sub (FH.P.modelP D (prefB D b cst)) ε μ m →
    LCat rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m Clow L → FHGR.U.Top10 rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m L →
    ∀ β, Allowed D.τ L β → (Nn L ≤ β ∧ β ≤ (Nn L) ^ 4) → ∀ u, (u = uStar D ε ∨ u = -uStar D ε) → pf β (Hmu D L ε μ - (u:ℂ) • Sop L) ≤ (1 + δ) * pf β (Hmu D L ε μ) := by
  obtain ⟨Cf, H⟩ := S2_B6
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 hA11 Clow hCl F hF hτ => ?_⟩
  obtain ⟨t2, H⟩ := H hD h1 hLC h4 Clow hCl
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
  have hTop := h5 F hF hτ _ ok.right μ m L ev hi hs (by rw [hi2]; omega) (by rw [hi2, Nat.add_sub_cancel]; exact h200') htop J ⟨k, rfl⟩ true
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
theorem S14x_of : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → TopBr D b cst rk t5 → A11 D b → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → S14x rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨Cf, H⟩ := S14_at
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 hA Clow hCl hlc F hF hτ => ?_⟩
  obtain ⟨t, H⟩ := H hD h1 hLC h4 h5 hA Clow hCl F hF hτ
  obtain ⟨t', hlc⟩ := hlc F hF hτ
  refine ⟨t.sup t', fun q δ hδ => ?_⟩
  obtain ⟨L1, H⟩ := H q δ hδ
  obtain ⟨L2, hlc⟩ := hlc q
  refine ⟨max L1 L2, fun ε ok L nz ev hL μ hS β hA hr u hu => ?_⟩
  obtain ⟨hμ, m, a, b', d, e⟩ := hS
  exact H ε ok.left L nz ev ((le_max_left _ _).trans hL) μ m hμ a b' (hlc ε ok.right L nz ev ((le_max_right _ _).trans hL) μ m hμ a b' d e) d.1 β hA hr u hu
end FH.HY
#print axioms FH.HY.S14_at
#print axioms FH.HY.S14x_of
