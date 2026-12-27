/-
FH.X_HG: Theorem H.21 and `HInput` with ALL hypotheses which the text asks of the statements of Part H (, l. 2162): slope in the window (J1), Theorem G.10 at `L`,
the prefix of Theorem C.11. The field `h21` of FH.Y_All asked H.21 from H.1 alone; `FH.HX.In21` asked H.14, H.15 on a fixed window `|μ| ≤ μ₀` without G.10, C.11.
Here one form of H.1, H.14, H.15, H.16 (`H1x`, `H14x`, `H15x`, `H16x`) serves `PartHat` and H.21. Subgradients of `p_∞` only for small `ε` (`SubE`, proved from G.1 in FH.HX_SF).
The proofs are those of FH.U_T3 and FH.HX_Y. No axioms, no `sorry`.
-/
import FH.HX_SF
import FH.HX_A1z
import FH.HX_H20
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U.X
open FH FHG FH.HI FH.HR FH.T.U FH.HX
set_option linter.unusedSectionVars false
variable [FHGR.U.Item3]

/-- `Z` holds at every slope with the hypotheses `SupH` (window (J1), `m ∈ ∂p_∞(μ)`, G.10 at `L`, C.11) and every allowed `β` in the range `R`. Order: `F; t; q; L₁; ε` -/
def AtAl (rk : FHG.RankRule) (D : Local) (M : Model) (R : ℕ → ℝ → Prop) (Z : ∀ (L : ℕ) (_ : NeZero L), ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ nz : NeZero L, Even L → L1 ≤ L →
    ∀ μ, SupH rk M F q ε μ L → ∀ β, Allowed D.τ L β → R L β → Z L nz ε μ β
/-- NAMED: Theorem H.1, constant `C_T1`, both ranges of `β` -/
def H1x (rk : FHG.RankRule) (D : Local) (M : Model) (CT c Cβ : ℝ) : Prop :=
  AtAl rk D M (fun L β => BLow L β ∨ BHigh c Cβ L β) fun L _ ε μ β => ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT ε μ β h L j
/-- NAMED: Theorem H.14, `N ≤ β ≤ N⁴`; the thresholds of items 4, 5 do not depend on `δ` (`o(1)` is `O(η₁)`), only `L₁` does -/
def H14x (rk : FHG.RankRule) (D : Local) (M : Model) : Prop :=
  ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∀ δ > 0, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ nz : NeZero L, Even L → L1 ≤ L →
    ∀ μ, SupH rk M F q ε μ L → ∀ β, Allowed D.τ L β → (Nn L ≤ β ∧ β ≤ (Nn L)^4) → ∀ m : ℕ, 1 ≤ m → PrS β (Hmu D L ε μ) m ≤ 2 * (1 + δ) * Real.exp (-(β * uStar D ε * m))
/-- Proposition H.15 at given `C_T1, K`: (H24) given (H1) at this `β`, `N ≤ β ≤ N⁴` -/
def H15At (rk : FHG.RankRule) (D : Local) (M : Model) (CT K : ℝ) : Prop :=
  AtAl rk D M (fun L β => Nn L ≤ β ∧ β ≤ (Nn L)^4) fun L _ ε μ β => (∀ j, H1at D CT ε μ β (hN L) L j) → H24 D.bF (Hmu D L ε μ) β K
/-- NAMED: Proposition H.15, `K` after `C_T1` -/
def H15x (rk : FHG.RankRule) (D : Local) (M : Model) : Prop := ∀ CT > 0, ∃ K, H15At rk D M CT K
/-- Theorem H.16 at a given constant -/
def H16At (rk : FHG.RankRule) (D : Local) (M : Model) (CT3 c Cβ : ℝ) : Prop :=
  AtAl rk D M (fun L β => BLow L β ∨ BHigh c Cβ L β) fun L _ ε μ β => VarQ D L β ε μ + Gcost D L β ε μ ≤ CT3
/-- NAMED: Theorem H.16, both ranges; `C_T3` before the exponents -/
def H16x (rk : FHG.RankRule) (D : Local) (M : Model) : Prop := ∀ c Cβ, 0 < c → c < Cβ → ∃ CT3, H16At rk D M CT3 c Cβ
/-- NAMED: Proposition H.15 for the pure model -/
def H15p : Prop := ∃ K L, H_15_pure K L

/-- the form `H1hypU` of FH.U_All gives `H1x` -/
theorem H1x_of {rk : FHG.RankRule} {D : Local} {M : Model} (h : H1hypU rk D M) : ∃ CT > 0, ∀ c Cβ, 0 < c → H1x rk D M CT c Cβ := by
  obtain ⟨CT, h0, h⟩ := h
  refine ⟨CT, h0, fun c Cβ hc F hF hτ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q c Cβ hc
  exact ⟨L1, fun ε ok L nz ev hL μ hS β hA hr => by obtain ⟨h1, m, a, b, d, e⟩ := hS; exact h ε ok L nz ev hL μ m h1 a b d e β hA hr⟩

theorem low4 {L : ℕ} {β : ℝ} (h1 : 1 ≤ L) (h : BLow L β) (h2 : 2 ≤ L) : Nn L ≤ β ∧ β ≤ (Nn L)^4 := by
  refine ⟨h.1, h.2.trans ?_⟩
  have a : (2 : ℝ) ≤ L := by exact_mod_cast h2
  have b : (4 : ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have c : (8 : ℝ) ≤ Nn L ^ 3 := by nlinarith [sq_nonneg (Nn L - 4), mul_self_nonneg (Nn L)]
  calc 2 * Nn L ≤ Nn L ^ 3 * Nn L := by nlinarith
    _ = _ := by ring
theorem H14w_of {rk : FHG.RankRule} {D : Local} {M : Model} (h : H14x rk D M) : H14w rk D M := by
  intro δ hδ F hF hτ
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q δ hδ
  exact ⟨max L1 2, fun ε ok L nz ev hL μ hS β hA hr => h ε ok L nz ev ((le_max_left _ _).trans hL) μ hS β hA (low4 (by have := (le_max_right _ _).trans hL; omega) hr ((le_max_right _ _).trans hL))⟩
theorem H15w_of {rk : FHG.RankRule} {D : Local} {M : Model} (h : H15x rk D M) : H15w rk D M := by
  intro CT hC
  obtain ⟨K, h⟩ := h CT hC
  refine ⟨K, fun F hF hτ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q
  exact ⟨max L1 2, fun ε ok L nz ev hL μ hS β hA hr => h ε ok L nz ev ((le_max_left _ _).trans hL) μ hS β hA (low4 (by have := (le_max_right _ _).trans hL; omega) hr ((le_max_right _ _).trans hL))⟩
theorem H16w_of {rk : FHG.RankRule} {D : Local} {M : Model} (h : H16x rk D M) : H16w rk D M := by
  obtain ⟨CT3, h⟩ := h 1 2 one_pos (by norm_num)
  refine ⟨CT3, fun F hF hτ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q
  exact ⟨L1, fun ε ok L nz ev hL μ hS β hA hr => h ε ok L nz ev hL μ hS β hA (.inl hr)⟩

/-- what Lemmas H.3, H.18 to H.20 give: H.21 on a window `[-μ_s, μ_s]` from H.1, H.14, H.15, H.16 on the SAME window; `C_tr` before the window -/
def Fill21 (D : Local) (CT CT3 K Ctr c Cβ : ℝ) : Prop := ∀ μs, 0 < μs → μs ≤ 1 → ∀ (ε1 e14 e15 e16 : ℝ) (L1 L15 L16 : ℕ), 0 < ε1 → 0 < e14 → 0 < e15 → 0 < e16 →
  H_1 D CT μs ε1 c Cβ L1 → H_14 D μs e14 → H_15 D CT K μs e15 L15 → H_16 D CT3 μs e16 c Cβ L16 → ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3
/-- **Theorem H.21** from its citations -/
theorem fill21 {D : Local} (hD : D.Good) (hp : H15p) (CT3 : ℝ) {c Cβ : ℝ} (hc : 0 < c) : ∃ Ctr, 0 ≤ Ctr ∧ ∀ CT K, Fill21 D CT CT3 K Ctr c Cβ := by
  obtain ⟨KX, LX, hp⟩ := hp
  obtain ⟨C19, b1, h19⟩ := H_19_unif hD CT3
  obtain ⟨c2, C20, L20, d1, h20⟩ := H_20_proof hD hp
  obtain ⟨C3, ε3, f1, f2, -, h3⟩ := H_3_proof hD
  obtain ⟨ε18, g1, h18⟩ := H_18_proof hD
  obtain ⟨C18, cm, g2, h18⟩ := h18 (mOrd/8) (by unfold mOrd; norm_num) (C19 / c)
  have h3' : H_3 D (C3 + 1) ε3 := fun ε h0 hl L nz hev hL4 μ hμ => by
    obtain ⟨x1, x2, x3⟩ := h3 ε h0 hl L nz hev hL4 μ hμ
    have hN := Nn_pos (L := L)
    refine ⟨fun σ st => ?_, x2.trans ?_, fun β hβ => (x3 β hβ).trans ?_⟩
    · obtain ⟨y1, y2, y3⟩ := x1 σ st
      have ex0 : 0 ≤ excess (Hmu D L ε μ) σ := sub_nonneg.mpr (ex_ge_gs st _)
      have q : 0 ≤ excess (Hmu D L ε μ) σ / Nn L := div_nonneg ex0 hN.le
      refine ⟨y1.trans ?_, y2.trans ?_, y3⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by have := abs_nonneg μ; linarith)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0.le) hN.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN.le) hβ.le
  have hc2 := h20.1
  refine ⟨2 * C19 / c + C18 * (1 + C19^2), by positivity, fun CT K μs m0 m1 ε1 e14 e15 e16 L1 L15 L16 hε1 p14 p15 p16 h1m h14m h15m h16 => ?_⟩
  obtain ⟨ε19, L19, b2, h19⟩ := h19 m1 hc hε1 p14 p15 p16 h1m h14m h15m h16
  obtain ⟨L3, h21⟩ := H_21_of D (conserve hD) hc ⟨m0, m1⟩ ⟨by linarith, g2, b1, d1⟩ le_rfl h3' h18 h19 h20
  exact ⟨_, lt_min g1 (lt_min (by positivity) (lt_min f2 (by positivity))), L3, h21⟩

section
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ} {I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)}
/-- G.10 and the prefix at every large even circumference, all slopes `|μ| ≤ μ_act`, from J.2; threshold for `L` independent of `ε, μ` -/
theorem top_of_J2 (hM : M.Ok) {es : ℝ} (hs : ∀ ε μ, 0 < ε → ε ≤ es → |μ| < 1 → ∃ m, Sub M ε μ m) {n : ℕ} (hsm : M.cμ * (q n).ε₀ < 1)
    (H : ∀ ε D, 0 < ε → ε < J.e _ _ _ I n → (q n).Df ≤ D → (As rk M F q).Good (Chof hF CK T q hb hD) n ε D) :
    ∃ L2 : ℕ, ∀ ε, 0 < ε → ε < min (J.e _ _ _ I n) es → ∀ L : ℕ, Even L → L2 ≤ L → ∀ μ, |μ| ≤ M.cμ * (q n).ε₀ →
      ∃ m, Sub M ε μ m ∧ FH.T.U.TopWithLC rk M F { q n with ε := ε } μ m L ∧ FHGR.U.PotOkM (q n).ε₀ (Pref M F { q n with ε := ε } μ L) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (q n).Df
  refine ⟨max N (J.L₁ _ _ _ I n), fun ε e0 e1' L hev hL μ hμ => ?_⟩
  have e1 := e1'.trans_le (min_le_left _ _)
  have LD : (q n).Df ≤ (L : ℝ) := hN.trans (by exact_mod_cast (le_max_left _ _).trans hL)
  have e' : ε < (Chof hF CK T q hb hD).e' n := e1.trans_le (min_le_left _ _)
  have ok : (Par.at (q n) ε).Ok F T := (hb n).ok e0 e'
  obtain ⟨m, hm⟩ := hs ε μ e0 (e1'.le.trans (min_le_right _ _)) (hμ.trans_lt hsm)
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have iL : InI M F (q n) L μ := hμ.trans (le_add_of_nonneg_right (mul_nonneg (mul_pos hM.pos.2.2.2.2 ok.e0.1).le (Real.rpow_nonneg L0 _)))
  have up : (As rk M F q).UpTo (Chof hF CK T q hb hD) n ε ((L : ℝ) / 2) := fun d a _ => by
    have d1 : (1 : ℝ) ≤ (q n).Df := ok.Df.2
    obtain ⟨x, y, z, w⟩ := H ε d e0 e1 (by change 3 / 2 * (q n).Df ≤ d at a; linarith)
    exact ⟨x, y, z, w a⟩
  have key := (J.L₁_spec _ _ _ I n ε L e0 e' ((le_max_right _ _).trans hL) hev up).1
  exact ⟨m, hm, key μ m iL hm, ((H ε L e0 e1 LD).1 μ m iL hm).1⟩
end
/-- a statement with the hypotheses `SupH` holds on the window `|μ| ≤ μ_act = c_μ ε₀`, if these hypotheses hold there -/
theorem win {rk : FHG.RankRule} {D : Local} {M : Model} {F : Fix3} {T tZ : Thr} {q : Par} {R : ℕ → ℝ → Prop} {Z : ∀ (L : ℕ) (_ : NeZero L), ℝ → ℝ → ℝ → Prop} {e e' : ℝ} {L1 : ℕ}
    (hM : M.Ok) (hsm : M.cμ * q.ε₀ < 1) (hb : ∀ ε, 0 < ε → ε < e' → Par.Ok F T { q with ε := ε }) (he : ∀ {ε : ℝ}, ε < e → ε < e')
    (h2 : ∃ L2 : ℕ, ∀ ε, 0 < ε → ε < e → ∀ L : ℕ, Even L → L2 ≤ L → ∀ μ, |μ| ≤ M.cμ * q.ε₀ →
      ∃ m, Sub M ε μ m ∧ FH.T.U.TopWithLC rk M F { q with ε := ε } μ m L ∧ FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ L))
    (hT : ∀ q : Par, q.Ok F T → q.Ok F tZ)
    (hz : ∀ ε, Par.Ok F tZ { q with ε := ε } → ∀ L : ℕ, ∀ nz : NeZero L, Even L → L1 ≤ L → ∀ μ, SupH rk M F q ε μ L → ∀ β, Allowed D.τ L β → R L β → Z L nz ε μ β) :
    ∃ L2 : ℕ, ∀ ε, 0 < ε → ε < e → ∀ L : ℕ, ∀ nz : NeZero L, Even L → L2 ≤ L → ∀ μ, |μ| ≤ M.cμ * q.ε₀ → ∀ β, Allowed D.τ L β → R L β → Z L nz ε μ β := by
  obtain ⟨L2, h2⟩ := h2
  refine ⟨max L1 L2, fun ε e0 e1 L nz ev hL μ hμ β hA hr => ?_⟩
  have ok := hb ε e0 (he e1)
  obtain ⟨m, s1, s2, s3⟩ := h2 ε e0 e1 L ev ((le_max_right _ _).trans hL) μ hμ
  exact hz ε (hT _ ok) L nz ev ((le_max_left _ _).trans hL) μ ⟨hμ.trans hsm.le, m, hμ.trans (le_add_of_nonneg_right (mul_nonneg (mul_pos hM.pos.2.2.2.2 ok.e0.1).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))), s1, s2, s3⟩ β hA hr

/-- **From Parts C–J to the hypothesis `HInput` of Theorem 0.1.** Named: the statements used in `J_from`; `side`: for every sequence of items 4, the
fields of `SideInputs` at the side `D` (steps 3, 4, 7, 8: Parts D, E, F); H.1 (`HR.H1hyp`); H.21 on every window. Constants in the order of the text:
`C_T1` before `F`, `t, C_K`; the tuple `q n`; `L₁`; then `ε`. `ε_3` of H.21 depends on the window `μ_act = c_μ ε₀(n)`. -/
theorem HInput_from {rk : FHG.RankRule} {M : Model} (hM : M.Ok) (f19 : FHGR.U.F_19 rk M) (g9 : FHGR.U.G_9 rk M) (g10 : FHGR.U.G_10L rk M) (c11 : FHGR.U.C11at rk M)
    (c11t : FHGR.U.C11tl rk M) (e2 : Eps2N rk M) {h : HC} (pH : PartHat rk M h) {Cper e2s : ℝ} (he2 : 0 < e2s) (g17 : G_17c rk M h Cper e2s) (g20 : G_20c rk M h e2s)
    {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀) (hs : FH.HX.SubE M)
    {D : Local} (hDτ : 0 < D.τ) {CT Ctr c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ)
    (hDg : D.Good) (h1 : H1x rk D M CT c Cβ) (h14 : H14x rk D M) {K : ℝ} (h15 : H15At rk D M CT K) {CT3 : ℝ} (h16 : H16At rk D M CT3 c Cβ)
    (h21 : Fill21 D CT CT3 K Ctr c Cβ)
    (side : ∀ (C9 CK : ℝ) (t : Thr), ∃ t' : Thr, ∀ (t'' : Thr) (q : ℕ → Par) (hb : ∀ n, Base F (t.sup (t'.sup t'')) (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
      (I : J.TorusInputs (Chof hF CK (t.sup (t'.sup t'')) q hb hD) (As rk M F q) (To rk M F h C9 q cF)), ∃ d17 d19 d20 : J.Sq → Prop,
        (∀ s, J.Cand _ _ _ I s → J.NoFail (As rk M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s) →
        J.SideInputs _ _ _ ⟨d17, d19, d20, G17s M F q, G20s M F q⟩ I) :
    ∃ εH > 0, HInput D CT Ctr c Cβ εH := by
  obtain ⟨C9, CK, t0, H⟩ := J_from hM f19 g9 g10 c11 c11t e2 pH he2 g17 g20 hF hA hτ hC h4
  obtain ⟨t', side⟩ := side C9 CK t0
  obtain ⟨th1, h1⟩ := h1 F hA hτ
  obtain ⟨th4, h14⟩ := h14 F hA hτ
  obtain ⟨th5, h15⟩ := h15 F hA hτ
  obtain ⟨th6, h16⟩ := h16 F hA hτ
  obtain ⟨es, hes, hs⟩ := hs
  set tH := (th1.sup th4).sup (th5.sup th6) with htH
  have cm := hM.pos.2.2.2.2
  -- a sequence of items 4 with `D_f ≥ c_μ + 1 + n`
  choose q hq using fun n : ℕ => Par.exists_ok (F := F) (((t0.sup (t'.sup tH))).sup (tDf (M.cμ + 1 + n)))
  have dn : ∀ n : ℕ, M.cμ + 1 + n ≤ (q n).Df := fun n => (hq n).right.Df.1
  have hb : ∀ n, Base F (t0.sup (t'.sup tH)) (q n) := fun n => ⟨(q n).ε, (hq n).left⟩
  have hD : Tendsto (fun n => (q n).Df) atTop atTop :=
    tendsto_atTop_mono (fun n => (by linarith [dn n] : (n : ℝ) ≤ (q n).Df)) tendsto_natCast_atTop_atTop
  obtain ⟨cF, I, -, hI⟩ := H (t'.sup tH) q hb hD
  obtain ⟨d17, d19, d20, hS⟩ := side tH q hb hD cF I
  obtain ⟨n, hn⟩ := J.J_2 _ _ _ _ I (hS hI)
  have e0 : 0 < (q n).ε₀ := (hq n).e0.1
  have small : M.cμ * (q n).ε₀ < 1 := by
    have a := (hq n).e0.2.2
    have b := dn n
    have c0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have tp := top_of_J2 (I := I) hM hs small hn
  have okH : ∀ q : Par, q.Ok F (t0.sup (t'.sup tH)) → q.Ok F tH := fun q hq => hq.right.right
  have μ0 : 0 < M.cμ * (q n).ε₀ := mul_pos cm e0
  have ep : 0 < min (J.e _ _ _ I n) es := lt_min (J.e_pos _ _ _ I n) hes
  obtain ⟨L1, h1⟩ := h1 (q n)
  obtain ⟨K1, w1⟩ := win (e' := (Chof hF CK (t0.sup (t'.sup tH)) q hb hD).e' n) hM small (fun ε a b => (hb n).ok a b) (fun e => (e.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) tp (tZ := th1) (fun q hq => (okH q hq).left.left) h1
  obtain ⟨L6, h16⟩ := h16 (q n)
  obtain ⟨K6, w6⟩ := win (e' := (Chof hF CK (t0.sup (t'.sup tH)) q hb hD).e' n) hM small (fun ε a b => (hb n).ok a b) (fun e => (e.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) tp (tZ := th6) (fun q hq => (okH q hq).right.right) h16
  obtain ⟨L5, h15⟩ := h15 (q n)
  obtain ⟨K5, w5⟩ := win (e' := (Chof hF CK (t0.sup (t'.sup tH)) q hb hD).e' n) hM small (fun ε a b => (hb n).ok a b) (fun e => (e.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) tp (tZ := th5) (fun q hq => (okH q hq).right.left) h15
  have hH1 : H_1 D CT (M.cμ * (q n).ε₀) (min (J.e _ _ _ I n) es) c Cβ K1 := fun ε a b L nz ev hL β hA' hr μ hμ => w1 ε a b L nz ev hL μ hμ β hA' hr
  have hH16 : H_16 D CT3 (M.cμ * (q n).ε₀) (min (J.e _ _ _ I n) es) c Cβ K6 := fun ε a b L nz ev hL β hA' hr μ hμ => w6 ε a b L nz ev hL μ hμ β hA' hr
  have hH15 : H_15 D CT K (M.cμ * (q n).ε₀) (min (J.e _ _ _ I n) es / 2) K5 := fun ε a b L nz ev hL β hA' b1 b2 μ hμ =>
    w5 ε a (b.trans_lt (half_lt_self ep)) L nz ev hL μ hμ β hA' ⟨b1, b2⟩
  have hH14 : H_14 D (M.cμ * (q n).ε₀) (min (J.e _ _ _ I n) es) := fun δ hδ => by
    obtain ⟨L4, h14⟩ := h14 (q n) δ hδ
    obtain ⟨K4, w4⟩ := win (e' := (Chof hF CK (t0.sup (t'.sup tH)) q hb hD).e' n) hM small (fun ε a b => (hb n).ok a b) (fun e => (e.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) tp (tZ := th4) (fun q hq => (okH q hq).left.right) h14
    exact ⟨K4, fun ε a b L nz ev hL β hA' b1 b2 μ hμ => w4 ε a b L nz ev hL μ hμ β hA' ⟨b1, b2⟩⟩
  obtain ⟨ε3, h3, L3, h21⟩ := h21 _ μ0 small.le _ _ _ _ _ _ _ ep ep (half_pos ep) ep hH1 hH14 hH15 hH16
  exact ⟨min (min (J.e _ _ _ I n) es) ε3, lt_min ep h3, HInput_of D hDτ hc hcC small.le hH1 h21⟩

/-- Order of constants, as in 0.8: `h, C_per, ε₂^*, c_q, C_q, k_max, C_T1, C_tr` (microscopic, before `F`); items 1–3 `F` with `8C_per ≤ C₁`; `s₀` of D.4;
thresholds; `D_f, Λ, r₀, ε₀, R₀`; `L₁`; `ε`. -/
theorem HInput_all {rk : RankRule} {M : Model} (hM : M.Ok)
    {Cs ps : ℝ} (hCs : 0 < Cs) (hps : 0 < ps) (st : StdAt M Cs ps) (f19 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → FH.U.F_19fix rk (XF F Cs ps)) (c11 : FHGR.U.C11at (pull rk) M) (c11t : FHGR.U.C11tl (pull rk) M) (e2 : Eps2N (pull rk) M)
    (hs : FH.HX.SubE M)
    (g9 : FHGR.U.G_9 (pull rk) M) (g10 : FHGR.U.G_10L (pull rk) M) {h : HC} (pH : PartHat (pull rk) M h)
    {Cper e2s C1 cq Cq kmin : ℝ} (he2 : 0 < e2s) (g17 : G_17c (pull rk) M h Cper e2s) (g20 : G_20c (pull rk) M h e2s) (hd : DensN (pull rk) M h e2s C1 cq Cq)
    {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hC1 : F.X.C₁ = C1) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    {v : ℝ} (v0 : 1 / 2 ≤ v) (v1 : v ≤ 1) (f1 : ∀ k, kmin ≤ k → F_1t rk (XF F Cs ps) k cq Cq) (f20 : F_20t rk (XF F Cs ps) v)
    (f22 : ∀ k, kmin ≤ k → F_22t rk (XF F Cs ps) k cq Cq) (hDD : ∀ C9 CK, ∃ k, kmin ≤ k ∧ DNamed rk M h F hF k C9 CK)
    {D : Local} (hDτ : 0 < D.τ) {CT Ctr c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ)
    (hDg : D.Good) (h1 : H1x (pull rk) D M CT c Cβ) (h14 : H14x (pull rk) D M) {K : ℝ} (h15 : H15At (pull rk) D M CT K) {CT3 : ℝ} (h16 : H16At (pull rk) D M CT3 c Cβ)
    (h21 : Fill21 D CT CT3 K Ctr c Cβ) : ∃ εH > 0, HInput D CT Ctr c Cβ εH :=
  HInput_from hM (F19_at hCs hps f19 c11t.tail st) g9 g10 c11 c11t e2 pH he2 g17 g20 hF hA hτ hC h4 hs hDτ hc hcC hDg h1 h14 h15 h16 h21
    (side_from hM e2 he2 st hd hF hA hτ hC1 h4 v0 v1 f1 f20 f22 hDD)
#print axioms fill21
#print axioms HInput_from
#print axioms HInput_all
end FH.T.U.X
