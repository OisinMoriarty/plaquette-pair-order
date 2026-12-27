/-
FH.T_HG: how the parts fit. From the conclusion of Proposition J.2 (all assertions at all sides at one tuple `q n`, for `ε < e(n)`) to Theorem H.1 on the
window of slopes and to `HInput`, the hypothesis of the proof of Theorem 0.1 in FH.HR_All.
`HR.Supply` asks G.10 and C.11 for EVERY `ε` allowed by 0.5 without the bound that contains `L₁`. J.2 gives them only for `ε < e(n) ≤ (4L₁/θ)^{-4}`, so
`Supply` is not supplied; `HR.H_1_of_hyp` uses it only for `ε` below a chosen `ε1`. Here the same step with that restriction.
No axioms, no `sorry`.
-/
import FH.T_J2
import FH.HR_H1
import FH.I_App
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH FHG FH.HI

/-- NAMED. Subgradients of `p_∞` exist at interior slopes (`p_∞` is a limit of convex functions, G.1) -/
def SubN (M : Model) : Prop := ∀ ε μ, 0 < ε → |μ| < 1 → ∃ m, Sub M ε μ m

section
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ} {I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)}

/-- G.10 and the prefix at every large even circumference, all slopes `|μ| ≤ μ_act`, from J.2; threshold for `L` independent of `ε, μ` -/
theorem top_of_J2 (hM : M.Ok) (hs : SubN M) {n : ℕ} (hsm : M.cμ * (q n).ε₀ < 1)
    (H : ∀ ε D, 0 < ε → ε < J.e _ _ _ I n → (q n).Df ≤ D → (As rk M F q).Good (Chof hF CK T q hb hD) n ε D) :
    ∃ L2 : ℕ, ∀ ε, 0 < ε → ε < J.e _ _ _ I n → ∀ L : ℕ, Even L → L2 ≤ L → ∀ μ, |μ| ≤ M.cμ * (q n).ε₀ →
      ∃ m, Sub M ε μ m ∧ FHG.Top10 rk M F { q n with ε := ε } μ m L ∧ FHG.PotOkM (q n).ε₀ (Pref M F { q n with ε := ε } μ L) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (q n).Df
  refine ⟨max N (J.L₁ _ _ _ I n), fun ε e0 e1 L hev hL μ hμ => ?_⟩
  have LD : (q n).Df ≤ (L : ℝ) := hN.trans (by exact_mod_cast (le_max_left _ _).trans hL)
  have e' : ε < (Chof hF CK T q hb hD).e' n := e1.trans_le (min_le_left _ _)
  have ok : (Par.at (q n) ε).Ok F T := (hb n).ok e0 e'
  obtain ⟨m, hm⟩ := hs ε μ e0 (hμ.trans_lt hsm)
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have iL : InI M F (q n) L μ := hμ.trans (le_add_of_nonneg_right (mul_nonneg (mul_pos hM.pos.2.2.2.2 ok.e0.1).le (Real.rpow_nonneg L0 _)))
  have up : (As rk M F q).UpTo (Chof hF CK T q hb hD) n ε ((L : ℝ) / 2) := fun d a _ => by
    have d1 : (1 : ℝ) ≤ (q n).Df := ok.Df.2
    obtain ⟨x, y, z, w⟩ := H ε d e0 e1 (by change 3 / 2 * (q n).Df ≤ d at a; linarith)
    exact ⟨x, y, z, w a⟩
  have key := (J.L₁_spec _ _ _ I n ε L e0 e' ((le_max_right _ _).trans hL) hev up).1
  exact ⟨m, hm, key μ m iL hm, ((H ε L e0 e1 LD).1 μ m iL hm).1⟩

/-- **Theorem H.1 on the window `|μ| ≤ min(1, μ_act)`** from J.2 -/
theorem H1_of_J2 (hM : M.Ok) (hs : SubN M) {D : Local} {CT1 : ℝ} {tH : Thr} (hT : ∀ q : Par, q.Ok F T → q.Ok F tH) {n : ℕ} {c Cβ : ℝ} {L1 : ℕ}
    (h1 : ∀ ε, FHG.Par.Ok F tH { q n with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
      ∀ μ m, |μ| ≤ 1 → FHG.InI M F (q n) L μ → FHG.Sub M ε μ m → FHG.Top10 rk M F { q n with ε := ε } μ m L →
        FHG.PotOkM (q n).ε₀ (FHG.Pref M F { q n with ε := ε } μ L) →
      ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT1 ε μ β h L j)
    (hsm : M.cμ * (q n).ε₀ < 1)
    (H : ∀ ε D, 0 < ε → ε < J.e _ _ _ I n → (q n).Df ≤ D → (As rk M F q).Good (Chof hF CK T q hb hD) n ε D) :
    ∃ L2 : ℕ, H_1 D CT1 (M.cμ * (q n).ε₀) (J.e _ _ _ I n) c Cβ L2 := by
  obtain ⟨L2, h2⟩ := top_of_J2 (I := I) hM hs hsm H
  refine ⟨max L1 L2, fun ε e0 e1 L nz hev hL β hβ hr μ hμ j x hx => ?_⟩
  have ok : (Par.at (q n) ε).Ok F T := (hb n).ok e0 (e1.trans_le (min_le_left _ _))
  obtain ⟨m, s1, s2, s3⟩ := h2 ε e0 e1 L hev ((le_max_right _ _).trans hL) μ hμ
  exact h1 ε (hT _ ok) L nz hev ((le_max_left _ _).trans hL) μ m (hμ.trans hsm.le)
    (hμ.trans (le_add_of_nonneg_right (mul_nonneg (mul_pos hM.pos.2.2.2.2 ok.e0.1).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))) s1 s2 s3 β hβ hr j x hx
end

/-- **From Parts C–J to the hypothesis `HInput` of Theorem 0.1.** Named: the statements used in `J_from`; `side`: for every sequence of items 4, the
fields of `SideInputs` at the side `D` (steps 3, 4, 7, 8: Parts D, E, F); H.1 (`HR.H1hyp`); H.21 on every window. Constants in the order of the text:
`C_T1` before `F`, `t, C_K`; the tuple `q n`; `L₁`; then `ε`. `ε_3` of H.21 depends on the window `μ_act = c_μ ε₀(n)`. -/
theorem HInput_from {rk : FHG.RankRule} {M : Model} (hM : M.Ok) (f19 : FHGR.F_19 rk M) (g9 : FHGR.G_9 rk M) (g10 : FHGR.G_10L rk M) (c11 : FHGR.C11at rk M)
    (c11t : C11tail rk M) (e2 : Eps2N rk M) {h : HC} (pH : PartHat rk M h) {Cper e2s : ℝ} (he2 : 0 < e2s) (g17 : G_17c rk M h Cper e2s) (g20 : G_20c rk M h e2s)
    {F : Fix3} (hF : F.Ok) (hτ : F.X.P₀.τ = M.τ) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀) (hs : SubN M)
    {D : Local} (hDτ : 0 < D.τ) {CT Ctr c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ)
    (h1 : ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
      ∀ μ m, |μ| ≤ 1 → FHG.InI M F q L μ → FHG.Sub M ε μ m → FHG.Top10 rk M F { q with ε := ε } μ m L →
        FHG.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L) →
      ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT ε μ β h L j)
    (h21 : ∀ μs > 0, ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3)
    (side : ∀ (C9 CK : ℝ) (t : Thr), ∃ t' : Thr, ∀ (t'' : Thr) (q : ℕ → Par) (hb : ∀ n, Base F (t.sup (t'.sup t'')) (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
      (I : J.TorusInputs (Chof hF CK (t.sup (t'.sup t'')) q hb hD) (As rk M F q) (To rk M F h C9 q cF)), ∃ d17 d19 d20 : J.Sq → Prop,
        (∀ s, J.Cand _ _ _ I s → J.NoFail (As rk M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s) →
        J.SideInputs _ _ _ ⟨d17, d19, d20, G17s M F q, G20s M F q⟩ I) :
    ∃ εH > 0, HInput D CT Ctr c Cβ εH := by
  obtain ⟨C9, CK, t0, H⟩ := J_from hM f19 g9 g10 c11 c11t e2 pH he2 g17 g20 hF hτ hC h4
  obtain ⟨t', side⟩ := side C9 CK t0
  obtain ⟨tH, h1⟩ := h1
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
  obtain ⟨L1, h1⟩ := h1 (q n)
  obtain ⟨L2, hH1⟩ := H1_of_J2 (I := I) (D := D) (CT1 := CT) (c := c) (Cβ := Cβ) hM hs (fun q hq => hq.right.right) h1 small hn
  obtain ⟨ε3, h3, L3, h21⟩ := h21 _ (mul_pos cm e0)
  exact ⟨min (J.e _ _ _ I n) ε3, lt_min (J.e_pos _ _ _ I n) h3, HInput_of D hDτ hc hcC small.le hH1 h21⟩
end FH.T
#print axioms FH.T.top_of_J2
#print axioms FH.T.HInput_from
