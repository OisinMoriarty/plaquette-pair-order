/-
FH.T_F19: how the parts fit. Proposition F.19 of Part F supplies the hypothesis `FHGR.F_19` of Part G (used in G.10 and in the definition of `L₁`),
after the translation of FH.T_Transl and the change of potential of FH.T_Tail. Left over, as named assumptions:
`F_19t` (F.19 under the S-prior that the induction supplies, losses 1/100), `C11tail` (Theorem C.11 and (C21) at `s`), `StdN` (the bounds on `μ, ν, p`).
No axioms, no `sorry`.
-/
import FH.T_Transl
import FH.T_Tail
import FH.GR_Cite1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH

/-- loss `1/100` of B.D5 (l. 566) -/
def τc : ℝ → ℝ := fun _ => 1 / 100
/-- Proposition F.19 (l. 3840) as printed, S-prior as the induction supplies it: assertions at `s'` for the prefix of `s'`, read with the prefix of `s` -/
def F_19t (rk : RankRule) (X : Fixd) : Prop := ∃ Df0, ∀ Df Λ r₀ ε₀, Df0 ≤ Df → ∃ c₁ > 0, ∃ s₀, ∀ c : Case, c.Df = Df → c.Λ = Λ → c.r₀ = r₀ →
  c.P.ε₀ = ε₀ → c.H = ⊤ → c.Hact = ⊤ → SPriort rk X Df0 τc c → s₀ ≤ c.D → F29at rk c c₁
/-- it is at least as strong as `F_19fix` of FR_Stmt2 -/
theorem F_19fix_of_t {rk : RankRule} {X : Fixd} (h : F_19t rk X) : F_19fix rk X := by
  obtain ⟨Df0, h⟩ := h
  refine ⟨Df0, fun Df Λ r₀ ε₀ hD => ?_⟩
  obtain ⟨c1, h1, s0, h⟩ := h Df Λ r₀ ε₀ hD
  exact ⟨c1, h1, s0, fun c a b d e f g hp => h c a b d e f g (.of_v (fun _ => by norm_num [τc]) hp)⟩

/-- NAMED. Theorem C.11 at `D` with (C21) and B.D5: the prefix of `D` obeys (A1), and on cubes of a prior side `s` it differs from the prefix of `s`
by at most `1/100`. The threshold `L0` comes before items 4, 5: Part J applies it along sequences in which these vary (with a threshold after `q`, as in
`FHGR.C11at`, step 1 of J.3 would not follow, see FH.T_J2). -/
def C11tail (rk : FHG.RankRule) (M : FHG.Model) : Prop := ∀ F : FHG.Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : FHG.Thr, ∃ L0 : ℝ, ∀ q : FHG.Par,
  ∀ ε D μ m, L0 ≤ D → FHG.InI M F q D μ → FHG.Sub M ε μ m → FHGR.SPr rk M F { q with ε := ε } t s₀ μ m D →
    FH.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ D) ∧ ∀ s, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D →
      TailLe (FHG.Pref M F { q with ε := ε } μ D) (FHG.Pref M F { q with ε := ε } μ s) s (1 / 100)
/-- NAMED here, proved in FH.T_Std from H.3 and G.4. The standing bounds quoted in F.4 (l. 3611) and (D1) (l. 3080): `|μ|, |ν-1|², |p-p_*| ≤ C ε₀`
for slopes in a window and `ν = 2m`, `m ∈ ∂p_∞(μ)`; `C`, `p_*` microscopic. -/
def StdN (M : FHG.Model) : Prop := ∃ Cs > 0, ∃ ps > 0, ∀ F : FHG.Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : FHG.Thr, ∀ q : FHG.Par, q.Ok F t → ∀ D μ m, 1 ≤ D →
  FHG.InI M F q D μ → FHG.Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(FHG.prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
    |(FHG.prm M F q μ m).p - ps| ≤ Cs * q.ε₀
/-- the fixed constants of Part F: those of Part G with the two numbers `Cst, pst` that Part G does not read -/
def XF (F : FHG.Fix3) (Cs ps : ℝ) : Fixd := { tXd F.X with Cst := Cs, pst := ps }
theorem XF_ok {F : FHG.Fix3} (hF : F.Ok) {Cs ps : ℝ} (h1 : 0 < Cs) (h2 : 0 < ps) : FixOk (XF F Cs ps) := by
  have h := (fixOk_iff F.X).1 hF.x
  exact ⟨h.g1, h.g2, h.g3, h.g4, h.g5, h.g6, h.g7, h.g8, h.g9, h.g10, h.g11, h.g12,
    ⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.1, h.pos.2.2.2.2.2.1, h.pos.2.2.2.2.2.2.1, h1, h2⟩, h.dd, h.gap, h.kk, h.bb⟩

/-- a threshold on `D_f` alone -/
def tDf (x : ℝ) : FHG.Thr := ⟨x, fun _ _ _ _ => 0, 1, one_pos⟩

/-- one case of Part F from the data of Part G at side `D` -/
def caseOf (M : FHG.Model) (F : FHG.Fix3) (q : FHG.Par) (μ m D : ℝ) (H Ha : ℝ≥0∞) : Case :=
  ⟨FHG.prm M F q μ m, q.Df, q.Λ, q.r₀, H, Ha, FHG.Pref M F q μ D, D⟩

/-- **S-prior of Part F from the local inputs of Part G** (and J): assertions of each side for its own prefix, at one slope. -/
theorem sprior_of {rk : RankRule} {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {μ m D s₀ Df0 Cs ps : ℝ} {t : FHG.Thr} (H Ha : ℝ≥0∞) (hF : F.Ok) (hq : q.Ok F t)
    (h1 : 1 ≤ q.Df) (h0 : Df0 ≤ q.Df) (hs0 : s₀ * F.X.P₀.K ≤ q.Df)
    (hI : FHGR.Inp (pull rk) M F q s₀ μ m ((1 - F.X.cgap) * D))
    (hstd : |μ| ≤ Cs * q.ε₀ ∧ |(FHG.prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧ |(FHG.prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    (hc : FH.PotOkM q.ε₀ (FHG.Pref M F q μ D))
    (ht : ∀ s, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D → TailLe (FHG.Pref M F q μ D) (FHG.Pref M F q μ s) s (1 / 100)) :
    SPriort rk (XF F Cs ps) Df0 τc (caseOf M F q μ m D H Ha) where
  same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  std := hstd
  par := ⟨h1, hq.Λ, hq.r, hq.e0.1.le, hq.e0.2.1, hq.e0.2.2⟩
  c11 := hc
  F s a b := F_tail (ht s a b) (assertF_iff.1 (hI.1 s a b).asF)
  P s a b := P_tail (ht s a b) (assertP_iff.1 (hI.1 s a b).asP)
  L s a b := L_tail (ht s a b) (lowerAt_iff.1 (hI.1 s a b).low)
  d4 s a b := by
    refine termAt_iff.1 (hI.2 _ (potOk_iff.2 hc) s ?_)
    have K0 : (0 : ℝ) < F.X.P₀.K := by have := hF.x.kk.2.1; exact_mod_cast (show 0 < F.X.P₀.K by omega)
    have a' : 3 / 2 * q.Df / F.X.P₀.K ≤ s := a
    refine le_trans ?_ a'
    rw [le_div_iff₀ K0]; linarith
  df := h0

/-- **F.19 supplies G.10 and the definition of `L₁`.** -/
theorem F19_supplies {rk : RankRule} {M : FHG.Model} (h19 : ∀ X : Fixd, FixOk X → F_19t rk X) (hc : C11tail (pull rk) M) (hst : StdN M) :
    FHGR.F_19 (pull rk) M := by
  intro F hF hτ s₀
  obtain ⟨Cs, hCs, ps, hps, hst⟩ := hst
  obtain ⟨Df0, h19⟩ := h19 _ (XF_ok hF hCs hps)
  obtain ⟨t1, L0, hc⟩ := hc F hF hτ s₀
  obtain ⟨t2, hst⟩ := hst F hF hτ
  refine ⟨(t1.sup t2).sup (tDf (max Df0 (s₀ * F.X.P₀.K))), fun q => ?_⟩
  by_cases hD : Df0 ≤ q.Df
  swap
  · exact ⟨1, one_pos, 0, fun s _ ε μ m _ _ hp => absurd ((le_max_left _ _).trans hp.1.right.Df.1) hD⟩
  obtain ⟨c, c0, s1, h19⟩ := h19 q.Df q.Λ q.r₀ q.ε₀ hD
  refine ⟨c, c0, max 1 (max s1 L0), fun s hs ε μ m hμ hm hp => ?_⟩
  have b1 : 1 ≤ s := (le_max_left _ _).trans hs
  have b2 : s1 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have b3 : L0 ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  obtain ⟨hq, hI⟩ := hp
  obtain ⟨c1, c2⟩ := hc q ε s μ m b3 hμ hm ⟨hq.left.left, hI⟩
  have pr := sprior_of (rk := rk) ⊤ ⊤ hF hq hq.Df.2 hD ((le_max_right _ _).trans hq.right.Df.1) hI (hst _ hq.left.right s μ m b1 hμ hm) c1 c2
  have key := h19 (caseOf M F { q with ε := ε } μ m s ⊤ ⊤) rfl rfl rfl rfl rfl rfl pr b2
  intro Q lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  set P := FHG.prm M F { q with ε := ε } μ m with hP
  have K1 : (P.K : ℝ) * e.r ≤ s := by
    have B0 : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
    have K0 : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
    have := mul_nonneg K0 (B0.trans a11)
    linarith
  have := key Q lam (tX ext) (tG G) (Fl.map tF) (tF e) a1 a2 a3 ((fits_iff _ _ _).1 a4) ((graphOk_iff _ _).1 a5) ((capBase_iff _).1 a6) a7
    ((flagsOk_iff _ _ _ _ _).1 a8) ⟨a9, a10, a11, K1, a13⟩ a12
  rw [zw_eq] at this
  have e1 : (fun fl => (tF e).prob rk P ⊤ ⟨Q, lam, tG G, fl, false⟩) = fun fl => e.prob (pull rk) P ⊤ ⟨Q, lam, G, fl, false⟩ :=
    funext fun fl => prob_eq rk P ⊤ e ⟨Q, lam, G, fl, false⟩
  have t2 : upper (FHG.Zw (pull rk) P 0 0 (FHG.Pref M F { q with ε := ε } μ s) ext Q lam G ⊤ Fl fun fl => (tF e).prob rk P ⊤ ⟨Q, lam, tG G, fl, false⟩)
    (P.p * Q.vol - c * TT P ⊤ s) := this
  rwa [e1] at t2
end FH.T
#print axioms FH.T.sprior_of
#print axioms FH.T.F19_supplies
#print axioms FH.T.F_19fix_of_t
