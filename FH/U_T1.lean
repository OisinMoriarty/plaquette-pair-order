/-
FH.U_T1: the translation `FHG → FH` and the change of prefix (FH.T_Transl, T_Tail, T_F19) for the repaired notions of FH.U_GStmt and FH.U_FStmt.
F.19 of Part F supplies `FHGR.U.F_19`.
No axioms, no `sorry`.
-/
import FH.U_FStmt
import FH.U_C11
import FH.T_F19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH
set_option linter.unusedSectionVars false
variable [FHGR.U.Item3]
theorem extOk_iff {Q : Box} {lam : Record} {e : FHG.ExtM} : FHGR.U.ExtOk e Q lam ↔ FH.U.ExtOk (tX e) Q lam := by cases e <;> exact Iff.rfl
theorem noIso_iff {G : FHG.Graph} : FHGR.U.NoIso G ↔ FH.U.NoIso (tG G) := Iff.rfl
theorem hist_iff (G : FHG.Graph) : FHGR.U.Hist G ↔ FH.U.Hist (tG G) := by
  have h : ∀ v o, FHGR.U.EndH v o ↔ FH.U.EndH (tN v) o := fun v o => by
    cases v with
    | station => exact Iff.rfl
    | phys x u a a' s b => cases b <;> exact Iff.rfl
  exact forall_congr' fun e => and_congr (h _ _) (h _ _)
theorem graphOk_iff (Q : Box) (G : FHG.Graph) : FHGR.U.GraphOk Q G ↔ FH.U.GraphOk Q (tG G) :=
  ⟨fun h => ⟨(FH.T.graphOk_iff Q G).1 h.toGraphOk, noIso_iff.1 h.noiso, (capBase_iff G).1 h.base, (hist_iff G).1 h.hist⟩,
   fun h => ⟨(FH.T.graphOk_iff Q G).2 h.toGraphOk, noIso_iff.2 h.noiso, (capBase_iff G).2 h.base, (hist_iff G).2 h.hist⟩⟩
section
variable {rk : FH.RankRule} {X : FHG.Fixd} {P : Params} {Λ r₀ s : ℝ} {Φ : MPot}
/-- (F3) of GR_Stmt = (F3) of FR_Stmt -/
theorem assertF_iff : FHGR.U.AssertFv (pull rk) X P Λ r₀ Φ s ↔ FH.U.AssertFv rk (tXd X) P Λ r₀ Φ s := by
  constructor
  · intro h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    obtain ⟨G, rfl⟩ : ∃ x, tG x = G := ⟨_, tG_sG G⟩
    obtain ⟨Fl, rfl⟩ : ∃ x : List FHG.Flag, x.map tF = Fl := ⟨_, tFl_sFl Fl⟩
    obtain ⟨e, rfl⟩ : ∃ x, tF x = e := ⟨_, tF_sF e⟩
    have := h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 (by rwa [capsOf_eq] at a7) (extOk_iff.2 a8) ((graphOk_iff _ _).2 a9) ((capBase_iff _).2 a10)
      a11 ((flagsOk_iff _ _ _ _ _).2 a12) a13 a14 a15 a16 a17
    rw [zw_eq]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; funext fl; exact prob_eq rk P H e ⟨Q, lam, G, fl, false⟩
    · unfold FH.Zo; rw [zoF_eq]
  · intro h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    have := h Q H Ha b lam (tX ext) (tG G) (Fl.map tF) (tF e) a1 a2 a3 a4 a5 a6 (by rwa [capsOf_eq]) (extOk_iff.1 a8) ((graphOk_iff _ _).1 a9)
      ((capBase_iff _).1 a10) a11 ((flagsOk_iff _ _ _ _ _).1 a12) a13 a14 a15 a16 a17
    rw [zw_eq] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; funext fl; exact (prob_eq rk P H e ⟨Q, lam, G, fl, false⟩).symm
    · unfold FH.Zo; rw [zoF_eq]
/-- (F4) -/
theorem assertP_iff : FHGR.U.AssertP (pull rk) X P Λ r₀ Φ s ↔ FH.U.AssertP rk (tXd X) P Λ r₀ Φ s := by
  constructor
  · intro h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    obtain ⟨G, rfl⟩ : ∃ x, tG x = G := ⟨_, tG_sG G⟩
    obtain ⟨Fl, rfl⟩ : ∃ x : List FHG.Flag, x.map tF = Fl := ⟨_, tFl_sFl Fl⟩
    rw [zw_eq]
    exact h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 (extOk_iff.2 a7) ((graphOk_iff _ _).2 a8) a9 ((flagsOk_iff _ _ _ _ _).2 a10)
  · intro h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have := h Q H Ha b lam (tX ext) (tG G) (Fl.map tF) a1 a2 a3 a4 a5 a6 (extOk_iff.1 a7) ((graphOk_iff _ _).1 a8) a9 ((flagsOk_iff _ _ _ _ _).1 a10)
    rwa [zw_eq] at this
/-- (F5) -/
theorem lowerAt_iff {C : ℝ} : FHGR.U.LowerAt P Φ C s ↔ FH.U.LowerAt P Φ C s := by
  constructor
  · intro h Q H Ha lam ext a1 a2 a3 a4 a5 a6
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    have := h Q H Ha lam ext a1 a2 a3 a4 a5 (extOk_iff.2 a6)
    unfold FH.Zo; rw [zoF_eq]; exact this
  · intro h Q H Ha lam ext a1 a2 a3 a4 a5 a6
    have := h Q H Ha lam (tX ext) a1 a2 a3 a4 a5 (extOk_iff.1 a6)
    unfold FH.Zo at this; rw [zoF_eq] at this; exact this
/-- (D6) -/
theorem termAt_iff {C : ℝ} : FHGR.U.TermAt P Φ C s ↔ FH.U.TermAt P Φ C s := by
  constructor
  · intro h Q H Ha b lam ext a1 a2 a3 a4 a5 a6 a7
    obtain ⟨ext, rfl⟩ : ∃ x, tX x = ext := ⟨_, tX_sX ext⟩
    have := h Q H Ha b lam ext a1 a2 a3 a4 a5 a6 (extOk_iff.2 a7)
    unfold FH.Zo; rw [zoF_eq]; exact this
  · intro h Q H Ha b lam ext a1 a2 a3 a4 a5 a6 a7
    have := h Q H Ha b lam (tX ext) a1 a2 a3 a4 a5 a6 (extOk_iff.1 a7)
    unfold FH.Zo at this; rw [zoF_eq] at this; exact this
theorem potOk_iff {e0 : ℝ} : FHGR.U.PotOkM e0 Φ ↔ FH.U.PotOkM e0 Φ :=
  ⟨fun h => ⟨FH.T.potOk_iff.1 h.toPotOkM, h.empty, h.conn⟩, fun h => ⟨FH.T.potOk_iff.2 h.toPotOkM, h.empty, h.conn⟩⟩
end
section
variable {rk : RankRule} {X : Fixd} {P : Params} {Λ r₀ : ℝ} {Φ Φ' : MPot} {τ s : ℝ}
/-- B.D5: "(F) for the prefix gives (F) for prefix plus tail with exponent `s^{-δ}T_s - 2τ_s`" -/
theorem F_tail (ht : TailLe Φ' Φ s τ) (h : FH.U.AssertFv rk X P Λ r₀ Φ s) : FH.U.AssertFt rk X P Λ r₀ Φ' τ s := by
  intro Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  refine (zw_tail ht a1 a2 rk P _ b ext lam G H Fl _).trans ?_
  refine (mul_le_mul' le_rfl (h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17)).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (zoF_tail ht.symm a1 a2 P _ b ext lam _))).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring
theorem P_tail (ht : TailLe Φ' Φ s τ) (h : FH.U.AssertP rk X P Λ r₀ Φ s) : FH.U.AssertPt rk X P Λ r₀ Φ' τ s :=
  fun Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    upper_tail (zw_tail ht a1 a2 rk P _ b ext lam G H Fl _) (h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
theorem L_tail {C : ℝ} (ht : TailLe Φ' Φ s τ) (h : FH.U.LowerAt P Φ C s) : FH.U.LowerAtt P Φ' τ s C :=
  fun Q H Ha lam ext a1 a2 a3 a4 a5 a6 => low_tail (zoF_tail ht.symm a1 a2 P _ 0 ext lam _) (h Q H Ha lam ext a1 a2 a3 a4 a5 a6)
end
/-- **S-prior of Part F from the local inputs of Part G** (and J): assertions of each side for its own prefix, at one slope. -/
theorem sprior_of {rk : RankRule} {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {μ m D s₀ Df0 Cs ps : ℝ} {t : FHG.Thr} (H Ha : ℝ≥0∞) (hF : F.Ok) (hq : q.Ok F t)
    (h1 : 1 ≤ q.Df) (h0 : Df0 ≤ q.Df) (hs0 : s₀ * F.X.P₀.K ≤ q.Df)
    (hI : FHGR.U.Inp (pull rk) M F q s₀ μ m ((1 - F.X.cgap) * D))
    (hstd : |μ| ≤ Cs * q.ε₀ ∧ |(FHG.prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧ |(FHG.prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    (hc : FH.U.PotOkM q.ε₀ (FHG.Pref M F q μ D))
    (ht : ∀ s, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D → TailLe (FHG.Pref M F q μ D) (FHG.Pref M F q μ s) s (1 / 100)) :
    FH.U.SPriorv rk (XF F Cs ps) Df0 (caseOf M F q μ m D H Ha) := by
  have hold : FH.U.SPrior rk (XF F Cs ps) (caseOf M F q μ m D H Ha) :=
    { same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      std := hstd
      par := ⟨h1, hq.Λ, hq.r, hq.e0.1.le, hq.e0.2.1, hq.e0.2.2⟩
      c11 := hc
      F := fun s a b => F_tail (ht s a b) (assertF_iff.1 (hI.1 s a b).asF)
      P := fun s a b => P_tail (ht s a b) (assertP_iff.1 (hI.1 s a b).asP)
      L := fun s a b => L_tail (ht s a b) (lowerAt_iff.1 (hI.1 s a b).low)
      d4 := fun s a b => by
        refine termAt_iff.1 (hI.2 _ (potOk_iff.2 hc) s ?_)
        have K0 : (0 : ℝ) < F.X.P₀.K := by have := hF.x.kk.2.1; exact_mod_cast (show 0 < F.X.P₀.K by omega)
        have a' : 3 / 2 * q.Df / F.X.P₀.K ≤ s := a
        refine le_trans ?_ a'
        rw [le_div_iff₀ K0]; linarith }
  exact ⟨hold, fun s a b => F_tail (ht s a b) (assertF_iff.1 (hI.1 s a b).asF), h0⟩
/-- **F.19 supplies G.10 and the definition of `L₁`.** -/
theorem F19_supplies {rk : RankRule} {M : FHG.Model} (h19 : ∀ Cs > 0, ∀ ps > 0, ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → FH.U.F_19fix rk (XF F Cs ps)) (hc : FHGR.U.C11tail (pull rk) M) (hst : StdN M) :
    FHGR.U.F_19 (pull rk) M := by
  intro F hF hτ s₀
  obtain ⟨Cs, hCs, ps, hps, hst⟩ := hst
  obtain ⟨Df0, h19⟩ := h19 Cs hCs ps hps F hF hτ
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
  have pr := sprior_of (rk := rk) ⊤ ⊤ hF.ok hq hq.Df.2 hD ((le_max_right _ _).trans hq.right.Df.1) hI (hst _ hq.left.right s μ m b1 hμ hm) (potOk_iff.1 c1) c2
  have key := h19 (caseOf M F { q with ε := ε } μ m s ⊤ ⊤) rfl rfl rfl rfl rfl rfl pr b2
  intro Q lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  set P := FHG.prm M F { q with ε := ε } μ m with hP
  have K1 : (P.K : ℝ) * e.r ≤ s := by
    have B0 : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
    have K0 : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
    have := mul_nonneg K0 (B0.trans a11)
    linarith
  have := key Q lam (tX ext) (tG G) (Fl.map tF) (tF e) a1 a2 a3 (extOk_iff.1 a4) ((graphOk_iff _ _).1 a5) ((capBase_iff _).1 a6) a7
    ((flagsOk_iff _ _ _ _ _).1 a8) ⟨a9, a10, a11, K1, a13⟩ a12
  rw [zw_eq] at this
  have e1 : (fun fl => (tF e).prob rk P ⊤ ⟨Q, lam, tG G, fl, false⟩) = fun fl => e.prob (pull rk) P ⊤ ⟨Q, lam, G, fl, false⟩ :=
    funext fun fl => prob_eq rk P ⊤ e ⟨Q, lam, G, fl, false⟩
  have t2 : upper (FHG.Zw (pull rk) P 0 0 (FHG.Pref M F { q with ε := ε } μ s) ext Q lam G ⊤ Fl fun fl => (tF e).prob rk P ⊤ ⟨Q, lam, tG G, fl, false⟩)
    (P.p * Q.vol - c * TT P ⊤ s) := this
  rwa [e1] at t2
end FH.T.U
#print axioms FH.T.U.assertF_iff
#print axioms FH.T.U.assertP_iff
#print axioms FH.T.U.sprior_of
#print axioms FH.T.U.F19_supplies
