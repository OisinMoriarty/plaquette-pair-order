/-
FH.U_T3: FH.T_J3, T_HG, T_End for the repaired notions: steps 3, 4, 7, 8 of J.3 and `HInput` of Theorem 0.1. The constants `C_s, p_*` of (D1) are
fixed before `F`; F.1, F.20, F.22 are asked for these only.
No axioms, no `sorry`.
-/
import FH.U_T2
import FH.U_F1
import FH.U_F20
import FH.U_F22
import FH.T_End
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FHG FH.HI
set_option linter.unusedSectionVars false
variable [FHGR.U.Item3]
/-- the standing bounds with their two constants named (`StdN` is `∃ C_s, p_*`) -/
def StdAt (M : Model) (Cs ps : ℝ) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ D μ m, 1 ≤ D →
  InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀
/-- Lemma F.1 at `D`, all prices -/
def F_1t (rk : RankRule) (X : Fixd) (kmax cq Cq : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c : ℕ → Case, FH.U.Sqv rk X Df0 c → FH.U.AtDs kmax cq Cq c →
  ∀ᶠ n in atTop, FH.U.LowerAt (c n).P (c n).Φ X.Cadm (c n).D
/-- Theorem F.20 at fixed constants; `v = 1 - Ad` -/
def F_20t (rk : RankRule) (X : Fixd) (v : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c : ℕ → Case, FH.U.Sqv rk X Df0 c → (∀ᶠ n in atTop, FH.U.UAt X (c n) (v * (c n).D)) →
  ∀ᶠ n in atTop, FH.U.AssertP rk X (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D
/-- Theorem F.22 at fixed constants -/
def F_22t (rk : RankRule) (X : Fixd) (kmax cq Cq : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c : ℕ → Case, FH.U.Sqv rk X Df0 c → (∀ n, FH.U.LowerAt (c n).P (c n).Φ X.Cadm (c n).D) →
  FH.U.AtDG X kmax cq Cq c → ∀ᶠ n in atTop, FH.U.AssertFv rk X (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D
/-- F.1 for all prices from F.1 along sequences of prices, `C ≤ C_adm` -/
theorem F_1t_of {rk : RankRule} {X : Fixd} {kmax cq Cq C : ℝ} (h : FH.U.F_1a rk X kmax cq Cq C) (hC : C ≤ X.Cadm) : F_1t rk X kmax cq Cq := by
  refine ⟨0, fun c hc hA => ev_of_sub fun s hs hf => ?_⟩
  simp only [FH.U.LowerAt, not_forall] at hf
  choose Q H Ha lam ext a1 a2 a3 a4 a5 a6 a7 using hf
  have hcs := hc.old.sub hs
  by_cases hz : ∀ᶠ n in atTop, H n ≠ 0
  swap
  · -- `H = 0` is below the price range for large `D`
    rw [not_eventually] at hz
    obtain ⟨n, h1, h2⟩ := (hz.and_eventually (hcs.top.eventually_gt_atTop 0)).exists
    have := a3 n
    rw [not_not.1 h1, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (mul_pos (cstar_pos _) (Real.rpow_pos_of_pos h2 _)))
  obtain ⟨n0, hz⟩ := eventually_atTop.1 hz
  have hsh : StrictMono fun n : ℕ => n + n0 := fun a b h => Nat.add_lt_add_right h n0
  set c' : ℕ → Case := fun n => { c (s (n + n0)) with H := H (n + n0), Hact := Ha (n + n0) } with hc'
  have hS := hc.old.sub (hs.comp hsh)
  have hq : FH.U.Sq rk X c' := ⟨hS.top, fun n => ⟨(hS.pri n).same, (hS.pri n).std, (hS.pri n).par, (hS.pri n).c11, (hS.pri n).F, (hS.pri n).P, (hS.pri n).L, (hS.pri n).d4⟩,
    fun n => a4 _, fun n => hz _ (Nat.le_add_left _ _)⟩
  have hD : FH.U.AtDs kmax cq Cq c' := fun φ hφ => by
    obtain ⟨s2, a, q, b, d⟩ := hA (fun n => s (φ n + n0)) (hs.comp (hsh.comp hφ))
    exact ⟨s2, a, q, b, fun s' hs' c2 h2 => d s' hs' c2 fun n => by obtain ⟨x, y, z, w⟩ := h2 n; exact ⟨x, y, z, w⟩⟩
  obtain ⟨n, hn, h1⟩ := ((h c' hq (fun n => a3 _) hD).and (hq.top.eventually_ge_atTop 0)).exists
  refine a7 (n + n0) (le_trans (EReal.coe_le_coe_iff.2 ?_) (hn _ _ _ (a1 (n + n0)) (a2 _) (a5 _) (a6 _)))
  have : 0 ≤ (c' n).T := by unfold Case.T TT; have : (0:ℝ) ≤ (c' n).D := h1; positivity
  have := mul_le_mul_of_nonneg_right hC this
  change (c' n).P.p * _ - X.Cadm * (c' n).T ≤ (c' n).P.p * _ - C * (c' n).T
  linarith
/-- NAMED. G.18 with the lower half of (E1) from D.16(i): a density exists on a subsequence, with constants `c_q, C_q` chosen
after `C₁` and before the exponents (0.8 item 3: `ω = max(C₁,C_bare)/c_per`), so for all `F` with the given `C₁` -/
def DensN (rk : FHG.RankRule) (M : Model) (h : HC) (e2s C1 cq Cq : ℝ) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → F.X.C₁ = C1 → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ c, FHGR.U.SeqG rk M F t h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq

section
variable {rk : RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ}
  {I : J.TorusInputs (Chof hF CK T q hb hD) (As (pull rk) M F q) (To (pull rk) M F h C9 q cF)}
/-- slopes of the window along `s` -/
def Slp (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) (μ m : ℕ → ℝ) : Prop := ∀ k, InI M F (q (s k).1) (s k).2.2 (μ k) ∧ Sub M (s k).2.1 (μ k) (m k)
/-- the sequence of Part F -/
def cs (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) (μ m : ℕ → ℝ) (k : ℕ) : Case :=
  caseOf M F (Par.at (q (s k).1) (s k).2.1) (μ k) (m k) (s k).2.2 ⊤ ⊤
/-- prices along the subsequence `φ` of the sequence of Part F -/
def Pr (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) (μ m : ℕ → ℝ) (φ : ℕ → ℕ) (c' : ℕ → Case) : Prop :=
  ∀ n, ∃ H Ha, c' n = { cs M F q s μ m (φ n) with H := H, Hact := Ha } ∧ H ≠ 0 ∧ B9 (c' n).P (c' n).D H Ha
/-- concrete `D17, D19, D20`: for all slopes, prices, subsequences and all densities (G36) of these -/
def D17s (M : Model) (F : Fix3) (q : ℕ → Par) (kmax : ℝ) (s : J.Sq) : Prop := ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → ∀ c', Pr M F q s μ m φ c' → FH.U.Need_D_17 kmax c' qq
def D19s (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) : Prop := ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → ∀ c', Pr M F q s μ m φ c' → FH.U.Need_D_19 c' qq
def D20s (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) : Prop := ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ c', Pr M F q s μ m φ c' → FH.U.Need_D_20 c'
theorem b9_top (P : Params) (D : ℝ) : B9 P D ⊤ ⊤ := by
  unfold B9
  exact ⟨le_top, le_top⟩
/-- the sequence of Part F obeys the S-prior of Part F -/
theorem cs_sqt (hM : M.Ok) {t2 : Thr} {s₀ Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) {μ m : ℕ → ℝ} (hμ : Slp M F q s μ m) :
    FH.U.Sqv rk (XF F Cs ps) Df0 (cs M F q s μ m) := by
  have key : ∀ k, FH.U.SPriorv rk (XF F Cs ps) Df0 (cs M F q s μ m k) := fun k => by
    have o := cand_ok hs k
    obtain ⟨o2, d0, d1⟩ := hT _ o
    have D1 : 1 ≤ (s k).2.2 := o.Df.2.trans (hs.side k)
    have g : (Kof hF CK).cgap = F.X.cgap := rfl
    have g' := hF.x.gap.1
    obtain ⟨p1, p2⟩ := hP k _ _ (hμ k).1 (hμ k).2
    exact sprior_of (rk := rk) ⊤ ⊤ hF o2 o.Df.2 d0 d1
      (inp_of_upTo hF hM h4 o (hs.sprior _ _ _ k) (by nlinarith) D1 (hμ k).1 (hμ k).2) (hst _ o2 _ _ _ D1 (hμ k).1 (hμ k).2) (potOk_iff.1 p1) p2
  exact ⟨⟨hs.D_tend, fun k => (key k).old, fun k => b9_top _ _, fun k => ENNReal.top_ne_zero⟩, key⟩

/-- **Step 7** from Theorem F.20 -/
theorem step7_of (hM : M.Ok) {t2 : Thr} {s₀ Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    {v : ℝ} (v0 : 1 / 2 ≤ v) (v1 : v ≤ 1) (f20 : ∀ c, FH.U.Sqv rk (XF F Cs ps) Df0 c → (∀ᶠ n in atTop, FH.U.UAt (XF F Cs ps) (c n) (v * (c n).D)) →
      ∀ᶠ n in atTop, FH.U.AssertP rk (XF F Cs ps) (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) (hG : G17s M F q s) : J.NoFail (As (pull rk) M F q).P s := by
  intro hn
  have hn' : ∀ k, ∃ μ m, (InI M F (q (s k).1) (s k).2.2 μ ∧ Sub M (s k).2.1 μ m) ∧ ¬ FHGR.U.AssertP (pull rk) F.X (prm M F (Par.at (q (s k).1) (s k).2.1) μ m)
      (q (s k).1).Λ (q (s k).1).r₀ (Pref M F (Par.at (q (s k).1) (s k).2.1) μ (s k).2.2) (s k).2.2 := fun k => by
    by_contra hc; push_neg at hc; exact hn k fun μ m a b => hc μ m ⟨a, b⟩
  choose μ m hμ hbad using hn'
  have key := f20 _ (cs_sqt hM h4 hT hst hs hP hμ) ((hG v v0 v1).mono fun k hk Q lam ext H Hact b a1 a2 a3 a4 a5 a6 a7 => by
    have := hk (μ k) (m k) (hμ k).1 (hμ k).2 Q lam (sX ext) H Hact b a1 a2 ⟨a3, by rw [extOk_iff, tX_sX]; exact a4⟩ (by rw [a1]; exact a5) (by rw [a1]; exact a6) (by rw [a1]; exact a7)
    unfold FHGR.Zu at this
    rw [← zoF_eq, tX_sX, a1] at this
    exact this)
  obtain ⟨k, hk⟩ := key.exists
  exact hbad k (assertP_iff.2 hk)
/-- densities along a sequence of candidates: `AtD` for F.1 and F.22 -/
theorem dens_of (hM : M.Ok) {t1 t : Thr} {e2s s₀ d1 kmax cq Cq : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (e2 : ∀ q D, FHGR.U.SPrAll (pull rk) M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hd : ∀ c, FHGR.U.SeqG (pull rk) M F t1 h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (h17 : D17s M F q kmax s) (h19 : D19s M F q s) (h20 : D20s M F q s) {μ m : ℕ → ℝ} (hμ : Slp M F q s μ m)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ φ', StrictMono φ' ∧ ∃ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ (φ ∘ φ')) qj qq ∧ QOk qq cq Cq ∧
      ∀ s' : ℕ → ℕ, StrictMono s' → ∀ c', Pr M F q s μ m (φ ∘ φ' ∘ s') c' → FH.U.Need_D_17 kmax c' qq ∧ FH.U.Need_D_19 c' qq ∧ FH.U.Need_D_20 c' := by
  obtain ⟨d0, h14⟩ := hyp14_of (I := I) hM h4 hT e2
  have g := hF.x.gap.1
  have S : FHGR.U.SeqG (pull rk) M F t1 h e2s s₀ (mem q (L1k I) s μ m ∘ φ) := by
    refine ⟨hs.D_tend.comp hφ.tendsto_atTop, fun n => cand_spr h4 hT1 hs (φ n), fun n => hμ (φ n), fun f f0 _ => ?_⟩
    have l := hs.D_tend.comp hφ.tendsto_atTop
    filter_upwards [l.eventually_ge_atTop (d0 / f), l.eventually_ge_atTop 0] with n n1 n2 d J hJ a b
    change d0 / f ≤ (s (φ n)).2.2 at n1
    change 0 ≤ (s (φ n)).2.2 at n2
    change f * (s (φ n)).2.2 ≤ d at a
    change (d : ℝ) ≤ (1 - F.X.cgap) * (s (φ n)).2.2 at b
    rw [div_le_iff₀ f0] at n1
    exact h14 s hs (φ n) d J (by linarith) (by nlinarith) hJ (μ (φ n)) (m (φ n)) (hμ _).1 (hμ _).2
  obtain ⟨φ', hφ', qj, qq, hq, ho⟩ := hd _ S
  have hq' : FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ (φ ∘ φ')) qj qq := ⟨fun j hj z => hq.1 j hj z, hq.2⟩
  have hsub : ∀ s' : ℕ → ℕ, StrictMono s' → FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ (φ ∘ φ' ∘ s')) qj qq := fun s' hs' =>
    ⟨fun j hj z => (hq'.1 j hj z).comp hs'.tendsto_atTop, hq'.2⟩
  exact ⟨φ', hφ', qj, qq, hq', ho, fun s' hs' c' hc => ⟨h17 μ m hμ _ (hφ.comp (hφ'.comp hs')) qj qq (hsub s' hs') c' hc,
    h19 μ m hμ _ (hφ.comp (hφ'.comp hs')) qj qq (hsub s' hs') c' hc, h20 μ m hμ _ (hφ.comp (hφ'.comp hs')) c' hc⟩⟩

/-- (G37) translated -/
theorem gAt_of {s : J.Sq} {μ m : ℕ → ℝ} {φ : ℕ → ℕ} {qq : (Fin 3 → ℝ) → ℝ} {Cs ps : ℝ} (hU : U20 M F (mem q (fun _ => 0) s μ m ∘ φ) qq) :
    FH.U.GAt (XF F Cs ps) (cs M F q s μ m ∘ φ) qq := by
  intro ρ hρ z et het
  filter_upwards [hU ρ hρ z et het] with n hn S lam ext z0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have := hn S lam (sX ext) z0 a1 a2 a3 a4 a5 a6 a7 ⟨a8, by rw [extOk_iff, tX_sX]; exact a9⟩ a10 a11
  unfold FHGR.Zu at this
  rw [← zoF_eq, tX_sX] at this
  exact this
/-- **Step 4** from Lemma F.1 -/
theorem step4_of (hM : M.Ok) {t1 t t2 : Thr} {e2s s₀ d1 kmax cq Cq Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (hT2 : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    (e2 : ∀ q D, FHGR.U.SPrAll (pull rk) M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hd : ∀ c, FHGR.U.SeqG (pull rk) M F t1 h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq)
    (f1 : ∀ c : ℕ → Case, FH.U.Sqv rk (XF F Cs ps) Df0 c → FH.U.AtDs kmax cq Cq c →
      ∀ᶠ n in atTop, FH.U.LowerAt (c n).P (c n).Φ F.X.Cadm (c n).D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) (h17 : D17s M F q kmax s) (h19 : D19s M F q s) (h20 : D20s M F q s) :
    J.NoFail (As (pull rk) M F q).Lo s := by
  intro hn
  have hn' : ∀ k, ∃ μ m, (InI M F (q (s k).1) (s k).2.2 μ ∧ Sub M (s k).2.1 μ m) ∧ ¬ FHGR.U.LowerAt (prm M F (Par.at (q (s k).1) (s k).2.1) μ m)
      (Pref M F (Par.at (q (s k).1) (s k).2.1) μ (s k).2.2) F.X.Cadm (s k).2.2 := fun k => by
    by_contra hc; push_neg at hc; exact hn k fun μ m a b => hc μ m ⟨a, b⟩
  choose μ m hμ hbad using hn'
  have key := f1 _ (cs_sqt hM h4 hT2 hst hs hP hμ) fun φ hφ => by
    obtain ⟨φ', a, qj, qq, -, b, c⟩ := dens_of (I := I) hM h4 hT hT1 e2 hd hs h17 h19 h20 hμ hφ
    exact ⟨φ', a, qq, b, c⟩
  obtain ⟨k, hk⟩ := key.exists
  exact hbad k (lowerAt_iff.2 hk)
/-- **Step 8** from Theorem F.22 -/
theorem step8_of (hM : M.Ok) {t1 t t2 : Thr} {e2s s₀ d1 kmax cq Cq Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (hT2 : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    (e2 : ∀ q D, FHGR.U.SPrAll (pull rk) M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hd : ∀ c, FHGR.U.SeqG (pull rk) M F t1 h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq)
    (f22 : ∀ c : ℕ → Case, FH.U.Sqv rk (XF F Cs ps) Df0 c → (∀ n, FH.U.LowerAt (c n).P (c n).Φ F.X.Cadm (c n).D) →
      FH.U.AtDG (XF F Cs ps) kmax cq Cq c →
      ∀ᶠ n in atTop, FH.U.AssertFv rk (XF F Cs ps) (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) (h17 : D17s M F q kmax s) (h19 : D19s M F q s) (h20 : D20s M F q s)
    (hL : J.Along (As (pull rk) M F q).Lo s) (hG : G20s M F q s) : J.NoFail (As (pull rk) M F q).F s := by
  intro hn
  have hn' : ∀ k, ∃ μ m, (InI M F (q (s k).1) (s k).2.2 μ ∧ Sub M (s k).2.1 μ m) ∧ ¬ FHGR.U.AssertFv (pull rk) F.X (prm M F (Par.at (q (s k).1) (s k).2.1) μ m)
      (q (s k).1).Λ (q (s k).1).r₀ (Pref M F (Par.at (q (s k).1) (s k).2.1) μ (s k).2.2) (s k).2.2 := fun k => by
    by_contra hc; push_neg at hc; exact hn k fun μ m a b => hc μ m ⟨a, b⟩
  choose μ m hμ hbad using hn'
  have key := f22 _ (cs_sqt hM h4 hT2 hst hs hP hμ) (fun k => lowerAt_iff.1 (hL k _ _ (hμ k).1 (hμ k).2)) fun φ hφ => by
    obtain ⟨φ', a, qj, qq, hq, b, c⟩ := dens_of (I := I) hM h4 hT hT1 e2 hd hs h17 h19 h20 hμ hφ
    exact ⟨φ', a, qq, b, gAt_of (hG μ m hμ _ (hφ.comp a) qj qq hq), c⟩
  obtain ⟨k, hk⟩ := key.exists
  exact hbad k (assertF_iff.2 hk)
end
/-- NAMED. Theorems D.17, D.19 and Lemma D.20 along sequences of candidates (J.3, steps 3, 4), for every sequence of items 4 above a threshold.
PROVED in FH.U_D3 from the named statements of Part D; `kmax` is the `k₀` of Theorem D.14. -/
def DNamed (rk : RankRule) (M : Model) (h : HC) (F : Fix3) (hF : F.Ok) (kmax C9 CK : ℝ) : Prop := ∃ t' : Thr, ∀ (T : Thr), (∀ q : Par, q.Ok F T → q.Ok F t') →
  ∀ (q : ℕ → Par) (hb : ∀ n, Base F T (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
    (I : J.TorusInputs (Chof hF CK T q hb hD) (As (pull rk) M F q) (To (pull rk) M F h C9 q cF)) (s : J.Sq) (d₀ : ℕ), J.Cand _ _ _ I s →
    J.Along (As (pull rk) M F q).Pre s → J.Standing _ _ _ I d₀ s → D17s M F q kmax s ∧ (D17s M F q kmax s → D19s M F q s) ∧ D20s M F q s
/-- **All nine fields of `SideInputs`**, in the form that `HInput_from` asks -/
theorem side_from {rk : RankRule} {M : Model} (hM : M.Ok) (e2 : Eps2N (pull rk) M) {h : HC} {e2s C1 cq Cq kmin : ℝ} (he2 : 0 < e2s) {Cs ps : ℝ} (hst : StdAt M Cs ps) (hd : DensN (pull rk) M h e2s C1 cq Cq)
    {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hC1 : F.X.C₁ = C1) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    {v : ℝ} (v0 : 1 / 2 ≤ v) (v1 : v ≤ 1) (f1 : ∀ k, kmin ≤ k → F_1t rk (XF F Cs ps) k cq Cq) (f20 : F_20t rk (XF F Cs ps) v)
    (f22 : ∀ k, kmin ≤ k → F_22t rk (XF F Cs ps) k cq Cq) (hDD : ∀ C9 CK, ∃ k, kmin ≤ k ∧ DNamed rk M h F hF k C9 CK) :
    ∀ (C9 CK : ℝ) (t : Thr), ∃ t' : Thr, ∀ (t'' : Thr) (q : ℕ → Par) (hb : ∀ n, Base F (t.sup (t'.sup t'')) (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
      (I : J.TorusInputs (Chof hF CK (t.sup (t'.sup t'')) q hb hD) (As (pull rk) M F q) (To (pull rk) M F h C9 q cF)), ∃ d17 d19 d20 : J.Sq → Prop,
        (∀ s, J.Cand _ _ _ I s → J.NoFail (As (pull rk) M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s) →
        J.SideInputs _ _ _ ⟨d17, d19, d20, G17s M F q, G20s M F q⟩ I := by
  intro C9 CK t
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨t1, d1, e2⟩ := e2 e2s he2 F hA hτ s₀
  obtain ⟨t2, hd⟩ := hd F hA hτ hC1 s₀
  obtain ⟨t3, hst⟩ := hst F hA hτ
  obtain ⟨kmax, hk, t5, hDD⟩ := hDD C9 CK
  obtain ⟨a1, f1⟩ := f1 kmax hk
  obtain ⟨a2, f20⟩ := f20
  obtain ⟨a3, f22⟩ := f22 kmax hk
  refine ⟨(t4.sup (t1.sup t2)).sup ((t3.sup t5).sup (tDf (max (max a1 a2) (max a3 (s₀ * F.X.P₀.K))))), fun t'' q hb hD cF I => ⟨D17s M F q kmax, D19s M F q, D20s M F q, fun H => ?_⟩⟩
  have k4 : D4all M F (t.sup (((t4.sup (t1.sup t2)).sup ((t3.sup t5).sup (tDf (max (max a1 a2) (max a3 (s₀ * F.X.P₀.K)))))).sup t'')) s₀ :=
    fun q hq => h4 q hq.right.left.left.left
  have kd : ∀ q : Par, q.Ok F (t.sup (((t4.sup (t1.sup t2)).sup ((t3.sup t5).sup (tDf (max (max a1 a2) (max a3 (s₀ * F.X.P₀.K)))))).sup t'')) →
      max (max a1 a2) (max a3 (s₀ * F.X.P₀.K)) ≤ q.Df := fun q hq => hq.right.left.right.right.Df.1
  have k3 : ∀ a, a ≤ max (max a1 a2) (max a3 (s₀ * F.X.P₀.K)) → ∀ q : Par, q.Ok F (t.sup (((t4.sup (t1.sup t2)).sup ((t3.sup t5).sup (tDf (max (max a1 a2) (max a3 (s₀ * F.X.P₀.K)))))).sup t'')) →
      q.Ok F t3 ∧ a ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df := fun a ha q hq =>
    ⟨hq.right.left.right.left.left, ha.trans (kd q hq), ((le_max_right _ _).trans (le_max_right _ _)).trans (kd q hq)⟩
  have DD := hDD _ (fun q hq => hq.right.left.right.left.right) q hb hD cF I
  exact ⟨fun s hs _ => (H s hs).1, fun s d₀ hs hP hS => (DD s d₀ hs hP hS).1, fun s d₀ hs hP hS => (DD s d₀ hs hP hS).2.1, fun s d₀ hs hP hS => (DD s d₀ hs hP hS).2.2,
    fun s hs hP h17 h19 h20 => step4_of hM k4 (fun q hq => hq.right.left.left.right.left) (fun q hq => hq.right.left.left.right.right)
      (k3 a1 ((le_max_left _ _).trans (le_max_left _ _))) hst e2 hd f1 hs hP h17 h19 h20,
    fun s _ hs _ _ => (H s hs).2.1, fun s _ hs _ _ => (H s hs).2.2,
    fun s hs hP hG => step7_of hM k4 (k3 a2 ((le_max_right _ _).trans (le_max_left _ _))) hst v0 v1 f20 hs hP hG,
    fun s hs hP h17 h19 h20 hL hG => step8_of hM k4 (fun q hq => hq.right.left.left.right.left) (fun q hq => hq.right.left.left.right.right)
      (k3 a3 ((le_max_left _ _).trans (le_max_right _ _))) hst e2 hd f22 hs hP h17 h19 h20 hL hG⟩
/-- **F.19 supplies G.10 and the definition of `L₁`.** -/
theorem F19_at {rk : RankRule} {M : FHG.Model} {Cs ps : ℝ} (hCs : 0 < Cs) (hps : 0 < ps) (h19 : ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → FH.U.F_19fix rk (XF F Cs ps)) (hc : FHGR.U.C11tail (pull rk) M) (hst : StdAt M Cs ps) :
    FHGR.U.F_19 (pull rk) M := by
  intro F hF hτ s₀
  obtain ⟨Df0, h19⟩ := h19 F hF hτ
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
section
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ} {I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)}
/-- G.10 and the prefix at every large even circumference, all slopes `|μ| ≤ μ_act`, from J.2; threshold for `L` independent of `ε, μ` -/
theorem top_of_J2 (hM : M.Ok) (hs : SubN M) {n : ℕ} (hsm : M.cμ * (q n).ε₀ < 1)
    (H : ∀ ε D, 0 < ε → ε < J.e _ _ _ I n → (q n).Df ≤ D → (As rk M F q).Good (Chof hF CK T q hb hD) n ε D) :
    ∃ L2 : ℕ, ∀ ε, 0 < ε → ε < J.e _ _ _ I n → ∀ L : ℕ, Even L → L2 ≤ L → ∀ μ, |μ| ≤ M.cμ * (q n).ε₀ →
      ∃ m, Sub M ε μ m ∧ FH.T.U.TopWithLC rk M F { q n with ε := ε } μ m L ∧ FHGR.U.PotOkM (q n).ε₀ (Pref M F { q n with ε := ε } μ L) := by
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
      ∀ μ m, |μ| ≤ 1 → FHG.InI M F (q n) L μ → FHG.Sub M ε μ m → FH.T.U.TopWithLC rk M F { q n with ε := ε } μ m L →
        FHGR.U.PotOkM (q n).ε₀ (FHG.Pref M F { q n with ε := ε } μ L) →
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
theorem HInput_from {rk : FHG.RankRule} {M : Model} (hM : M.Ok) (f19 : FHGR.U.F_19 rk M) (g9 : FHGR.U.G_9 rk M) (g10 : FHGR.U.G_10L rk M) (c11 : FHGR.U.C11at rk M)
    (c11t : FHGR.U.C11tl rk M) (e2 : Eps2N rk M) {h : HC} (pH : PartHat rk M h) {Cper e2s : ℝ} (he2 : 0 < e2s) (g17 : G_17c rk M h Cper e2s) (g20 : G_20c rk M h e2s)
    {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀) (hs : SubN M)
    {D : Local} (hDτ : 0 < D.τ) {CT Ctr c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ)
    (h1 : ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
      ∀ μ m, |μ| ≤ 1 → FHG.InI M F q L μ → FHG.Sub M ε μ m → FH.T.U.TopWithLC rk M F { q with ε := ε } μ m L →
        FHGR.U.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L) →
      ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT ε μ β h L j)
    (h21 : ∀ μs > 0, ∀ ε1 > 0, ∀ L1, H_1 D CT μs ε1 c Cβ L1 → ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3)
    (side : ∀ (C9 CK : ℝ) (t : Thr), ∃ t' : Thr, ∀ (t'' : Thr) (q : ℕ → Par) (hb : ∀ n, Base F (t.sup (t'.sup t'')) (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
      (I : J.TorusInputs (Chof hF CK (t.sup (t'.sup t'')) q hb hD) (As rk M F q) (To rk M F h C9 q cF)), ∃ d17 d19 d20 : J.Sq → Prop,
        (∀ s, J.Cand _ _ _ I s → J.NoFail (As rk M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s) →
        J.SideInputs _ _ _ ⟨d17, d19, d20, G17s M F q, G20s M F q⟩ I) :
    ∃ εH > 0, HInput D CT Ctr c Cβ εH := by
  obtain ⟨C9, CK, t0, H⟩ := J_from hM f19 g9 g10 c11 c11t e2 pH he2 g17 g20 hF hA hτ hC h4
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
  obtain ⟨ε3, h3, L3, h21⟩ := h21 _ (mul_pos cm e0) _ (J.e_pos _ _ _ I n) _ hH1
  exact ⟨min (J.e _ _ _ I n) ε3, lt_min (J.e_pos _ _ _ I n) h3, HInput_of D hDτ hc hcC small.le hH1 h21⟩
/-- Order of constants, as in 0.8: `h, C_per, ε₂^*, c_q, C_q, k_max, C_T1, C_tr` (microscopic, before `F`); items 1–3 `F` with `8C_per ≤ C₁`; `s₀` of D.4;
thresholds; `D_f, Λ, r₀, ε₀, R₀`; `L₁`; `ε`. -/
theorem HInput_all {rk : RankRule} {M : Model} (hM : M.Ok)
    {Cs ps : ℝ} (hCs : 0 < Cs) (hps : 0 < ps) (st : StdAt M Cs ps) (f19 : ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → FH.U.F_19fix rk (XF F Cs ps)) (c11 : FHGR.U.C11at (pull rk) M) (c11t : FHGR.U.C11tl (pull rk) M) (e2 : Eps2N (pull rk) M)
    (hs : SubN M)
    (g9 : FHGR.U.G_9 (pull rk) M) (g10 : FHGR.U.G_10L (pull rk) M) {h : HC} (pH : PartHat (pull rk) M h)
    {Cper e2s C1 cq Cq kmin : ℝ} (he2 : 0 < e2s) (g17 : G_17c (pull rk) M h Cper e2s) (g20 : G_20c (pull rk) M h e2s) (hd : DensN (pull rk) M h e2s C1 cq Cq)
    {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hC1 : F.X.C₁ = C1) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    {v : ℝ} (v0 : 1 / 2 ≤ v) (v1 : v ≤ 1) (f1 : ∀ k, kmin ≤ k → F_1t rk (XF F Cs ps) k cq Cq) (f20 : F_20t rk (XF F Cs ps) v)
    (f22 : ∀ k, kmin ≤ k → F_22t rk (XF F Cs ps) k cq Cq) (hDD : ∀ C9 CK, ∃ k, kmin ≤ k ∧ DNamed rk M h F hF k C9 CK)
    {D : Local} (hDτ : 0 < D.τ) {CT Ctr c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ)
    (h1 : ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
      ∀ μ m, |μ| ≤ 1 → FHG.InI M F q L μ → FHG.Sub M ε μ m → FH.T.U.TopWithLC (pull rk) M F { q with ε := ε } μ m L →
        FHGR.U.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L) →
      ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT ε μ β h L j)
    (h21 : ∀ μs > 0, ∀ ε1 > 0, ∀ L1, H_1 D CT μs ε1 c Cβ L1 → ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3) : ∃ εH > 0, HInput D CT Ctr c Cβ εH :=
  HInput_from hM (F19_at hCs hps f19 c11t.tail st) g9 g10 c11 c11t e2 pH he2 g17 g20 hF hA hτ hC h4 hs hDτ hc hcC h1 h21
    (side_from hM e2 he2 st hd hF hA hτ hC1 h4 v0 v1 f1 f20 f22 hDD)
end FH.T.U
#print axioms FH.T.U.F_1t_of
#print axioms FH.T.U.side_from
#print axioms FH.T.U.HInput_from
#print axioms FH.T.U.HInput_all
