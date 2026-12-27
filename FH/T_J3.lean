/-
FH.T_J3: how the parts fit. Steps 3, 4, 7, 8 of J.3 with concrete statements: `J.SideInputs` from Lemma F.1, Theorems F.20, F.22 (stated for the
S-prior that the induction supplies), Theorems D.17, D.19, D.20 at the side `D`, and G.18 with D.16(i) for the density. One density for D and G: every
statement is made for ALL densities (G36) of all subsequences, so the lower bound (D.17) and the upper bound (G.20) are used at the same `q`.
No axioms, no `sorry`.
-/
import FH.T_HG
import FH.T_DF
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH FHG

/-! ## Statements of Part F at the side `D`, S-prior as supplied by the induction -/

/-- all prices allowed along `c` -/
def Rates (c : ℕ → Case) (H Ha : ℕ → ℝ≥0∞) : Prop := ∀ n, H n ≠ 0 ∧ B9 (c n).P (c n).D (H n) (Ha n)
def withH (c : ℕ → Case) (H Ha : ℕ → ℝ≥0∞) (n : ℕ) : Case := { c n with H := H n, Hact := Ha n }
/-- D.17, D.19, D.20 along `c ∘ φ` for the density `q`, all prices -/
def DAt (kmax : ℝ) (c : ℕ → Case) (φ : ℕ → ℕ) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ H Ha, Rates c H Ha →
  Need17k kmax (withH c H Ha ∘ φ) q ∧ Need19k (withH c H Ha ∘ φ) q ∧ Need20k (withH c H Ha ∘ φ)
/-- conclusion of G.20 for `q` along `c ∘ φ`: boxes with fixed ratios -/
def GAt (X : Fixd) (c : ℕ → Case) (φ : ℕ → ℕ) (q : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c (φ n)).D| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c (φ n)).D| ≤ b₀ → |S.len - ρ 2 * (c (φ n)).D| ≤ b₀ → S.len ≤ (c (φ n)).D →
    (S.L1 : ℝ) ≤ (c (φ n)).D → (S.L2 : ℝ) ≤ (c (φ n)).D → Unrestr S lam → ext.fits S lam → 0 ≤ z0 → z0 ≤ Real.exp (-((c (φ n)).D ^ X.κ₁)) →
      upper (Zo (c (φ n)).P z0 (fun i => (c (φ n)).D ^ (-X.P₀.γ) * z i) (c (φ n)).Φ ext S lam)
        ((c (φ n)).P.p * S.vol + ((c (φ n)).D ^ (-X.P₀.γ)) ^ 2 * S.vol * (q z + et))
/-- conclusion of G.17 at `c n`, second clause -/
def UAt (X : Fixd) (c : Case) : Prop := ∀ (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), Q.s = c.D → Q.IsCube → Unrestr Q lam →
  ext.fits Q lam → B10 c.P Q.s H b → er (1 / 2 * cstar X.P₀ * Q.s ^ X.P₀.ξ₁) ≤ H → B9 c.P Q.s H Hact →
    upper (Zo c.P (gOf Hact) b c.Φ ext Q lam) (c.P.p * Q.vol + X.C₁ / 4 * sq3 b * Q.vol + X.C₂ / 4 * Q.s ^ (2 + X.P₀.σ))
/-- Lemma F.1 at `D` -/
def F_1t (rk : RankRule) (X : Fixd) (kmax cq Cq : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c : ℕ → Case, Sqt rk X Df0 τc c →
  (∀ φ : ℕ → ℕ, StrictMono φ → ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∃ q, QOk q cq Cq ∧ DAt kmax c (φ ∘ φ') q) → ∀ᶠ n in atTop, LowerAt (c n).P (c n).Φ X.Cadm (c n).D
/-- Theorem F.20 -/
def F_20t (rk : RankRule) (X : Fixd) : Prop := ∃ Df0 : ℝ, ∀ c : ℕ → Case, Sqt rk X Df0 τc c → (∀ᶠ n in atTop, UAt X (c n)) →
  ∀ᶠ n in atTop, AssertP rk X (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D
/-- Theorem F.22 -/
def F_22t (rk : RankRule) (X : Fixd) (kmax cq Cq : ℝ) : Prop := ∃ Df0 : ℝ, ∀ c : ℕ → Case, Sqt rk X Df0 τc c → (∀ n, LowerAt (c n).P (c n).Φ X.Cadm (c n).D) →
  (∀ φ : ℕ → ℕ, StrictMono φ → ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∃ q, QOk q cq Cq ∧ DAt kmax c (φ ∘ φ') q ∧ GAt X c (φ ∘ φ') q) →
    ∀ᶠ n in atTop, AssertFv rk X (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D
/-- NAMED. G.18 with the lower half of (E1) from D.16(i): a density exists on a subsequence, with constants `c_q, C_q` chosen before -/
def DensN (rk : FHG.RankRule) (M : Model) (h : HC) (e2s cq Cq : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ c, Seq1 rk M F t h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq

section
variable {rk : RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ}
  {I : J.TorusInputs (Chof hF CK T q hb hD) (As (pull rk) M F q) (To (pull rk) M F h C9 q cF)}

/-- slopes of the window along `s` -/
def Slp (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) (μ m : ℕ → ℝ) : Prop := ∀ k, InI M F (q (s k).1) (s k).2.2 (μ k) ∧ Sub M (s k).2.1 (μ k) (m k)
/-- the sequence of Part F -/
def cs (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) (μ m : ℕ → ℝ) (k : ℕ) : Case :=
  caseOf M F (Par.at (q (s k).1) (s k).2.1) (μ k) (m k) (s k).2.2 ⊤ ⊤
/-- concrete `D17, D19, D20`: for all slopes, prices, subsequences and all densities (G36) of these -/
def D17s (M : Model) (F : Fix3) (q : ℕ → Par) (kmax : ℝ) (s : J.Sq) : Prop := ∀ μ m, Slp M F q s μ m → ∀ H Ha, Rates (cs M F q s μ m) H Ha → ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → Need17k kmax (withH (cs M F q s μ m) H Ha ∘ φ) qq
def D19s (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) : Prop := ∀ μ m, Slp M F q s μ m → ∀ H Ha, Rates (cs M F q s μ m) H Ha → ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → Need19k (withH (cs M F q s μ m) H Ha ∘ φ) qq
def D20s (M : Model) (F : Fix3) (q : ℕ → Par) (s : J.Sq) : Prop := ∀ μ m, Slp M F q s μ m → ∀ H Ha, Rates (cs M F q s μ m) H Ha → ∀ φ : ℕ → ℕ, StrictMono φ →
  Need20k (withH (cs M F q s μ m) H Ha ∘ φ)

theorem b9_top (P : Params) (D : ℝ) : B9 P D ⊤ ⊤ := by
  unfold B9
  exact ⟨le_top, le_top⟩

/-- the sequence of Part F obeys the S-prior of Part F -/
theorem cs_sqt (hM : M.Ok) {t2 : Thr} {s₀ Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) {μ m : ℕ → ℝ} (hμ : Slp M F q s μ m) :
    Sqt rk (XF F Cs ps) Df0 τc (cs M F q s μ m) where
  top := hs.D_tend
  pri k := by
    have o := cand_ok hs k
    obtain ⟨o2, d0, d1⟩ := hT _ o
    have D1 : 1 ≤ (s k).2.2 := o.Df.2.trans (hs.side k)
    have g : (Kof hF CK).cgap = F.X.cgap := rfl
    have g' := hF.x.gap.1
    obtain ⟨p1, p2⟩ := hP k _ _ (hμ k).1 (hμ k).2
    exact sprior_of (rk := rk) ⊤ ⊤ hF o2 o.Df.2 d0 d1
      (inp_of_upTo hF hM h4 o (hs.sprior _ _ _ k) (by nlinarith) D1 (hμ k).1 (hμ k).2) (hst _ o2 _ _ _ D1 (hμ k).1 (hμ k).2) (potOk_iff.1 p1) p2
  rate k := b9_top _ _
  pos k := ENNReal.top_ne_zero

/-- **Step 7** from Theorem F.20 -/
theorem step7_of (hM : M.Ok) {t2 : Thr} {s₀ Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    (f20 : ∀ c, Sqt rk (XF F Cs ps) Df0 τc c → (∀ᶠ n in atTop, UAt (XF F Cs ps) (c n)) →
      ∀ᶠ n in atTop, AssertP rk (XF F Cs ps) (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) (hG : G17s M F q s) : J.NoFail (As (pull rk) M F q).P s := by
  intro hn
  have hn' : ∀ k, ∃ μ m, (InI M F (q (s k).1) (s k).2.2 μ ∧ Sub M (s k).2.1 μ m) ∧ ¬ FHG.AssertP (pull rk) F.X (prm M F (Par.at (q (s k).1) (s k).2.1) μ m)
      (q (s k).1).Λ (q (s k).1).r₀ (Pref M F (Par.at (q (s k).1) (s k).2.1) μ (s k).2.2) (s k).2.2 := fun k => by
    by_contra hc; push_neg at hc; exact hn k fun μ m a b => hc μ m ⟨a, b⟩
  choose μ m hμ hbad using hn'
  have key := f20 _ (cs_sqt hM h4 hT hst hs hP hμ) (hG.mono fun k hk Q lam ext H Hact b a1 a2 a3 a4 a5 a6 a7 => by
    have := hk (μ k) (m k) (hμ k).1 (hμ k).2 Q lam (sX ext) H Hact b a1 a2 ⟨a3, by rw [fits_iff, tX_sX]; exact a4⟩ a5 a6 a7
    unfold FHGR.Zu at this
    rw [← zoF_eq, tX_sX, a1] at this
    rw [a1]; exact this)
  obtain ⟨k, hk⟩ := key.exists
  exact hbad k (assertP_iff.2 hk)

/-- densities along a sequence of candidates: `AtD` for F.1 and F.22 -/
theorem dens_of (hM : M.Ok) {t1 t : Thr} {e2s s₀ d1 kmax cq Cq : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (e2 : ∀ q D, SPr1 (pull rk) M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hd : ∀ c, Seq1 (pull rk) M F t1 h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (h17 : D17s M F q kmax s) (h19 : D19s M F q s) (h20 : D20s M F q s) {μ m : ℕ → ℝ} (hμ : Slp M F q s μ m)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ φ', StrictMono φ' ∧ ∃ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ (φ ∘ φ')) qj qq ∧ QOk qq cq Cq ∧
      DAt kmax (cs M F q s μ m) (φ ∘ φ') qq := by
  obtain ⟨d0, h14⟩ := hyp14_of (I := I) hM h4 hT e2
  have g := hF.x.gap.1
  have S : Seq1 (pull rk) M F t1 h e2s s₀ (mem q (L1k I) s μ m ∘ φ) := by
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
  exact ⟨φ', hφ', qj, qq, hq', ho, fun H Ha hr => ⟨h17 μ m hμ H Ha hr _ (hφ.comp hφ') qj qq hq', h19 μ m hμ H Ha hr _ (hφ.comp hφ') qj qq hq',
    h20 μ m hμ H Ha hr _ (hφ.comp hφ')⟩⟩

/-- (G37) translated -/
theorem gAt_of {s : J.Sq} {μ m : ℕ → ℝ} {φ : ℕ → ℕ} {qq : (Fin 3 → ℝ) → ℝ} {Cs ps : ℝ} (hU : U20 M F (mem q (fun _ => 0) s μ m ∘ φ) qq) :
    GAt (XF F Cs ps) (cs M F q s μ m) φ qq := by
  intro ρ hρ z et het
  filter_upwards [hU ρ hρ z et het] with n hn S lam ext z0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have := hn S lam (sX ext) z0 a1 a2 a3 a4 a5 a6 a7 ⟨a8, by rw [fits_iff, tX_sX]; exact a9⟩ a10 a11
  unfold FHGR.Zu at this
  rw [← zoF_eq, tX_sX] at this
  exact this

/-- **Step 4** from Lemma F.1 -/
theorem step4_of (hM : M.Ok) {t1 t t2 : Thr} {e2s s₀ d1 kmax cq Cq Df0 Cs ps : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (hT2 : ∀ q : Par, q.Ok F T → q.Ok F t2 ∧ Df0 ≤ q.Df ∧ s₀ * F.X.P₀.K ≤ q.Df)
    (hst : ∀ q : Par, q.Ok F t2 → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → |μ| ≤ Cs * q.ε₀ ∧ |(prm M F q μ m).ν - 1| ^ 2 ≤ Cs * q.ε₀ ∧
      |(prm M F q μ m).p - ps| ≤ Cs * q.ε₀)
    (e2 : ∀ q D, SPr1 (pull rk) M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hd : ∀ c, Seq1 (pull rk) M F t1 h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq)
    (f1 : ∀ c : ℕ → Case, Sqt rk (XF F Cs ps) Df0 τc c → (∀ φ : ℕ → ℕ, StrictMono φ → ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∃ q, QOk q cq Cq ∧ DAt kmax c (φ ∘ φ') q) →
      ∀ᶠ n in atTop, LowerAt (c n).P (c n).Φ F.X.Cadm (c n).D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) (h17 : D17s M F q kmax s) (h19 : D19s M F q s) (h20 : D20s M F q s) :
    J.NoFail (As (pull rk) M F q).Lo s := by
  intro hn
  have hn' : ∀ k, ∃ μ m, (InI M F (q (s k).1) (s k).2.2 μ ∧ Sub M (s k).2.1 μ m) ∧ ¬ FHG.LowerAt (prm M F (Par.at (q (s k).1) (s k).2.1) μ m)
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
    (e2 : ∀ q D, SPr1 (pull rk) M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hd : ∀ c, Seq1 (pull rk) M F t1 h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, FHGR.QLim M F (c ∘ φ) qj qq ∧ QOk qq cq Cq)
    (f22 : ∀ c : ℕ → Case, Sqt rk (XF F Cs ps) Df0 τc c → (∀ n, LowerAt (c n).P (c n).Φ F.X.Cadm (c n).D) →
      (∀ φ : ℕ → ℕ, StrictMono φ → ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∃ q, QOk q cq Cq ∧ DAt kmax c (φ ∘ φ') q ∧ GAt (XF F Cs ps) c (φ ∘ φ') q) →
      ∀ᶠ n in atTop, AssertFv rk (XF F Cs ps) (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) (hP : J.Along (As (pull rk) M F q).Pre s) (h17 : D17s M F q kmax s) (h19 : D19s M F q s) (h20 : D20s M F q s)
    (hL : J.Along (As (pull rk) M F q).Lo s) (hG : G20s M F q s) : J.NoFail (As (pull rk) M F q).F s := by
  intro hn
  have hn' : ∀ k, ∃ μ m, (InI M F (q (s k).1) (s k).2.2 μ ∧ Sub M (s k).2.1 μ m) ∧ ¬ FHGR.AssertFv (pull rk) F.X (prm M F (Par.at (q (s k).1) (s k).2.1) μ m)
      (q (s k).1).Λ (q (s k).1).r₀ (Pref M F (Par.at (q (s k).1) (s k).2.1) μ (s k).2.2) (s k).2.2 := fun k => by
    by_contra hc; push_neg at hc; exact hn k fun μ m a b => hc μ m ⟨a, b⟩
  choose μ m hμ hbad using hn'
  have key := f22 _ (cs_sqt hM h4 hT2 hst hs hP hμ) (fun k => lowerAt_iff.1 (hL k _ _ (hμ k).1 (hμ k).2)) fun φ hφ => by
    obtain ⟨φ', a, qj, qq, hq, b, c⟩ := dens_of (I := I) hM h4 hT hT1 e2 hd hs h17 h19 h20 hμ hφ
    exact ⟨φ', a, qq, b, c, gAt_of (hG μ m hμ _ (hφ.comp a) qj qq hq)⟩
  obtain ⟨k, hk⟩ := key.exists
  exact hbad k (assertF_iff.2 hk)
end

/-- NAMED. Theorems D.17, D.19 and Lemma D.20 along sequences of candidates (J.3, steps 3, 4), for every sequence of items 4 above a threshold.
`partD_supplies` (FH.T_DF) proves the inner statement from `partD` for the density notion `DensC` and the side conditions `StdOk`. -/
def DNamed (rk : RankRule) (M : Model) (h : HC) (F : Fix3) (hF : F.Ok) (kmax : ℝ) : Prop := ∀ (C9 CK : ℝ), ∃ t' : Thr, ∀ (T : Thr), (∀ q : Par, q.Ok F T → q.Ok F t') →
  ∀ (q : ℕ → Par) (hb : ∀ n, Base F T (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
    (I : J.TorusInputs (Chof hF CK T q hb hD) (As (pull rk) M F q) (To (pull rk) M F h C9 q cF)) (s : J.Sq) (d₀ : ℕ), J.Cand _ _ _ I s →
    J.Along (As (pull rk) M F q).Pre s → J.Standing _ _ _ I d₀ s → D17s M F q kmax s ∧ (D17s M F q kmax s → D19s M F q s) ∧ D20s M F q s

/-- **All nine fields of `SideInputs`**, in the form that `HInput_from` asks -/
theorem side_from {rk : RankRule} {M : Model} (hM : M.Ok) (e2 : Eps2N (pull rk) M) {h : HC} {e2s cq Cq kmax : ℝ} (he2 : 0 < e2s) (hst : StdN M) (hd : DensN (pull rk) M h e2s cq Cq)
    {F : Fix3} (hF : F.Ok) (hτ : F.X.P₀.τ = M.τ) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    (f1 : ∀ Cs > 0, ∀ ps > 0, F_1t rk (XF F Cs ps) kmax cq Cq) (f20 : ∀ Cs > 0, ∀ ps > 0, F_20t rk (XF F Cs ps))
    (f22 : ∀ Cs > 0, ∀ ps > 0, F_22t rk (XF F Cs ps) kmax cq Cq) (hDD : DNamed rk M h F hF kmax) :
    ∀ (C9 CK : ℝ) (t : Thr), ∃ t' : Thr, ∀ (t'' : Thr) (q : ℕ → Par) (hb : ∀ n, Base F (t.sup (t'.sup t'')) (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) (cF : ℕ → ℝ)
      (I : J.TorusInputs (Chof hF CK (t.sup (t'.sup t'')) q hb hD) (As (pull rk) M F q) (To (pull rk) M F h C9 q cF)), ∃ d17 d19 d20 : J.Sq → Prop,
        (∀ s, J.Cand _ _ _ I s → J.NoFail (As (pull rk) M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s) →
        J.SideInputs _ _ _ ⟨d17, d19, d20, G17s M F q, G20s M F q⟩ I := by
  intro C9 CK t
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨t1, d1, e2⟩ := e2 e2s he2 F hF hτ s₀
  obtain ⟨t2, hd⟩ := hd F hF hτ s₀
  obtain ⟨Cs, c0, ps, p0, hst⟩ := hst
  obtain ⟨t3, hst⟩ := hst F hF hτ
  obtain ⟨a1, f1⟩ := f1 Cs c0 ps p0
  obtain ⟨a2, f20⟩ := f20 Cs c0 ps p0
  obtain ⟨a3, f22⟩ := f22 Cs c0 ps p0
  obtain ⟨t5, hDD⟩ := hDD C9 CK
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
    fun s hs hP hG => step7_of hM k4 (k3 a2 ((le_max_right _ _).trans (le_max_left _ _))) hst f20 hs hP hG,
    fun s hs hP h17 h19 h20 hL hG => step8_of hM k4 (fun q hq => hq.right.left.left.right.left) (fun q hq => hq.right.left.left.right.right)
      (k3 a3 ((le_max_left _ _).trans (le_max_right _ _))) hst e2 hd f22 hs hP h17 h19 h20 hL hG⟩
end FH.T
#print axioms FH.T.step7_of
#print axioms FH.T.step4_of
#print axioms FH.T.step8_of
#print axioms FH.T.side_from
