import FH.RCB_Real

/-
At rate zero the side-specific reference F estimate is transferred to the current prefix, and D.4 is applied at that prefix directly.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

theorem tilt_free (P : Params) (s : ℝ) (a : 0 ≤ s) (H : ℝ≥0∞) :
    B10 P s H 0 := by
  have b : 0 ≤ amp P H s := (Real.rpow_nonneg a _).trans (le_max_left _ _)
  rw [B10,show n3 0 = 0 by simp [n3]]
  exact le_min (Real.rpow_nonneg a _) (mul_nonneg (Real.rpow_nonneg a _) b)

theorem top_price : FHGR.Hof 0 ≠ 0 := by simp [FHGR.Hof]

theorem zero_regular [FHGR.U.Item3] (a : 0 ≤ u)
    (w : FHGR.U.AssertFv (pull rk) F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ u) u)
    (y : TailLe (M.pref F q μ j Fld.zero 0) (Pref M F q μ u) u (1/100)) :
    Regular rk (currentCase M F q μ m j 0 D) F.X.d u := by
  intro Q lam E G Fl e h hs ad p b g f l z
  let c := currentCase M F q μ m j 0 D
  have i : ∀ i, q.Λ-u^(-c.P.δ) ≤ (G.edge i).charge := fun i =>
    ((sub_le_self _ (Real.rpow_nonneg a _)).trans (le_add_of_nonneg_right one_pos.le)).trans (f i)
  have k := FH.T.U.F_tail y (FH.T.U.assertF_iff.1 w)
    Q c.H c.Hact 0 lam E G Fl e h hs top_price (pin_same _ u a _) (tilt_free _ u a _) 
      ad p b g g.base i l z.law z.deep z.low z.short z.long
  refine k.trans (mul_le_mul' (expE_le ?_) le_rfl)
  change -(u^(-c.P.δ)*TT c.P c.H u)+2*(1/100) ≤ loss c u
  have y : 0 ≤ u^(-c.P.δ)*TT c.P c.H u := by unfold TT;positivity
  unfold loss FH.U.τc
  linarith

theorem zero_terminal [FHGR.U.Item3] (hD : 0 ≤ D) (d : 1 ≤ q.Df) (lo : s₀ ≤ 3/2*q.Df)
    (h : FHGR.U.PotOkM q.ε₀ (M.pref F q μ j Fld.zero 0))
    (k : FHGR.U.D4 (M:=M) F q s₀ μ m) :
    Terminal (currentCase M F q μ m j 0 D) F.X.C4 (3/2*q.Df) := by
  intro Q lam y u a
  let c := currentCase M F q μ m j 0 D
  have p : 0 ≤ 3/2*q.Df := by linarith
  have z := FH.T.U.termAt_iff.1 (k _ h _ lo) Q c.H c.Hact 0 lam .open_ y u
    top_price (pin_same _ _ p _) (tilt_free _ _ p _) a trivial
  apply lower_debit
  have e : debit c Q lam = 0 := by simp [debit,c,currentCase,FHGR.Hof]
  rw [e]
  have i : (Hm c.Hact (netCount Q lam):EReal) = (0:ℝ) :=
    (debit_eq (pin_same _ _ (show 0 ≤ c.D from hD) _) a.1).trans (by rw [e])
  rw [i] at z
  exact z
#print axioms zero_regular
#print axioms zero_terminal
end FH.RiskC
end

/-
One zero-rate stage from side-local inputs and an explicit short tail, before induction.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

theorem zero_current [FHGR.U.Item3] (p : M.Ok) (k : Tools rk)
    (h : F.Ok) (v : q.Ok F t) (a : SetUp M F q s₀ F.X.C4)
    (d : 1 ≤ D) (x : InI M F q D μ)
    (b : FHGR.U.Inp (pull rk) M F q s₀ μ m (2*Rj F q j))
    (w : FHGR.U.PotOkM q.ε₀ (M.pref F q μ j Fld.zero 0))
    (tail : ∀ u,3/2*q.Df ≤ u → u ≤ 2*Rj F q j →
      TailLe (M.pref F q μ j Fld.zero 0) (Pref M F q μ u) u (1/100)) :
    FHGR.U.LCa (pull rk) M F q μ m j 0 (q.Λ+1) 1 := by
  refine pull_compare le_rfl zero_le_one (fun s y z => FH.RiskC.compare
    (prepare p h v d x k a y (weak_of (FH.T.U.potOk_iff.1 w)) ?_ ?_))
  · intro u lo hi
    have r : 0 ≤ u := by linarith [v.Df.2]
    exact zero_regular r (b.1 u lo (hi.trans z)).asF (tail u lo (hi.trans z))
  exact zero_terminal (zero_le_one.trans ((a.start j).trans y)) v.Df.2 a.interval w b.2
#print axioms zero_current
end FH.RiskC
end

/-
The independent induction at zero pin rate. This adapts the lower-bound argument of FH.W_LC. No premise about B.10 is used. Each local F estimate is transferred only through strictly earlier C.17 increments.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
open FH hiding RankRule MPot Marks PotOkM er Hm ExtM PhiOnM
variable [Item3] {M : Model}
set_option maxHeartbeats 1000000 in
theorem cleared_lc0 {r : FH.RankRule} (p : M.Ok) (k0 : FH.RiskF.Tools r) (hp : Pbd M) (h10 : C10zS (FH.T.pull r) M) (hc : C11preS (FH.T.pull r) M) : LC0S (FH.T.pull r) M := by
  obtain ⟨Cp, hCp, hp⟩ := hp
  set Cl : ℝ := 8 * Cp + 2 with hCl
  have Cl0 : 0 < Cl := by positivity
  refine ⟨Cl, Cl0, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t1, ht1⟩ := FH.RiskC.threshold M hF.ok s₀ F.X.C4
  obtain ⟨t2, hp⟩ := hp F hF.ok hτ
  obtain ⟨C17c, t3, h10⟩ := h10 Cl Cl0 F hF hτ
  obtain ⟨t4, hc⟩ := hc Cl Cl0 F hF hτ
  obtain ⟨d1, hd⟩ := log_small F.M
  obtain ⟨S1, hS1⟩ := amp_small hF.ok F.X.Cadm
  obtain ⟨S0, -, hS⟩ := stage_sum (C := C17c) (ν := F.νt) (ρ := F.rh) (a := F.M) hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ⟨max d1 S0, fun Df _ _ _ => max (max (3 / 2 * Df) 128) (max d1 (max S0 S1)), 1, one_pos⟩, fun q hq μ m d i => ?_⟩
  have r := hq.right.R.2
  simp only [max_le_iff] at r
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := r
  have R0 := R0_pos hq
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro d1' hi hs hid hin
  have ri := Rj_ge hF.ok R0.le i
  have mono : ∀ k ≤ i, Rj F q k ≤ Rj F q i := fun k hk => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF.s.2.1.le hk) R0.le
  have lc : ∀ k < i, LC (FH.T.pull r) M F q μ m k 0 (q.Λ + 1) 1 Cl := fun k hk => ih k hk d1' hi hs (hk.trans hid) (hin.mono (by linarith [mono k hk.le]))
  have pot : ∀ J ≤ i, PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0) := fun J hJ =>
    hc q hq.left.right.right μ m d J d1' hi hs (hJ.trans hid.le) fun k hk => lc k (hk.trans_le hJ)
  have c17 : ∀ k < i, C17 M F q C17c μ k Fld.zero 0 := fun k hk =>
    h10 q hq.left.right.left μ m d k 0 d1' hi hs le_rfl zero_le_one fun k' hk' => lc k' (hk'.trans_lt hk)
  have tails : ∀ u,3/2*q.Df ≤ u → u ≤ 2*Rj F q i →
      FH.T.TailLe (M.pref F q μ i Fld.zero 0) (Pref M F q μ u) u (1/100) := by
    intro u a b
    have z : max d1 S0 ≤ q.Df := hq.right.Df.1
    have f := max_le_iff.1 z
    have hq1 := hq.Df.2
    have j : Jd F q u ≤ i := by
      refine Nat.sInf_le (show Real.log (2+u)^F.M < Rj F q i from ?_)
      linarith [hd u (by linarith [f.1])]
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le j
    have y := stages_tail (q:=q) (μ:=μ) (e:=q.ε₀) (j0:=Jd F q u) hF.ok R0 hS n
      (by rw [← hn];exact c17) (by rw [← hn];exact pot)
      (show S0 ≤ u by linarith [f.2]) (by linarith) (Rj_mem hF.ok R0 u).le
    rwa [← hn] at y
  have first := FH.RiskC.zero_current p k0 hF.ok hq (ht1 q hq.left.left.left)
    d1' hi hin (pot i le_rfl) tails
  refine fun Q lam ext h1 h2 h3 h4 h5 h6 => ⟨first Q lam ext h1 h2 h3 h4 h5 h6, ?_⟩
  set s := Q.s with hsQ
  have s128 : 128 ≤ s := by linarith
  -- the prefix of the side `s` is a stage `≤ i`
  have Js : Jd F q s ≤ i := by
    refine Nat.sInf_le (show Real.log (2 + s) ^ F.M < Rj F q i from ?_)
    have a := hd s (by linarith)
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le Js
  have T := stages_tail (q := q) (μ := μ) (e := q.ε₀) (j0 := Jd F q s) hF.ok R0 hS n (by rw [← hn]; exact c17) (by rw [← hn]; exact pot)
    (show S0 ≤ s by linarith) (by linarith) (Rj_mem hF.ok R0 s).le
  rw [← hn] at T
  have H0 : Hof 0 = ⊤ := by simp [Hof]
  rw [H0] at h4
  have m0 : netCount Q lam = 0 := h4.2.2.1.2.2.2 rfl
  have low := (hin.1 s (by linarith) h3).low Q ⊤ ⊤ lam ext h1 rfl le_top ⟨le_top, le_rfl⟩ ⟨h4, fun a ha hk => absurd (h5 a ha) (by rw [hk]; decide)⟩ h6
  have g0 : gOf ⊤ = 0 := by simp [gOf]
  rw [g0, m0] at low
  have e0 : (FHG.Hm ⊤ 0 : EReal) = 0 := by simp [FHG.Hm]
  rw [e0, add_zero] at low
  -- size of the exponent
  have vol : Q.vol ≤ 4 * s ^ 3 := by
    have a := h1.2.2.1; norm_num [b₀] at a
    have b := (abs_le.1 a).2
    have c : Q.vol = (Q.L1 : ℝ) ^ 2 * s := by unfold Box.vol; rw [← h1.2.1, h1.2.2.2]; ring
    have d' : (Q.L1 : ℝ) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    rw [c]; nlinarith
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have P1 := hp q hq.left.left.right d μ m d1' hi
  have pv : -(4 * Cp * s ^ 3) ≤ (prm M F q μ m).p * Q.vol := by
    have := (abs_le.1 P1).1
    calc -(4 * Cp * s ^ 3) = -Cp * (4 * s ^ 3) := by ring
      _ ≤ -Cp * Q.vol := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right this v0
  have tt := hS1 s (by linarith) (prm M F q μ m) ⊤ rfl rfl
  have s3 : 1 ≤ s ^ 3 := one_le_pow₀ (by linarith)
  -- back to the kernel
  set Z := Zo (prm M F q μ m) 0 0 (Pref M F q μ s) ext Q lam with hZ
  set Z' := Zo (prm M F q μ m) 0 0 (M.pref F q μ i Fld.zero 0) ext Q lam with hZ'
  have ZZ : Z ≤ er (Real.exp (1 / 100)) * Z' := FH.T.kernelF_tail (prm M F q μ m) 0 0
    (fun x => by have := (abs_le.1 (T Q (FH.T.tX ext) [] x h1 rfl)).1; rw [phi_tX, phi_tX] at this; show PhiOnM (M.pref F q μ (Jd F q s) Fld.zero 0) Q ext [] x ≤ PhiOnM (M.pref F q μ i Fld.zero 0) Q ext [] x + 1 / 100; linarith)
    Q lam.wlo lam.whi lam.timed fun _ => 1
  have Zl : er (Real.exp (-((4 * Cp + 1) * s ^ 3))) ≤ Z := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have nt : Z ≠ ⊤ := ne_top_of_lt hlt
    have l2 : logZ Z < ((-((4 * Cp + 1) * s ^ 3) : ℝ) : EReal) := by
      unfold logZ
      by_cases h0 : Z = 0
      · rw [if_pos h0]; exact EReal.bot_lt_coe _
      · rw [if_neg h0, if_neg nt, EReal.coe_lt_coe_iff]
        rw [Real.log_lt_iff_lt_exp (ENNReal.toReal_pos h0 nt)]
        exact (ENNReal.lt_ofReal_iff_toReal_lt nt).1 hlt
    have := low.trans_lt l2
    rw [EReal.coe_lt_coe_iff] at this
    linarith
  rw [m0]
  simp only [Int.natAbs_zero, pow_zero, mul_one]
  have k := Zl.trans ZZ
  have : er (Real.exp (-(1 / 100))) * er (Real.exp (-((4 * Cp + 1) * s ^ 3))) ≤ Z' := by
    calc _ ≤ er (Real.exp (-(1 / 100))) * (er (Real.exp (1 / 100)) * Z') := mul_le_mul_left' k _
      _ = Z' := by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine le_trans ?_ this
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : 0 ≤ Cp * s ^ 3 := by positivity
  rw [hCl]; nlinarith


theorem cleared_b10 {r : FH.RankRule} (p : M.Ok) (k : FH.RiskF.Tools r)
    (hp : Pbd M) (h10 : C10zS (FH.T.pull r) M) (hc : C11preS (FH.T.pull r) M) :
    B10T (FH.T.pull r) M := by
  obtain ⟨C,_,H⟩ := cleared_lc0 p k hp h10 hc
  intro F hF hτ s₀
  obtain ⟨t,w⟩ := H F hF hτ s₀
  refine ⟨t,fun q hq μ m d i d1 hi hs y b _ Q lam ext h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  exact (w q hq μ m d i d1 hi hs y b Q lam ext h₁ h₂ h₃ h₄ h₅ h₆).1

#print axioms cleared_lc0
#print axioms cleared_b10
end FHGR.U.W
end

/-
The exact two stage obligations with the prescribed rank and concrete prefix.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

open FH.HI FH.PA FH.R6 FH.P
theorem canonical : Tools (FH.W.rkF (FH.K.rkK FH.b₀)) :=
  ⟨FH.W.rankOk_of (FH.K.rkK_ok _),local_of (FH.K.rkK_loc _),FH.K.measOk_of (FH.K.rkK_M _)⟩

theorem both [FHGR.U.Item3] {Cf : ℝ → ℝ} {D : Local} (hD : D.Good)
    {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1)
    (hp : FHGR.Pbd (modelP D (prefB D b cst)))
    (hc : C10T (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)))
    (hs : PrefS (modelP D (prefB D b cst))) :
    B10T (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) ∧
    ClearS (pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) := by
  have z := c10z_of hc
  have p := modelP_Ok hD (prefB D b cst)
  exact ⟨cleared_b10 p canonical hp z (c11_of z hs),positive_stage p canonical z (shapes hD h1)⟩
#print axioms canonical
#print axioms both
end FH.RiskC
end
