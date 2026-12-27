/-
The final reference increment also needs LC at i = Jd d when D is just above d. RCB_All uses only the non-strict inequality in its zero-rate induction, so the proof works verbatim with that strengthened endpoint.
-/
import FH.RCB_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
open FH hiding RankRule MPot Marks PotOkM er Hm ExtM PhiOnM
variable [Item3] {M : Model}
def RefInclusive (rk : RankRule) (M : Model) : Prop := ∃ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℝ) (i : ℕ), 1 ≤ d →
  InI M F q d μ → Sub M q.ε μ m → i ≤ Jd F q d → Inp rk M F q s₀ μ m (2 * Rj F q i) → LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow

set_option maxHeartbeats 1000000 in
theorem ref_inclusive {r : FH.RankRule} (p : M.Ok) (k0 : FH.RiskF.Tools r) (hp : Pbd M) (h10 : C10zS (FH.T.pull r) M) (hc : C11preS (FH.T.pull r) M) : RefInclusive (FH.T.pull r) M := by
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
  have lc : ∀ k < i, LC (FH.T.pull r) M F q μ m k 0 (q.Λ + 1) 1 Cl := fun k hk => ih k hk d1' hi hs (hk.le.trans hid) (hin.mono (by linarith [mono k hk.le]))
  have pot : ∀ J ≤ i, PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0) := fun J hJ =>
    hc q hq.left.right.right μ m d J d1' hi hs (hJ.trans hid) fun k hk => lc k (hk.trans_le hJ)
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



#print axioms ref_inclusive
end FHGR.U.W
