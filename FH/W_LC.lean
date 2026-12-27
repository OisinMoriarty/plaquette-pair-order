/-
FH.W_LC: (LC) at rate 0. "At `g = 0`, (C12) is Theorem B.10(2), and (C13) follows from Lemma F.1" (C.5). The second half is PROVED here: Lemma F.1 at the sides
`[R_i, 2R_i]` is part of the local inputs (`Inp`, for the prefix of the side itself), and the change from the prefix of the side `s` to `Φ^{[i]}` costs `1/100` by (C17),
by induction on the stage. What is left is `B10T`: Theorem B.10(2). No axioms, no `sorry`.
-/
import FH.W_G8
import FH.T_Transl
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
open FH hiding RankRule MPot Marks PotOkM er Hm ExtM PhiOnM
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- RESULT: Theorem B.10(2) (B19) at `g = 0` for the potential `Φ^{[i]}`, records without crossing edge and cap, marks and flags at depth `≥ s/6`. Its hypotheses (F) and (T)
are assertion F and Theorem D.4 at sides `≤ 2R_i`: both are in `Inp` -/
def B10T (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℝ) (i : ℕ), 1 ≤ d →
  InI M F q d μ → Sub M q.ε μ m → i < Jd F q d → Inp rk M F q s₀ μ m (2 * Rj F q i) → PotOkM q.ε₀ (M.pref F q μ i Fld.zero 0) → LCa rk M F q μ m i 0 (q.Λ + 1) 1

/-- `T_s(H) = o(s³)`, uniformly in `H` -/
theorem amp_small (hF : F.Ok) (C : ℝ) : ∃ S : ℝ, ∀ s, S ≤ s → ∀ (P : Params) (H : ℝ≥0∞), P.γ = F.X.P₀.γ → P.θ₁ = F.X.P₀.θ₁ → C * TT P H s ≤ s ^ 3 := by
  have t0 : 0 < F.X.P₀.θ₁ := by linarith [hF.x.g11.1, hF.x.g11.2.2.2.2.1]
  have g0 := hF.gpos
  have a := (tendsto_rpow_neg_atTop g0).eventually_le_const (show (0 : ℝ) < (|C| + 1)⁻¹ by positivity)
  have b := (tendsto_rpow_neg_atTop t0).eventually_le_const (show (0 : ℝ) < (|C| + 1)⁻¹ by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (a.and (b.and (eventually_gt_atTop 0)))
  refine ⟨S, fun s hs P H h1 h2 => ?_⟩
  obtain ⟨a, b, s0⟩ := hS s hs
  have k0 : 0 < (|C| + 1)⁻¹ := by positivity
  have k1 : (|C| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
  have up : amp P H s ≤ (|C| + 1)⁻¹ := by
    unfold amp; rw [h1, h2]; exact max_le a ((min_le_left _ _).trans b)
  have lo : 0 ≤ amp P H s := (Real.rpow_nonneg s0.le _).trans (le_max_left _ _)
  have sq : amp P H s ^ 2 ≤ (|C| + 1)⁻¹ := by nlinarith
  have : |C| * amp P H s ^ 2 ≤ 1 := by
    calc |C| * amp P H s ^ 2 ≤ (|C| + 1) * (|C| + 1)⁻¹ := mul_le_mul (by linarith) sq (sq_nonneg _) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  unfold TT
  calc C * (amp P H s ^ 2 * s ^ 3) ≤ |C| * (amp P H s ^ 2 * s ^ 3) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = (|C| * amp P H s ^ 2) * s ^ 3 := by ring
    _ ≤ 1 * s ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

theorem phi_tX (Φ : MPot) (Q : Box) (ext : ExtM) (m : Marks) (x : History) : FH.PhiOnM Φ Q (FH.T.tX ext) m x = PhiOnM Φ Q ext m x := by cases ext <;> rfl

/-- change of the prefix between the stages `j0` and `j0 + n` on cubes of side `s` -/
theorem stages_tail {C17c S0 s e : ℝ} {μ : ℝ} {j0 : ℕ} (hF : F.Ok) (R0 : 0 < q.R₀)
    (hS : ∀ s, S0 ≤ s → ∀ r, Real.log (2 + s) ^ F.M ≤ r → ∀ n : ℕ, (∑ k ∈ Finset.range n, |C17c| * (r * F.rh ^ k) ^ (15 : ℝ) * Real.exp (-((r * F.rh ^ k) ^ F.νt))) * (3 * (s + 128) ^ 3) ≤ 1 / 100)
    (n : ℕ) (h10 : ∀ i < j0 + n, C17 M F q C17c μ i Fld.zero 0) (pot : ∀ J ≤ j0 + n, PotOkM e (M.pref F q μ J Fld.zero 0)) (sS : S0 ≤ s) (s1 : 1 ≤ s) (hr : Real.log (2 + s) ^ F.M ≤ Rj F q j0) :
    FH.T.TailLe (M.pref F q μ (j0 + n) Fld.zero 0) (M.pref F q μ j0 Fld.zero 0) s (1 / 100) := by
  have Re : ∀ k, Rj F q (j0 + k) = Rj F q j0 * F.rh ^ k := fun k => by unfold Rj; rw [pow_add]; ring
  have rj := Rj_pos hF R0 j0
  have rh := lt_trans one_pos hF.s.2.1
  have step : ∀ k ≤ n, FH.T.TailLe (M.pref F q μ (j0 + k) Fld.zero 0) (M.pref F q μ j0 Fld.zero 0) s
      ((∑ i ∈ Finset.range k, |C17c| * (Rj F q j0 * F.rh ^ i) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ i) ^ F.νt))) * (3 * (s + 128) ^ 3)) := by
    intro k
    induction k with
    | zero => intro _; simpa using FH.T.TailLe.refl _ s
    | succ k ih =>
      intro hk
      obtain ⟨β, b1, b2⟩ := h10 (j0 + k) (by omega)
      have T := tail_of_inc (B := |C17c| * (Rj F q j0 * F.rh ^ k) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ k) ^ F.νt)))
        (pot (j0 + k) (by omega)) (pot (j0 + k + 1) (by omega)) b1 (by positivity)
        (fun z S h => (b2 z S h).trans (by rw [Re k]; gcongr; exact le_abs_self _)) s1
      rw [Finset.sum_range_succ, add_mul, add_comm (Finset.sum _ _ * _)]
      exact T.trans (ih (by omega))
  exact FH.T.TailLe.mono (step n le_rfl) (hS s sS _ hr n)

/-- **(LC) at rate 0 from Theorem B.10(2)**: the half (C13) is proved -/
theorem lc0_of (hb : B10T rk M) (hp : Pbd M) (h10 : C10zS rk M) (hc : C11preS rk M) : LC0S rk M := by
  obtain ⟨Cp, hCp, hp⟩ := hp
  set Cl : ℝ := 8 * Cp + 2 with hCl
  have Cl0 : 0 < Cl := by positivity
  refine ⟨Cl, Cl0, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t1, hb⟩ := hb F hF hτ s₀
  obtain ⟨t2, hp⟩ := hp F hF.ok hτ
  obtain ⟨C17c, t3, h10⟩ := h10 Cl Cl0 F hF hτ
  obtain ⟨t4, hc⟩ := hc Cl Cl0 F hF hτ
  obtain ⟨d1, hd⟩ := log_small F.M
  obtain ⟨S1, hS1⟩ := amp_small hF.ok F.X.Cadm
  obtain ⟨S0, -, hS⟩ := stage_sum (C := C17c) (ν := F.νt) (ρ := F.rh) (a := F.M) hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ⟨0, fun Df _ _ _ => max (max (3 / 2 * Df) 128) (max d1 (max S0 S1)), 1, one_pos⟩, fun q hq μ m d i => ?_⟩
  have r := hq.right.R.2
  simp only [max_le_iff] at r
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := r
  have R0 := R0_pos hq
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro d1' hi hs hid hin
  have ri := Rj_ge hF.ok R0.le i
  have mono : ∀ k ≤ i, Rj F q k ≤ Rj F q i := fun k hk => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF.s.2.1.le hk) R0.le
  have lc : ∀ k < i, LC rk M F q μ m k 0 (q.Λ + 1) 1 Cl := fun k hk => ih k hk d1' hi hs (hk.trans hid) (hin.mono (by linarith [mono k hk.le]))
  have pot : ∀ J ≤ i, PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0) := fun J hJ =>
    hc q hq.left.right.right μ m d J d1' hi hs (hJ.trans hid.le) fun k hk => lc k (hk.trans_le hJ)
  have c17 : ∀ k < i, C17 M F q C17c μ k Fld.zero 0 := fun k hk =>
    h10 q hq.left.right.left μ m d k 0 d1' hi hs le_rfl zero_le_one fun k' hk' => lc k' (hk'.trans_lt hk)
  have first := hb q hq.left.left.left μ m d i d1' hi hs hid hin (pot i le_rfl)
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

#print axioms lc0_of
end FHGR.U.W
