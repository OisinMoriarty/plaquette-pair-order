/-
FH.U_G18: the derivations of FH.GR_Grid, FH.GR_18a, FH.GR_18 for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_G17
import FH.GR_18
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- NAMED. Lemma B.7(2) for unmarked kernels: seam area at most `(n₁+n₂+n₃)D²`. A fixed exterior history meets only terms at `∂Q`, area `≤ 6D²`. -/
def CutN (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∃ Cc > 0, ∀ q : Par, q.Ok F t → ∀ μ m (D z0 : ℝ) (b : Fin 3 → ℝ) (Q : Box)
  (lam : Record) (ext : ExtM) (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), 1 ≤ D → InI M F q D μ → PotOkM q.ε₀ (Pref M F q μ D) → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 →
  WallOk Q lam ext → (Q.L1 : ℝ) ≤ D → (Q.L2 : ℝ) ≤ D → Q.len ≤ D → Div Q.L1 Q.L2 Q.len n a1 a2 a3 →
  Zu M F q μ m D z0 b ext Q lam (fun _ => 1) ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * D ^ 2)) * ∏ i ∈ grid n, So M F q μ m D z0 b (gbox Q a1 a2 a3 i)
/-- NAMED. Opening a torus of side and period `d ∈ [fR, R]` (Lemma B.7(2)) and passing from the prefix at `d` to the one at `R` (Theorem C.12(d), tails);
the periodic integral is positive and finite. -/
def CutT (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cc > 0, ∀ f > 0, ∃ R0, ∀ q : Par, ∀ μ m (R : ℝ) (d : ℕ)
  (b : Fin 3 → ℝ), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → Even d → f * R ≤ d → (d : ℝ) ≤ R →
  Zp M F q μ m d d b ≠ 0 ∧ Zp M F q μ m d d b ≠ ⊤ ∧ ∀ (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), Div d d d n a1 a2 a3 →
  Zp M F q μ m d d b ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * R ^ 2)) * ∏ i ∈ grid n, So M F q μ m R 0 b (gbox (tbox d d) a1 a2 a3 i)
/-- NAMED. Lemma F.4 for one box with constant field, unmarked, pins at price `∞` or at least `R^{κ₁}`, sides in `[w₁, R]`; prefix at `R`. -/
def F4u (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∃ C4 > 0, ∃ R0, ∀ q : Par, ∀ μ m (R w1 z0 : ℝ)
  (b : Fin 3 → ℝ) (B : Box) (lam : Record), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ Real.exp (-(R ^ F.X.κ₁)) →
  1 ≤ w1 → w1 ≤ B.L1 → w1 ≤ B.L2 → w1 ≤ B.len → (B.L1 : ℝ) ≤ R → (B.L2 : ℝ) ≤ R → B.len ≤ R → Unrestr B lam →
  upper (Zu M F q μ m R z0 b .open_ B lam fun _ => 1) ((prm M F q μ m).p * B.vol + C3 * sq3 b * B.vol + C4 * (B.vol * w1 ^ (-1 + F.σ)))
/-- NAMED. The same for the periodic pressure, along a ray. -/
def CvxT (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (z : Fin 3 → ℝ), 1 ≤ d →
  PotOkM q.ε₀ (Pref M F q μ d) → ConvexOn ℝ Set.univ fun s : ℝ => Pp M F q μ m d d fun i => s * z i
variable {Q : Box} {n c : ℕ × ℕ × ℕ} {a1 a2 : ℕ → ℕ} {a3 : ℕ → ℝ}
theorem SPrAll.mono {t : Thr} {s₀ D D' : ℝ} (hF : Adm3 F) (h : SPrAll rk M F q t s₀ D) (hD : D' ≤ D) : SPrAll rk M F q t s₀ D' :=
  ⟨h.1, fun s μ m a b => h.2.1 s μ m a (b.trans (mul_le_mul_of_nonneg_left hD (by
    have := hF.x.gap.2.trans (min_le_right _ _); linarith))), h.2.2⟩
section seq
variable {c : ℕ → Mem} {t : Thr} {h : HC} {e2s s₀ : ℝ}
theorem evR (hc : SeqG rk M F t h e2s s₀ c) {P : ℝ → Prop} (hP : ∀ᶠ R in atTop, P R) : ∀ᶠ n in atTop, P (c n).R := hc.top.eventually hP
/-- from a real limit of `rat` to a bound of `supL` -/
theorem lim_supL (hc : SeqG rk M F t h e2s s₀ c) {j : ℕ} {z : Fin 3 → ℝ} {l : ℝ} (hl : Tendsto (fun n => rat M F (c n) j z) atTop (𝓝 (l : EReal))) {et : ℝ} (he : 0 < et) :
    ∀ᶠ n in atTop, supL M F (c n).q (c n).μ (c n).m (c n).R (DN j (c n).R) (fun i => (c n).a F * z i) ≤
      (((l + et) * ((c n).a F ^ 2 * (DN j (c n).R : ℝ) ^ 3) : ℝ) : EReal) := by
  filter_upwards [hl.eventually (ge_mem_nhds (EReal.coe_lt_coe_iff.2 (show l < l + et by linarith))), evR hc (eventually_gt_atTop 0), evR hc (DN_pos j)] with n h1 h2 h3
  exact (rat_le h2 h3).1 h1
end seq
/-- `q_j ≤ C₃|z|²`, before the limit -/
theorem up18 (hF : Adm3 F) {t : Thr} {s₀ C3 C4 R0 : ℝ} (hC4 : 0 < C4)
    (f4 : ∀ q : Par, ∀ μ m (R w1 z0 : ℝ) (b : Fin 3 → ℝ) (B : Box) (lam : Record), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → 0 ≤ z0 →
      z0 ≤ Real.exp (-(R ^ F.X.κ₁)) → 1 ≤ w1 → w1 ≤ B.L1 → w1 ≤ B.L2 → w1 ≤ B.len → (B.L1 : ℝ) ≤ R → (B.L2 : ℝ) ≤ R → B.len ≤ R → Unrestr B lam →
      upper (Zu M F q μ m R z0 b .open_ B lam fun _ => 1) ((prm M F q μ m).p * B.vol + C3 * sq3 b * B.vol + C4 * (B.vol * w1 ^ (-1 + F.σ))))
    {h : HC} {e2s : ℝ} {c : ℕ → Mem} (hc : SeqG rk M F t h e2s s₀ c) (j : ℕ) (z : Fin 3 → ℝ) {et : ℝ} (he : 0 < et) :
    ∀ᶠ n in atTop, rat M F (c n) j z ≤ ((C3 * sq3 z + et : ℝ) : EReal) := by
  have s0 := (exps hF.ok).1
  filter_upwards [evR hc (dom hF.ok j C4 he), evR hc (DN_pos j), evR hc (small hF.ok z), evR hc (eventually_ge_atTop (max R0 1))] with n h1 h2 h3 h4
  have R1 : 1 ≤ (c n).R := (le_max_right _ _).trans h4
  have Rp : 0 < (c n).R := by linarith
  have D1 : (1 : ℝ) ≤ DN j (c n).R := by exact_mod_cast h2
  have DR := DN_leR Rp.le j
  refine (rat_le Rp h2).2 (supL_le.2 fun Q lam a1 a2 a3 a4 => ?_)
  have a5 : (Q.L2 : ℝ) = DN j (c n).R := by rw [← a1.2.1]; exact a3
  have a6 : Q.len = DN j (c n).R := by rw [a1.2.2.2, a2]
  refine upper.mono (f4 _ _ _ _ (DN j (c n).R) 0 _ Q lam ((le_max_left _ _).trans h4) (hc.pri n) (hc.slope n).1 (hc.slope n).2 h3 le_rfl (Real.exp_pos _).le D1 a3.ge a5.ge a6.ge
    (a3.le.trans DR) (a5.le.trans DR) (a6.le.trans DR) a4) ?_
  rw [Q_vol a1 a2 a3, sq3_smul]
  have e : (DN j (c n).R : ℝ) ^ 3 * (DN j (c n).R : ℝ) ^ (-1 + F.σ) = (DN j (c n).R : ℝ) ^ (2 + F.σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
  have m : C4 * (DN j (c n).R : ℝ) ^ (2 + F.σ) ≤ C4 * (c n).R ^ (2 + F.σ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) DR (by linarith)) hC4.le
  rw [e]
  have := m.trans h1
  have a : (c n).a F = (c n).R ^ (-F.γ) := rfl
  rw [← a] at this
  nlinarith
set_option maxHeartbeats 1000000 in
/-- `q_j ≥ c_per|z|²` (D.16(i)), before the limit -/
theorem low18 (hF : Adm3 F) (hM : M.Ok) (hτ : F.X.P₀.τ = M.τ) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (cut : CutT rk M) (cv : CvxT M) (c11 : C11D rk M) (s₀ : ℝ) :
    ∃ t : Thr, ∀ t' : Thr, ∀ c, SeqG rk M F (t.sup t') h e2s s₀ c → ∀ j ≥ 1, ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ((cper * sq3 z - et : ℝ) : EReal) ≤ rat M F (c n) j z := by
  obtain ⟨CK, -, t1, g28⟩ := g28 F hF hτ s₀
  obtain ⟨t2, Cc, hCc, cut⟩ := cut F hF hτ s₀
  obtain ⟨t3, cv⟩ := cv F hF hτ
  obtain ⟨t4, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨(t1.sup t2).sup (t3.sup t4), fun t' c hc j hj z et het => ?_⟩
  obtain ⟨R0, cut⟩ := cut (1 / 2 ^ (j + 1)) (by positivity)
  have γ0 := hF.gpos
  set a0 : ℝ := (2 ^ j : ℝ)⁻¹ ^ F.γ with ha0
  have a00 : 0 < a0 := by positivity
  obtain ⟨dl, gl⟩ := g28 a0 a00 z (et / 8) (by positivity)
  obtain ⟨d1, g1⟩ := g28 a0 a00 (fun i => 0 * z i) 1 one_pos
  obtain ⟨d2, g2⟩ := g28 a0 a00 (fun i => 2 * z i) 1 one_pos
  obtain ⟨d9, h9⟩ := hyp9v (rk := rk) (t := ((t1.sup t2).sup (t3.sup t4)).sup t') (s₀ := s₀) hF hM CK
  -- facts at large `n`
  have DT : ∀ K : ℝ, ∀ᶠ R : ℝ in atTop, K ≤ DN j R := fun K => by
    filter_upwards [DN_low j, eventually_ge_atTop (K * 2 ^ (j + 1))] with R h1 h2
    exact le_trans (by rw [le_div_iff₀ (by positivity)]; exact h2) h1
  have base : ∀ᶠ n in atTop, 1 ≤ (c n).R ∧ R0 ≤ (c n).R ∧ (max (max dl d1) (max d2 4) : ℝ) ≤ DN j (c n).R ∧ (max d9 dc : ℝ) ≤ DN j (c n).R ∧
      (c n).R / 2 ^ (j + 1) ≤ DN j (c n).R ∧ Hyp14 M F (c n).q h e2s (c n).L₁ (c n).μ (DN j (c n).R) (DN j (c n).R) := by
    have hh := hc.h14 (1 / 2 ^ (j + 1)) (by positivity) (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega))
    filter_upwards [hh, evR hc (eventually_ge_atTop 1), evR hc (eventually_ge_atTop R0), evR hc (DT (max (max dl d1) (max d2 4))), evR hc (DT (max d9 dc)), evR hc (DN_low j)] with n a1 a2 a3 a4 a5 a6
    refine ⟨a2, a3, a4, a5, a6, a1 _ _ ⟨DN_even _ _, DN_even _ _, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hF.cp⟩ (by rw [one_div, inv_mul_eq_div]; exact a6) ?_⟩
    have := DN_half (show 0 ≤ (c n).R by linarith) hj
    have := hF.x.gap.2.trans (min_le_right _ _)
    nlinarith
  -- bundle of facts for one `n`
  have pack : ∀ᶠ n in atTop, ∀ A : ℝ, A = a0 * (DN j (c n).R : ℝ) ^ (-F.γ) → 0 < A ∧
      (cper * sq3 z - et / 8 ≤ (A ^ 2)⁻¹ * (Pp M F (c n).q (c n).μ (c n).m (DN j (c n).R) (DN j (c n).R) (fun i => A * z i) - (prm M F (c n).q (c n).μ (c n).m).p)) ∧
      ((A ^ 2)⁻¹ * (Pp M F (c n).q (c n).μ (c n).m (DN j (c n).R) (DN j (c n).R) (fun i => 0 * (A * z i)) - (prm M F (c n).q (c n).μ (c n).m).p) ≤ 4 * Cper * sq3 z + 1) ∧
      ((A ^ 2)⁻¹ * (Pp M F (c n).q (c n).μ (c n).m (DN j (c n).R) (DN j (c n).R) (fun i => 2 * (A * z i)) - (prm M F (c n).q (c n).μ (c n).m).p) ≤ 4 * Cper * sq3 z + 1) ∧
      ConvexOn ℝ Set.univ (fun s : ℝ => Pp M F (c n).q (c n).μ (c n).m (DN j (c n).R) (DN j (c n).R) fun i => s * (A * z i)) := by
    filter_upwards [base] with n hb A hA
    obtain ⟨R1, -, b1, b2, b3, g7, ⟨Rn, hRn⟩, hE⟩ := hb
    simp only [max_le_iff] at b1 b2
    obtain ⟨⟨b11, b12⟩, b13, b14⟩ := b1
    have Rp : 0 < (c n).R := by linarith
    have DR := DN_leR Rp.le j
    have pr := hc.pri n
    have dp : (0 : ℝ) < DN j (c n).R := by linarith
    have in' := InI.mono hF hM pr.1.e0.1 dp DR (hc.slope n).1
    have tor : TorOk F (DN j (c n).R) (DN j (c n).R) := ⟨DN_even _ _, DN_even _ _, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hF.cp⟩
    have H9 := h9 _ pr.1 _ pr _ _ b2.1 DR tor _ _ in' (hc.slope n).2
    have S : Set14 rk M F (c n).q h s₀ CK (c n).L₁ (c n).μ (c n).m (DN j (c n).R) (DN j (c n).R) Rn := ⟨by exact_mod_cast b14, g7, H9, hRn⟩
    have q1 := pr.left.left.left.1
    have A0 : 0 < A := by rw [hA]; positivity
    refine ⟨A0, ?_, ?_, ?_, ?_⟩
    · have := (gl _ q1 _ _ _ _ _ _ (by exact_mod_cast b11) S hE).1; rwa [← hA] at this
    · have := (g1 _ q1 _ _ _ _ _ _ (by exact_mod_cast b12) S hE).2; rw [← hA] at this
      have e : (fun i => A * (0 * z i)) = fun i => 0 * (A * z i) := by funext i; ring
      rw [e, sq3_smul] at this
      have := mul_nonneg hCp.le (sq3_nn z)
      refine le_trans ‹_› ?_; nlinarith
    · have := (g2 _ q1 _ _ _ _ _ _ (by exact_mod_cast b13) S hE).2; rw [← hA] at this
      have e : (fun i => A * (2 * z i)) = fun i => 2 * (A * z i) := by funext i; ring
      rw [e, sq3_smul] at this
      refine this.trans (le_of_eq (by ring))
    · exact cv _ pr.left.right.left.1 _ _ _ (fun i => A * z i) (by exact_mod_cast (show (1 : ℝ) ≤ DN j (c n).R by linarith))
        (c11 _ _ b2.2 (pr.left.right.right.mono hF DR) _ _ in' (hc.slope n).2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 pack
  set d : ℕ → ℕ := fun n => DN j (c n).R with hd
  set A : ℕ → ℝ := fun n => a0 * (d n : ℝ) ^ (-F.γ) with hA
  set f : ℕ → ℝ → ℝ := fun n s => (A (n + N) ^ 2)⁻¹ * (Pp M F (c (n + N)).q (c (n + N)).μ (c (n + N)).m (d (n + N)) (d (n + N)) (fun i => s * (A (n + N) * z i)) -
    (prm M F (c (n + N)).q (c (n + N)).μ (c (n + N)).m).p) with hf
  have T1 : Tendsto (fun n => (c n).a F / A n) atTop (𝓝 1) := by
    have r : Tendsto (fun R : ℝ => (DN j R : ℝ) / R * 2 ^ j) atTop (𝓝 1) := by
      have l : Tendsto (fun R : ℝ => 1 - 256 * 2 ^ j / R) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at l
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with R hR
        have := DN_ge (R := R) j
        have e : 1 - 256 * 2 ^ j / R = (R / 2 ^ j - 256) / R * 2 ^ j := by field_simp
        rw [e]; gcongr
      · filter_upwards [eventually_gt_atTop 0] with R hR
        have := DN_le hR.le j
        calc (DN j R : ℝ) / R * 2 ^ j ≤ R / 2 ^ j / R * 2 ^ j := by gcongr
          _ = 1 := by field_simp
    have r2 := ((r.rpow_const (p := F.γ) (Or.inl one_ne_zero)).comp hc.top)
    rw [Real.one_rpow] at r2
    refine r2.congr' ?_
    filter_upwards [evR hc (eventually_gt_atTop 0), evR hc (DN_pos j)] with n h1 h2
    have h2' : (0 : ℝ) < d n := by exact_mod_cast h2
    simp only [Function.comp, hA, ha0, Mem.a]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow h2'.le h1.le, Real.inv_rpow (by positivity), Real.rpow_neg h1.le, Real.rpow_neg h2'.le]
    field_simp
  have cvx : ∀ n, ConvexOn ℝ Set.univ (f n) := fun n => by
    obtain ⟨p1, -, -, -, p5⟩ := hN (n + N) (Nat.le_add_left _ _) _ rfl
    have := (ConvexOn.sub p5 (concaveOn_const (prm M F (c (n + N)).q (c (n + N)).μ (c (n + N)).m).p convex_univ)).smul (show 0 ≤ (A (n + N) ^ 2)⁻¹ by positivity)
    exact this
  have ray := Fin.ray cvx (l := cper * sq3 z - et / 8) (L := 4 * Cper * sq3 z + 1)
    (fun e he => Eventually.of_forall fun n => by
      have := (hN (n + N) (Nat.le_add_left _ _) _ rfl).2.1
      simp only [hf, one_mul]; exact le_trans (by linarith) this)
    (Eventually.of_forall fun n => (hN (n + N) (Nat.le_add_left _ _) _ rfl).2.2.1)
    (Eventually.of_forall fun n => (hN (n + N) (Nat.le_add_left _ _) _ rfl).2.2.2.1)
    ((tendsto_add_atTop_iff_nat N).2 T1) (et / 8) (by positivity)
  have ray' : ∀ᶠ n in atTop, cper * sq3 z - et / 4 ≤ (A n ^ 2)⁻¹ * (Pp M F (c n).q (c n).μ (c n).m (d n) (d n) (fun i => (c n).a F * z i) - (prm M F (c n).q (c n).μ (c n).m).p) := by
    refine (eventually_atTop.2 ?_)
    obtain ⟨N', h'⟩ := eventually_atTop.1 ray
    refine ⟨N' + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
    have a := h' k (by omega)
    have A0 := (hN (k + N) (Nat.le_add_left _ _) _ rfl).1
    simp only [hf] at a
    have e : (fun i => (c (k + N)).a F / A (k + N) * (A (k + N) * z i)) = fun i => (c (k + N)).a F * z i := by
      funext i; rw [← mul_assoc, div_mul_cancel₀ _ A0.ne']
    rw [e] at a; linarith
  have half : ∀ᶠ n in atTop, ((c n).a F / A n) ^ 2 ≤ 2 ∧ 1 / 2 ≤ ((c n).a F / A n) ^ 2 := by
    have := T1.pow 2; rw [one_pow] at this
    exact (this.eventually (ge_mem_nhds (by norm_num))).and (this.eventually (le_mem_nhds (by norm_num)))
  filter_upwards [base, ray', eventually_ge_atTop N, evR hc (small hF.ok z), evR hc (dom hF.ok j (9 * Cc) (b := et / 8) (by positivity)), evR hc (DN_pos j), half,
    evR hc (eventually_gt_atTop 0)] with n hb r1 hn b1 dm Dp hf2 Rp
  obtain ⟨R1, R0', -, -, b3, -⟩ := hb
  have DR := DN_leR Rp.le j
  have A0 : 0 < A n := (hN n hn _ rfl).1
  have a0' : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  have Dp' : (0 : ℝ) < d n := by exact_mod_cast Dp
  -- `A ≥ a` because `D_j ≤ 2^{-j}R`
  have Aa : (c n).a F ≤ A n := by
    have e : A n = ((2 ^ j : ℝ) * d n) ^ (-F.γ) := by
      simp only [hA, ha0]; rw [Real.mul_rpow (by positivity) Dp'.le, Real.inv_rpow (by positivity), Real.rpow_neg (show (0 : ℝ) ≤ 2 ^ j by positivity)]
    rw [e]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := DN_le Rp.le j; rw [le_div_iff₀ (by positivity)] at this; linarith
  refine le_of_not_gt fun hlt => ?_
  have s1 := (rat_le Rp Dp).1 hlt.le
  have cu := (cut (c n).q (c n).μ (c n).m (c n).R (d n) (fun i => (c n).a F * z i) R0' (hc.pri n).left.left.right (hc.slope n).1 (hc.slope n).2 b1 (DN_even _ _)
    (by rw [one_div, inv_mul_eq_div]; exact b3) DR)
  obtain ⟨z0, zt, cu⟩ := cu
  have D1 : (1 : ℝ) ≤ d n := by exact_mod_cast Dp
  have dv : Div (d n) (d n) (d n) (1, 1, 1) (fun _ => d n) (fun _ => d n) (fun _ => (d n : ℝ)) :=
    ⟨by simp, by simp, by simp, by simp, fun _ _ => Dp, fun _ _ => Dp, fun _ _ => D1⟩
  have cu := cu _ _ _ _ dv
  have g1 : grid (1, 1, 1) = {(0, 0, 0)} := rfl
  have m0 : ((0, 0, 0) : ℕ × ℕ × ℕ) ∈ grid (1, 1, 1) := by simp [grid]
  obtain ⟨k1, k2, k3⟩ := gbox_cube (Q := tbox (d n) (d n)) dv (DN_dvd _ _) m0 rfl rfl rfl
  rw [g1, Finset.prod_singleton] at cu
  have cu := cu.trans (mul_le_mul_left' (So_cube s1 k1 k2 k3) _)
  rw [er_exp_add] at cu
  have lg := log_le z0 zt cu
  have tv : tvol (d n) (d n) = (d n : ℝ) ^ 3 := by unfold tvol; ring
  have ep : Real.log (Zp M F (c n).q (c n).μ (c n).m (d n) (d n) fun i => (c n).a F * z i).toReal =
      (d n : ℝ) ^ 3 * Pp M F (c n).q (c n).μ (c n).m (d n) (d n) fun i => (c n).a F * z i := by unfold Pp; rw [tv]; field_simp
  rw [ep] at lg
  set PP := Pp M F (c n).q (c n).μ (c n).m (d n) (d n) fun i => (c n).a F * z i
  set p := (prm M F (c n).q (c n).μ (c n).m).p
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at r1
  have a2 : (c n).a F ^ 2 ≤ A n ^ 2 := pow_le_pow_left₀ a0'.le Aa 2
  have hsq := sq_le_rpow R1 (exps hF.ok).1.le
  have D3 : 0 < (d n : ℝ) ^ 3 := by positivity
  have dm' : 9 * Cc * (c n).R ^ 2 ≤ et / 8 * ((c n).a F ^ 2 * (d n : ℝ) ^ 3) := (mul_le_mul_of_nonneg_left hsq (by positivity)).trans dm
  -- lower bound of `P - p` at amplitude `a`
  have A2 : A n ^ 2 ≤ 2 * (c n).a F ^ 2 := by
    have := hf2.2; rw [div_pow, le_div_iff₀ (by positivity)] at this; linarith
  have lb : (c n).a F ^ 2 * (cper * sq3 z - et / 2) ≤ PP - p := by
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg hcp.le (sq3_nn z))
    have := mul_le_mul_of_nonneg_left A2 (show 0 ≤ et / 4 by positivity)
    nlinarith
  have lb3 := mul_le_mul_of_nonneg_left lb D3.le
  have a3 : 0 < (c n).a F ^ 2 * (d n : ℝ) ^ 3 := by positivity
  have R2 : 0 ≤ Cc * (c n).R ^ 2 := by positivity
  push_cast at lg
  have e1 : (d n : ℝ) ^ 3 * ((c n).a F ^ 2 * (cper * sq3 z - et / 2)) = (cper * sq3 z - et) * ((c n).a F ^ 2 * (d n : ℝ) ^ 3) + et / 2 * ((c n).a F ^ 2 * (d n : ℝ) ^ 3) := by ring
  have e2 : (d n : ℝ) ^ 3 * (PP - p) = (d n : ℝ) ^ 3 * PP - p * (d n : ℝ) ^ 3 := by ring
  have e3 : Cc * (1 + 1 + 1) * (c n).R ^ 2 = 3 * (Cc * (c n).R ^ 2) := by ring
  have e4 : 9 * Cc * (c n).R ^ 2 = 9 * (Cc * (c n).R ^ 2) := by ring
  have pos : 0 < et * ((c n).a F ^ 2 * (d n : ℝ) ^ 3) := by positivity
  rw [e1, e2] at lb3; rw [e3] at lg; rw [e4] at dm'
  linarith

end FHGR.U
#print axioms FHGR.U.evR
#print axioms FHGR.U.lim_supL
#print axioms FHGR.U.up18
#print axioms FHGR.U.low18
