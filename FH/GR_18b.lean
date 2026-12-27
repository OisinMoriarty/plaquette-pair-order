/-
FH.GR_18b: monotonicity `q_j ≤ q_{j+1}`, convexity, the subsequence, and **Lemma G.18** in full from G.14, F.4, B.7(2), C.11, Hölder.
No axioms, no `sorry`.
-/
import FH.GR_18
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- conclusion of `F4u` for fixed constants -/
def F4c (rk : RankRule) (M : Model) (F : Fix3) (t : Thr) (s₀ C3 C4 R0 : ℝ) : Prop :=
  ∀ q : Par, ∀ μ m (R w1 z0 : ℝ) (b : Fin 3 → ℝ) (B : Box) (lam : Record), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → 0 ≤ z0 →
    z0 ≤ Real.exp (-(R ^ F.X.κ₁)) → 1 ≤ w1 → w1 ≤ B.L1 → w1 ≤ B.L2 → w1 ≤ B.len → (B.L1 : ℝ) ≤ R → (B.L2 : ℝ) ≤ R → B.len ≤ R → Unrestr B lam →
    upper (Zu M F q μ m R z0 b .open_ B lam fun _ => 1) ((prm M F q μ m).p * B.vol + C3 * sq3 b * B.vol + C4 * (B.vol * w1 ^ (-1 + F.σ)))
/-- conclusion of `CutN` for fixed constants -/
def CutC (M : Model) (F : Fix3) (t : Thr) (Cc : ℝ) : Prop := ∀ q : Par, q.Ok F t → ∀ μ m (D z0 : ℝ) (b : Fin 3 → ℝ) (Q : Box)
  (lam : Record) (ext : ExtM) (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), 1 ≤ D → InI M F q D μ → PotOkM q.ε₀ (Pref M F q μ D) → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 →
  WallOk Q lam ext → (Q.L1 : ℝ) ≤ D → (Q.L2 : ℝ) ≤ D → Q.len ≤ D → Div Q.L1 Q.L2 Q.len n a1 a2 a3 →
  Zu M F q μ m D z0 b ext Q lam (fun _ => 1) ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * D ^ 2)) * ∏ i ∈ grid n, So M F q μ m D z0 b (gbox Q a1 a2 a3 i)

/-- F.4 for a box of a division -/
theorem F4c.So {t : Thr} {s₀ C3 C4 R0 : ℝ} (f4 : F4c rk M F t s₀ C3 C4 R0) {μ m R w1 z0 : ℝ} {b : Fin 3 → ℝ} (h1 : R0 ≤ R) (h2 : SPrAll rk M F q t s₀ R) (h3 : InI M F q R μ)
    (h4 : Sub M q.ε μ m) (h5 : n3 b ≤ 1) (h6 : 0 ≤ z0) (h7 : z0 ≤ Real.exp (-(R ^ F.X.κ₁))) (h8 : 1 ≤ w1) {Q : Box} {L1 L2 : ℕ} {L3 : ℝ} {n : ℕ × ℕ × ℕ} {a1 a2 : ℕ → ℕ} {a3 : ℕ → ℝ}
    (dv : Div L1 L2 L3 n a1 a2 a3) {i} (hi : i ∈ grid n) (g : (w1 ≤ a1 i.1 ∧ w1 ≤ a2 i.2.1 ∧ w1 ≤ a3 i.2.2) ∧ (a1 i.1 : ℝ) ≤ R ∧ (a2 i.2.1 : ℝ) ≤ R ∧ a3 i.2.2 ≤ R) :
    So M F q μ m R z0 b (gbox Q a1 a2 a3 i) ≤ er (Real.exp ((prm M F q μ m).p * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2) +
      (C3 * sq3 b + C4 * w1 ^ (-1 + F.σ)) * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2))) := by
  refine iSup₂_le fun lam hl => le_of_upper ?_
  have e := gbox_len (Q := Q) dv hi
  have := f4 q μ m R w1 z0 b (gbox Q a1 a2 a3 i) lam h1 h2 h3 h4 h5 h6 h7 h8 g.1.1 g.1.2.1 (by rw [e]; exact g.1.2.2) g.2.1 g.2.2.1 (by rw [e]; exact g.2.2.2) hl
  rw [gbox_vol dv hi] at this
  exact upper.mono this (le_of_eq (by ring))

set_option maxHeartbeats 1000000 in
/-- "Cutting a cube of side `D_j` into eight cubes of side `D_{j+1}` costs `CD_j²`, and rounding costs `CD_j²`" -/
theorem mono18 (hF : F.Ok) {t : Thr} {s₀ C3 C4 R0 Cc dc : ℝ} (hC3 : 0 < C3) (hC4 : 0 < C4) (hCc : 0 < Cc) (f4 : F4c rk M F t s₀ C3 C4 R0) (cut : CutC M F t Cc)
    (c11 : ∀ q : Par, ∀ D, dc ≤ D → SPrAll rk M F q t s₀ D → ∀ μ m, InI M F q D μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ D))
    {h : HC} {e2s : ℝ} {c : ℕ → Mem} (hc : SeqG rk M F t h e2s s₀ c) (j : ℕ) (z : Fin 3 → ℝ) {l : ℝ} (l0 : 0 ≤ l)
    (hl : Tendsto (fun n => rat M F (c n) (j + 1) z) atTop (𝓝 (l : EReal))) {et : ℝ} (he : 0 < et) : ∀ᶠ n in atTop, rat M F (c n) j z ≤ ((l + et : ℝ) : EReal) := by
  have s0 := (exps hF).1
  set K : ℝ := 9 * Cc + (C3 * sq3 z + C4) * 768 with hK
  have zz := sq3_nn z
  filter_upwards [evR hc (dom hF j K (b := et / 2) (by positivity)), evR hc (DN_pos j), evR hc (DN_pos (j + 1)), evR hc (small hF z), evR hc (eventually_ge_atTop (max (max R0 dc) 1)),
    lim_supL hc hl (et := et / 2) (by positivity)] with n h1 h2 h3 h4 h5 h6
  simp only [max_le_iff] at h5
  obtain ⟨⟨R0', Rc⟩, R1⟩ := h5
  have Rp : 0 < (c n).R := by linarith
  have DR := DN_leR Rp.le j
  have pr := hc.pri n
  obtain ⟨sl, su⟩ := hc.slope n
  refine (rat_le Rp h2).2 (supL_le.2 fun Q lam a1 a2 a3 a4 => ?_)
  have a5 : Q.L1 = DN j (c n).R := by exact_mod_cast a3
  have a5' : Q.L2 = DN j (c n).R := by rw [← a1.2.1]; exact a5
  have a6 : Q.len = DN j (c n).R := by rw [a1.2.2.2, a2]
  obtain ⟨tw1, tw2⟩ := DN_two Rp.le j
  obtain ⟨n', a, dv, nn, ha, hp, n9, vr⟩ := halve h3 tw1 tw2
  have cu := cut _ pr.1 (c n).μ (c n).m (c n).R 0 (fun i => (c n).a F * z i) Q lam .open_ n' a a _ R1 sl (c11 _ _ Rc pr _ _ sl su) h4 le_rfl zero_le_one ⟨a4, trivial⟩
    (by rw [a5]; exact DR) (by rw [a5']; exact DR) (by rw [a6]; exact DR) (by rw [a5, a5', a6]; exact dv)
  have aa : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  set A := (l + et / 2) * (c n).a F ^ 2 with hA
  have A0 : 0 ≤ A := by positivity
  set B := C3 * sq3 (fun i => (c n).a F * z i) + C4 * (1 : ℝ) ^ (-1 + F.σ) with hB
  have a1' : (c n).a F ^ 2 ≤ 1 := pow_le_one₀ aa.le (Real.rpow_le_one_of_one_le_of_nonpos R1 (by linarith [hF.gpos]))
  have B1 : B ≤ C3 * sq3 z + C4 := by
    rw [hB, Real.one_rpow, mul_one, sq3_smul]
    have := mul_le_mul_of_nonneg_right a1' (mul_nonneg hC3.le zz); linarith
  have B0 : 0 ≤ B := by rw [hB, Real.one_rpow]; have := mul_nonneg hC3.le (sq3_nn fun i => (c n).a F * z i); linarith
  have gb := grid_bound (c := (2, 2, 2)) (p := (prm M F (c n).q (c n).μ (c n).m).p) (A := A) (B := B) dv nn cu (fun i hi => ?_) (fun i hi _ => ?_)
  · refine upper.mono gb ?_
    rw [Q_vol a1 a2 a3]
    have k1 : Cc * (n'.1 + n'.2.1 + n'.2.2) * (c n).R ^ 2 ≤ 9 * Cc * (c n).R ^ 2 := by
      have := mul_le_mul_of_nonneg_left n9 hCc.le; have := mul_le_mul_of_nonneg_right this (sq_nonneg (c n).R); linarith
    have k2 := mul_le_mul_of_nonneg_left vr B0
    have k3 : B * (768 * (DN j (c n).R : ℝ) ^ 2) ≤ (C3 * sq3 z + C4) * (768 * (c n).R ^ 2) :=
      mul_le_mul B1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) DR 2) (by norm_num)) (by positivity) (by positivity)
    have k4 := (mul_le_mul_of_nonneg_left (sq_le_rpow R1 s0.le) (show 0 ≤ K by positivity)).trans h1
    have ea : (c n).a F = (c n).R ^ (-F.γ) := rfl
    rw [← ea] at k4
    have e1 : A * ((DN j (c n).R : ℝ) * DN j (c n).R * DN j (c n).R) = (l + et / 2) * ((c n).a F ^ 2 * (DN j (c n).R : ℝ) ^ 3) := by rw [hA]; ring
    have e2 : K * (c n).R ^ 2 = 9 * Cc * (c n).R ^ 2 + (C3 * sq3 z + C4) * (768 * (c n).R ^ 2) := by rw [hK]; ring
    have e3 : (prm M F (c n).q (c n).μ (c n).m).p * ((DN j (c n).R : ℝ) * DN j (c n).R * DN j (c n).R) = (prm M F (c n).q (c n).μ (c n).m).p * (DN j (c n).R : ℝ) ^ 3 := by ring
    rw [e1, e3]; rw [e2] at k4
    linarith
  · obtain ⟨i1, i2, i3⟩ := mem_grid.1 hi
    replace i1 : i.1 < 2 := i1
    replace i2 : i.2.1 < 2 := i2
    replace i3 : i.2.2 < 2 := i3
    have hi' : i ∈ grid n' := mem_grid.2 ⟨by have := nn.1; omega, by have := nn.2.1; omega, by have := nn.2.2; omega⟩
    obtain ⟨b1, b2, b3⟩ := gbox_cube (Q := Q) dv (DN_dvd (j + 1) (c n).R) hi' (ha _ i1) (ha _ i2) (by rw [ha _ i3])
    refine (So_cube h6 b1 b2 b3).trans (le_of_eq ?_)
    rw [ha _ i1, ha _ i2, ha _ i3]; congr 2; rw [hA]; ring
  · have g := hp i hi
    have cs : ∀ {x : ℕ}, x ≤ DN j (c n).R → (x : ℝ) ≤ (c n).R := fun hx => le_trans (by exact_mod_cast hx) DR
    refine (f4.So R0' pr sl su h4 le_rfl (Real.exp_pos _).le le_rfl dv hi ⟨⟨by exact_mod_cast g.1, by exact_mod_cast g.2.1, by exact_mod_cast g.2.2.1⟩,
      cs g.2.2.2.1, cs g.2.2.2.2.1, cs g.2.2.2.2.2⟩).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have : 0 ≤ A * ((a i.1 : ℝ) * a i.2.1 * a i.2.2) := by positivity
    rw [add_mul A B]
    exact add_le_add_left (le_add_of_nonneg_left this) _

/-- convexity at one member of the sequence -/
theorem cvx18 (hz : HolZ M) {c : Mem} {j : ℕ} (Rp : 0 < c.R) (h2 : 0 < DN j c.R) (x y : Fin 3 → ℝ) {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hab : α + β = 1) {u v : ℝ} (h3 : rat M F c j x ≤ (u : EReal)) (h4 : rat M F c j y ≤ (v : EReal)) :
      rat M F c j (fun i => α * x i + β * y i) ≤ ((α * u + β * v : ℝ) : EReal) := by
  replace h3 := supL_le.1 ((rat_le Rp h2).1 h3); replace h4 := supL_le.1 ((rat_le Rp h2).1 h4)
  refine (rat_le Rp h2).2 (supL_le.2 fun Q lam a1 a2 a3 a4 => upper_of_le ?_)
  have k1 := le_of_upper (h3 Q lam a1 a2 a3 a4); have k2 := le_of_upper (h4 Q lam a1 a2 a3 a4)
  have e : (fun i => c.a F * (α * x i + β * y i)) = fun i => α * (c.a F * x i) + β * (c.a F * y i) := by funext i; ring
  rw [e]
  refine (hz F _ _ _ _ _ Q lam _ _ α β ha hb hab).trans ((mul_le_mul' (ENNReal.rpow_le_rpow k1 ha.le) (ENNReal.rpow_le_rpow k2 hb.le)).trans (le_of_eq ?_))
  have pw : ∀ r s : ℝ, 0 ≤ s → er (Real.exp r) ^ s = er (Real.exp (s * r)) := fun r s hs => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hs, ← Real.exp_mul, mul_comm]
  rw [pw _ _ ha.le, pw _ _ hb.le, er_exp_add]
  congr 2
  have : β = 1 - α := by linarith
  subst this; ring

set_option maxHeartbeats 1000000 in
/-- **Lemma G.18** -/
theorem G18_of (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4u rk M) (cutT : CutT rk M) (cut : CutN M) (cv : CvxT M)
    (hz : HolZ M) (c11 : C11D rk M) : ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∀ t' : Thr, ∀ c, SeqG rk M F (t.sup t') h e2s s₀ c →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
        (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ (∀ z, qq z ≤ C3 * sq3 z) ∧ ∀ j ≥ 1, ∀ z, qj j z ≤ qq z := by
  intro F hF hτ s₀
  obtain ⟨t1, lo⟩ := low18 hF hM hτ hcp hCp g28 cutT cv c11 s₀
  obtain ⟨t2, C3, hC3, C4, hC4, R0, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t3, Cc, hCc, cut⟩ := cut F hF hτ
  obtain ⟨t4, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨t1.sup (t2.sup (t3.sup t4)), C3, hC3, fun t' c hc => ?_⟩
  have mv : ∀ {t0 : Thr}, (∀ {q D}, SPrAll rk M F q ((t1.sup (t2.sup (t3.sup t4))).sup t') s₀ D → SPrAll rk M F q t0 s₀ D) → SeqG rk M F t0 h e2s s₀ c :=
    fun hh => ⟨hc.top, fun n => hh (hc.pri n), hc.slope, hc.h14⟩
  have low := lo (t2.sup (t3.sup t4)) c (mv fun h => h.left)
  have c2 : SeqG rk M F t2 h e2s s₀ c := mv fun h => h.left.right.left
  have c3 : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ c := mv fun h => h.left.right
  have up := fun j z et (he : (0 : ℝ) < et) => up18 hF hC4 f4 c2 j z he
  -- limits at rational points
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq (fun n => fun i : ℕ × (Fin 3 → ℚ) => rat M F (c n) i.1 fun k => (i.2 k : ℝ))
  have hL' : ∀ j (r : Fin 3 → ℚ), Tendsto (fun n => rat M F (c (φ n)) j fun k => (r k : ℝ)) atTop (𝓝 (L (j, r))) := fun j r => (tendsto_pi_nhds.1 hL) (j, r)
  have ht := hφ.tendsto_atTop
  have lowφ := fun j hj z et he => ht.eventually (low j hj z et he)
  have upφ := fun j z et he => ht.eventually (up j z et he)
  have fin : ∀ {x : EReal} {u v : ℝ}, (u : EReal) ≤ x → x ≤ (v : EReal) → ((x.toReal : ℝ) : EReal) = x := fun h1 h2 =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1)
  have cn := sq3_nn
  have real : ∀ j ≥ 1, ∀ z, ∀ᶠ n in atTop, (((rat M F (c (φ n)) j z).toReal : ℝ) : EReal) = rat M F (c (φ n)) j z ∧ -1 ≤ (rat M F (c (φ n)) j z).toReal ∧
      (rat M F (c (φ n)) j z).toReal ≤ C3 * sq3 z + 1 := fun j hj z => by
    filter_upwards [lowφ j hj z 1 one_pos, upφ j z 1 one_pos] with n h1 h2
    have e := fin h1 h2
    refine ⟨e, ?_, ?_⟩
    · rw [← e, EReal.coe_le_coe_iff] at h1; have := mul_nonneg hcp.le (cn z); linarith
    · rw [← e, EReal.coe_le_coe_iff] at h2; exact h2
  have ex : ∀ j ≥ 1, ∀ z, ∃ l : ℝ, Tendsto (fun n => (rat M F (c (φ n)) j z).toReal) atTop (𝓝 l) := fun j hj => by
    refine dens hC3.le (fun x y α β ha hb hab et he => ?_) (fun z => (real j hj z).mono fun n h => h.2.2) (fun z => (real j hj z).mono fun n h => h.2.1) fun r => ?_
    · filter_upwards [real j hj x, real j hj y, real j hj (fun i => α * x i + β * y i), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0))] with n h1 h2 h3 h4 h5
      have := cvx18 hz h5 h4 x y ha hb hab h1.1.ge h2.1.ge
      rw [← h3.1, EReal.coe_le_coe_iff] at this
      linarith
    · refine ⟨(L (j, r)).toReal, ?_⟩
      have a1 := ge_of_tendsto (hL' j r) (lowφ j hj _ 1 one_pos)
      have a2 := le_of_tendsto (hL' j r) (upφ j _ 1 one_pos)
      exact (EReal.tendsto_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) a2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) a1)).comp (hL' j r)
  choose! qj hq using ex
  have hQ : ∀ j ≥ 1, ∀ z, Tendsto (fun n => rat M F (c (φ n)) j z) atTop (𝓝 ((qj j z : ℝ) : EReal)) := fun j hj z =>
    ((continuous_coe_real_ereal.tendsto _).comp (hq j hj z)).congr' ((real j hj z).mono fun n h => h.1)
  have b1 : ∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := ge_of_tendsto (hQ j hj z) (lowφ j hj z et he)
    rw [EReal.coe_le_coe_iff] at this; linarith
  have b2 : ∀ j ≥ 1, ∀ z, qj j z ≤ C3 * sq3 z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := le_of_tendsto (hQ j hj z) (upφ j z et he)
    rwa [EReal.coe_le_coe_iff] at this
  have b0 : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z := fun j hj z => (mul_nonneg hcp.le (cn z)).trans (b1 j hj z)
  have cφ : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ (c ∘ φ) := ⟨hc.top.comp ht, fun n => c3.pri _, fun n => hc.slope _, fun f h0 h1 => ht.eventually (hc.h14 f h0 h1)⟩
  have b3 : ∀ j ≥ 1, ∀ z, qj j z ≤ qj (j + 1) z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := mono18 (C3 := C3) (C4 := C4) (R0 := R0) (Cc := Cc) (dc := dc) hF hC3 hC4 hCc (fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.left) (fun q hq => cut q hq.right.left)
      (fun q D hD hS => c11 q D hD hS.right.right) cφ j z (b0 (j + 1) (by omega) z) (hQ (j + 1) (by omega) z) he
    have := le_of_tendsto (hQ j hj z) this
    rwa [EReal.coe_le_coe_iff] at this
  have b4 : ∀ j ≥ 1, Cvx (qj j) := fun j hj => by
    refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha
    · have : β = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb
    · have : α = 1 := by linarith
      subst this; simp
    refine le_of_tendsto_of_tendsto (hq j hj _) (((hq j hj x).const_mul α).add ((hq j hj y).const_mul β)) ?_
    filter_upwards [real j hj x, real j hj y, real j hj (α • x + β • y), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0))] with n h1 h2 h3 h4 h5
    have := cvx18 hz h5 h4 x y ha hb hab h1.1.ge h2.1.ge
    rwa [show (fun i => α * x i + β * y i) = α • x + β • y from rfl, ← h3.1, EReal.coe_le_coe_iff] at this
  obtain ⟨qq, h1, h2, h3, h4⟩ := q_of_qj (C3 := C3) (fun j hj z => ⟨b0 j hj z, b2 j hj z, b3 j hj z⟩) b4
  exact ⟨φ, hφ, qj, qq, ⟨hQ, h1⟩, fun j hj z => ⟨b1 j hj z, b2 j hj z, b3 j hj z⟩, b4, h2, fun z => (h3 z).2, h4⟩

/-- the statement `G_18` itself, with `ε₂^*` of Theorem G.14 -/
theorem G18_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4u rk M) (cutT : CutT rk M) (cut : CutN M)
    (cv : CvxT M) (hz : HolZ M) (c11 : C11D rk M) : G_18 rk M h e2s := by
  intro F hF hτ s₀
  obtain ⟨t, C3, hC3, H⟩ := G18_of hM hcp hCp g28 f4 cutT cut cv hz c11 F hF hτ s₀
  refine ⟨t.sup t, C3, hC3, fun c hc => ?_⟩
  obtain ⟨φ, hφ, qj, qq, a1, a2, a3, a4, a5, -⟩ := H t c hc
  exact ⟨φ, hφ, qj, qq, a1, fun j hj z => ⟨(mul_nonneg hcp.le (sq3_nn z)).trans (a2 j hj z).1, (a2 j hj z).2⟩, a3, a4, a5⟩

end FHGR
#print axioms FHGR.mono18
#print axioms FHGR.cvx18
#print axioms FHGR.G18_full
