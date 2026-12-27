/-
FH.GR_19: **Lemma G.19**, uniform in the torus side `d ∈ [κR, R]` (the text has `d/R → κ`; G.20 needs the uniform form, because the inner cube of
G.15, hence `d`, depends on the wall), and the filling step used again for the box in G.20. No axioms, no `sorry`.
-/
import FH.GR_18b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

set_option maxHeartbeats 1000000 in
/-- filling with cubes of side `D_j`: cubes at `y` per `a²·volume`, remainder by F.4, seams `C_jR²` -/
theorem fill_bound (hF : F.Ok) {t : Thr} {s₀ C3 C4 R0 Cc κ : ℝ} (hC3 : 0 < C3) (hC4 : 0 < C4) (hCc : 0 < Cc) (hκ : 0 < κ) (f4 : F4c rk M F t s₀ C3 C4 R0) {c : Mem} {j : ℕ}
    (R0' : R0 ≤ c.R) (R1 : 1 ≤ c.R) (pr : SPrAll rk M F c.q t s₀ c.R) (sl : InI M F c.q c.R c.μ) (su : Sub M c.q.ε c.μ c.m) {z : Fin 3 → ℝ} (b1 : n3 (fun i => c.a F * z i) ≤ 1)
    {z0 : ℝ} (z00 : 0 ≤ z0) (z01 : z0 ≤ Real.exp (-(c.R ^ F.X.κ₁))) (Dp : 0 < DN j c.R) (Dl : c.R / 2 ^ (j + 1) ≤ DN j c.R) {y : ℝ} (hy : 0 ≤ y) {Q : Box} {L1 L2 : ℕ} {L3 : ℝ}
    (l1 : DN j c.R ≤ L1) (l2 : DN j c.R ≤ L2) (l3 : (DN j c.R : ℝ) ≤ L3) (u1 : (L1 : ℝ) ≤ c.R) (u2 : (L2 : ℝ) ≤ c.R) (u3 : L3 ≤ c.R)
    (k1 : κ * c.R ≤ L1) (k2 : κ * c.R ≤ L2) (k3 : κ * c.R ≤ L3) {Z : ℝ≥0∞}
    (cut : ∀ n a1 a2 a3, Div L1 L2 L3 n a1 a2 a3 → Z ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * c.R ^ 2)) * ∏ i ∈ grid n, So M F c.q c.μ c.m c.R z0 (fun i => c.a F * z i) (gbox Q a1 a2 a3 i))
    (cub : ∀ B : Box, B.IsCube → B.s = DN j c.R → (B.L1 : ℝ) = DN j c.R → So M F c.q c.μ c.m c.R z0 (fun i => c.a F * z i) B ≤
      er (Real.exp ((prm M F c.q c.μ c.m).p * (DN j c.R : ℝ) ^ 3 + y * (c.a F ^ 2 * (DN j c.R : ℝ) ^ 3)))) :
    upper Z ((prm M F c.q c.μ c.m).p * ((L1 : ℝ) * L2 * L3) + c.a F ^ 2 * ((L1 : ℝ) * L2 * L3) * (y + 6 * C3 * sq3 z / (κ * 2 ^ j)) +
      (3 * 2 ^ (j + 1) * Cc + 6 * C4) * c.R ^ (2 + F.σ)) := by
  have s0 := (exps hF).1
  have Rp : 0 < c.R := by linarith
  have D1 : (1 : ℝ) ≤ DN j c.R := by exact_mod_cast Dp
  have aa : 0 < c.a F := Real.rpow_pos_of_pos Rp _
  have zz := sq3_nn z
  obtain ⟨n, c', a1, a2, a3, dv, nn, hc', hg, n9, vr⟩ := fill3 Dp l1 l2 l3 u1 u2 u3
  have A0 : 0 ≤ y * c.a F ^ 2 := by positivity
  have B0 : 0 ≤ C3 * sq3 (fun i => c.a F * z i) + C4 * (DN j c.R : ℝ) ^ (-1 + F.σ) := by have := sq3_nn fun i => c.a F * z i; positivity
  have gb := grid_bound (c := c') (p := (prm M F c.q c.μ c.m).p) (A := y * c.a F ^ 2) (B := C3 * sq3 (fun i => c.a F * z i) + C4 * (DN j c.R : ℝ) ^ (-1 + F.σ)) dv nn (cut _ _ _ _ dv)
    (fun i hi => ?_) (fun i hi _ => ?_)
  · refine upper.mono gb ?_
    have e0 : (DN j c.R : ℝ) ≤ c.R / 2 ^ j := DN_le Rp.le j
    have DR := DN_leR Rp.le j
    set D : ℝ := (DN j c.R : ℝ)
    set l1' : ℝ := (L1 : ℝ); set l2' : ℝ := (L2 : ℝ)
    set V := l1' * l2' * L3 with hV
    set S := l2' * L3 + l1' * L3 + l1' * l2' with hS
    have L10 : 0 < l1' := lt_of_lt_of_le (by positivity) k1
    have L20 : 0 < l2' := lt_of_lt_of_le (by positivity) k2
    have L30 : 0 < L3 := lt_of_lt_of_le (by positivity) k3
    have S0 : 0 < S := by positivity
    have S3 : S ≤ 3 * c.R ^ 2 := by
      have := mul_le_mul u2 u3 L30.le Rp.le; have := mul_le_mul u1 u3 L30.le Rp.le; have := mul_le_mul u1 u2 L20.le Rp.le
      rw [hS]; nlinarith
    have SV : κ * c.R * S ≤ 3 * V := by
      have x1 := mul_le_mul_of_nonneg_right k1 (mul_pos L20 L30).le
      have x2 := mul_le_mul_of_nonneg_right k2 (mul_pos L10 L30).le
      have x3 := mul_le_mul_of_nonneg_right k3 (mul_pos L10 L20).le
      have : κ * c.R * S = κ * c.R * (l2' * L3) + κ * c.R * (l1' * L3) + κ * c.R * (l1' * l2') := by rw [hS]; ring
      rw [this, hV]; linarith
    have h1 := mul_le_mul_of_nonneg_left vr B0
    have h2 : Cc * (n.1 + n.2.1 + n.2.2) * c.R ^ 2 ≤ 3 * 2 ^ (j + 1) * Cc * c.R ^ (2 + F.σ) := by
      have a : c.R / D ≤ 2 ^ (j + 1) := by rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ (by positivity)] at Dl; linarith
      have b : (n.1 : ℝ) + n.2.1 + n.2.2 ≤ 3 * 2 ^ (j + 1) := n9.trans (by linarith)
      calc _ ≤ Cc * (3 * 2 ^ (j + 1)) * c.R ^ (2 + F.σ) := mul_le_mul (mul_le_mul_of_nonneg_left b hCc.le) (sq_le_rpow R1 s0.le) (by positivity) (by positivity)
        _ = _ := by ring
    have h3 : C3 * sq3 (fun i => c.a F * z i) * (2 * D * S) ≤ c.a F ^ 2 * V * (6 * C3 * sq3 z / (κ * 2 ^ j)) := by
      rw [sq3_smul]
      have : D * S ≤ 3 * V / (κ * 2 ^ j) := by
        rw [le_div_iff₀ (by positivity)]
        calc D * S * (κ * 2 ^ j) = (D * 2 ^ j) * (κ * S) := by ring
          _ ≤ c.R * (κ * S) := mul_le_mul_of_nonneg_right (by rwa [le_div_iff₀ (by positivity)] at e0) (by positivity)
          _ ≤ _ := by linarith
      calc C3 * (c.a F ^ 2 * sq3 z) * (2 * D * S) = (2 * C3 * c.a F ^ 2 * sq3 z) * (D * S) := by ring
        _ ≤ (2 * C3 * c.a F ^ 2 * sq3 z) * (3 * V / (κ * 2 ^ j)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h4 : C4 * D ^ (-1 + F.σ) * (2 * D * S) ≤ 6 * C4 * c.R ^ (2 + F.σ) := by
      have a : D ^ (-1 + F.σ) * D = D ^ F.σ := by
        nth_rw 2 [← Real.rpow_one D]; rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have b : D ^ F.σ ≤ c.R ^ F.σ := Real.rpow_le_rpow (by linarith) DR s0.le
      have d : c.R ^ (2 + F.σ) = c.R ^ F.σ * c.R ^ 2 := by rw [add_comm, Real.rpow_add Rp, Real.rpow_two]
      calc C4 * D ^ (-1 + F.σ) * (2 * D * S) = 2 * C4 * ((D ^ (-1 + F.σ) * D) * S) := by ring
        _ ≤ 2 * C4 * (c.R ^ F.σ * (3 * c.R ^ 2)) := by rw [a]; gcongr
        _ = _ := by rw [d]; ring
    have h5 := h1
    rw [add_mul (C3 * sq3 fun i => c.a F * z i)] at h5
    rw [add_mul (C3 * sq3 fun i => c.a F * z i)] at h5
    have e1 : c.a F ^ 2 * V * (y + 6 * C3 * sq3 z / (κ * 2 ^ j)) = y * c.a F ^ 2 * V + c.a F ^ 2 * V * (6 * C3 * sq3 z / (κ * 2 ^ j)) := by ring
    have e2 : (3 * 2 ^ (j + 1) * Cc + 6 * C4) * c.R ^ (2 + F.σ) = 3 * 2 ^ (j + 1) * Cc * c.R ^ (2 + F.σ) + 6 * C4 * c.R ^ (2 + F.σ) := by ring
    rw [e1, e2, add_mul (C3 * sq3 fun i => c.a F * z i)]
    linarith
  · have hi' : i ∈ grid n := by obtain ⟨i1, i2, i3⟩ := mem_grid.1 hi; exact mem_grid.2 ⟨by have := nn.1; omega, by have := nn.2.1; omega, by have := nn.2.2; omega⟩
    obtain ⟨e1, e2, e3⟩ := hc' i hi
    obtain ⟨g1, g2, g3⟩ := gbox_cube (Q := Q) dv (DN_dvd j c.R) hi' e1 e2 e3
    refine (cub _ g1 g2 g3).trans (le_of_eq ?_)
    rw [e1, e2, e3]; congr 2; ring
  · refine (f4.So R0' pr sl su b1 z00 z01 D1 dv hi (hg i hi)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have g := (hg i hi).1.2.2
    have : 0 ≤ y * c.a F ^ 2 * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2) := mul_nonneg A0 (mul_nonneg (by positivity) (by linarith))
    rw [add_mul (y * c.a F ^ 2)]
    exact add_le_add_left (le_add_of_nonneg_left this) _

/-- the choice of `j`: `C 2^{-j} ≤ et` -/
theorem choose_j (C κ : ℝ) (hκ : 0 < κ) {et : ℝ} (he : 0 < et) : ∃ j ≥ 1, C / (κ * 2 ^ j) ≤ et ∧ (1 : ℝ) / 2 ^ j ≤ κ := by
  have h : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := h.const_mul (C / κ); rw [mul_zero] at h1
  obtain ⟨j, a, b, d⟩ := ((eventually_ge_atTop 1).and ((h1.eventually (ge_mem_nhds he)).and (h.eventually (ge_mem_nhds hκ)))).exists
  refine ⟨j, a, ?_, by simpa [one_div] using d⟩
  refine le_trans (le_of_eq ?_) b
  rw [one_div, inv_pow]; field_simp

set_option maxHeartbeats 1000000 in
/-- Lemma G.19, uniform in `d ∈ [κR, R]`, from the properties of the `q_j` -/
theorem G19u (hF : F.Ok) {t : Thr} {s₀ C3 C4 R0 Cc : ℝ} (hC3 : 0 < C3) (hC4 : 0 < C4) (hCc : 0 < Cc) (f4 : F4c rk M F t s₀ C3 C4 R0)
    (cut : ∀ f > 0, ∃ R0, ∀ q : Par, ∀ μ m (R : ℝ) (d : ℕ) (b : Fin 3 → ℝ), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → Even d → f * R ≤ d → (d : ℝ) ≤ R →
      Zp M F q μ m d d b ≠ 0 ∧ Zp M F q μ m d d b ≠ ⊤ ∧ ∀ (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), Div d d d n a1 a2 a3 →
      Zp M F q μ m d d b ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * R ^ 2)) * ∏ i ∈ grid n, So M F q μ m R 0 b (gbox (tbox d d) a1 a2 a3 i))
    {h : HC} {e2s : ℝ} {c : ℕ → Mem} (hc : SeqG rk M F t h e2s s₀ c) {qj qq} (hq : QLim M F c qj qq) (q0 : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ qq z)
    {κ : ℝ} (hκ : 0 < κ) (z : Fin 3 → ℝ) {et : ℝ} (he : 0 < et) : ∀ᶠ n in atTop, ∀ d : ℕ, Even d → κ * (c n).R ≤ d → (d : ℝ) ≤ (c n).R →
      Pp M F (c n).q (c n).μ (c n).m d d (fun i => (c n).a F * z i) ≤ (prm M F (c n).q (c n).μ (c n).m).p + (c n).a F ^ 2 * (qq z + et) := by
  obtain ⟨j, j1, hj, jκ⟩ := choose_j (6 * C3 * sq3 z) κ hκ (et := et / 3) (by positivity)
  obtain ⟨R0c, cut⟩ := cut κ hκ
  filter_upwards [lim_supL hc (hq.1 j j1 z) (et := et / 3) (by positivity), evR hc (small hF z), evR hc (eventually_ge_atTop (max (max R0 R0c) 1)), evR hc (DN_pos j), evR hc (DN_low j),
    evR hc (dom0 hF (3 * 2 ^ (j + 1) * Cc + 6 * C4) (b := et / 3 * κ ^ 3) (by positivity))] with n h1 h2 h3 h4 h5 h6 d ev d1 d2
  simp only [max_le_iff] at h3
  obtain ⟨⟨R0', Rc⟩, R1⟩ := h3
  have Rp : 0 < (c n).R := by linarith
  have aa : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  obtain ⟨sl, su⟩ := hc.slope n
  obtain ⟨z0, zt, cu⟩ := cut _ _ _ _ d _ Rc (hc.pri n) sl su h2 ev d1 d2
  have Dd : (DN j (c n).R : ℝ) ≤ d := by
    refine (DN_le Rp.le j).trans (le_trans ?_ d1)
    calc (c n).R / 2 ^ j = 1 / 2 ^ j * (c n).R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right jκ Rp.le
  have Dd' : DN j (c n).R ≤ d := by exact_mod_cast Dd
  have fb := fill_bound hF hC3 hC4 hCc hκ f4 (c := c n) (j := j) (z0 := 0) (z := z) (y := qj j z + et / 3) (Q := tbox d d) (L1 := d) (L2 := d) (L3 := d) R0' R1 (hc.pri n) sl su h2 le_rfl (Real.exp_pos _).le h4 h5
    (by have := (q0 j j1 z).1; linarith) Dd' Dd' Dd d2 d2 d2 d1 d1 d1 cu (fun B b1 b2 b3 => So_cube h1 b1 b2 b3)
  have lg := log_le z0 zt (le_of_upper fb)
  have d0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) d1
  have ep : Real.log (Zp M F (c n).q (c n).μ (c n).m d d fun i => (c n).a F * z i).toReal = ((d : ℝ) * d * d) * Pp M F (c n).q (c n).μ (c n).m d d fun i => (c n).a F * z i := by
    unfold Pp tvol; field_simp
  replace lg := ep.symm.le.trans lg
  have V0 : (0 : ℝ) < d * d * d := by positivity
  have h7 : et / 3 * κ ^ 3 * (((c n).R ^ (-F.γ)) ^ 2 * (c n).R ^ 3) ≤ (c n).a F ^ 2 * ((d : ℝ) * d * d) * (et / 3) := by
    have : (κ * (c n).R) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) d1 3
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ et / 3 * (c n).a F ^ 2 by positivity)
    have ea : (c n).a F = (c n).R ^ (-F.γ) := rfl
    rw [← ea]; calc _ = et / 3 * (c n).a F ^ 2 * (κ * (c n).R) ^ 3 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h8 := mul_le_mul_of_nonneg_left (show qj j z + et / 3 + 6 * C3 * sq3 z / (κ * 2 ^ j) ≤ qq z + et / 3 + et / 3 by linarith [(q0 j j1 z).2]) (show 0 ≤ (c n).a F ^ 2 * ((d : ℝ) * d * d) by positivity)
  refine le_of_mul_le_mul_left ?_ V0
  refine lg.trans ?_
  have e1 : (d : ℝ) * d * d * ((prm M F (c n).q (c n).μ (c n).m).p + (c n).a F ^ 2 * (qq z + et)) = (prm M F (c n).q (c n).μ (c n).m).p * ((d : ℝ) * d * d) +
    (c n).a F ^ 2 * ((d : ℝ) * d * d) * (qq z + et / 3 + et / 3) + (c n).a F ^ 2 * ((d : ℝ) * d * d) * (et / 3) := by ring
  rw [e1]; linarith

/-- the properties of `q_j, q` used in G.19 and G.20 hold for the limits along the given sequence -/
theorem q_props {qj' qj : ℕ → (Fin 3 → ℝ) → ℝ} {qq' qq : (Fin 3 → ℝ) → ℝ} {c : ℕ → Mem} {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : QLim M F c qj qq) (h' : QLim M F (c ∘ φ) qj' qq')
    (p : ∀ j ≥ 1, ∀ z, 0 ≤ qj' j z ∧ qj' j z ≤ qq' z) : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ qq z := fun j hj z => by
  have u := (h.sub hφ).uniq h'
  rw [u.1 j hj, u.2]; exact p j hj z

/-- **Lemma G.19** from Theorem G.14 (through G.18), F.4, B.7(2) -/
theorem G19_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4u rk M) (cutT : CutT rk M) (cut : CutN M)
    (cv : CvxT M) (hz : HolZ M) (c11 : C11D rk M) : G_19 rk M h e2s := by
  intro F hF hτ s₀
  obtain ⟨t1, C3', -, H⟩ := G18_of hM hcp hCp g28 f4 cutT cut cv hz c11 F hF hτ s₀
  obtain ⟨t2, C3, hC3, C4, hC4, R0, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t3, Cc, hCc, cutT⟩ := cutT F hF hτ s₀
  refine ⟨t1.sup (t2.sup t3), fun c hc qj qq hq d κ k0 k1 ev hd z et het => ?_⟩
  obtain ⟨φ, hφ, qj', qq', a1, a2, -, -, -, a6⟩ := H _ c hc
  have q0 := q_props hφ hq a1 fun j hj z => ⟨(mul_nonneg hcp.le (sq3_nn z)).trans (a2 j hj z).1, a6 j hj z⟩
  have c' : SeqG rk M F (t2.sup t3) h e2s s₀ c := ⟨hc.top, fun n => (hc.pri n).right, hc.slope, hc.h14⟩
  have u := G19u hF hC3 hC4 hCc (t := t2.sup t3) (fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.left)
    (fun f hf => by obtain ⟨R0, x⟩ := cutT f hf; exact ⟨R0, fun q μ m R d b h1 h2 => x q μ m R d b h1 h2.right⟩) c' hq q0 (show 0 < κ / 2 by positivity) z het
  filter_upwards [u, hd.eventually (le_mem_nhds (show κ / 2 < κ by linarith)), hd.eventually (ge_mem_nhds k1), evR hc (eventually_gt_atTop 0)] with n h1 h2 h3 h4
  exact h1 (d n) (ev n) ((le_div_iff₀ h4).1 h2) (by have := (div_le_iff₀ h4).1 h3; linarith)

end FHGR
#print axioms FHGR.fill_bound
#print axioms FHGR.G19u
#print axioms FHGR.G19_full
