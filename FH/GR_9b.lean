/-
FH.GR_9b: assembly of **Theorem G.9** (a)-(d) from G.7, G.8 and the named cores of `GR_9`. No axioms, no `sorry`.
-/
import FH.GR_9
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

theorem exps9 (hF : F.Ok) : 0 < F.κs ∧ 0 < F.ξ ∧ 0 < F.γ := by
  refine ⟨?_, ?_, hF.gpos⟩
  · have := hF.x.g11.1; unfold Fix3.κs Fix3.σ; linarith
  · have a := hF.x.g11; unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]

/-- everything that "d large" must give; `B` a constant, `n` an exponent -/
structure Big (F : Fix3) (CK B : ℝ) (n : ℕ) (d : ℝ) : Prop where
  four : 4 ≤ d
  w2 : wd F d ≤ d ^ (-F.γ)
  g1 : 2 * d ^ (-F.γ) ≤ 1
  lg : 2 * Real.log (2 + d) ^ F.M ≤ CK * d ^ (F.κs / F.ξ)
  ex : B * d ^ 3 * wd F d ^ (1 / 2 : ℝ) ≤ d ^ (-(n : ℝ)) / 2
theorem big_ev (hF : F.Ok) {CK : ℝ} (hCK : 0 < CK) {B : ℝ} (hB : 0 < B) (n : ℕ) : ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → Big F CK B n d := by
  obtain ⟨k0, x0, γ0⟩ := exps9 hF
  have e1 : ∀ᶠ d : ℝ in atTop, F.γ * Real.log d ≤ d ^ F.κs := by
    filter_upwards [(isLittleO_log_rpow_atTop k0).bound (show 0 < 1 / F.γ by positivity), eventually_ge_atTop 1] with d h1 h2
    rw [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (by positivity)] at h1
    calc F.γ * Real.log d ≤ F.γ * (1 / F.γ * d ^ F.κs) := mul_le_mul_of_nonneg_left h1 γ0.le
      _ = _ := by field_simp
  have e2 : ∀ᶠ d : ℝ in atTop, d ^ (-F.γ) < 1 / 2 := (tendsto_rpow_neg_atTop γ0).eventually (gt_mem_nhds (by norm_num))
  have r0 : 0 < F.κs / F.ξ := by positivity
  have e3 : ∀ᶠ d : ℝ in atTop, 2 * Real.log (2 + d) ^ F.M ≤ CK * d ^ (F.κs / F.ξ) := by
    set r := F.κs / F.ξ with hr
    have h := (isLittleO_log_rpow_rpow_atTop F.M r0).bound (show (0 : ℝ) < CK / (2 * 2 ^ r) by positivity)
    filter_upwards [(tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).eventually h, eventually_ge_atTop 2] with d a1 a2
    simp only [id] at a1
    have l0 : 0 ≤ Real.log (2 + d) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg l0 _), Real.norm_of_nonneg (by positivity)] at a1
    have a3 : (2 + d) ^ r ≤ 2 ^ r * d ^ r := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]; exact Real.rpow_le_rpow (by linarith) (by linarith) r0.le
    have a4 := a1.trans (mul_le_mul_of_nonneg_left a3 (by positivity))
    have : CK / (2 * 2 ^ r) * (2 ^ r * d ^ r) = CK * d ^ r / 2 := by field_simp
    linarith
  have e4 : ∀ᶠ d : ℝ in atTop, B * d ^ 3 * wd F d ^ (1 / 2 : ℝ) ≤ d ^ (-(n : ℝ)) / 2 := by
    -- `log d ≤ c d^κ` with `c` small, and `log(2B) ≤ d^κ/4`
    have p : (0 : ℝ) < 1 / (4 * (3 + n)) := by positivity
    filter_upwards [(isLittleO_log_rpow_atTop k0).bound p, eventually_ge_atTop 1, (tendsto_rpow_atTop k0).eventually_ge_atTop (4 * Real.log (2 * B))] with d h1 h2 h3
    have d0 : 0 < d := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (by positivity)] at h1
    have h4 : (3 + n) * Real.log d ≤ d ^ F.κs / 4 := by
      calc (3 + n) * Real.log d ≤ (3 + n) * (1 / (4 * (3 + n)) * d ^ F.κs) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    have w : wd F d ^ (1 / 2 : ℝ) = Real.exp (-(d ^ F.κs / 2)) := by unfold wd; rw [← Real.exp_mul]; ring_nf
    have b : 2 * B = Real.exp (Real.log (2 * B)) := (Real.exp_log (by positivity)).symm
    have d3 : d ^ 3 = Real.exp (3 * Real.log d) := by rw [mul_comm, Real.exp_mul, Real.exp_log d0]; norm_cast
    have dn : d ^ (-(n : ℝ)) = Real.exp (-(n * Real.log d)) := by rw [Real.rpow_def_of_pos d0]; ring_nf
    have : 2 * B * d ^ 3 * wd F d ^ (1 / 2 : ℝ) ≤ d ^ (-(n : ℝ)) := by
      rw [b, d3, w, dn, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    linarith
  have := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually ((((e1.and e2).and e3).and e4).and (eventually_ge_atTop 4))
  obtain ⟨d0, h⟩ := eventually_atTop.1 this
  refine ⟨d0, fun d hd => ?_⟩
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩ := h d hd
  have dp : (0 : ℝ) < d := by linarith
  exact ⟨f, by unfold wd; rw [Real.rpow_def_of_pos dp (-F.γ)]; exact Real.exp_le_exp.2 (by linarith), by linarith, c, e⟩

/-- `|log(a/b)| ≤ 2δ` from `|a/b - 1| ≤ δ ≤ 1/2` -/
theorem log_near {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a / b - 1| ≤ δ) (hδ : δ ≤ 1 / 2) : |Real.log a - Real.log b| ≤ 2 * δ := by
  rw [← Real.log_div ha.ne' hb.ne']
  set x := a / b
  have x0 : 0 < x := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have u := Real.log_le_sub_one_of_pos x0
  have l := Real.one_sub_inv_le_log_of_pos x0
  have : x⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ x0]; nlinarith
  rw [abs_le]; constructor <;> linarith

theorem of_nm (z : Fin 3 → ℝ) : (Fld.of z).nm = n3 z := by
  unfold Fld.nm Fld.of n3; congr 1; simp [Fin.sum_univ_three]
theorem fld_nm (a b v : ℝ) (hor : Bool) : (⟨a, b, v, 0, hor⟩ : Fld).nm = Real.sqrt (a ^ 2 + b ^ 2 + v ^ 2) := by
  unfold Fld.nm; congr 1; simp

set_option maxHeartbeats 2000000 in
/-- **Theorem G.9** -/
theorem G9_of (hM : 0 < M.τ) (h7 : G_7v rk M) (h8 : G_8 rk M) (hy : C10y rk M) (ha : TopStep rk M) (hb : TraceB rk M) (hi : Id19 M) (hp : PinOff rk M)
    (h1 : G1per M) : G_9 rk M := by
  obtain ⟨Cs, hCs, h7⟩ := h7
  obtain ⟨C8, hC8, h8⟩ := h8
  obtain ⟨CB, hCB, hb⟩ := hb
  obtain ⟨CI, hCI, hi⟩ := hi
  obtain ⟨C1, hC1, h1⟩ := h1
  set Clow := max Cs C8 with hCl
  have Cl0 : 0 < Clow := lt_max_of_lt_left hCs
  refine ⟨CB + C1 + 5, by positivity, fun F hF hτ s₀ => ?_⟩
  have Cp1 := hF.cp
  obtain ⟨κ0, ξ0, γ0⟩ := exps9 hF
  obtain ⟨t8, h8⟩ := h8 F hF hτ s₀
  obtain ⟨C17c, ty, hy⟩ := hy Clow Cl0 F hF hτ
  obtain ⟨C', -, CK, hCK, t7, h7⟩ := h7 Clow (le_max_left _ _) F hF hτ s₀ C17c
  obtain ⟨ta, ha⟩ := ha F hF hτ s₀ Clow C'
  obtain ⟨tb, hb⟩ := hb F hF hτ
  obtain ⟨tp, hp⟩ := hp F hF hτ Clow Cl0
  obtain ⟨tg, h1⟩ := h1 F hF hτ
  refine ⟨CK, hCK, ((t8.sup ty).sup (t7.sup ta)).sup (tb.sup (tp.sup tg)), fun Cy hCy n => ?_⟩
  obtain ⟨dy, hy⟩ := hy Cy hCy
  obtain ⟨d7, h7⟩ := h7 Cy hCy
  obtain ⟨da, ha⟩ := ha Cy hCy
  obtain ⟨n', dp, hp⟩ := hp Cy hCy n
  obtain ⟨db, hbn⟩ := hb Cy hCy n
  obtain ⟨db', hbm⟩ := hb Cy hCy (n + n' + 2)
  set CC := CB * F.Cp with hCC
  have CC0 : 0 < CC := by positivity
  set B := F.Cp * (8 * M.τ * CC + 1 + CI + 2 * CC) with hB
  have B0 : 0 < B := by positivity
  obtain ⟨d2, hd2⟩ := big_ev hF hCK B0 (n + n')
  refine ⟨max (max (max dy d7) (max da dp)) (max (max db db') (max d2 8)), fun q hq μ m d J hd H => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨ddy, dd7⟩, dda, ddp⟩, ⟨ddb, ddb'⟩, dd2, dd8⟩ := hd
  obtain ⟨T, I, -, N⟩ := H
  have b := hd2 d dd2
  have q8 := hq.left.left.left; have qy := hq.left.left.right; have q7 := hq.left.right.left; have qa := hq.left.right.right
  have qb := hq.right.left; have qp := hq.right.right.left
  have R0 : 0 ≤ q.R₀ := (Real.exp_pos _).le.trans (hq.r.trans hq.R.1)
  have d8 : (8 : ℝ) ≤ d := by exact_mod_cast dd8
  have dpos : (0 : ℝ) < d := by linarith
  have w0 : 0 < wd F d := Real.exp_pos _
  have w1 : 2 * wd F d ≤ 1 := by linarith [b.w2, b.g1]
  have Gw : G11 F d (wd F d) := ⟨le_rfl, by linarith [b.w2]⟩
  have G2w : G11 F d (2 * wd F d) := ⟨by linarith, by linarith [b.w2]⟩
  have LCall : ∀ g, (G11 F d g ∨ g = 0) → ∀ j < Jd F q d, LC rk M F q μ m j g (q.Λ + 1) 1 Clow := fun g hg j hj =>
    LC.mono (R0.trans (Rj_ge hF R0 j)) (h8 q q8 μ m d g I hg (N.mono b.lg) j hj) (le_max_right _ _)
  have z0 : (Fld.zero).nm ≤ Cy * (d : ℝ) ^ (-F.γ) := by rw [zero_nm]; positivity
  -- (a)
  have A : ∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
      C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J := by
    intro g y hg hyn
    have g0 : 0 < g := w0.trans_le hg.1
    have lg1 : Real.log (1 / g) ≤ (d : ℝ) ^ F.κs := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log w0 hg.1
      unfold wd at this; rw [Real.log_exp] at this; linarith
    have lg0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ g0]; linarith [hg.2, b.g1])
    have lg : CK * Real.log (1 / g) ^ (1 / F.ξ) ≤ CK * (d : ℝ) ^ (F.κs / F.ξ) := by
      refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow lg0 lg1 (by positivity)).trans_eq ?_) hCK.le
      rw [← Real.rpow_mul dpos.le]; ring_nf
    have c17 : ∀ y' : Fld, y'.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → ∀ i < Jd F q d, C17 M F q C17c μ i y' g := fun y' hy' i hi' =>
      hy q qy μ m d i g y' ddy I hg hi' hy' fun k hk => LCall g (Or.inl hg) k (hk.trans_lt hi')
    refine ha q qa μ m d J g y dda T I hg hyn fun u u1 u2 => h7 q q7 μ m d g y (Jd F q d) u dd7 hg hyn I le_rfl u1 u2 (Or.inr rfl)
      (fun i hi' _ => ⟨LCall g (Or.inl hg) i hi', LCall 0 (Or.inr rfl) i hi'⟩) (fun i hi' _ => ⟨c17 y hyn i hi', c17 _ z0 i hi'⟩)
      (N.mono ((min_le_right _ _).trans lg))
  have Bn := hbn q qb μ m d J ddb T I A
  have Bm := hbm q qb μ m d J ddb' T I A
  obtain ⟨i1, i2, i3⟩ := hi F q hF hτ hq.e.1 μ m d J (by omega) T
  -- volume
  have J1 : (d : ℝ) ≤ J := by exact_mod_cast T.2.2.1
  set V := tvol d J with hV
  have V1 : (d : ℝ) ^ 3 ≤ V := by
    rw [hV]; unfold tvol; calc (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left J1 (by positivity)
  have V2 : V ≤ F.Cp * (d : ℝ) ^ 3 := by
    rw [hV]; unfold tvol; calc (d : ℝ) ^ 2 * J ≤ (d : ℝ) ^ 2 * (F.Cp * d) := mul_le_mul_of_nonneg_left T.2.2.2 (by positivity)
      _ = _ := by ring
  have V8 : 8 ≤ V := by
    have : (8 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) d8 3
    norm_num at this; linarith
  have V0 : 0 < V := by linarith
  have lP : ∀ y g, V * Pd M q μ m d J y g = Real.log (M.Zex q.ε μ (2 * m) d J y g) := fun y g => by unfold Pd; rw [← hV]; field_simp
  -- powers
  set δ := (d : ℝ) ^ (-((n + n' + 2 : ℕ) : ℝ)) with hδ
  have pw : ∀ k : ℕ, (d : ℝ) ^ (-(k : ℝ)) = ((d : ℝ) ^ k)⁻¹ := fun k => by rw [Real.rpow_neg dpos.le, Real.rpow_natCast]
  have δa : ∀ k : ℕ, k ≤ n + n' → δ ≤ (d : ℝ) ^ (-(k : ℝ)) / 64 := fun k hk => by
    rw [hδ, pw, pw]
    have e : (d : ℝ) ^ (n + n' + 2) = (d : ℝ) ^ (n + n') * (d : ℝ) ^ 2 := by rw [← pow_add]
    have a1 : (d : ℝ) ^ k ≤ (d : ℝ) ^ (n + n') := pow_le_pow_right₀ (by linarith) hk
    have a2 : (64 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have a3 : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    rw [e, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul a1 a2 (by norm_num) (by positivity))
  have one : ∀ k : ℕ, (d : ℝ) ^ (-(k : ℝ)) ≤ 1 := fun k => by
    rw [pw]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have δh : δ ≤ 1 / 2 := by
    refine (δa 0 (by omega)).trans ((div_le_div_of_nonneg_right (one 0) (by norm_num)).trans (by norm_num))
  -- (c), in the strong form for `log Z`
  have C : ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) → |Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (wd F d)) - Real.log (Zp M F q μ m d J z).toReal| ≤ 2 * (d : ℝ) ^ (-(n : ℝ)) := by
    intro z hz
    have hz' : (Fld.of z).nm ≤ Cy * (d : ℝ) ^ (-F.γ) := by rw [of_nm]; exact hz
    obtain ⟨x1, x2, x3, x4, -⟩ := Bm _ _ Gw hz'
    obtain ⟨y1, y2, y3, y4, -⟩ := Bm _ _ G2w hz'
    have n1 := log_near x1 (ENNReal.toReal_pos x2 x3) x4 δh
    have n2 := log_near y1 (ENNReal.toReal_pos y2 y3) y4 δh
    have zn : n3 z = Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by unfold n3; rw [Fin.sum_univ_three]
    have rng : ∀ g ∈ Set.Icc (wd F d) (2 * wd F d), G11 F d g := fun g hg => ⟨hg.1, hg.2.trans (by linarith [b.w2])⟩
    have nmz : ∀ a c hor, a ^ 2 + c ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 → (⟨a, c, z 2, 0, hor⟩ : Fld).nm ≤ Cy * (d : ℝ) ^ (-F.γ) := fun a c hor h => by
      rw [fld_nm]; refine le_trans (Real.sqrt_le_sqrt ?_) (zn ▸ hz); linarith
    have key := three_cases (P := fun a c g => Pd M q μ m d J ⟨a, c, z 2, 0, true⟩ g) (τ := M.τ) (C1 := CC) (C2 := CI) (w := wd F d) (b1 := z 0) (b2 := z 1) hM CC0 hCI w0
      (by linarith)
      (fun g hg => (i1 _ _ _ _ g (w0.trans_le hg.1) (Bm g _ (rng g hg) (nmz _ _ true le_rfl)).1).1)
      (fun g hg => by
        have gp : 0 < g := w0.trans_le hg.1
        have sk : ∀ hor : Bool, |deriv (fun x => Pd M q μ m d J ⟨z 0, z 1, z 2, x, hor⟩ g) 0| ≤ CC := fun hor => by
          have := ((Bm g ⟨z 0, z 1, z 2, 0, hor⟩ (rng g hg) (nmz _ _ hor le_rfl)).2.2.2.2 ⟨0, 0, 0, 1, hor⟩ (by unfold Fld.nm; simp) rfl).2
          have e : (fun x : ℝ => Pd M q μ m d J (FHG.Fld.add ⟨z 0, z 1, z 2, 0, hor⟩ ⟨0, 0, 0, 1, hor⟩ x) g) = fun x => Pd M q μ m d J ⟨z 0, z 1, z 2, x, hor⟩ g := by
            funext x; simp only [FHG.Fld.add, mul_zero, add_zero, mul_one, zero_add]
          rw [e] at this; exact this
        have eq : ∀ hor : Bool, (fun g => Pd M q μ m d J ⟨z 0, z 1, z 2, 0, hor⟩ g) = fun g => Pd M q μ m d J ⟨z 0, z 1, z 2, 0, true⟩ g := fun hor => by
          funext g; cases hor
          · exact (i2 _ _ _ g).symm
          · rfl
        have use : ∀ hor : Bool, |Real.sinh (if hor then z 0 else z 1)| / (4 * M.τ) * deriv (fun g => Pd M q μ m d J ⟨z 0, z 1, z 2, 0, true⟩ g) g ^ 2 ≤ CC := fun hor => by
          have a := sk hor
          rw [(i1 _ _ _ hor g gp (Bm g _ (rng g hg) (nmz _ _ hor le_rfl)).1).2.2, eq hor, abs_mul, abs_div, abs_of_pos (show 0 < 4 * M.τ by positivity), abs_pow, sq_abs] at a
          exact a
        exact ⟨by simpa using use true, by simpa using use false⟩)
      (fun g hg h1 h2 hh l l0 l2 => by
        have gp : 0 < g := w0.trans_le hg.1
        have ny := nmz (l * h1) (l * h2) true (by nlinarith)
        have BB := Bm g _ (rng g hg) ny
        have D1 := (i1 _ _ _ _ g gp BB.1).2.1 h1 h2
        have D2 := (BB.2.2.2.2 ⟨h1, h2, 0, 0, true⟩ (by rw [fld_nm]; simp [hh]) rfl).2
        obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => Pd M q μ m d J ⟨x * h1, x * h2, z 2, 0, true⟩ g := ⟨_, rfl⟩
        have e : (fun x : ℝ => Pd M q μ m d J ⟨l * h1 + x * h1, l * h2 + x * h2, z 2, 0, true⟩ g) = fun x => G (l + x) := by
          funext x; rw [hG]; simp only [add_mul]
        have e' : (fun x : ℝ => Pd M q μ m d J (FHG.Fld.add ⟨l * h1, l * h2, z 2, 0, true⟩ ⟨h1, h2, 0, 0, true⟩ x) g) = fun x => G (l + x) := by
          funext x; rw [hG]; simp only [FHG.Fld.add, add_mul, mul_zero, add_zero]
        rw [e'] at D2; rw [e] at D1
        have e2 : deriv (fun x => G (l + x)) 0 = deriv G l := by rw [deriv_comp_const_add, add_zero]
        rw [e2] at D2
        have D3 : DifferentiableAt ℝ G l := by
          have h := DifferentiableAt.comp (x := l) (g := fun x => G (l + x)) (f := fun x => x - l) (by simpa using D1) (by fun_prop)
          have : (fun x => G (l + x)) ∘ (fun x => x - l) = G := by funext x; simp
          rwa [this] at h
        rw [hG] at D2 D3
        exact ⟨D3, D2⟩)
      (by
        have := i3 (z 2) (2 * wd F d) (wd F d) (by positivity) w1 w0.le (by linarith)
        rwa [show 2 * wd F d - wd F d = wd F d by ring, abs_of_pos w0] at this)
    have eof : (Fld.of z) = ⟨z 0, z 1, z 2, 0, true⟩ := rfl
    have K : |Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (2 * wd F d)) - Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (wd F d))| ≤ (d : ℝ) ^ (-((n + n' : ℕ) : ℝ)) / 2 := by
      rw [← lP, ← lP, ← mul_sub, abs_mul, abs_of_pos V0, eof]
      refine le_trans (mul_le_mul V2 key (abs_nonneg _) (by positivity)) (le_trans (le_of_eq ?_) b.ex)
      rw [hB]; ring
    have n'le : (d : ℝ) ^ (-((n + n' : ℕ) : ℝ)) ≤ (d : ℝ) ^ (-(n' : ℝ)) := by
      rw [pw, pw]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have d1 := δa n' (by omega)
    have pn' : 0 < (d : ℝ) ^ (-(n' : ℝ)) := by positivity
    have P := hp q qp μ m d J z ddp T I hz (fun g hg => LCall g (by rcases hg with rfl | rfl | rfl; exacts [Or.inl Gw, Or.inl G2w, Or.inr rfl])) x2 x3 (by
      obtain ⟨a1, a2⟩ := abs_le.1 n1; obtain ⟨a3, a4⟩ := abs_le.1 n2; obtain ⟨a5, a6⟩ := abs_le.1 K
      rw [abs_le]; constructor <;> linarith)
    have d3 := δa n (by omega)
    have pn : 0 < (d : ℝ) ^ (-(n : ℝ)) := by positivity
    obtain ⟨a1, a2⟩ := abs_le.1 n1; obtain ⟨a3, a4⟩ := abs_le.1 P
    rw [abs_le]; constructor <;> linarith
  refine ⟨fun g y hg hyn => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨x1, x2, x3, x4, x5⟩ := Bn g y hg hyn
    refine ⟨A g y hg hyn, x1, x2, x3, x4, fun h h1' h2 => ⟨(x5 h h1' h2).1, (x5 h h1' h2).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have c := C z hz
    have : Pd M q μ m d J (Fld.of z) (wd F d) - Pp M F q μ m d J z = (Real.log (M.Zex q.ε μ (2 * m) d J (Fld.of z) (wd F d)) - Real.log (Zp M F q μ m d J z).toReal) / V := by
      unfold Pd Pp; rw [← hV]; ring
    rw [this, abs_div, abs_of_pos V0, div_le_iff₀ V0]
    have pn : 0 < (d : ℝ) ^ (-(n : ℝ)) := by positivity
    nlinarith
  · have nz : n3 (0 : Fin 3 → ℝ) ≤ Cy * (d : ℝ) ^ (-F.γ) := by
      have : n3 (0 : Fin 3 → ℝ) = 0 := by unfold n3; simp
      rw [this]; positivity
    have c := C 0 nz
    have ez : Fld.of (0 : Fin 3 → ℝ) = Fld.zero := rfl
    have ez' : Fld.zero = ⟨0, 0, 0, 0, true⟩ := rfl
    have h3 := i3 0 (wd F d) 0 w0.le (by linarith) le_rfl zero_le_one
    rw [sub_zero, abs_of_pos w0, ← ez'] at h3
    have sq : 0 < wd F d ^ (1 / 2 : ℝ) := by positivity
    have ws : wd F d ≤ wd F d ^ (1 / 2 : ℝ) := by
      calc wd F d = wd F d ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge w0 (by linarith) (by norm_num)
    have h4 : V * |Pd M q μ m d J Fld.zero (wd F d) - Pd M q μ m d J Fld.zero 0| ≤ 1 := by
      have a1 : V * |Pd M q μ m d J Fld.zero (wd F d) - Pd M q μ m d J Fld.zero 0| ≤ (F.Cp * (d : ℝ) ^ 3) * (CI * wd F d ^ (1 / 2 : ℝ)) :=
        mul_le_mul V2 (h3.trans (mul_le_mul_of_nonneg_left ws hCI.le)) (abs_nonneg _) (by positivity)
      have a2 : (F.Cp * (d : ℝ) ^ 3) * (CI * wd F d ^ (1 / 2 : ℝ)) ≤ B * (d : ℝ) ^ 3 * wd F d ^ (1 / 2 : ℝ) := by
        have : F.Cp * CI ≤ B := by
          rw [hB]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have : 0 < M.τ * CC := by positivity
          linarith
        calc _ = (F.Cp * CI) * ((d : ℝ) ^ 3 * wd F d ^ (1 / 2 : ℝ)) := by ring
          _ ≤ B * ((d : ℝ) ^ 3 * wd F d ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
      linarith [b.ex, one (n + n')]
    have h5 := h1 q hq.right.right.right μ m d J (by omega) T I
    rw [ez, ← lP] at c
    rw [← abs_of_pos V0, ← abs_mul, mul_sub] at h4
    have o := one n
    have big : 1 ≤ F.Cp * (d : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le Cp1 (one_le_pow₀ (by linarith))
    have : (CB + C1 + 5) * F.Cp * (d : ℝ) ^ 2 = CB * (F.Cp * (d : ℝ) ^ 2) + C1 * F.Cp * (d : ℝ) ^ 2 + 5 * (F.Cp * (d : ℝ) ^ 2) := by ring
    have p : 0 ≤ CB * (F.Cp * (d : ℝ) ^ 2) := by positivity
    rw [← hV] at h5
    rw [this]
    obtain ⟨a1, a2⟩ := abs_le.1 c; obtain ⟨a3, a4⟩ := abs_le.1 h4; obtain ⟨a5, a6⟩ := abs_le.1 h5
    rw [abs_le]; constructor <;> linarith

end FHGR
#print axioms FHGR.big_ev
#print axioms FHGR.G9_of
