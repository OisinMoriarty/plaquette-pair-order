/-
FH.U_G9: the derivations of FH.GR_9, FH.GR_9b for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_G8
import FH.GR_9b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- NAMED. Proposition C.10 and Lemma C.8 at real fields: (LC_k), `k ≤ i`, at `y = 0` give (C17) for stage `i` at `|y| ≤ C_y d^{-γ}` -/
def C10y (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (i : ℕ)
  (g : ℝ) (y : Fld), d0 ≤ d → InI M F q d μ → G11 F d g → i < Jd F q d → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → (∀ k ≤ i, LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i y g
/-- NAMED. REPAIRED: (LC_i) for all stages of the prefix (then (A1) by Theorem C.11); graphs without isolated nodes. *Flag step* and *Edge step* of (a): (Fa), (Ta) at all sides `u ≤ d/2`, screened trial cubes on the torus by Theorem B.13 -/
def TopStep (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ Clow C' : ℝ, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ) (g : ℝ)
  (y : Fld), d0 ≤ d → TorOk F d J → InI M F q d μ → G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
  (∀ i < Jd F q d, LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) → (∀ u, s₀ ≤ u → u ≤ d / 2 → Loc7 rk M F q Clow C' μ m (Jd F q d) y g u) →
  C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J
/-- NAMED. REPAIRED: `m ∈ ∂p_∞(μ)` (else `∂_v P` is not bounded), and (LC_i) for all stages of the prefix. Theorem C.11(e) with (C22), Theorem C.12(d), count moment: (b) from (a) -/
def TraceB (rk : RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ Clow > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ),
  d0 ≤ d → TorOk F d J → InI M F q d μ → Sub M q.ε μ m →
  (∀ g, (G11 F d g ∨ g = 0) → ∀ i < Jd F q d, LC rk M F q μ m i g (q.Λ + 1) 1 Clow) →
  (∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J) →
  ∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
    0 < M.Zex q.ε μ (2 * m) d J y g ∧ ZPhi M F q μ m d J y g ≠ 0 ∧ ZPhi M F q μ m d J y g ≠ ⊤ ∧
    |M.Zex q.ε μ (2 * m) d J y g / (ZPhi M F q μ m d J y g).toReal - 1| ≤ (d : ℝ) ^ (-(n : ℝ)) ∧
    ∀ h : Fld, h.nm ≤ 1 → h.hor = y.hor →
      |deriv (fun x => Pd M q μ m d J (y.add h x) g) 0 - deriv (fun x => PPhi M F q μ m d J (y.add h x) g) 0| ≤ (d : ℝ) ^ (-(n : ℝ)) ∧
      |deriv (fun x => Pd M q μ m d J (y.add h x) g) 0| ≤ C * F.Cp
/-- NAMED. *Steps 2, 3 of (c)*, by Theorem C.13 on the torus and C.12(b): if `log Z^Φ_per` at the rates `w, 2w` agree, pins are absent at rate `w` -/
def PinOff (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ Clow > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ n' : ℕ, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ)
  (z : Fin 3 → ℝ), d0 ≤ d → TorOk F d J → InI M F q d μ → n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
  (∀ g, g = wd F d ∨ g = 2 * wd F d ∨ g = 0 → ∀ i < Jd F q d, LC rk M F q μ m i g (q.Λ + 1) 1 Clow) →
  ZPhi M F q μ m d J (Fld.of z) (wd F d) ≠ 0 → ZPhi M F q μ m d J (Fld.of z) (wd F d) ≠ ⊤ →
  |Real.log (ZPhi M F q μ m d J (Fld.of z) (2 * wd F d)).toReal - Real.log (ZPhi M F q μ m d J (Fld.of z) (wd F d)).toReal| ≤ (d : ℝ) ^ (-(n' : ℝ)) →
  |Real.log (ZPhi M F q μ m d J (Fld.of z) (wd F d)).toReal - Real.log (Zp M F q μ m d J z).toReal| ≤ (d : ℝ) ^ (-(n : ℝ))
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
  obtain ⟨κ0, ξ0, γ0⟩ := exps9 hF.ok
  obtain ⟨t8, h8⟩ := h8 F hF hτ s₀
  obtain ⟨C17c, ty, hy⟩ := hy Clow Cl0 F hF hτ
  obtain ⟨C', -, CK, hCK, t7, h7⟩ := h7 Clow (le_max_left _ _) F hF hτ s₀ C17c
  obtain ⟨ta, ha⟩ := ha F hF hτ s₀ Clow C'
  obtain ⟨tb, hb⟩ := hb F hF hτ Clow Cl0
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
  obtain ⟨d2, hd2⟩ := big_ev hF.ok hCK B0 (n + n')
  refine ⟨max (max (max dy d7) (max da dp)) (max (max db db') (max d2 8)), fun q hq μ m d J hd H => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨ddy, dd7⟩, dda, ddp⟩, ⟨ddb, ddb'⟩, dd2, dd8⟩ := hd
  obtain ⟨T, I, SB, N⟩ := H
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
    LC.mono (R0.trans (Rj_ge hF.ok R0 j)) (h8 q q8 μ m d g I hg (N.mono b.lg) j hj) (le_max_right _ _)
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
    refine ha q qa μ m d J g y dda T I hg hyn (fun i hi' => ⟨LCall g (Or.inl hg) i hi', LCall 0 (Or.inr rfl) i hi'⟩) fun u u1 u2 => h7 q q7 μ m d g y (Jd F q d) u dd7 hg hyn I le_rfl u1 u2 (Or.inr rfl)
      (fun i hi' _ => ⟨LCall g (Or.inl hg) i hi', LCall 0 (Or.inr rfl) i hi'⟩) (fun i hi' _ => ⟨c17 y hyn i hi', c17 _ z0 i hi'⟩)
      (N.mono ((min_le_right _ _).trans lg))
  have Bn := hbn q qb μ m d J ddb T I SB LCall A
  have Bm := hbm q qb μ m d J ddb' T I SB LCall A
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

end FHGR.U
#print axioms FHGR.U.G9_of
