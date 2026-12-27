/-
FH.HX_WR: **`ExpM (modelP D pref)`**: Lemma B.8 with (B28) as Lemma G.15 uses it, for every prefix. Of the prefix only (A1) (`PotOkM`) is used. The slope `m` is bounded by the charge of the ground vectors of the finite tori
(`supp_line`). No axioms, no `sorry`.
-/
import FH.HX_WQ
import FH.HX_UK
import FH.HX_TZP
import FH.U_B8
import FH.U_G15
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX.Ex
open FH FHG FHGR FH.HX.Sh
/-- `weight_leF` with `|ν| ≤ 6` -/
theorem weight_le6 {P : Params} {Cμ : ℝ} (e0 : 0 ≤ P.ε₀) (e1 : P.ε₀ ≤ 1) (hμ : |P.μ| ≤ Cμ * P.ε₀) (hν : |P.ν| ≤ 6) {g : ℝ} (hg : 0 ≤ g) (g1 : g ≤ 1) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {Ψ : History → ℝ}
    {Q : Box} (hΨ : ∀ h, |Ψ h| ≤ P.ε₀ * (3 * Q.vol)) (w w' : Word) (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w w' pres ts ev ≤ er (∏ i, B.okRate P b Q (ev i)) * er (Real.exp ((2 * P.τ * |Cμ| + 14) * Q.vol)) := by
  let P' : Params := { P with ν := 1 }
  have h := BR.weight_leF (P := P') (Cμ := Cμ) ⟨e0, e1, hμ, by norm_num [P'], by norm_num [P']⟩ hg hb hΨ w w' pres ts ev
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have b2 : |b 2| ≤ 1 := (BR.abs_le_n3 b 2).trans hb
  have e : weight P g b Ψ Q w w' pres ts ev ≤ er (Real.exp (7 * Q.vol)) * weight P' g b Ψ Q w w' pres ts ev := by
    unfold weight
    dsimp only
    by_cases c : (∀ i, (ev i).ok Q.sites) ∧ ∃ v, run (allActs pres ts ev) w = some v ∧ ∀ x ∈ Q.sites, v x = w' x
    · rw [if_pos c, if_pos c, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have amp0 : ∀ i, 0 ≤ amplitude P g (ev i) := fun i => by have := P.hτ; cases ev i <;> simp only [amplitude] <;> positivity
      have ea : (∏ i, amplitude P' g (ev i)) = ∏ i, amplitude P g (ev i) := rfl
      rw [ea, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun i _ => amp0 i)
      simp only [Fin.sum_univ_three, current, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have : b 2 * (1 - P.ν) * Q.vol ≤ 7 * Q.vol := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) v0
        rw [abs_mul]
        have h1 : |1 - P.ν| ≤ 7 := by rw [abs_le] at hν ⊢; constructor <;> linarith [hν.1, hν.2]
        calc _ ≤ 1 * 7 := mul_le_mul b2 h1 (abs_nonneg _) zero_le_one
          _ = 7 := one_mul _
      show _ ≤ 7 * Q.vol + (P.τ * P.μ * _ + (_ + _ + b 2 * (_ - 1 * Q.vol)) + _)
      linarith
    · rw [if_neg c, if_neg c, mul_zero]
  refine e.trans ((mul_le_mul_left' h _).trans ?_)
  have g2 : er (g ^ B.nPin ev) ≤ 1 := by rw [ENNReal.ofReal_le_one]; exact pow_le_one₀ hg g1
  have e2 : (∏ i, B.okRate P' b Q (ev i)) = ∏ i, B.okRate P b Q (ev i) := rfl
  rw [e2]
  calc _ ≤ er (Real.exp (7 * Q.vol)) * (1 * er (∏ i, B.okRate P b Q (ev i)) * er (Real.exp (BR.cV P' Cμ * Q.vol))) := mul_le_mul_left' (mul_le_mul_right' (mul_le_mul_right' g2 _) _) _
    _ = er (∏ i, B.okRate P b Q (ev i)) * (er (Real.exp (7 * Q.vol)) * er (Real.exp (BR.cV P' Cμ * Q.vol))) := by ring
    _ = _ := by
      rw [show er (Real.exp (7 * Q.vol)) * er (Real.exp (BR.cV P' Cμ * Q.vol)) = er (Real.exp (7 * Q.vol) * Real.exp (BR.cV P' Cμ * Q.vol)) from (ENNReal.ofReal_mul (Real.exp_pos _).le).symm, ← Real.exp_add]
      congr 3; have : P'.τ = P.τ := rfl
      unfold BR.cV; rw [this]; ring
/-- the sum over histories in the Poisson process -/
theorem EPi_exp {P : Params} {b : Fin 3 → ℝ} {Q : Box} {Y l q : ℝ} (hW : B.totRate P b Q * 2 ≤ Y) (hY : 0 < Y) (hq : 0 < q) (hq1 : q ≤ 1) (hl : 0 < l) (hk : Y * (1 / l + 2 * q) ≤ 1 / 2) (hL : 1 ≤ Q.len) :
    B.EPi P b Q (fun fl => er (Real.exp (1 / 4 * Xo q fl))) ≤ er (2 * Real.exp (l * Q.len) + Real.exp (24 * Q.len * Y)) := by
  have t0 : 0 ≤ B.totRate P b Q := tsum_nonneg fun ev => BR.okRate_nonneg P b Q ev
  have e1 : ∑' ev, er (B.okRate P b Q ev) ≤ er (B.totRate P b Q) := by
    have hs : Summable fun ev => B.okRate P b Q ev := summable_of_ne_finset_zero (s := BR.evs Q.sites) fun ev h => by unfold B.okRate; rw [if_neg fun h' => h (BR.ok_mem h')]
    exact le_of_eq (ENNReal.ofReal_tsum_of_nonneg (fun ev => BR.okRate_nonneg P b Q ev) hs).symm
  have lt : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  set κ := 1 / l + 2 * q with hκ
  have κ0 : 0 < κ := by positivity
  have term : ∀ n : ℕ, ∑' ev : Fin n → FreeEvent, er (∏ i, B.okRate P b Q (ev i)) * ∫⁻ ts in simplex Q n, er (Real.exp (1 / 4 * Xo q ⟨n, ts, ev⟩)) ≤
      er (Real.exp (l * Q.len) * (1 / 2) ^ n) + er ((24 * Q.len * Y) ^ n / n.factorial) := fun n => by
    set T : ℝ≥0∞ := er 2 ^ n * (er (Real.exp (l * Q.len)) * er κ ^ n + er (24 * Q.len) ^ n / n.factorial) with hT
    have h1 : ∀ ev : Fin n → FreeEvent, er (∏ i, B.okRate P b Q (ev i)) * ∫⁻ ts in simplex Q n, er (Real.exp (1 / 4 * Xo q ⟨n, ts, ev⟩)) ≤ (∏ i, er (B.okRate P b Q (ev i))) * T := fun ev => by
      rw [show er (∏ i, B.okRate P b Q (ev i)) = ∏ i, er (B.okRate P b Q (ev i)) from ENNReal.ofReal_prod_of_nonneg fun i _ => BR.okRate_nonneg _ _ _ _]
      refine mul_le_mul_left' ?_ _
      have := Xo_int (q := q) (l := l) (a := Q.t0) (b := Q.t1) hq hq1 hl (by rw [lt]; exact hL) ev
      rw [lt] at this; exact this
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_right, BR.tsum_fin_prod (fun e => er (B.okRate P b Q e)) n]
    have e2 : (∑' ev, er (B.okRate P b Q ev)) ^ n * er 2 ^ n ≤ er Y ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (zero_le _) ((mul_le_mul_right' e1 _).trans ?_) n
      rw [show er (B.totRate P b Q) * er 2 = er (B.totRate P b Q * 2) from (ENNReal.ofReal_mul t0).symm]; exact ENNReal.ofReal_le_ofReal hW
    rw [hT, ← mul_assoc]
    refine (mul_le_mul_right' e2 _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [mul_left_comm, ← mul_pow, show er Y * er κ = er (Y * κ) from (ENNReal.ofReal_mul hY.le).symm, show er (Y * κ) ^ n = er ((Y * κ) ^ n) from (ENNReal.ofReal_pow (by positivity) n).symm,
        show er (Real.exp (l * Q.len)) * er ((Y * κ) ^ n) = er (Real.exp (l * Q.len) * (Y * κ) ^ n) from (ENNReal.ofReal_mul (Real.exp_pos _).le).symm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk n) (Real.exp_pos _).le)
    · rw [← mul_div_assoc, ← mul_pow, show er Y * er (24 * Q.len) = er (24 * Q.len * Y) by rw [mul_comm]; exact (ENNReal.ofReal_mul (by linarith)).symm, show er (24 * Q.len * Y) ^ n = er ((24 * Q.len * Y) ^ n) from (ENNReal.ofReal_pow (by positivity) n).symm,
        ← ENNReal.ofReal_natCast, er, ← ENNReal.ofReal_div_of_pos (by exact_mod_cast n.factorial_pos)]
  unfold B.EPi
  calc _ ≤ 1 * ∑' n : ℕ, (er (Real.exp (l * Q.len) * (1 / 2) ^ n) + er ((24 * Q.len * Y) ^ n / n.factorial)) := by
        refine mul_le_mul' ?_ (ENNReal.tsum_le_tsum term)
        rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
        have := mul_nonneg t0 Q.hlen.le; linarith
    _ = _ := by
        have y0 : 0 ≤ 24 * Q.len * Y := by have := Q.hlen; positivity
        rw [one_mul, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two.mul_left _), ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _),
          ← ENNReal.ofReal_add (tsum_nonneg fun n => by positivity) (tsum_nonneg fun n => by positivity), tsum_mul_left, tsum_geometric_two, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        congr 1; ring
/-- the potential on a box, types of Part G -/
theorem phi_bdG [FHGR.U.Item3] {ε : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε Φ) (h0 : 0 ≤ ε) {Q : Box} (hl : 1 ≤ Q.len) (ext : FHG.ExtM) (m : FHG.Marks) (h : History) :
    |FHG.PhiOnM Φ Q ext m h| ≤ ε * (3 * Q.vol) := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BR.cells_card hl) h0)
  obtain ⟨β, n1, n2⟩ := hΦ.norm
  cases ext with
  | open_ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X h m) (fun X => n1 X h m) n2 (BR.cellsOf Q) Q.inside fun X hX h0 => BR.inside_cell hX fun hh => h0 (by rw [hh]; exact hΦ.empty _ _)).2
  | cond h₀ m₀ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X (merge h₀ h) (m₀ ++ m)) (fun X => n1 X _ _) n2 (BR.cellsOf Q) Q.meets fun X hX _ => BR.meets_cell hX).2
section m
open FH.HI FH.HR FH.HX.U FH.P
variable {D : HI.Local}
/-- the subgradients of `p_∞` are bounded -/
theorem sub_bd (hD : D.Good) (pref) : ∃ e1 > 0, ∀ ε, 0 < ε → ε ≤ e1 → ∀ μ m, |μ| ≤ 1 / 2 → FHG.IsSub (FH.P.modelP D pref) ε μ m → |m| ≤ 3 := by
  obtain ⟨e, he, C, hC, h⟩ := FH.HX.Pm.G_1_modelP hD pref
  refine ⟨e, he, fun ε e0 e1 μ m hμ hs => ?_⟩
  have lim : ∀ μ, |μ| ≤ 1 → Tendsto (fun k : ℕ => -gs (Hmu D (2 * k + 3 + 1) ε μ) / Nn (2 * k + 3 + 1)) atTop (𝓝 (FHG.pinf (FH.P.modelP D pref) ε μ)) := fun μ h1 => by
    have := ((h ε e0 e1).2 μ h1 4 (by decide) le_rfl 1 le_rfl).1
    refine ((tendsto_add_atTop_iff_nat 2).2 this).congr fun k => ?_
    show (layP D ε (FHG.tor (2 * k + 3 + 1))).pr0 μ 0 0 = _
    rw [pr0_tor (D := D) ε μ 0 (2 * k + 3) (by omega)]; simp [neg_div]
  have lip : ∀ μ μ', |μ| ≤ 1 → |μ'| ≤ 1 → FHG.pinf (FH.P.modelP D pref) ε μ' ≤ FHG.pinf (FH.P.modelP D pref) ε μ + 3 * |μ' - μ| := fun μ μ' h1 h2 => by
    refine le_of_tendsto_of_tendsto' (lim μ' h2) ((lim μ h1).add_const _) fun k => ?_
    obtain ⟨m, m1, m2⟩ := supp_line D (2 * k + 3 + 1) ε μ'
    have := m2 μ
    have h3 : |m * (μ - μ')| ≤ 3 * |μ' - μ| := by rw [abs_mul, abs_sub_comm μ]; exact mul_le_mul_of_nonneg_right m1 (abs_nonneg _)
    have := (abs_le.1 h3).1
    linarith
  obtain ⟨m1, m2⟩ := abs_le.1 hμ
  have a1 := hs 1 (by norm_num); have a2 := hs (-1) (by norm_num)
  have b1 := lip μ 1 (by linarith) (by norm_num); have b2 := lip μ (-1) (by linarith) (by norm_num)
  rw [abs_of_pos (by linarith)] at b1; rw [abs_of_neg (by linarith)] at b2
  rw [abs_le]; constructor
  · have : -m * (1 + μ) ≤ 3 * (1 + μ) := by linarith
    have := le_of_mul_le_mul_right this (by linarith); linarith
  · have : m * (1 - μ) ≤ 3 * (1 - μ) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
end m
/-- what Lemma B.8 reads of `prm`: bounded slope and centre -/
theorem prm_bd [FHGR.U.Item3] {D : HI.Local} (hD : D.Good) (pref) : ∃ t : Thr, ∀ F : Fix3, FHGR.U.Adm3 F → ∀ q : Par, q.Ok F t → ∀ (s μ m : ℝ), 1 ≤ s → InI (FH.P.modelP D pref) F q s μ → Sub (FH.P.modelP D pref) q.ε μ m →
    0 ≤ q.ε₀ ∧ q.ε₀ ≤ 1 ∧ |μ| ≤ 2 * q.ε₀ ∧ |2 * m| ≤ 6 := by
  obtain ⟨e1, he, h⟩ := sub_bd hD pref
  refine ⟨⟨1, fun _ _ _ _ => 1, e1, he⟩, fun F hF q hq s μ m hs hi hm => ?_⟩
  have e0 := hq.e0
  have L1 : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have e4 : q.ε₀ ≤ 1 / 4 := by
    refine e0.2.1.trans ?_
    have h1 : Real.exp (-(4 * q.Λ ^ 2)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    refine h1.trans ?_
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
  have hγ : 0 ≤ F.δμ := by unfold Fix3.δμ; have := hF.ok.gpos; linarith
  have mu : |μ| ≤ 2 * q.ε₀ := by
    unfold InI at hi
    have h1 : s ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
    have h2 : (FH.P.modelP D pref).cμ = 1 := rfl
    rw [h2, one_mul] at hi
    have := mul_le_mul_of_nonneg_left h1 e0.1.le
    linarith
  refine ⟨e0.1.le, by linarith, mu, ?_⟩
  have := h q.ε hq.e.1 hq.e.2.2.2 μ m (by linarith) hm.1
  rw [abs_mul, abs_two]; linarith
theorem expM_proof [FHGR.U.Item3] {D : HI.Local} (hD : D.Good) (pref) : FHGR.U.ExpM (FH.P.modelP D pref) := by
  obtain ⟨t, ht⟩ := prm_bd hD pref
  have τ0 := hD.τpos
  set A0 : ℝ := 1056 * D.τ * 129 ^ 2 with hA0
  have A00 : 0 < A0 := by positivity
  refine ⟨16 * A0 + 1, by positivity, 1 / 4, by norm_num, (4 * D.τ + 14) * 129 ^ 2 + A0 + 48 * A0 + 2, by positivity, fun F hF hτ => ⟨t, fun q hq μ m Q lam ext b z0 hs hQ hw hb z00 z01 hi hsub hP => ?_⟩⟩
  obtain ⟨e0, e1, hμ, hν⟩ := ht F hF q hq Q.s μ m hs hi hsub
  have hτ : F.X.P₀.τ = D.τ := hτ
  set P := prm (FH.P.modelP D pref) F q μ m with hPd
  have Pτ : P.τ = D.τ := hτ
  obtain ⟨-, L12, L1s, len⟩ := hQ
  have b0v : (b₀ : ℝ) = 256 := by norm_num [b₀]
  have hL1 : (Q.L1 : ℝ) ≤ 129 * Q.s := by have := (abs_le.1 L1s).2; rw [b0v] at this; linarith
  have hA : (Q.L1 : ℝ) * Q.L2 ≤ 129 ^ 2 * Q.s ^ 2 := by
    rw [← L12]; have : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
    nlinarith
  have hV : Q.vol ≤ 129 ^ 2 * Q.s ^ 3 := by
    unfold Box.vol; rw [len]
    calc _ ≤ 129 ^ 2 * Q.s ^ 2 * Q.s := mul_le_mul_of_nonneg_right hA (by linarith)
      _ = _ := by ring
  have hl1 : 1 ≤ Q.len := by rw [len]; exact hs
  have s0 : 0 < Q.s := by linarith
  have rate : B.totRate P b Q ≤ A0 * Q.s ^ 2 := by
    refine (BR.totRate_le P hb Q).trans ?_
    rw [Pτ, hA0]
    calc _ ≤ 1056 * D.τ * (129 ^ 2 * Q.s ^ 2) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  have hΨ : ∀ h, |FHG.PhiOnM (Pref (FH.P.modelP D pref) F q μ Q.s) Q ext [] h| ≤ P.ε₀ * (3 * Q.vol) := fun h => phi_bdG hP e0 hl1 ext [] h
  have w : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), 1 * weight P z0 b (FHG.PhiOnM (Pref (FH.P.modelP D pref) F q μ Q.s) Q ext []) Q lam.wlo lam.whi lam.timed ts ev ≤ er (∏ i, B.okRate P b Q (ev i)) * er (Real.exp ((2 * P.τ * |2| + 14) * Q.vol)) := fun n ts ev => by
    rw [one_mul]; exact weight_le6 (P := P) (Cμ := 2) e0 e1 hμ hν z00 z01 hb hΨ _ _ _ ts ev
  set qq := Q.s ^ (-2 : ℝ) / (16 * A0 + 1) with hqq
  have sq : Q.s ^ (-2 : ℝ) = (Q.s ^ 2)⁻¹ := by rw [Real.rpow_neg s0.le]; norm_num
  have q0 : 0 < qq := by positivity
  have s2 : 1 ≤ Q.s ^ 2 := one_le_pow₀ hs
  have s3 : 1 ≤ Q.s ^ 3 := one_le_pow₀ hs
  have q1 : qq ≤ 1 := by
    rw [hqq, sq, div_le_one (by positivity)]
    have := inv_le_one_of_one_le₀ s2; linarith
  have k := BR.kernelF_le (P := P) (g := z0) (w := lam.wlo) (w' := lam.whi) (pres := lam.timed) (f := fun fl => er (Real.exp (1 / 4 * Xo qq fl))) hb ENNReal.one_ne_top w
  have ep := EPi_exp (P := P) (b := b) (Q := Q) (Y := 2 * A0 * Q.s ^ 2) (l := 8 * A0 * Q.s ^ 2) (q := qq) (by linarith) (by positivity) q0 q1 (by positivity) (by
    rw [hqq, sq]
    have : 2 * A0 * Q.s ^ 2 * (1 / (8 * A0 * Q.s ^ 2) + 2 * ((Q.s ^ 2)⁻¹ / (16 * A0 + 1))) = 1 / 4 + 4 * A0 / (16 * A0 + 1) := by field_simp; ring
    rw [this]
    have : 4 * A0 / (16 * A0 + 1) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith) hl1
  rw [one_mul] at k
  refine k.trans ((mul_le_mul_left' ep _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [len, Pτ, abs_two]
  have x1 : Real.exp (8 * A0 * Q.s ^ 2 * Q.s) ≤ Real.exp (48 * A0 * Q.s ^ 3) := Real.exp_le_exp.2 (by have : 0 ≤ A0 * Q.s ^ 3 := by positivity
                                                                                                      nlinarith)
  have x2 : Real.exp (24 * Q.s * (2 * A0 * Q.s ^ 2)) = Real.exp (48 * A0 * Q.s ^ 3) := by congr 1; ring
  have x3 : (3 : ℝ) ≤ Real.exp (2 * Q.s ^ 3) := by linarith [Real.add_one_le_exp (2 * Q.s ^ 3)]
  rw [x2]
  have pe := Real.exp_pos (48 * A0 * Q.s ^ 3)
  calc _ ≤ Real.exp ((2 * D.τ * 2 + 14) * Q.vol + 1056 * D.τ * Q.vol) * (Real.exp (2 * Q.s ^ 3) * Real.exp (48 * A0 * Q.s ^ 3)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    _ = Real.exp ((2 * D.τ * 2 + 14) * Q.vol + 1056 * D.τ * Q.vol + (2 * Q.s ^ 3 + 48 * A0 * Q.s ^ 3)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 4 * D.τ + 14 + 1056 * D.τ by positivity)
      rw [hA0]; nlinarith
end FH.HX.Ex
#print axioms FH.HX.Ex.expM_proof
