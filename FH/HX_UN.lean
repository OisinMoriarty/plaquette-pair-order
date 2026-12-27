/-
FH.HX_UN: the Jensen step of Lemma G.13, part 3: `jen_of : Jen13 rk M` from Theorem G.8, Proposition C.10 and `PrefSy` (the prefix AT A NONZERO FIELD is zero at stage 0 and measurable in the times).
As encoded, `Jen13` says nothing about the prefix at `(y,g) ≠ (0,0)`; without `PrefSy` it cannot be derived. No axioms, no `sorry`.
-/
import FH.HX_UM
import FH.X_G
import FH.P_Model
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX.U
open FH FHG FHGR.U FHGR.U.W FHGR.U.X
open FHGR (Rj_ge big_ev)
variable [FHGR.U.Item3]
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {q : Par}

/-- GLUE (definition of the prefix, C.4; Theorem C.11, measurability): at the rates and fields of G.13 the prefix is zero at stage `0`, and its functions are measurable in the times. No size, no hypothesis (LC), no symmetry -/
def PrefSy (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ (d : ℕ), d0 ≤ d → InI M F q d μ → ∀ (g : ℝ) (y : Fld), G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
  (∀ X h mk, M.pref F q μ 0 y g X h mk = 0) ∧
  ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => M.pref F q μ (Jd F q d) y g X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m

/-- **(A1), size, at a field**: from (C17) for the stages `< J` -/
theorem norm_of (hF : Adm3 F) (C : ℝ) : ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ (J : ℕ) (y : Fld) (g : ℝ), (∀ X h mk, M.pref F q μ 0 y g X h mk = 0) → (∀ i < J, C17 M F q C μ i y g) →
    ∃ β : Finset Cell → ℝ, (∀ X h m, |M.pref F q μ J y g X h m| ≤ β X) ∧ ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ q.ε₀ := by
  classical
  obtain ⟨x0, x1, hx⟩ := stage_term (C := C) hF.ok.s.1
  have hρ := hF.ok.s.2.1
  set G := (1 - F.rh⁻¹)⁻¹ with hG
  have ρi : F.rh⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ρ0 : 0 < F.rh⁻¹ := inv_pos.2 (by linarith)
  have G0 : 0 < G := inv_pos.2 (by linarith)
  refine ⟨⟨0, fun _ _ _ e => max x0 (G / e), 1, one_pos⟩, fun q hq μ J y g z0 h => ?_⟩
  have R := hq.R.2
  simp only [max_le_iff] at R
  have R0 := R0_pos hq
  have e0 := hq.e0.1
  have hb : ∀ i, ∃ β : Finset Cell → ℝ, i < J → (∀ X h mk, |M.pref F q μ (i + 1) y g X h mk - M.pref F q μ i y g X h mk| ≤ β X) ∧
      ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ (Rj F q i)⁻¹ := by
    intro i
    by_cases hi : i < J
    · obtain ⟨β, b1, b2⟩ := h i hi
      refine ⟨β, fun _ => ⟨b1, fun z S hS => (b2 z S hS).trans ?_⟩⟩
      have r := Rj_ge hF.ok R0.le i
      have r0 := Rj_pos hF.ok R0 i
      calc _ ≤ |C| * Rj F q i ^ (15 : ℝ) * Real.exp (-(Rj F q i ^ F.νt)) := by gcongr; exact le_abs_self _
        _ ≤ _ := hx _ (R.1.trans r)
        _ ≤ 1 * (Rj F q i)⁻¹ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by have : 0 ≤ Rj F q i ^ F.νt := by positivity
                                                                                      linarith)) (by positivity)
        _ = _ := one_mul _
    · exact ⟨0, fun h => absurd h hi⟩
  choose β hβ using hb
  have tel : ∀ n ≤ J, ∀ X h mk, |M.pref F q μ n y g X h mk| ≤ ∑ i ∈ Finset.range n, β i X := by
    intro n
    induction n with
    | zero => intro _ X h mk; rw [z0]; simp
    | succ n ih =>
      intro hn X h mk
      rw [Finset.sum_range_succ]
      have a := (hβ n (by omega)).1 X h mk
      have b := ih (by omega) X h mk
      have := abs_add_le (M.pref F q μ n y g X h mk) (M.pref F q μ (n + 1) y g X h mk - M.pref F q μ n y g X h mk)
      rw [add_sub_cancel] at this
      linarith
  refine ⟨fun X => ∑ i ∈ Finset.range J, β i X, fun X h mk => tel J le_rfl X h mk, fun z S hS => ?_⟩
  calc ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * ∑ i ∈ Finset.range J, β i X = ∑ i ∈ Finset.range J, ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β i X := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun X _ => Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range J, (Rj F q i)⁻¹ := Finset.sum_le_sum fun i hi => (hβ i (Finset.mem_range.1 hi)).2 z S hS
      _ = q.R₀⁻¹ * ∑ i ∈ Finset.range J, F.rh⁻¹ ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by unfold Rj; rw [mul_inv, inv_pow]
      _ ≤ q.R₀⁻¹ * G := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hG, ← tsum_geometric_of_lt_one ρ0.le ρi]
          exact (summable_geometric_of_lt_one ρ0.le ρi).sum_le_tsum _ fun _ _ => by positivity
      _ ≤ q.ε₀ := by
          have := R.2; rw [div_le_iff₀ e0] at this
          rw [inv_mul_le_iff₀ R0]; linarith

lemma fe_nm {e : ℝ × ℝ} {hor : Bool} (ue : UE e hor) (b s : ℝ) : (fe e hor b s).nm = Real.sqrt (b ^ 2 + s ^ 2) := by
  unfold Fld.nm fe; congr 1; have := ue.1; simp only; linear_combination b ^ 2 * this
set_option maxHeartbeats 2000000 in
/-- the Jensen step from size and measurability of the prefix on the ball `|y| ≤ 2 C_y d^{-γ}` -/
theorem jen_core (hM : 0 < M.τ) (hc : |M.cμ| ≤ 1) (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) {Cy : ℝ} (hCy : 0 < Cy) : ∃ d0 : ℕ, ∀ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d → TorOk F d J → InI M F q d μ →
    ∀ e2, Eps2 M F q μ d J e2 → ∀ e hor b g s, UE e hor → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
    (∀ y : Fld, y.nm ≤ 2 * Cy * (d : ℝ) ^ (-F.γ) → PotM q.ε₀ (M.pref F q μ (Jd F q d) y g)) →
    let P := fun b s => PPhi M F q μ m d J (fe e hor b s) g
    P 0 0 ≤ (P b 0 + P (-b) 0) / 2 + (96 * CT M.τ + 1) * e2 * b ^ 2 ∧
    P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + (96 * CT M.τ + 1) * s ^ 2 + (96 * CT M.τ + 1) * e2 * (b ^ 2 + s ^ 2) := by
  have γ0 := hF.ok.gpos
  obtain ⟨d1, hd1⟩ := log_pow_small γ0 (11 * F.M) (show 0 < 2 * Cy by positivity)
  obtain ⟨d2, hd2⟩ := log_pow_small γ0 0 (show 0 < 32 * Cy by positivity)
  refine ⟨max (max d1 d2) 1, fun t q hq μ m d J hd T I e2 E e hor b g s ue hbs hg hP => ?_⟩
  simp only [max_le_iff] at hd
  have dd : (1 : ℝ) ≤ d := by exact_mod_cast hd.2
  have dp : (0 : ℝ) < d := by linarith
  have dn : 0 < d := hd.2
  have Jn : 0 < J := lt_of_lt_of_le dn T.2.2.1
  have J0 : (0:ℝ) < J := by exact_mod_cast Jn
  have x0 : 0 < (d : ℝ) ^ (-F.γ) := by positivity
  have x1 : (d : ℝ) ^ (-F.γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos dd (by linarith)
  set r := 2 * Cy * (d : ℝ) ^ (-F.γ) with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 16 := by have := hd2 d hd.1.2; rw [Real.rpow_zero, mul_one] at this; rw [hr]; linarith
  have rl : r ≤ Real.log (2 + d) ^ (-11 * F.M) := by
    have l0 : 0 < Real.log (2 + (d:ℝ)) := Real.log_pos (by linarith)
    have := hd1 d hd.1.1
    rw [show -11 * F.M = -(11 * F.M) by ring, Real.rpow_neg l0.le, ← one_div, le_div_iff₀ (by positivity)]; exact this
  have nb : ∀ b s : ℝ, b ^ 2 + s ^ 2 ≤ r ^ 2 → (fe e hor b s).nm ≤ r := fun b s h => by
    rw [fe_nm ue]; exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq r0.le)
  have V0 : 0 < tvol d J := by unfold tvol; positivity
  have ad : ∀ b s b' s' x, (fe e hor b s).add (fe e hor b' s') x = fe e hor (b + x * b') (s + x * s') := fun b s b' s' x => by
    unfold fe Fld.add; congr 1 <;> ring
  have e20 : 0 ≤ e2 := by
    have h := E g (fe e hor 0 0) (fe e hor r 0) hg rfl ((nb 0 0 (by simpa using sq_nonneg r)).trans rl) ((nb r 0 (by simp)).trans rl) (fun _ => .e) [] []
    have h' := (abs_nonneg _).trans h
    rw [fe_nm ue, Real.sq_sqrt (by positivity)] at h'
    by_contra hc; push_neg at hc
    have : e2 * (r ^ 2 + 0 ^ 2) * tvol d J < 0 := by
      have : 0 < (r ^ 2 + 0 ^ 2) * tvol d J := by positivity
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hc this
    linarith
  have ee := ue.1
  have H : Hy (prm M F q μ m) g d J e (fun b s => M.pref F q μ (Jd F q d) (fe e hor b s) g) q.ε₀ e2 r :=
    { hd := dn, hJ := Jn, g0 := (Real.exp_pos _).le.trans hg.1, g2 := hg.2.trans (by linarith)
      t0 := by show 0 ≤ F.X.P₀.τ; rw [hτ]; exact hM.le
      mu := by
        show |μ| ≤ 2
        have e0 := hq.e0.1
        have e1 : q.ε₀ ≤ 1 := hq.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ]))
        have p : (d:ℝ) ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos dd (by unfold Fix3.δμ; linarith)
        have p0 : 0 ≤ (d:ℝ) ^ (-F.δμ) := by positivity
        have c1 := (le_abs_self _).trans hc
        have k : M.cμ * q.ε₀ ≤ 1 := by nlinarith
        have k2 : M.cμ * q.ε₀ * (d:ℝ) ^ (-F.δμ) ≤ 1 := by nlinarith
        have : |μ| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * (d:ℝ) ^ (-F.δμ) := I
        linarith
      e1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg e.2]
      e2' := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg e.1]
      r0 := r0, r1 := r1
      eps := hq.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ]))
      ok := fun b s h => hP _ (nb b s h)
      e20 := e20
      c23 := fun b s b' s' h1 h2 h3 h4 w n ev ts => by
        have := E g (fe e hor b s) (fe e hor b' s') hg rfl ((nb b s h1).trans rl) ((nb b' s' h2).trans rl) (perW w) (FH.P.TH d J (perW w) ts ev).base Graph.empty.marks
        rw [ad, ad, fe_nm ue, Real.sq_sqrt (by positivity), one_mul, one_mul, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
        exact this }
  have hbs4 : 4 * (b ^ 2 + s ^ 2) ≤ r ^ 2 := by
    have := Real.sqrt_le_iff.mp hbs
    calc 4 * (b ^ 2 + s ^ 2) ≤ 4 * (Cy * (d : ℝ) ^ (-F.γ)) ^ 2 := by linarith [this.2]
      _ = _ := by rw [hr]; ring
  have b2 := sq_nonneg b; have s2 := sq_nonneg s
  have LP : ∀ b s : ℝ, |s| ≤ 1 / 8 → PPhi M F q μ m d J (fe e hor b s) g = LL (prm M F q μ m) g d J (EE (prm M F q μ m) d J e hor (fun b s => M.pref F q μ (Jd F q d) (fe e hor b s) g) b s 0) / tvol d J := fun b s hs => by
    unfold PPhi ZPhi LL
    rw [← Zper_JJ _ _ _ _ _ _ (fun b s => M.pref F q μ (Jd F q d) (fe e hor b s) g) hs]
  have s0 : |(0:ℝ)| ≤ 1 / 8 := by rw [abs_zero]; norm_num
  have s1 : |2 * s| ≤ 1 / 8 := (H.s8 (b := 0) (s := 2 * s) (by linarith)).2.trans (by norm_num)
  have g1 := H.g26 (hor := hor) (b := b) (by linarith)
  have g2 := H.g27 (hor := hor) hbs4
  have τe : (prm M F q μ m).τ = M.τ := hτ
  rw [τe] at g2
  have C0 := CT_pos hM.le
  have DD : deriv (fun s => PPhi M F q μ m d J (fe e hor b s) g) 0 = deriv (fun s => LL (prm M F q μ m) g d J (EE (prm M F q μ m) d J e hor (fun b s => M.pref F q μ (Jd F q d) (fe e hor b s) g) b s 0)) 0 / tvol d J := by
    rw [← deriv_div_const]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 1 / 8 by norm_num)] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact LP b x hx.le
  have Ve : (d : ℝ) ^ 2 * J = tvol d J := rfl
  rw [Ve] at g1 g2
  dsimp only
  rw [DD, LP 0 0 s0, LP b 0 s0, LP (-b) 0 s0, LP (2 * b) 0 s0, LP 0 (2 * s) s1]
  constructor
  · have k := div_le_div_of_nonneg_right g1 V0.le
    refine k.trans ?_
    rw [add_div, mul_div_assoc _ (tvol d J), div_self V0.ne', mul_one]
    have : e2 * b ^ 2 / 2 ≤ (96 * CT M.τ + 1) * e2 * b ^ 2 := by have := mul_nonneg e20 b2; nlinarith [mul_nonneg C0.le this]
    refine (add_le_add_left this _).trans (le_of_eq ?_); ring
  · have k := div_le_div_of_nonneg_right g2 V0.le
    have l : ∀ A B x : ℝ, (A + s * B) / x = A / x + s * (B / x) := fun A B x => by ring
    rw [l] at k
    refine k.trans ?_
    rw [add_div, mul_div_assoc _ (tvol d J), div_self V0.ne', mul_one]
    have : 96 * CT M.τ * s ^ 2 + e2 * (b ^ 2 + s ^ 2) ≤ (96 * CT M.τ + 1) * s ^ 2 + (96 * CT M.τ + 1) * e2 * (b ^ 2 + s ^ 2) := by
      have := mul_nonneg e20 (add_nonneg b2 s2); nlinarith [mul_nonneg C0.le this]
    refine (add_le_add_left this _).trans (le_of_eq ?_); ring
/-- **The Jensen step of Lemma G.13** from G.8, C.10 and `PrefSy` -/
theorem jen_of (hM : 0 < M.τ) (hc : |M.cμ| ≤ 1) (h8 : G_8S rk M) (hy : C10yS rk M) (hs : PrefSy M) : Jen13 rk M := by
  obtain ⟨C8, hC8, h8⟩ := h8
  refine ⟨96 * CT M.τ + 1, by have := CT_pos hM.le; positivity, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t8, h8⟩ := h8 F hF hτ s₀
  obtain ⟨C17c, ty, hy⟩ := hy C8 hC8 F hF hτ
  obtain ⟨tn, hn⟩ := norm_of (M := M) hF C17c
  obtain ⟨ts, hs⟩ := hs F hF hτ
  refine ⟨1, one_pos, (t8.sup ty).sup (tn.sup ts), fun Cy hCy => ?_⟩
  obtain ⟨dy, hy⟩ := hy (2 * Cy) (by positivity)
  obtain ⟨ds, hs⟩ := hs (2 * Cy) (by positivity)
  obtain ⟨dc, hj⟩ := jen_core hM hc hF hτ hCy
  obtain ⟨d2, hd2⟩ := big_ev hF.ok one_pos one_pos 1
  refine ⟨max (max dy ds) (max dc d2), fun q hq μ m d J hd H e2 E e hor b g s ue hbs hg => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨T, I, SB, N⟩ := H
  have lc := h8 q hq.left.left μ m d g I SB (Or.inl hg) (N.mono (hd2 d hd.2.2).lg)
  refine hj _ q hq μ m d J hd.2.1 T I e2 E e hor b g s ue hbs hg fun y hyn => ?_
  obtain ⟨z0, me⟩ := hs q hq.right.right μ d hd.1.2 I g y hg hyn
  exact ⟨hn q hq.right.left μ _ y g z0 fun i hi => hy q hq.left.right μ m d i g y hd.1.1 I SB hg hi hyn fun k hk => lc k (hk.trans_lt hi), me⟩
/-- for the definite model -/
theorem jen_modelP {D : FH.HI.Local} (hD : D.Good) {pref} (h8 : G_8S rk (FH.P.modelP D pref)) (hy : C10yS rk (FH.P.modelP D pref)) (hs : PrefSy (FH.P.modelP D pref)) : Jen13 rk (FH.P.modelP D pref) :=
  jen_of hD.τpos (by show |(1:ℝ)| ≤ 1; simp) h8 hy hs
/-- **the field `jen` of the list** from its other fields (`PartBC`, `RestG9`) and `PrefSy` -/
theorem jen_field {rk₀ : FH.B.RankRule} {D : FH.HI.Local} (hD : D.Good) {pref} (h : FHGR.U.W.PartBC rk₀ (FH.P.modelP D pref)) (r : FHGR.U.X.RestG9 (FH.T.pull (FH.W.rkF rk₀)) (FH.P.modelP D pref))
    (hs : PrefSy (FH.P.modelP D pref)) : Jen13 (FH.T.pull (FH.W.rkF rk₀)) (FH.P.modelP D pref) :=
  jen_modelP hD (FHGR.U.X.G_9_of h r).1 (FHGR.U.W.field_c10y h) hs
end FH.HX.U
#print axioms FH.HX.U.jen_field
#print axioms FH.HX.U.jen_of
#print axioms FH.HX.U.jen_modelP
