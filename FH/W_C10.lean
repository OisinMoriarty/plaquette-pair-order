/-
FH.W_C10: Proposition C.10 in the types of Part G as ONE statement `C10T`, and what follows from it.
MISMATCHES repaired here.
(1) `FHGR.U.C10z`, `C10y`, `C11pre` do not ask `m ∈ ∂p_∞(μ)`. The centre of the tests is `ν = 2m`; the text fixes `m ∈ ∂p_∞(μ)` (G.0). For other `m` the hypothesis
(LC) is about tests centred at a wrong density; for `m` far outside no wall is admitted and (LC) is void (argument by hand, not in Lean). Here `Sub M q.ε μ m` is asked.
(2) The disc of Proposition C.10 is `|y| ≤ δ_i = c_* R_i^{-10}` with `c_*` chosen after `κ, r₀, ε₀`, before `R₀`. `C10y` asks `|y| ≤ C_y d^{-γ}`, `d ≥ d₀(F, C_y)`; DERIVED,
since `i < J(d)` gives `R_i ≤ (log(2+d))^M`, and `1/c_* ≤ R₀`.
(3) (A1) of Theorem C.11(b) is DERIVED from (C17) (sum over the stages); left is `PrefS`, the algebraic properties of the construction (locality, C.11(c), measurability).
LEFT OVER: `FHG.Model.pref` has no argument `m`. If `∂p_∞(μ)` has more than one point, "the prefix at `μ`" is ambiguous; the text fixes one `m`. No axioms, no `sorry`.
-/
import FH.W_C17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
open FH hiding RankRule MPot Marks PotOkM
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- RESULT: Proposition C.10 (l. 1194) for the prefix of Part G, rate `g ∈ [0,1]`, real fields in the disc `δ_i = c_* R_i^{-10}`; `m ∈ ∂p_∞(μ)` -/
def C10T (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ cs : ℝ → ℝ → ℝ → ℝ → ℝ, (∀ a b c d, 0 < cs a b c d) ∧
  ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (D : ℝ) (i : ℕ) (g : ℝ) (y : Fld), 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
    y.nm ≤ cs q.Df q.Λ q.r₀ q.ε₀ / Rj F q i ^ 10 → (∀ k ≤ i, LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i y g

/-- `C10z` with `m ∈ ∂p_∞(μ)` -/
def C10zS (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℝ) (i : ℕ) (g : ℝ),
  1 ≤ d → InI M F q d μ → Sub M q.ε μ m → 0 ≤ g → g ≤ 1 → (∀ k ≤ i, LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i Fld.zero g
/-- `C10y` with `m ∈ ∂p_∞(μ)` -/
def C10yS (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (i : ℕ)
  (g : ℝ) (y : Fld), d0 ≤ d → InI M F q d μ → Sub M q.ε μ m → G11 F d g → i < Jd F q d → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → (∀ k ≤ i, LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i y g
/-- `C11pre` with `m ∈ ∂p_∞(μ)` -/
def C11preS (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (D : ℝ) (J : ℕ), 1 ≤ D →
  InI M F q D μ → Sub M q.ε μ m → J ≤ Jd F q D → (∀ i < J, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) → PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0)

open Classical in
/-- the properties of a potential in `PotOkM` other than its size -/
structure Shape (Φ : MPot) : Prop where
  reads : ∀ X h h' m m', AgreeOn X h h' →
    m.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = m'.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) → Φ X h m = Φ X h' m'
  periods : ∀ (a : Site) (j : ℤ) X h m, Even a.1 → Even a.2 →
    Φ (shiftCells a j X) (h.shift a j) (m.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + j)) = Φ X h m
  /-- R3: see `FHG.PotOkM.rev` -/
  rev : ∀ X h m, RevSafe h → Φ (X.image fun z => (z.1, -z.2 - 1)) h.grev (m.map fun p => (p.1, -p.2)) = Φ X h m
  refl : ∀ ax X h m, Φ (X.image fun z => (FHG.reflSite ax z.1, z.2)) (h.grefl ax) (m.map fun p => (FHG.reflSite ax p.1, p.2)) = Φ X h m
  nopin : ∀ X h m, (∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, ∃ z ∈ X, z.1 = u.x ∧ a.t ∈ cellTime z.2) → Φ X h m = 0
  meas : ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m
  empty : ∀ h mk, Φ ∅ h mk = 0
  conn : ∀ X, ¬ FH.B.Conn X → ∀ h mk, Φ X h mk = 0
/-- GLUE, with Theorem C.11(c) (l. 1245): the reference prefix is zero at stage `0` (C.4); its functions read their (connected, nonempty) support, have the periods and the
symmetries, omit histories with a free pin in the support, and are measurable. No smallness and no hypothesis (LC) enters. -/
def PrefS (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ (D : ℝ), 1 ≤ D → InI M F q D μ →
  (∀ X h mk, M.pref F q μ 0 Fld.zero 0 X h mk = 0) ∧ ∀ J ≤ Jd F q D, Shape (M.pref F q μ J Fld.zero 0)

theorem Rj_pos (hF : F.Ok) (hR : 0 < q.R₀) (j : ℕ) : 0 < Rj F q j := mul_pos hR (pow_pos (by linarith [hF.s.2.1]) _)
theorem R0_pos {t : Thr} (hq : q.Ok F t) : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)

theorem c10z_of (h : C10T rk M) : C10zS rk M := by
  intro Cl hCl F hF hτ
  obtain ⟨C, cs, hc, t, h⟩ := h Cl hCl F hF hτ
  refine ⟨C, t, fun q hq μ m d i g d1 hi hs g0 g1 hl => h q hq μ m d i g Fld.zero d1 hi hs g0 g1 ?_ hl⟩
  rw [zero_nm]
  exact div_nonneg (hc _ _ _ _).le (pow_nonneg (Rj_pos hF.ok (R0_pos hq) i).le _)

/-- `C_y d^{-γ} (log(2+d))^{11M} ≤ 1` for large `d` -/
theorem log_pow_small {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {Cy : ℝ} (hC : 0 < Cy) : ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → Cy * (d : ℝ) ^ (-γ) * Real.log (2 + d) ^ a ≤ 1 := by
  obtain ⟨D, hD⟩ := eventually_atTop.1 ((FH.C.log_small a (show 0 < γ / 2 by positivity)).and
    ((tendsto_rpow_atTop (show 0 < γ / 2 by positivity)).eventually_ge_atTop Cy))
  refine ⟨max ⌈D⌉₊ 1, fun d hd => ?_⟩
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
  obtain ⟨a1, a2⟩ := hD d ((Nat.le_ceil D).trans (by exact_mod_cast (le_max_left _ _).trans hd))
  have dp : (0 : ℝ) < d := by linarith
  have l0 : 0 ≤ Real.log (2 + d) ^ a := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  set u := (d : ℝ) ^ (γ / 2)
  have u0 : 0 < u := by positivity
  have e : (d : ℝ) ^ (-γ) = u⁻¹ * u⁻¹ := by rw [← mul_inv, ← Real.rpow_add dp, ← Real.rpow_neg dp.le]; ring_nf
  calc Cy * (d : ℝ) ^ (-γ) * Real.log (2 + d) ^ a ≤ u * (u⁻¹ * u⁻¹) * u := by rw [e]; gcongr; linarith
    _ = 1 := by field_simp

theorem c10y_of (h : C10T rk M) : C10yS rk M := by
  intro Cl hCl F hF hτ
  obtain ⟨C, cs, hc, t, h⟩ := h Cl hCl F hF hτ
  refine ⟨C, t.sup ⟨0, fun a b c d => max 1 (1 / cs a b c d), 1, one_pos⟩, fun Cy hCy => ?_⟩
  have γ0 := hF.ok.gpos
  obtain ⟨d1, hd1⟩ := log_pow_small γ0 (11 * F.M) hCy
  obtain ⟨d2, hd2⟩ := log_pow_small γ0 0 two_pos
  refine ⟨max (max d1 d2) 1, fun q hq μ m d i g y hd hi hs hg hij hy hl => ?_⟩
  simp only [max_le_iff] at hd
  have dd : (1 : ℝ) ≤ d := by exact_mod_cast hd.2
  have g1 : g ≤ 1 := by have := hd2 d hd.1.2; rw [Real.rpow_zero, mul_one] at this; exact hg.2.trans this
  have R := hq.right.R.2
  simp only [max_le_iff] at R
  obtain ⟨R1, R2⟩ := R
  have R0 := R0_pos hq
  have c0 := hc q.Df q.Λ q.r₀ q.ε₀
  refine h q hq.left μ m d i g y dd hi hs ((Real.exp_pos _).le.trans hg.1) g1 (hy.trans ?_) hl
  have r0 := Rj_pos hF.ok R0 i
  have rr : q.R₀ ≤ Rj F q i := Rj_ge hF.ok R0.le i
  have rl := Rj_lt hij
  have l0 : 0 ≤ Real.log (2 + (d : ℝ)) := Real.log_nonneg (by linarith)
  have p11 : Rj F q i ^ 11 ≤ Real.log (2 + d) ^ (11 * F.M) := by
    calc Rj F q i ^ 11 ≤ (Real.log (2 + d) ^ F.M) ^ 11 := pow_le_pow_left₀ r0.le rl 11
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul l0]; norm_num [mul_comm]
  rw [le_div_iff₀ (by positivity)]
  have k1 : 1 ≤ cs q.Df q.Λ q.r₀ q.ε₀ * Rj F q i := by
    have := R2.trans rr; rw [div_le_iff₀ c0] at this; linarith
  have x0 : 0 ≤ Cy * (d : ℝ) ^ (-F.γ) := by positivity
  have k2 : Cy * (d : ℝ) ^ (-F.γ) * Rj F q i ^ 11 ≤ 1 := (mul_le_mul_of_nonneg_left p11 x0).trans (hd1 d hd.1.1)
  have : Cy * (d : ℝ) ^ (-F.γ) * Rj F q i ^ 10 * Rj F q i ≤ cs q.Df q.Λ q.r₀ q.ε₀ * Rj F q i := by
    calc _ = Cy * (d : ℝ) ^ (-F.γ) * Rj F q i ^ 11 := by ring
      _ ≤ _ := k2.trans k1
  exact le_of_mul_le_mul_right this r0

open Classical in
/-- **Theorem C.11(b), (A1), from (C17)**: the sum over the stages is at most `ε₀` for `R₀` large -/
theorem c11_of (h : C10zS rk M) (hs : PrefS M) : C11preS rk M := by
  intro Cl hCl F hF hτ
  obtain ⟨C, t1, h⟩ := h Cl hCl F hF hτ
  obtain ⟨t2, hs⟩ := hs F hF hτ
  obtain ⟨x0, x1, hx⟩ := stage_term (C := C) hF.ok.s.1
  have hρ := hF.ok.s.2.1
  set G := (1 - F.rh⁻¹)⁻¹ with hG
  have ρi : F.rh⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ρ0 : 0 < F.rh⁻¹ := inv_pos.2 (by linarith)
  have G0 : 0 < G := inv_pos.2 (by linarith)
  refine ⟨(t1.sup t2).sup ⟨0, fun _ _ _ e => max x0 (G / e), 1, one_pos⟩, fun q hq μ m D J hD hμ hsub hJ hl => ?_⟩
  obtain ⟨z0, hsh⟩ := hs q hq.left.right μ D hD hμ
  have sh := hsh J hJ
  have R := hq.right.R.2
  simp only [max_le_iff] at R
  have R0 := R0_pos hq
  have e0 := hq.e0.1
  -- the bounds of the stages
  have hb : ∀ i, ∃ β : Finset Cell → ℝ, i < J → (∀ X h mk, |M.pref F q μ (i + 1) Fld.zero 0 X h mk - M.pref F q μ i Fld.zero 0 X h mk| ≤ β X) ∧
      ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ (Rj F q i)⁻¹ := by
    intro i
    by_cases hi : i < J
    · obtain ⟨β, b1, b2⟩ := h q hq.left.left μ m D i 0 hD hμ hsub le_rfl zero_le_one fun k hk => hl k (by omega)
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
  have tel : ∀ n ≤ J, ∀ X h mk, |M.pref F q μ n Fld.zero 0 X h mk| ≤ ∑ i ∈ Finset.range n, β i X := by
    intro n
    induction n with
    | zero => intro _ X h mk; rw [z0]; simp
    | succ n ih =>
      intro hn X h mk
      rw [Finset.sum_range_succ]
      have a := (hβ n (by omega)).1 X h mk
      have b := ih (by omega) X h mk
      have := abs_add_le (M.pref F q μ n Fld.zero 0 X h mk) (M.pref F q μ (n + 1) Fld.zero 0 X h mk - M.pref F q μ n Fld.zero 0 X h mk)
      rw [add_sub_cancel] at this
      linarith
  refine { toPotOkM := ⟨sh.reads, ⟨fun X => ∑ i ∈ Finset.range J, β i X, fun X h mk => tel J le_rfl X h mk, fun z S hS => ?_⟩, ?_, sh.periods, sh.rev, sh.refl, sh.nopin, sh.meas⟩,
           empty := sh.empty, conn := sh.conn }
  · calc ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * ∑ i ∈ Finset.range J, β i X = ∑ i ∈ Finset.range J, ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β i X := by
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
  · exact hq.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ]))

#print axioms c10z_of
#print axioms c10y_of
#print axioms c11_of
end FHGR.U.W
