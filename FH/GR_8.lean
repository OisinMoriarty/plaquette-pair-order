/-
FH.GR_8: **Theorem G.8** by induction on the stage, from Lemma G.7, Proposition C.10 (`C10z`), Theorem B.10(2) with Lemma F.1 at `g = 0` (`LC0`), and the
clearing argument with (Fa), (Ta) in place of (B17), (T) (`Clear`). Proved: the induction is well founded (no stage `≥ j` is used), the hypotheses of G.7 at
every side `u ≤ 2R_j`, `d` large from `j < J(d)`, second half of (G17) from (La). No axioms, no `sorry`.
-/
import FH.GR_Cite1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- conclusions (Fa), (La), (Ta) of Lemma G.7 at side `u` -/
def Loc7 (rk : RankRule) (M : Model) (F : Fix3) (q : Par) (Clow C' μ m : ℝ) (j : ℕ) (y : Fld) (g u : ℝ) : Prop :=
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
  (3 / 2 * q.Df ≤ u → ∀ (G : Graph) (Fl : List Flag) (e : Flag), lam.caps.Perm (capsOf rk Q G) → GraphOk Q G → CapBase G →
    (∀ i, q.Λ + 1 - u ^ (-F.X.P₀.δ) ≤ (G.edge i).charge) → FlagsOk (prm M F q μ m) q.r₀ u Q Fl → ∑' ph, e.law ph = 1 →
    Q.gdeep e.x (F.X.d * u) → (F.X.P₀.B : ℝ) ≤ e.r → F.X.P₀.K * e.r ≤ u → u ≤ 2 * F.X.P₀.K ^ 2 * e.r →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk (prm M F q μ m) (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u))) * Zact M F q μ m j y g ext Q lam) ∧
  ((3 / 2 * q.Df ≤ u → er (Real.exp (-(Clow * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam) ∧
    (Real.log (1 / g) < cstar F.X.P₀ * u ^ F.ξ → er (Real.exp (-(C' * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam)) ∧
  (u ≤ 3 * q.Df → er (Real.exp (-(C' * q.Df ^ (3 + 7 * F.σ)))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam)

/-- first half of (LC_j) -/
def LCa (rk : RankRule) (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (j : ℕ) (g Ccl ccl : ℝ) : Prop :=
  let P := prm M F q μ m
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Rj F q j ≤ Q.s → Q.s ≤ 2 * Rj F q j → Admitted P (Hof g) Q lam →
    (∀ a ∈ lam.acts, a.kind = .half) → ext.fits Q lam →
    ∀ (G : Graph) (Fl : List Flag), GraphOk Q G → (∀ e, Full Q G e) → (∀ v, Q.gdeep (pt (G.node v)) (Q.s / 6)) →
      FlagsOk P q.r₀ Q.s Q Fl → (∀ f ∈ Fl, Q.gdeep f.x (Q.s / 6)) →
      ZG P g 0 (M.pref F q μ j Fld.zero g) ext Q lam G (fun fl => (Fl.map fun f => f.prob rk P (Hof g) ⟨Q, lam, G, fl, false⟩).prod) ≤
        er (Real.exp (Ccl * G.E - ccl * (Fl.map fun f => f.r ^ (3 / 2 : ℝ)).sum)) * Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam

/-- NAMED. Proposition C.10 at `y = 0`: (LC_i) gives (C17) for stage `i`; the constant after `F` and `C_low` -/
def C10z (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (i : ℕ) (g : ℝ),
  InI M F q d μ → 0 < g → (∀ k ≤ i, LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i Fld.zero g
/-- NAMED. "At `g = 0` this is Theorem B.10(2) and Lemma F.1", from local inputs up to `2R_i` -/
def LC0 (rk : RankRule) (M : Model) : Prop := ∃ Clow > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (i : ℕ),
  InI M F q d μ → i < Jd F q d → Inp rk M F q s₀ μ m (2 * Rj F q i) → LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow
/-- NAMED. *Clearing*: the proof of Theorem B.10 with (Fa), (Ta) at the sides `u ≤ 2R_j`; it uses in addition only (B13), Lemmas B.8, B.9 -/
def Clear (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ Clow C' : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (j : ℕ) (g : ℝ),
  InI M F q d μ → G11 F d g → j < Jd F q d → (∀ u, s₀ ≤ u → u ≤ 2 * Rj F q j → Loc7 rk M F q Clow C' μ m j Fld.zero g u) → LCa rk M F q μ m j g (q.Λ + 1) 1

theorem Rj_lt {d : ℝ} {j : ℕ} (h : j < Jd F q d) : Rj F q j ≤ Real.log (2 + d) ^ F.M := by
  by_contra hc; exact absurd (Nat.sInf_le (show j ∈ {j | Real.log (2 + d) ^ F.M < Rj F q j} from not_le.1 hc)) (not_le.2 h)
theorem Rj_ge (hF : F.Ok) (h0 : 0 ≤ q.R₀) (j : ℕ) : q.R₀ ≤ Rj F q j := le_mul_of_one_le_right h0 (one_le_pow₀ hF.s.2.1.le)
theorem Zact_zero {μ m : ℝ} {j : ℕ} {g : ℝ} {ext : ExtM} {Q : Box} {lam : Record} :
    Zact M F q μ m j Fld.zero g ext Q lam = Zo (prm M F q μ m) g 0 (M.pref F q μ j Fld.zero g) ext Q lam := by
  unfold Zact Zo
  have e1 : (Fld.zero).vec = 0 := by funext i; fin_cases i <;> rfl
  have e2 : skewF Fld.zero = fun _ => 1 := by
    funext fl; simp [skewF, Fld.zero]
  rw [e1, e2]

/-- Lemma G.7 for one value of `C_low`. In `G_7` one existential `C_low` stands both in the hypothesis (LC_i) and in (La); then the (LC_i) at rate 0, whose constant
comes from Lemma F.1, cannot be fed in. The proof of the text gives the statement for every `C_low` above a microscopic number: `G_7v`.
The threshold for `D_f` stands before `C_y` (`C_y` enters only through `|y|u³ = o(1)`, l. 2772); in `G_7` it stood after it, and then Theorem G.9 could not use it. -/
def G7c (rk : RankRule) (M : Model) (Clow : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ C17c : ℝ, ∃ C' > 0, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∃ d0,
  ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (g : ℝ) (y : Fld) (j : ℕ) (u : ℝ), d0 ≤ d → G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
  InI M F q d μ → j ≤ Jd F q d → s₀ ≤ u → u ≤ d / 2 → (u ≤ 2 * Rj F q j ∨ j = Jd F q d) →
  (∀ i < j, Rj F q i ≤ Real.log (2 + u) ^ F.M₀ → LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) →
  (∀ i < j, Real.log (2 + u) ^ F.M₀ < Rj F q i → C17 M F q C17c μ i y g ∧ C17 M F q C17c μ i Fld.zero g) →
  Inp rk M F q s₀ μ m (min u (CK * Real.log (1 / g) ^ (1 / F.ξ))) → Loc7 rk M F q Clow C' μ m j y g u
def G_7v (rk : RankRule) (M : Model) : Prop := ∃ Cs > 0, ∀ Clow, Cs ≤ Clow → G7c rk M Clow
theorem G7v_G7 (h : G_7v rk M) : G_7 rk M := by
  obtain ⟨Cs, h0, h⟩ := h
  refine ⟨Cs, h0, fun F hF hτ s₀ c => ?_⟩
  obtain ⟨C', h1, CK, h2, t, h⟩ := h Cs le_rfl F hF hτ s₀ c
  refine ⟨C', h1, CK, h2, fun Cy hy => ?_⟩
  obtain ⟨d0, h⟩ := h Cy hy
  exact ⟨d0, t, h⟩

theorem LC.mono {μ m g a b C C' : ℝ} {j : ℕ} (hR : 0 ≤ Rj F q j) (h : LC rk M F q μ m j g a b C) (hC : C ≤ C') : LC rk M F q μ m j g a b C' :=
  fun Q lam ext h1 h2 h3 h4 h5 h6 => ⟨(h Q lam ext h1 h2 h3 h4 h5 h6).1, le_trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (hR.trans h2) 3))))) _) (h Q lam ext h1 h2 h3 h4 h5 h6).2⟩

theorem zero_nm : (Fld.zero).nm = 0 := by unfold Fld.nm Fld.zero; simp

/-- `2(log(2+d))^M ≤ d/2` for large `d` -/
theorem log_small (a : ℝ) : ∃ d1 : ℝ, ∀ d : ℝ, d1 ≤ d → 2 * Real.log (2 + d) ^ a ≤ d / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop a one_pos).bound (show (0 : ℝ) < 1 / 8 by norm_num)
  have h2 := (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).eventually h
  obtain ⟨d1, h3⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 2))
  refine ⟨d1, fun d hd => ?_⟩
  obtain ⟨a1, a2⟩ := h3 d hd
  simp only [id, Real.rpow_one] at a1
  have l0 : 0 ≤ Real.log (2 + d) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg l0 _), Real.norm_of_nonneg (by linarith)] at a1
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem G.8** -/
theorem G8_of (h7 : G_7v rk M) (h10 : C10z rk M) (h0 : LC0 rk M) (hc : Clear rk M) : G_8 rk M := by
  obtain ⟨Cs, hCs, h7⟩ := h7
  obtain ⟨C0, hC0, h0⟩ := h0
  set Clow := max Cs C0 with hCl
  refine ⟨Clow, lt_max_of_lt_left hCs, fun F hF hτ s₀ => ?_⟩
  obtain ⟨C17c, t1, h10⟩ := h10 Clow (lt_max_of_lt_left hCs) F hF hτ
  obtain ⟨t2, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C', -, CK, -, t3, h7⟩ := h7 Clow (le_max_left _ _) F hF hτ s₀ C17c
  obtain ⟨d0, h7⟩ := h7 1 one_pos
  obtain ⟨t4, hc⟩ := hc F hF hτ s₀ Clow C'
  obtain ⟨d1, hd1⟩ := log_small F.M
  -- threshold on `R₀` that makes `d` large
  set K : ℝ := Real.log (2 + max (max (d0 : ℝ) d1) 1) ^ F.M + 1 with hK
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ⟨0, fun Df _ _ _ => max (3 / 2 * Df) (max s₀ K), 1, one_pos⟩, fun q hq μ m d g hi hg hin => ?_⟩
  have q1 := hq.left.left.left; have q2 := hq.left.left.right; have q3 := hq.left.right.left; have q4 := hq.left.right.right
  have r := hq.right.R.2
  simp only [max_le_iff] at r
  obtain ⟨r1, r2, r3⟩ := r
  have Df := hq.Df.2
  have R0 : 0 ≤ q.R₀ := by linarith
  have big : ∀ j < Jd F q d, max (max (d0 : ℝ) d1) 1 < d := fun j hj => by
    by_contra h
    have a := (Rj_ge hF R0 j).trans (Rj_lt hj)
    have M0 : 0 ≤ F.M := by have := hF.s; nlinarith [this.1, this.2.2.2.1]
    have b : Real.log (2 + d) ^ F.M ≤ Real.log (2 + max (max (d0 : ℝ) d1) 1) ^ F.M :=
      Real.rpow_le_rpow (Real.log_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith)) (Real.log_le_log (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith) (by linarith [not_lt.1 h])) M0
    linarith
  have zero : ∀ i < Jd F q d, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow := fun i hj =>
    LC.mono (R0.trans (Rj_ge hF R0 i)) (h0 q q2 μ m d i hi hj (hin.mono (by linarith [Rj_lt hj]))) (le_max_right _ _)
  rcases hg with hg | rfl
  swap
  · exact zero
  have g0 : 0 < g := lt_of_lt_of_le (Real.exp_pos _) hg.1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have B := big j hj
    simp only [max_lt_iff] at B
    obtain ⟨⟨B1, B2⟩, B3⟩ := B
    have J2 : 2 * Rj F q j ≤ d / 2 := by linarith [Rj_lt hj, hd1 d B2.le]
    have loc : ∀ u, s₀ ≤ u → u ≤ 2 * Rj F q j → Loc7 rk M F q Clow C' μ m j Fld.zero g u := fun u u1 u2 =>
      h7 q q3 μ m d g Fld.zero j u (by exact_mod_cast B1.le) hg (by rw [zero_nm]; positivity) hi hj.le u1 (u2.trans J2) (Or.inl u2)
        (fun i hij _ => ⟨ih i hij (hij.trans hj), zero i (hij.trans hj)⟩)
        (fun i hij _ => by
          have := h10 q q1 μ m d i g hi g0 fun k hk => ih k (lt_of_le_of_lt hk hij) ((lt_of_le_of_lt hk hij).trans hj)
          exact ⟨this, this⟩)
        (hin.mono ((min_le_left _ _).trans (by linarith [Rj_lt hj])))
    have cl := hc q q4 μ m d j g hi hg hj loc
    refine fun Q lam ext h1 h2 h3 h4 h5 h6 => ⟨cl Q lam ext h1 h2 h3 h4 h5 h6, ?_⟩
    have R := Rj_ge hF R0 j
    have := (loc Q.s (by linarith) h3 Q lam ext h1 rfl ⟨h4, fun a ha hk => absurd (h5 a ha) (by rw [hk]; decide)⟩ h6).2.1.1 (by linarith)
    rwa [Zact_zero] at this

end FHGR
#print axioms FHGR.G7v_G7
#print axioms FHGR.G8_of
