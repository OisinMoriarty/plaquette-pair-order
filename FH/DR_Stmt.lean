/-
FH.DR_Stmt: second reading of Part D: corrected statements (suffix `v`), text of the working text.md. Each docstring says what was changed and why.
Changes used in several statements, collected in `StdOk` and `Ext.ok`:
(1) the pressure datum is the pressure of the state (`PresOk`); without it `D_14`, `D_20`, `D_21` are false (`DR_RefuteP`);
(2) `D_f ≥ D_f⁰` (l. 3326, );
(3) the hypotheses of Theorem G.14 at the tori used (l. 3087, , ) are an ARGUMENT `G14 S D`;
(4) the potential is measurable in the times (C.0, l. 1238), needed for the integrations over slots;
(5) exteriors are histories that can occur (`Ext.ok`); with `ExtFits` alone an impossible outer action switches off the word (`bad_ext`);
(6) the palette fits the grain (`Pal.Fits`), assumed in `D_7` only;
(7) caps lie near their face (`CapsNear` of FH.F_Defs).
NOT ENCODED: as in FH.D_Stmt1, FH.D_Stmt2 (D.9-D.13, Operation B, second sentence of D.16(ii)); D.4, D.1-D.3, D.6, D.7, D.15, D.16, D.18 are not restated.
-/
import FH.DR_Upper
import FH.D_CiteMain17
import FH.F_Defs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
/-! ## Exteriors -/

/-- the exterior can occur: every inner history from `λ_lo` to `λ_hi` merges with it to a history without zero matrix element -/
def ExtValid (Q : Box) (lam : Record) (ext : History) : Prop := ∀ acts : List Timed,
  (∀ a ∈ acts, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites) →
  (∃ v, run (chron acts) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) → (run (chron (ext.acts ++ acts)) ext.w).isSome = true
/-- `Ext.fits` with validity -/
def Ext.ok (Q : Box) (lam : Record) : Ext → Prop | .open_ => True | .cond h => ExtFits Q lam h ∧ ExtValid Q lam h
theorem Ext.ok.fits {Q : Box} {lam : Record} {e : Ext} (h : e.ok Q lam) : e.fits Q lam := by cases e <;> first | trivial | exact h.1

namespace DR
open FH Letter

/-- a unit with a wrong letter at a site that nothing else touches stops the run -/
theorem run_none {x : Site} : ∀ (l : List Timed) (w : Word), (∃ a ∈ l, ∃ u ∈ a.us, u.x = x ∧ u.a ≠ w x) →
    (∀ a ∈ l, ∀ u ∈ a.us, u.x = x → u.a ≠ w x) → run l w = none := by
  have units : ∀ (us : List Unit1) (w v : Word), runUnits us w = some v → (∀ u ∈ us, u.x = x → u.a ≠ w x) →
      v x = w x ∧ ∀ u ∈ us, u.x ≠ x := by
    intro us
    induction us with
    | nil => intro w v h _; obtain rfl := (Option.some.injEq _ _).mp h; simp
    | cons u us ih =>
      intro w v h hw
      simp only [runUnits, Option.bind_eq_some_iff, Unit1.app] at h
      obtain ⟨w', h1, h2⟩ := h
      split at h1
      · next hu =>
        obtain rfl := (Option.some.injEq _ _).mp h1
        have hne : u.x ≠ x := fun he => hw u (by simp) he (by rw [← he, hu])
        have e : Function.update w u.x u.a' x = w x := Function.update_of_ne hne.symm _ _
        obtain ⟨a1, a2⟩ := ih _ _ h2 (fun u' hu' hx => by rw [e]; exact hw u' (by simp [hu']) hx)
        exact ⟨a1.trans e, by simpa [hne] using a2⟩
      · exact absurd h1 (by simp)
  intro l
  induction l with
  | nil => rintro w ⟨a, ha, _⟩; exact absurd ha (by simp)
  | cons a l ih =>
    rintro w ⟨b, hb, u, hu, hux, hua⟩ hall
    unfold run
    cases h : runUnits a.us w with
    | none => rfl
    | some w' =>
      obtain ⟨a1, a2⟩ := units _ _ _ h (hall a (by simp))
      refine ih w' ⟨b, ?_, u, hu, hux, by rw [a1]; exact hua⟩ fun a' ha' u' hu' hx => by rw [a1]; exact hall a' (by simp [ha']) u' hu' hx
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hux (a2 u hu)
      · exact hb

/-- **An exterior allowed by `ExtFits` that switches the word off.** One outer action with a wrong letter at a site `x` outside `Q`: after it,
every term of `Φ` reads the frozen outer word at every site, whatever happens inside `Q`. So `Φ` no longer sees the history, and changing the
exterior changes `log Z` by `ε₀|Q|`, not by `ε₀|∂Q|` (l. 3401 uses the latter). -/
theorem bad_ext {Q : Box} {lam : Record} {x : Site} (hx : x ∉ Q.sites) {t₀ : ℝ} (h0 : t₀ ≤ Q.t0) (w : Word) (hw : ∀ y ∈ Q.sites, w y = lam.wlo y)
    {a a' : Letter} (ha : a ≠ w x) : let ext : History := ⟨w, [⟨t₀, [⟨x, a, a'⟩], false⟩]⟩
    ExtFits Q lam ext ∧ ∀ (h : History), (∀ b ∈ h.acts, ∀ u ∈ b.us, u.x ∈ Q.sites) → ∀ t, t₀ ≤ t → wordAt (merge ext h).w (merge ext h).acts t = w := by
  intro ext
  have key : ∀ l : List Timed, ⟨t₀, [⟨x, a, a'⟩], false⟩ ∈ l → (∀ b ∈ l, b = ⟨t₀, [⟨x, a, a'⟩], false⟩ ∨ ∀ u ∈ b.us, u.x ∈ Q.sites) →
      run (chron l) w = none := by
    intro l hl hall
    refine run_none (x := x) _ _ ⟨_, (Fin.chron_perm l).mem_iff.2 hl, _, List.mem_singleton.2 rfl, rfl, ha⟩ fun b hb u hu hux => ?_
    rcases hall b ((Fin.chron_perm l).mem_iff.1 hb) with rfl | h'
    · obtain rfl := List.mem_singleton.1 hu; exact ha
    · exact absurd (hux ▸ h' u hu) hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b hb u hu h
    obtain rfl := List.mem_singleton.1 hb
    obtain rfl := List.mem_singleton.1 hu
    exact hx h.1
  · intro y hy
    unfold wordAt
    rw [key]
    · exact hw y hy
    · simp [ext, h0]
    · intro b hb; exact Or.inl (List.mem_singleton.1 (List.mem_filter.1 hb).1)
  · intro h hh t ht
    unfold wordAt
    have hmem : ∀ b, b ∈ (merge ext h).acts ↔ b = ⟨t₀, [⟨x, a, a'⟩], false⟩ ∨ b ∈ h.acts := fun b => by
      unfold merge; rw [(Fin.chron_perm _).mem_iff]; simp [ext]
    have e : run (chron ((merge ext h).acts.filter fun b => decide (b.t ≤ t))) (merge ext h).w = none := by
      refine key _ (List.mem_filter.2 ⟨(hmem _).2 (Or.inl rfl), by simpa using ht⟩) fun b hb => ?_
      rcases (hmem b).1 (List.mem_filter.1 hb).1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hh b h1)
    rw [e]; rfl
#print axioms bad_ext

/-! ## Standing data -/

/-- the datum `p` is the pressure of the state: limit of the open suprema per volume at zero field -/
def PresOk (str : ℝ) (S : State) : Prop := ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
  (((S.P.p - ε) * (cubeBox m).vol : ℝ) : EReal) ≤ openSup S str (cubeBox m) 0 ∧
    openSup S str (cubeBox m) 0 ≤ (((S.P.p + ε) * (cubeBox m).vol : ℝ) : EReal)
/-- measurability in the times (C.0) -/
def MeasOk (Φ : Potential) : Prop := ∀ X w (n : ℕ) (us : Fin n → List Unit1 × Bool),
  Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩
/-- what the text assumes besides `StateOk` and S-prior -/
structure StdOk (G14 : State → ℝ → Prop) (c : DConst) (Df0 : ℝ) (S : State) (D : ℝ) : Prop where
  pres : PresOk c.str S
  meas : MeasOk S.Φ
  df : Df0 ≤ S.Df
  g14 : G14 S D

variable (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) (Ok : State → ℝ → Prop)

/-! ## Statements for a given side condition `Ok S D` -/

/-- D.14 for states with `Ok`. Changes against `D_14`: `Ok`, valid exteriors. -/
def D_14g : Prop := ∃ L : ℝ, 0 < L ∧ ∀ (S : State) (D : ℝ), StateOk P₀ c S → SPrior_D A c S D → Ok S D →
  ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → Q.s ≤ D →
    ext.ok Q lam → Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → J ≤ c.hstar →
    lower (S.P.p * Q.vol - L * Wc S.P Q.s J) (Zfree S 0 ext Q lam)
/-- **Theorem D.14**, l. 3326 of v19: `h_*` (and the grain, D.7) first, then `L_*`, `D_f⁰` for all `D_f ≥ D_f⁰`. Changes: `∃ hs` before the
constants `c` with `c.hstar ≤ hs` (`D_14` is stated for every value of `c.hstar`), `Pal.Fits`, `StdOk`, valid exteriors. Added as in `D_14`: `𝖡 ≤ s`. -/
def D_14v (G14 : State → ℝ → Prop) : Prop := ∃ hs > 0, ∃ B₀ : ℕ, ∀ (P₀ : Params) (c : DConst) (Pal : Palette), B₀ ≤ P₀.B → c.hstar ≤ hs →
  Pal.Fits P₀.B → ∃ Df0 : ℝ, D_14g A P₀ c Pal (StdOk G14 c Df0)

/-- **Lemma D.17″**, l. 3425 of v19. Changes: `Ok` along the run, valid exteriors, and `PerCompat` (integer time length) removed: v19 says "any
starting time" and any residue class of the corner, without a condition on the length. -/
def D_17''g : Prop := ∀ Mv > 0, ∀ ε₁ > 0, ∃ ε' > 0, ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ),
  Density R qj q → ∀ (N : ℕ) (z v : Fin N → V3_D), (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) →
  ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop, ∀ (k : Fin N) (Q : Box) (lam : Record) (u : Face → ℝ) (ext : Ext),
    Near c Q → Q.s = dj (R.D n) j → ext.ok Q lam → Regular Pal (R.S n).P Q lam u →
    (∀ f, |u f - aR (R.S n).P (R.D n) * f.dot (v k)| ≤ ε' * aR (R.S n).P (R.D n)) →
    lower ((R.S n).P.p * Q.vol - aR (R.S n).P (R.D n) ^ 2 * Q.vol * (qstar q (v k) + ε₁)) (Zfree (R.S n) 0 ext Q lam)

/-- **Theorem D.17**, l. 3435 of v19. Changes: `Ok` along the run, valid exteriors, caps near their face. -/
def D_17g : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n) ∧ CapsNear (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ C : ℝ, Cmin q l < ENNReal.ofReal C → ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - C * TR (R.S n).P (R.D n)) (Zfree (R.S n) 0 (ext n) (Q n) (lam n))
def D_17v (G14 : State → ℝ → Prop) : Prop := ∃ Df0, D_17g A P₀ c (StdOk G14 c Df0)

/-- **Theorem D.19**, l. 3485. Changes as in `D_17g`. -/
def D_19g : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (H Hact : ℕ → ℝ≥0∞) (lm : ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (l : FluxSys_D),
    (∀ n, H n ≠ ⊤ ∧ H n ≠ 0 ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) → 0 < lm →
    Tendsto (fun n => lamD (R.S n).P (H n) (Hact n) (R.D n)) atTop (𝓝 lm) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Adm (R.S n).P (H n) (Q n) (lam n)) →
    FluxConv R (fun n => amp (R.S n).P (H n) (R.D n)) Q lam l →
    ∀ C : ℝ, Clam q l lm < ENNReal.ofReal C → ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - C * TT (R.S n).P (H n) (R.D n) - (Hact n).toReal * mAbs (Q n) (lam n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))
/-- **Lemma D.20**, l. 3504. Changes as in `D_17g`; in `D_20` the pressure was not tied to the model at all. -/
def D_20g : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
  ∀ (H Hact : ℕ → ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext),
    (∀ n, H n ≠ ⊤ ∧ H n ≠ 0 ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) →
    Tendsto (fun n => lamD (R.S n).P (H n) (Hact n) (R.D n)) atTop (𝓝 0) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Adm (R.S n).P (H n) (Q n) (lam n)) →
    ∀ ε > 0, ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - ε * TT (R.S n).P (H n) (R.D n) - (Hact n).toReal * mAbs (Q n) (lam n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))
/-- **Lemma D.21**, l. 3515. Changes as in `D_20g`. -/
def D_21g : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
  ∀ (H Hact : ℕ → ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext),
    (∀ n, H n ≠ 0 ∧ H n ≤ ENNReal.ofReal (R.D n ^ (R.S n).P.ξ₁) ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).ok (Q n) (lam n) ∧ WellFormed (Q n) (lam n) ∧ CapsNear (Q n) (lam n) ∧ (lam n).added = []) →
    (∀ n, test1 (H n) (Q n) (lam n) ∧ test2 (R.S n).P (tol₀ (R.S n).P) (Q n) (lam n) ∧
      test3 (R.S n).P (Q n) (lam n) ∧ test4 (R.S n).P (tol₀ (R.S n).P) (H n) (Q n) (lam n)) →
    ∀ ε > 0, ∀ᶠ n in atTop, lower ((R.S n).P.p * (Q n).vol - ε * TT (R.S n).P (H n) (R.D n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))

/-- "`L` bounds the ratio in (P5) for all regular boxes of side `< w`", valid exteriors -/
def RatioBelowv (S : State) (L w : ℝ) : Prop :=
  ∀ (Q' : Box) (lam' : Record) (v' : Face → ℝ) (J : ℝ) (e : Ext), Near c Q' → (S.P.B : ℝ) ≤ Q'.s → Q'.s < w →
    e.ok Q' lam' → Regular Pal S.P Q' lam' v' → (∀ f, |v' f| ≤ J) → J ≤ c.hstar →
    lower (S.P.p * Q'.vol - L * Wc S.P Q'.s J) (Zfree S 0 e Q' lam')
/-- **Operation A as used**, l. 3336. Change against `OpA'`: a threshold `w₀`, chosen after `C_m`, for the side. `OpA'` is false without it
(`not_OpA'`). It is needed because the displaced tiles of an inherited face give mobility only at widths `≥ C_m`. -/
def OpA'v : Prop := ∃ C' > 0, ∃ cA > 0, ∀ Cm : ℝ, 0 ≤ Cm → ∃ C'' O w₀ : ℝ, ∀ (S : State), StateOk P₀ c S → MeasOk S.Φ →
  ∀ (Q : Box) (lam : Record) (a L : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam →
    InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ cA → 0 < L → RatioBelowv c Pal S L Q.s →
    lower (S.P.p * Q.vol - errA S.P C' C'' O L a Q.s) (Zfree S 0 ext Q lam)

/-- (d) of D.8 with valid exteriors -/
def GlueDv (S : State) (CB C : ℝ) (W : Box) (lamW : Record) (ext : Ext) (R : RawDec) : Prop :=
  ∀ (x : Fin R.nU → ℝ) (y : Fin R.nT → ℝ),
    (∀ t ∈ R.slots, (∀ i, ∀ e : Ext, e.ok (R.U i) (R.recU i t) → lower (x i) (Zfree S 0 e (R.U i) (R.recU i t))) ∧
      (∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) → lower (y i) (Zfree S 0 e (R.T i) (R.recT i t)))) →
    lower (∑ i, x i + ∑ i, y i - (CB + C * S.P.ε₀) * W.s ^ 2 * Real.log W.s) (Zfree S 0 ext W lamW)

/-- For a box smaller than the stopping width, (c) as encoded in `RawDecOk.c2` leaves no room for the terminal that the box itself is. In the
text a node of side at most `r_*` is terminal, so a box `W` with `w ≤ r_*` is one terminal. -/
theorem c2_no_terminal {P : Params} {h rs C Cρ : ℝ} {W : Box} {lamW : Record} {I : Finset Face} {v : Face → ℝ} {Ha T0 N0 : ℝ} {R : RawDec}
    (hR : RawDecOk Pal P c h rs C Cρ W lamW I v Ha T0 N0 R) (hW : W.s ≤ rs) (hs : C * (W.s / rs) ^ 2 < 1) : R.nT = 0 := by
  by_contra hne
  have h1 := hR.c2
  have h2 : (Finset.univ.filter fun i => (R.T i).s ≤ rs) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => ((hR.termNear i).2.2).trans hW
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  have : (1 : ℝ) ≤ R.nT := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  linarith

/-- **Lemma D.8**, l. 3194. Changes: `r_* ≤ w` (`c2_no_terminal`), palette fits, valid exteriors, `MeasOk`; `∃ Cra₀` before the constants, since
"`C_ra` absolute" is part of the claim. -/
def D_8v : Prop := ∃ Cra₀ : ℝ, ∀ (P₀ : Params) (c : DConst) (Pal : Palette), Cra₀ ≤ c.Cra → Pal.Fits P₀.B →
  ∃ cH > 0, ∃ C Cρ : ℝ, ∀ rs : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB : ℝ, ∀ (S : State), StateOk P₀ c S → MeasOk S.Φ →
  ∀ (h : ℝ) (W : Box) (lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → Near c W → rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P c h rs C Cρ W lamW I v Ha T0 N0 R ∧ GlueDv S CB C W lamW ext R

open Classical in
/-- **Lemma D.8′**, l. 3241. Changes as in `D_8v`; the condition on standard faces of `W` is `SepStd`, as in `D_8'` (queue item 14). -/
def D_8'v : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB C L₀ : ℝ, ∀ (S : State),
  StateOk P₀ c S → MeasOk S.Φ → ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ)
    (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Near c Q → Near c W →
    (S.P.B : ℝ) ≤ W.s → rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
    RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
    CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
    SepStd S.P Csep Q lam W lamW I →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P c h rs C₁ Cρ W lamW I v Ha T0 N0 R ∧ GlueDv S CB C₁ W lamW ext R ∧
      ∃ y : Fin R.nT → ℝ, (∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
          lower (y i) (Zfree S 0 e (R.T i) (R.recT i t))) ∧
        -∑ i, y i ≤ C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
            ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
          C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s

/-- gluing over the seams with valid exteriors -/
def Glue17v (S : State) (D Eg : ℝ) {N : ℕ} (G : Grid17 N) (Q : Box) (lam : Record) (ext : Ext) : Prop :=
  ∀ (xE : Fin G.nE → ℝ) (xU : Fin G.nU → ℝ) (xV : Fin G.nV → ℝ) (xW : Fin G.nW → ℝ),
    (∀ t ∈ G.Sl, (∀ i e, Ext.ok (G.E i) (G.rE i t) e → lower (xE i) (Zfree S 0 e (G.E i) (G.rE i t))) ∧
      (∀ i e, Ext.ok (G.U i) (G.rU i t) e → lower (xU i) (Zfree S 0 e (G.U i) (G.rU i t))) ∧
      (∀ i e, Ext.ok (G.V i) (G.rV i t) e → lower (xV i) (Zfree S 0 e (G.V i) (G.rV i t))) ∧
      (∀ i e, Ext.ok (G.W i) (G.rW i t) e → lower (xW i) (Zfree S 0 e (G.W i) (G.rW i t)))) →
    lower (∑ i, xE i + ∑ i, xU i + ∑ i, xV i + ∑ i, xW i - Eg * (D ^ 2 * (1 + Real.log D) ^ 2)) (Zfree S 0 ext Q lam)
/-- **Core_grid17** with `Ok`, valid exteriors, caps near their face (a deep cap lies in no first-layer cell, so `RawEmb` cannot hold for it). -/
def Core_grid17v : Prop :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n) ∧ CapsNear (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ C₁ : ℝ, Cmin q l < ENNReal.ofReal C₁ → ∀ Λ : ℝ, 0 ≤ Λ → ∃ Mv > 0, ∃ ε₁ > 0, ∀ ε' > 0,
    ∃ (N : ℕ) (z v : Fin N → V3_D), (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) ∧
    ∀ j₁ : ℕ, ∃ j ≥ j₁, ∃ (Nc : ℕ) (Hb Cm Eg Cs : ℝ), 0 ≤ Cm ∧ ∀ᶠ n in atTop, ∃ G : Grid17 N,
      let P := (R.S n).P; let D := R.D n; let a := aR P D
      Grid17Ok Pal P c D a ε' Hb Cm (max Csep Cs) j Nc v (Q n) (lam n) G ∧ Glue17v (R.S n) D Eg G (Q n) (lam n) (ext n) ∧
      ∑ i, a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁) +
        Λ * (∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 + ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 + ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3) ≤
        C₁ * TR P D

/-- **Lemma D.17′**, l. 3397. Changes: `Ok`; the spatial residue is prescribed modulo `c_P` (v19, ), `cp` being the integer `c_P`; core
records have net count zero and even parity (queue item 1). The time phase is modulo 1, the time period of `Φ` in `PotOk`. -/
def D_17'v : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
  ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0, ∃ c₁ > 0, ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
  ∀ o : ℤ × ℤ, ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 1 ∧ ENNReal.ofReal c₁ ≤ volume Θ ∧
  ∀ θ ∈ Θ, ∃ Qv : Box, Near c Qv ∧ Qv.s = dj (R.D n) j ∧ (cp : ℤ) ∣ Qv.x1 - o.1 ∧ (cp : ℤ) ∣ Qv.x2 - o.2 ∧
    (∃ i : ℤ, Qv.t0 = θ + i) ∧
    ∃ (F : Finset ℕ) (d : ℕ → CoreDatum) (G : ∀ i, Set (Fin (d i).n → ℝ)),
      (∀ i ∈ F, ∀ i' ∈ F, d i = d i' → i = i') ∧
      (∀ i ∈ F, (d i).Ok (coreBox Qv k hk) ∧ MeasurableSet (G i) ∧ ∀ ts ∈ G i, StrictMono ts ∧
        netCount (coreBox Qv k hk) ((d i).rcd ts) = 0 ∧ netParity (coreBox Qv k hk) ((d i).rcd ts) = 0 ∧
        GoodCore (R.S n).P (aR (R.S n).P (R.D n)) ω v Qv (coreBox Qv k hk) k ((d i).rcd ts)) ∧
      lower ((R.S n).P.p * (coreBox Qv k hk).vol -
          aR (R.S n).P (R.D n) ^ 2 * (coreBox Qv k hk).vol * (qstar q v + ω))
        (∑ i ∈ F, ∫⁻ ts in G i, ENNReal.ofReal (((R.S n).P.τ / 2) ^ (d i).n) *
          Zfree (R.S n) 0 .open_ (coreBox Qv k hk) ((d i).rcd ts))

/-! ## The refuted assumptions make the old derivations empty -/

/-- With the false `OpA'` as hypothesis, `D_17` (and everything else about a `Run`) follows from nothing. -/
theorem D_17_from_false (hA : OpA' P₀ c Pal) : D_17 A P₀ c := fun R _ _ _ => absurd hA (not_OpA' Pal (R.ok 0))
#print axioms D_17_from_false
#print axioms c2_no_terminal
end DR
end FH
