/-
FH.T_J1: how the parts fit. Concrete meaning of the abstract propositions of FH.J_Induction, and all four fields of `TorusInputs` from the statements of
Parts C, F, G, H (`FHGR.F_19`, `G_9`, `G_10L`, `C11at`, `PartH_all`). One index `n`: a tuple `q n` of the constants of items 4 (`D_f, Λ, r₀, ε₀, R₀`).
Every assertion at a side means: for all slopes of the window (J1) of that side. No axioms, no `sorry`.
-/
import FH.T_F19
import FH.GR_10b
import FH.J_Induction
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH FHG

section
variable (rk : FHG.RankRule) (M : Model) (F : Fix3)
/-- the tuple with hopping `ε` -/
def Par.at (q : Par) (ε : ℝ) : Par := { q with ε := ε }
/-- items 4 obey 0.5 for some `ε` -/
def Base (t : Thr) (q : Par) : Prop := ∃ ε, (Par.at q ε).Ok F t
/-- the threshold of 0.5 without the bound that contains `L₁` -/
def e0of (t : Thr) (q : Par) : ℝ := min (q.ε₀ ^ (4 * F.A)) (min (Real.exp (-q.R₀)) t.em)
variable {F}
theorem Base.ok {t : Thr} {q : Par} (h : Base F t q) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < e0of F t q) : (Par.at q ε).Ok F t := by
  obtain ⟨e, h⟩ := h
  exact ⟨h.Df, h.Λ, h.r, h.e0, h.R, h0, h1.le.trans (min_le_left _ _), h1.le.trans ((min_le_right _ _).trans (min_le_left _ _)),
    h1.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
theorem Base.pos {t : Thr} {q : Par} (h : Base F t q) : 0 < e0of F t q := by
  obtain ⟨e, h⟩ := h
  exact lt_min (Real.rpow_pos_of_pos h.e0.1 _) (lt_min (Real.exp_pos _) t.pos)

/-- exponent of the local sides of G.9 -/
theorem e9 (hF : F.Ok) : 0 < F.κs / F.ξ ∧ F.κs / F.ξ < 1 := by
  have g1 := hF.glt
  have ks : 0 < F.κs := by have := hF.x.g11.1; unfold Fix3.κs Fix3.σ; linarith
  have xi : 0 < F.ξ := by have a := hF.x.g11; unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]
  exact ⟨div_pos ks xi, by have := hF.g2; rw [mul_div_assoc] at this; linarith [div_pos ks xi]⟩
/-- fixed constants of J -/
def Kof (hF : F.Ok) (CK : ℝ) : J.Fixed where
  cgap := F.X.cgap
  θ := F.θ
  e₉ := F.κs / F.ξ
  CK := max CK 1
  M := F.M
  cgap_pos := hF.x.gap.1
  cgap_le := hF.x.gap.2.trans (min_le_right _ _)
  θ_pos := hF.θ.1
  θ_le := hF.θ.2
  e₉_pos := (e9 hF).1
  e₉_lt := (e9 hF).2
  CK_ge := le_max_right _ _
  M_pos := by have h := hF.s; by_contra hc; push_neg at hc; nlinarith [h.1, h.2.2.2.1]
/-- choices of J.3 -/
def Chof (hF : F.Ok) (CK : ℝ) (t : Thr) (q : ℕ → Par) (hb : ∀ n, Base F t (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) : J.Choice (Kof hF CK) where
  Df n := (q n).Df
  e' n := e0of F t (q n)
  Df_pos n := by obtain ⟨e, h⟩ := hb n; exact h.Df.2
  Df_tend := hD
  e'_pos n := (hb n).pos
variable (F)
/-- "at side `D`, for all slopes of `I_D`" -/
def AllS (q : ℕ → Par) (n : ℕ) (ε D : ℝ) (Z : ℝ → ℝ → Prop) : Prop := ∀ μ m, InI M F (q n) D μ → Sub M ε μ m → Z μ m
/-- the four assertions of J.1. `Pre`: Theorem C.11 at `D`, with the tails of B.D5 to all prior sides -/
def As (q : ℕ → Par) : J.Asserts where
  Pre n ε D := AllS M F q n ε D fun μ _ => FHG.PotOkM (q n).ε₀ (Pref M F (Par.at (q n) ε) μ D) ∧ ∀ s, 3 / 2 * (q n).Df ≤ s → s ≤ (1 - F.X.cgap) * D →
    TailLe (Pref M F (Par.at (q n) ε) μ D) (Pref M F (Par.at (q n) ε) μ s) s (1 / 100)
  Lo n ε D := AllS M F q n ε D fun μ m => FHG.LowerAt (prm M F (Par.at (q n) ε) μ m) (Pref M F (Par.at (q n) ε) μ D) F.X.Cadm D
  P n ε D := AllS M F q n ε D fun μ m => FHG.AssertP rk F.X (prm M F (Par.at (q n) ε) μ m) (q n).Λ (q n).r₀ (Pref M F (Par.at (q n) ε) μ D) D
  F n ε D := AllS M F q n ε D fun μ m => FHGR.AssertFv rk F.X (prm M F (Par.at (q n) ε) μ m) (q n).Λ (q n).r₀ (Pref M F (Par.at (q n) ε) μ D) D
/-- the torus statements: (F29) with constant `cF n`; the pressure clause of G.9; Theorem G.10 (all allowed `𝖩`); Part H for `β ∈ [L²,2L²]`, `β/τ ∈ 2Lℕ` -/
def To (h : HC) (C9 : ℝ) (q : ℕ → Par) (cF : ℕ → ℝ) : J.Torus where
  F19 n ε s := AllS M F q n ε s fun μ m => FHGR.F19At rk M F (Par.at (q n) ε) μ m (cF n) s
  G9 n ε d := AllS M F q n ε d fun μ m => ∀ J, TorOk F d J →
    |Real.log (Zp M F (Par.at (q n) ε) μ m d J 0).toReal - (prm M F (Par.at (q n) ε) μ m).p * tvol d J| ≤ C9 * F.Cp * (d : ℝ) ^ 2
  G10 n ε L := AllS M F q n ε L fun μ m => FHGR.Top10 rk M F (Par.at (q n) ε) μ m L
  H n ε L := ∀ β, (L : ℝ) ^ 2 ≤ β → β ≤ 2 * (L : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * L * k) → PartH M F (Par.at (q n) ε) h L β
end

/-- Theorem D.4 for the tuples used (l. 3139): it is unconditional, `D4` is its form in G_Defs -/
def D4all (M : Model) (F : Fix3) (t : Thr) (s₀ : ℝ) : Prop := ∀ q : Par, q.Ok F t → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → FHG.D4 F q (M := M) s₀ μ m

/-- `PartH_all` with the constants `h` shown: `h` is microscopic, so `C_per` of G.14 and then `C₁ ≥ 8C_per` may depend on it -/
def PartHat (rk : FHG.RankRule) (M : Model) (h : HC) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L0 : ℝ, ∀ ε, Par.Ok F t { q with ε := ε } →
  ∀ R : ℕ, L0 ≤ R → Even R → (∀ μ m, InI M F q R μ → Sub M ε μ m → FHGR.Top10 rk M F { q with ε := ε } μ m R ∧
      FHG.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ R)) →
  ∀ β, (R : ℝ) ^ 2 ≤ β → β ≤ 2 * (R : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * R * k) → PartH M F { q with ε := ε } h R β
theorem partHat_iff (rk : FHG.RankRule) (M : Model) : FHGR.PartH_all rk M ↔ ∃ h, PartHat rk M h := Iff.rfl

variable {rk : FHG.RankRule} {M : Model} {F : Fix3}
/-- the local inputs of Part G at one slope of `I_R` from the assertions for all slopes at sides `≤ S ≤ R` -/
theorem inp_of_upTo (hF : F.Ok) (hM : M.Ok) {CK : ℝ} {t t4 : Thr} {q : ℕ → Par} {hb hD} {s₀ : ℝ} (h4 : D4all M F t4 s₀) {n : ℕ} {ε S R μ m : ℝ}
    (hq : (Par.at (q n) ε).Ok F t4) (hU : (As rk M F q).UpTo (Chof hF CK t q hb hD) n ε S) (hR : S ≤ R) (R1 : 1 ≤ R)
    (hμ : InI M F (q n) R μ) (hm : Sub M ε μ m) : FHGR.Inp rk M F (Par.at (q n) ε) s₀ μ m S := by
  refine ⟨fun s a b => ?_, h4 _ hq R μ m R1 hμ hm⟩
  have s0 : 0 < s := by have := hq.Df.2; linarith
  have i : InI M F (q n) s μ := InI.mono hF hM hq.e0.1 s0 (b.trans hR) hμ
  obtain ⟨x, y, z, w⟩ := hU s a b
  exact ⟨w μ m i hm, z μ m i hm, y μ m i hm, (x μ m i hm).1⟩

set_option maxHeartbeats 1000000 in
/-- **All four fields of `TorusInputs`** from the statements of Parts C, D, F, G, H. Order: items 1-3 (`F`, `s₀`), threshold `t`, `C_K`; then any sequence of
items 4; then `cF`, the constant of F.19, which may depend on `n`. -/
theorem torusInputs (hM : M.Ok) (hF : F.Ok) (hτ : F.X.P₀.τ = M.τ) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    (f19 : FHGR.F_19 rk M) (g9 : FHGR.G_9 rk M) (g10 : FHGR.G_10L rk M) (c11 : FHGR.C11at rk M) {h : HC} (pH : PartHat rk M h) :
    ∃ (C9 : ℝ) (CK : ℝ) (t : Thr), ∀ t' : Thr, ∀ q : ℕ → Par, ∀ (hb : ∀ n, Base F (t.sup t') (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop),
      ∃ cF : ℕ → ℝ, (∀ n, 0 < cF n) ∧ J.TorusInputs (Chof hF CK (t.sup t') q hb hD) (As rk M F q) (To rk M F h C9 q cF) := by
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨C9, hC9, g9⟩ := g9
  obtain ⟨CK, hCK, t9, g9⟩ := g9 F hF hτ s₀
  obtain ⟨d9, g9⟩ := g9 1 one_pos 1
  obtain ⟨t1, f19⟩ := f19 F hF hτ s₀
  obtain ⟨t2, g10⟩ := g10 F hF hτ s₀
  obtain ⟨t3, c11⟩ := c11 F hF hτ s₀
  obtain ⟨t5, pH⟩ := pH F hF hτ
  refine ⟨C9, CK, (t4.sup t9).sup ((t1.sup t2).sup (t3.sup t5)), fun t' q hb hD => ?_⟩
  set Ch := Chof hF CK (((t4.sup t9).sup ((t1.sup t2).sup (t3.sup t5))).sup t') q hb hD
  have ok : ∀ n ε, 0 < ε → ε < Ch.e' n → (Par.at (q n) ε).Ok F ((t4.sup t9).sup ((t1.sup t2).sup (t3.sup t5))) := fun n ε a b => ((hb n).ok a b).left
  choose c c0 s1 f19 using fun n => f19 (q n)
  have gap := hF.x.gap.1
  have gap' : F.X.cgap ≤ 1 / 4 := hF.x.gap.2.trans (min_le_right _ _)
  refine ⟨c, c0, ⟨fun n => ⟨max 1 (s1 n), fun ε s a b hs hS μ m hμ hm => ?_⟩, ?_, ⟨1024, by norm_num, fun n => ?_⟩, fun n => ?_⟩⟩
  · have o := ok n ε a b
    have s0 : 1 ≤ s := (le_max_left _ _).trans hs
    exact f19 n s ((le_max_right _ _).trans hs) ε μ m hμ hm ⟨o.right.left.left, inp_of_upTo hF hM h4 o.left.left hS (by nlinarith) s0 hμ hm⟩
  · obtain ⟨g, hg⟩ := J.g9side_small (Kof hF CK) 1 one_pos
    refine ⟨max (max g d9) 1, fun n ε d a b hd hev hU μ m hμ hm J hJ => ?_⟩
    have o := ok n ε a b
    have d1 : g ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
    have d2 : d9 ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd
    have d3 : (1 : ℝ) ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
    have i := inp_of_upTo hF hM h4 o.left.left hU (by have := hg d d1; linarith) d3 hμ hm
    refine (g9 _ o.left.right μ m d J d2 ⟨hJ, hμ, hm, i.mono ?_⟩).2.2
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨L0, g10⟩ := g10 (2 * b₀) dvd_rfl (by norm_num [b₀]) (q n) (c n) (c0 n)
    refine ⟨max L0 2048, fun ε L a b hL hev hU hF19 _ μ m hμ hm J hJ hJ0 => ?_⟩
    have o := ok n ε a b
    have l1 : (2048 : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    have el1 : (ellOf (2 * b₀) L : ℝ) ≤ L / 2 := by
      have : ellOf (2 * b₀) L ≤ L / 2 := Nat.mul_div_le _ _
      calc (ellOf (2 * b₀) L : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ L / 2 := Nat.cast_div_le
    have el2 : (L : ℝ) / 2 - 1024 ≤ ellOf (2 * b₀) L := by
      have : L ≤ 2 * ellOf (2 * b₀) L + 2048 := by simp only [ellOf, b₀]; omega
      have : (L : ℝ) ≤ 2 * ellOf (2 * b₀) L + 2048 := by exact_mod_cast this
      linarith
    have elp : (0 : ℝ) < ellOf (2 * b₀) L := by
      have h2 : 2048 ≤ L := (le_max_right _ _).trans hL
      have : 512 ≤ ellOf (2 * b₀) L := by simp only [ellOf, b₀]; omega
      have : (512 : ℝ) ≤ ellOf (2 * b₀) L := by exact_mod_cast this
      linarith
    exact g10 ε o.right.left.right μ m L J ((le_max_left _ _).trans hL) hev hJ hJ0 hμ hm (inp_of_upTo hF hM h4 o.left.left hU (by linarith) (by linarith) hμ hm)
      (hF19 _ el2 el1 μ m (InI.mono hF hM o.e0.1 elp (by linarith) hμ) hm)
  · obtain ⟨L3, c11⟩ := c11 (q n)
    obtain ⟨L4, pH⟩ := pH (q n)
    obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (max L3 L4))
    refine ⟨N, fun ε L a b hL hev hU hG β b1 b2 b3 => ?_⟩
    have o := ok n ε a b
    have l : max 2 (max L3 L4) ≤ (L : ℝ) := hN.trans (by exact_mod_cast hL)
    have l2 : (2 : ℝ) ≤ L := (le_max_left _ _).trans l
    refine pH ε o.right.right.right L ((le_max_right _ _).trans ((le_max_right _ _).trans l)) hev (fun μ m hμ hm => ⟨hG μ m hμ hm, ?_⟩) β b1 b2 b3
    exact c11 ε o.right.right.left L ((le_max_left _ _).trans ((le_max_right _ _).trans l)) μ m hμ hm
      (inp_of_upTo hF hM h4 o.left.left hU (by linarith) (by linarith) hμ hm)
end FH.T
#print axioms FH.T.inp_of_upTo
#print axioms FH.T.torusInputs
