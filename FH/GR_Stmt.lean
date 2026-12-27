/-
FH.GR_Stmt: second reading of the statements G.7-G.20 of the working text.md. The text of G_Defs (LocAt), G_Stmt2 and G_Stmt3 is copied into the
namespace FHGR with these corrections; everything else is unchanged, so that all statements use the corrected local inputs.
(1) `AssertFv` (as in FR_Stmt): assertion F only for graphs whose caps sit in a slot of their base. The old `LocAt.asF` asks F for graphs that no
    sequence of cuts produces; as a hypothesis this is more than S-prior gives.
(2) `F19At`: the same, and trial sides at least `𝖡` (B.D8).
(3) `G_7`: the record is `Adm` (caps near their face). The old conclusions (La), (Ta) were claimed for records with caps deep inside the cube, where
    neither Lemma F.1 (`LowerAt`) nor Theorem D.4 (`TermAt`), both stated for `Adm`, says anything.
    (La) at sides below `3D_f/2` with `C'` in place of the microscopic `C_low`.
(4) `InnerOk`: the inner cube lies on the lattice of `Q`. The old one had its own free phase, so "spatial faces on the grid" said nothing.
(5) `G_17`, (G34): `C e (1+C₁)` for `C e C₁`: widths below `3D_f/2` in the frame are bounded by (F8), whose constant `C_bare` of `|b|²` is microscopic
    but not a multiple of an arbitrary `C₁ > 0`. With `C₁ = 100 C_phys` both forms agree.
No axioms, no `sorry`. A `def … : Prop` is a statement, not a theorem.
-/
import FH.G_Stmt3
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG

/-- a cap based at `j` sits in a slot of `j`, within `η/2` (B3) -/
def CapBase (G : Graph) : Prop := ∀ v x u a a' s j, G.node v = .phys x u a a' s (some j) → |u - (j : ℝ)| ≤ η / 2
/-- (F3), as `FH.AssertFv` of FR_Stmt -/
def AssertFv (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ext.fits Q lam → GraphOk Q G → CapBase G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.gdeep e.x (X.d * s) → (P.B : ℝ) ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam
theorem AssertFv.of_old {rk X P Λ r₀ Φ s} (h : AssertF rk X P Λ r₀ Φ s) : AssertFv rk X P Λ r₀ Φ s :=
  fun Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 _ => h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9

section
variable (M : Model) (F : Fix3) (q : Par)
/-- F, P, Lemma F.1 and the prefix at one side. MODEL: Theorem C.11 enters as (A1), periods and symmetries of the prefix. -/
structure LocAt (rk : RankRule) (μ m s : ℝ) : Prop where
  asF : AssertFv rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s
  asP : AssertP rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s
  low : LowerAt (prm M F q μ m) (Pref M F q μ s) F.X.Cadm s
  c11 : PotOkM q.ε₀ (Pref M F q μ s)
/-- at all sides in `[3D_f/2, S]` -/
def Loc (rk : RankRule) (μ m S : ℝ) : Prop := ∀ s, 3 / 2 * q.Df ≤ s → s ≤ S → LocAt M F q rk μ m s
end
variable (rk : RankRule) (M : Model) (F : Fix3) (q : Par)

/-- `H = log(1/g)`, `⊤` at `g = 0` -/
def Hof (g : ℝ) : ℝ≥0∞ := if g = 0 then ⊤ else er (Real.log (1 / g))
/-- (G11) -/
def G11 (d g : ℝ) : Prop := wd F d ≤ g ∧ g ≤ 2 * d ^ (-F.γ)

/-- (LC_j) = (C12), (C13), at rate `g`, `y = 0`, potential `Φ^{[j],0,g}`. "Contains no crossing edge and no cap": the record has only
half-actions. All edges are full; the marks and flags have distance at least `s/6` from the faces; flags are not weighted. -/
def LC (μ m : ℝ) (j : ℕ) (g Ccl ccl Clow : ℝ) : Prop :=
  let P := prm M F q μ m
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Rj F q j ≤ Q.s → Q.s ≤ 2 * Rj F q j → Admitted P (Hof g) Q lam →
    (∀ a ∈ lam.acts, a.kind = .half) → ext.fits Q lam →
    (∀ (G : Graph) (Fl : List Flag), GraphOk Q G → (∀ e, Full Q G e) → (∀ v, Q.gdeep (pt (G.node v)) (Q.s / 6)) →
      FlagsOk P q.r₀ Q.s Q Fl → (∀ f ∈ Fl, Q.gdeep f.x (Q.s / 6)) →
      ZG P g 0 (M.pref F q μ j Fld.zero g) ext Q lam G (fun fl => (Fl.map fun f => f.prob rk P (Hof g) ⟨Q, lam, G, fl, false⟩).prod) ≤
        er (Real.exp (Ccl * G.E - ccl * (Fl.map fun f => f.r ^ (3 / 2 : ℝ)).sum)) *
          Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam) ∧
    er (Real.exp (-(Clow * Q.s ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam

/-- (C17) for stage `i` at field `y`, rate `g`, in the weighted form of J.1: the functions `Φ^{[i+1]} - Φ^{[i]}` have incidence at most
`C R_i^{15} e^{-R_i^{ν_t}}` with the weight `(1+diam)⁶`. NOT recorded: analyticity in complex fields (Lemma C.8). -/
def C17 (C μ : ℝ) (i : ℕ) (y : Fld) (g : ℝ) : Prop := ∃ β : Finset Cell → ℝ,
  (∀ X h mk, |M.pref F q μ (i + 1) y g X h mk - M.pref F q μ i y g X h mk| ≤ β X) ∧
  ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
    ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ C * Rj F q i ^ (15 : ℝ) * Real.exp (-(Rj F q i ^ F.νt))

/-- actual unmarked and weighted kernels of G.4: rate `g`, field `y` with skew factors, potential `Φ^{[j],y,g}`, tests at `H` -/
def Zact (μ m : ℝ) (j : ℕ) (y : Fld) (g : ℝ) (ext : ExtM) (Q : Box) (lam : Record) : ℝ≥0∞ :=
  ZoF (prm M F q μ m) g y.vec (M.pref F q μ j y g) ext Q lam (skewF y)
def Zwact (μ m : ℝ) (j : ℕ) (y : Fld) (g : ℝ) (ext : ExtM) (Q : Box) (lam : Record) (G : Graph) (Fl : List Flag)
    (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  Zw rk (prm M F q μ m) g y.vec (M.pref F q μ j y g) ext Q lam G (Hof g) Fl fun fl => skewF y fl * f fl

/-- F, P, Lemma F.1, prefix at sides `[3D_f/2, S]` and Theorem D.4 at sides `≥ s₀`: the local inputs of G.7–G.10 -/
def Inp (s₀ μ m S : ℝ) : Prop := Loc M F q rk μ m S ∧ D4 F q (M := M) s₀ μ m

/-- Lemma G.7 (l. 2766). `C_low` microscopic; `C'` and `C_K` on `F`; thresholds: `d₀` on `F, C_y`; those on `D_f` in `t`. Hypotheses as
in the text: (LC_i) at `g` and at `0` for stages `i < j` with `R_i ≤ (log(2+u))^{M₀}`, (C17) for the others, the sides of the
local inputs at most `min(u, C_K H^{1/ξ₁})`. 
(La) below `3D_f/2` (only for `H < c_*u^{ξ₁}`) has the constant `C'`: there the constant of Lemma B.12 depends on `𝖡`, it is not microscopic. -/
def G_7 : Prop := ∃ Clow > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ C17c : ℝ, ∃ C' > 0, ∃ CK > 0, ∀ Cy > 0, ∃ d0, ∃ t : Thr,
  ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (g : ℝ) (y : Fld) (j : ℕ) (u : ℝ), d0 ≤ d → G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
  InI M F q d μ → j ≤ Jd F q d → s₀ ≤ u → u ≤ d / 2 → (u ≤ 2 * Rj F q j ∨ j = Jd F q d) →
  (∀ i < j, Rj F q i ≤ Real.log (2 + u) ^ F.M₀ → LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) →
  (∀ i < j, Real.log (2 + u) ^ F.M₀ < Rj F q i → C17 M F q C17c μ i y g ∧ C17 M F q C17c μ i Fld.zero g) →
  Inp rk M F q s₀ μ m (min u (CK * Real.log (1 / g) ^ (1 / F.ξ))) →
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Adm (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
  (3 / 2 * q.Df ≤ u → ∀ (G : Graph) (Fl : List Flag) (e : Flag), lam.caps.Perm (capsOf rk Q G) → GraphOk Q G → CapBase G →
    (∀ i, q.Λ + 1 - u ^ (-F.X.P₀.δ) ≤ (G.edge i).charge) → FlagsOk (prm M F q μ m) q.r₀ u Q Fl → ∑' ph, e.law ph = 1 →
    Q.gdeep e.x (F.X.d * u) → (F.X.P₀.B : ℝ) ≤ e.r → F.X.P₀.K * e.r ≤ u → u ≤ 2 * F.X.P₀.K ^ 2 * e.r →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk (prm M F q μ m) (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u))) * Zact M F q μ m j y g ext Q lam) ∧
  ((3 / 2 * q.Df ≤ u → er (Real.exp (-(Clow * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam) ∧
    (Real.log (1 / g) < cstar F.X.P₀ * u ^ F.ξ → er (Real.exp (-(C' * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam)) ∧
  (u ≤ 3 * q.Df → er (Real.exp (-(C' * q.Df ^ (3 + 7 * F.σ)))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam)

/-- Theorem G.8 (l. 2793), (G17). The text gives no threshold for `d`; `j < J(d)` forces `d` large in terms of `R₀`. -/
def G_8 : Prop := ∃ Clow > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t →
  ∀ μ m (d : ℕ) (g : ℝ), InI M F q d μ → (G11 F d g ∨ g = 0) → Inp rk M F q s₀ μ m (2 * Real.log (2 + d) ^ F.M) →
  ∀ j < Jd F q d, LC rk M F q μ m j g (q.Λ + 1) 1 Clow

/-! ## G.5 -/

def Fld.add (y h : Fld) (x : ℝ) : Fld := { y with b1 := y.b1 + x * h.b1, b2 := y.b2 + x * h.b2, v := y.v + x * h.v, s := y.s + x * h.s }
/-- the local inputs of Theorem G.9 at `d` -/
def Hyp9 (s₀ CK μ m : ℝ) (d J : ℕ) : Prop := TorOk F d J ∧ InI M F q d μ ∧ Sub M q.ε μ m ∧
  Inp rk M F q s₀ μ m (CK * (d : ℝ) ^ (F.κs / F.ξ))
/-- `V^{-1} log Z^Φ_per(y)` at rate `g` -/
def PPhi (μ m : ℝ) (d J : ℕ) (y : Fld) (g : ℝ) : ℝ := Real.log (ZPhi M F q μ m d J y g).toReal / tvol d J

/-- Theorem G.9 (l. 2810). `C` microscopic (times `C_p`, the ratio of the periods). MODEL: the threshold `d₀` is put before `q`: it does
not depend on `D_f, Λ, r₀, ε₀, R₀, ε`. The text says only "`d` large"; Theorem G.14 needs this form (see report). -/
def G_9 : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0,
  ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d → Hyp9 rk M F q s₀ CK μ m d J →
  (∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
    C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J ∧
    0 < M.Zex q.ε μ (2 * m) d J y g ∧ ZPhi M F q μ m d J y g ≠ 0 ∧ ZPhi M F q μ m d J y g ≠ ⊤ ∧
    |M.Zex q.ε μ (2 * m) d J y g / (ZPhi M F q μ m d J y g).toReal - 1| ≤ (d : ℝ) ^ (-(n : ℝ)) ∧
    ∀ h : Fld, h.nm ≤ 1 → h.hor = y.hor →
      |deriv (fun x => Pd M q μ m d J (y.add h x) g) 0 - deriv (fun x => PPhi M F q μ m d J (y.add h x) g) 0| ≤ (d : ℝ) ^ (-(n : ℝ)) ∧
      |deriv (fun x => Pd M q μ m d J (y.add h x) g) 0| ≤ C * F.Cp) ∧
  (∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) → |Pd M q μ m d J (Fld.of z) (wd F d) - Pp M F q μ m d J z| ≤ (d : ℝ) ^ (-(n : ℝ))) ∧
  |Real.log (Zp M F q μ m d J 0).toReal - (prm M F q μ m).p * tvol d J| ≤ C * F.Cp * (d : ℝ) ^ 2

/-! ## G.6 -/

/-- Proposition F.19 (l. 3836) at one side `s` with constant `c`: `H = ∞`, `b = 0`, ratios `s/r ∈ [2K,2K²]`, depth `≥ s/8`,
every unrestricted wall, graph and flag family -/
def F19At (μ m c s : ℝ) : Prop := let P := prm M F q μ m
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag), Q.IsCube → Q.s = s → Unrestr Q lam →
    ext.fits Q lam → GraphOk Q G → CapBase G → (∀ i, q.Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P q.r₀ s Q Fl →
    ∑' ph, e.law ph = 1 → Q.gdeep e.x (s / 8) → (P.B : ℝ) ≤ e.r → 2 * P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    upper (Zw rk P 0 0 (Pref M F q μ s) ext Q lam G ⊤ Fl fun fl => e.prob rk P ⊤ ⟨Q, lam, G, fl, false⟩) (P.p * Q.vol - c * TT P ⊤ s)

/-- S-prior(`D`) at one slope (F.0): all sides in `[3D_f/2, (1-c_gap)D]`, Theorem D.4, and 0.5 without the bound with `L₁` -/
def SPr (t : Thr) (s₀ μ m D : ℝ) : Prop := q.Ok F t ∧ Inp rk M F q s₀ μ m ((1 - F.X.cgap) * D)

/-- Proposition F.19 (l. 3836). Order: the constants up to `R₀` fixed (`q` without `ε`), then `c, s₀`, then side, `ε`, slope. -/
def F_19 : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, ∃ c > 0, ∃ s1, ∀ s, s1 ≤ s → ∀ ε,
  ∀ μ m, InI M F { q with ε := ε } s μ → Sub M ε μ m → SPr rk M F { q with ε := ε } t s₀ μ m s →
    F19At rk M F { q with ε := ε } μ m c s

/-- `ℓ`: the largest multiple of `b₁` with `ℓ ≤ L/2` -/
def ellOf (b1 L : ℕ) : ℕ := b1 * (L / 2 / b1)

/-- Theorem G.10 (l. 2853), (G20). `b₁` a fixed even multiple of `b₀`. Threshold `L₀` after `q` without `ε` and after the constant `c` of
Proposition F.19, before `ε`, the slope and `𝖩`. The slope is any one at which the local inputs hold. -/
def G_10 : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q (L / 2) μ → Sub M ε μ m →
  Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → F19At rk M F { q with ε := ε } μ m c (ellOf b1 L) →
  C25 rk (prm M F { q with ε := ε } μ m) ⊤ 0 Fld.zero (Pref M F { q with ε := ε } μ L) q.r₀ (topR F q L) q.Λ 1 L J

/-- conclusion of G.10 at `L` for all allowed `𝖩`: Corollary G.11, first sentence -/
def Top10 (μ m : ℝ) (L : ℕ) : Prop := ∀ J : ℕ, 2 * L ∣ J → 0 < J →
  C25 rk (prm M F q μ m) ⊤ 0 Fld.zero (Pref M F q μ L) q.r₀ (topR F q L) q.Λ 1 L J

/-! ## The definition of `L₁` (G.3) -/

/-- "`L₁` is chosen so that for every `ε` below the other bounds of 0.5, every slope of the window and every `R ≥ L₁` for which the
assertions hold at all sides `≤ R/2`, the conclusions of Theorem G.10 and Part H hold at `R`." The window is read as `I_R`.
The predicate reads the constants up to `R₀` only: `q.ε` is replaced and `L₁` occurs only in `L₁ ≤ R`. -/
def IsL1 (t : Thr) (h : HC) (s₀ : ℝ) (L₁ : ℝ) : Prop := ∀ ε, Par.Ok F t { q with ε := ε } → ∀ R : ℕ, Even R → L₁ ≤ R →
  (∀ μ m, InI M F q R μ → Sub M ε μ m → Inp rk M F { q with ε := ε } s₀ μ m (R / 2)) →
  (∀ μ m, InI M F q R μ → Sub M ε μ m → Top10 rk M F { q with ε := ε } μ m R) ∧
  ∀ β, (R : ℝ) ^ 2 ≤ β → β ≤ 2 * (R : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * R * k) → PartH M F { q with ε := ε } h R β

/-- `IsL1` does not depend on `q.ε`: the definition is not circular through (G7) -/
theorem IsL1_eps (t : Thr) (h : HC) (s₀ L₁ ε : ℝ) : IsL1 rk M F { q with ε := ε } t h s₀ L₁ ↔ IsL1 rk M F q t h s₀ L₁ := Iff.rfl
/-- and it is monotone: a larger `L₁` also works -/
theorem IsL1_mono {t : Thr} {h : HC} {s₀ L L' : ℝ} (hL : L ≤ L') (H : IsL1 rk M F q t h s₀ L) : IsL1 rk M F q t h s₀ L' :=
  fun ε he R hR hr => H ε he R hR (hL.trans hr)

/-- Part H (Theorems H.1–H.16, H.14, Lemma H.19, Corollary H.22(b)) as Part G uses it: microscopic constants, threshold on the constants
up to `R₀`, uniform in `ε` and the slope; hypothesis: Theorem G.10 at the circumference for all slopes of `I_R`, and the prefix. -/
def PartH_all : Prop := ∃ h : HC, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L0 : ℝ, ∀ ε, Par.Ok F t { q with ε := ε } →
  ∀ R : ℕ, L0 ≤ R → Even R → (∀ μ m, InI M F q R μ → Sub M ε μ m → Top10 rk M F { q with ε := ε } μ m R ∧
      PotOkM q.ε₀ (Pref M F { q with ε := ε } μ R)) →
  ∀ β, (R : ℝ) ^ 2 ≤ β → β ≤ 2 * (R : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * R * k) → PartH M F { q with ε := ε } h R β


/-! ## G.7 -/

/-- (C23) for `n = 2` as Part G uses it, constant `e2 = ε₂(R₀)`: second differences in the real field of the potential on the torus, for
fields up to `(log(2+d))^{-11M}`, which is below `δ_{J-1}/2` for large `d` by `R_{J-1} ≤ (log(2+d))^M`. -/
def Eps2 (μ : ℝ) (d J : ℕ) (e2 : ℝ) : Prop := ∀ (g : ℝ) (y h : Fld), G11 F d g → y.hor = h.hor →
  y.nm ≤ Real.log (2 + d) ^ (-11 * F.M) → h.nm ≤ Real.log (2 + d) ^ (-11 * F.M) → ∀ w base mk,
  |PhiT (M.pref F q μ (Jd F q d) (y.add h 1) g) d J w base mk + PhiT (M.pref F q μ (Jd F q d) (y.add h (-1)) g) d J w base mk -
    2 * PhiT (M.pref F q μ (Jd F q d) y g) d J w base mk| ≤ e2 * h.nm ^ 2 * tvol d J

/-- the standing data of G.12–G.14 for one torus -/
def Set14 (h : HC) (s₀ CK L₁ μ m : ℝ) (d J R : ℕ) : Prop :=
  4 ≤ d ∧ G7 F q L₁ ∧ Hyp9 rk M F q s₀ CK μ m d J ∧ AnchorHyp M F q h L₁ d R

/-- Lemma G.12 (l. 2899), (G25). The text states no hypothesis on the anchor and the slope; the proof uses (G9), so the setting of G.5 is
added here (see report). `Real.log` is the logarithm of the absolute value. -/
def G_12 : Prop := ∀ h : HC, ∃ c1 > 0, ∃ C > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0,
  ∀ F : Fix3, F.Ok → F.θ = θ → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁, G7 F q L₁ →
  ∀ μ m (d J R : ℕ), d0 ≤ d → TorOk F d J → InI M F q d μ → Sub M q.ε μ m → AnchorHyp M F q h L₁ d R →
  ∀ (y : Fld) (g : ℝ), wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → |y.v| ≤ Cy * (d : ℝ) ^ (-F.γ) →
    Pd M q μ m d J y g ≤ (prm M F q μ m).p + C * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + Cθ / d + C * brk F q L₁ d

/-- the field `𝖻 e` with skew field `s` on axis `hor` -/
def fe (e : ℝ × ℝ) (hor : Bool) (b s : ℝ) : Fld := ⟨b * e.1, b * e.2, 0, s, hor⟩
/-- unit vector with `e_j ≥ 1/√2` on the axis of the skew field -/
def UE (e : ℝ × ℝ) (hor : Bool) : Prop := e.1 ^ 2 + e.2 ^ 2 = 1 ∧ (Real.sqrt 2)⁻¹ ≤ (if hor then e.1 else e.2)

/-- Lemma G.13 (l. 2904), (G26), (G27). Hypotheses of Theorem G.9 at `d` added (the proof uses G.9(b); the text does not say so). -/
def G_13 : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0,
  ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d → Hyp9 rk M F q s₀ CK μ m d J → ∀ e2, Eps2 M F q μ d J e2 →
  ∀ e hor b g s, UE e hor → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
    let P := fun b s => Pd M q μ m d J (fe e hor b s) g
    P 0 0 - C * e2 * b ^ 2 - (d : ℝ) ^ (-(n : ℝ)) ≤ P b 0 ∧
    P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C * s ^ 2 + C * e2 * (b ^ 2 + s ^ 2) + (d : ℝ) ^ (-(n : ℝ))

/-- Theorem G.14 (l. 2910). `c_per, C_per, ε₂^*` microscopic, before `θ`, the exponents and `a₀`. The threshold `d₀` for error `η` is chosen
after items 1–3 (`F`), `a₀`, `z = (z,ζ)`, before `D_f, Λ, r₀, ε₀, R₀, ε, L₁` and the slope. In (G29) the threshold depends on `C_y`. -/
def G_14 : Prop := ∀ h : HC, ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0, ∀ F : Fix3, F.Ok → F.θ = θ →
  F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr,
  (∀ a0 > 0, ∀ z : Fin 3 → ℝ, ∀ et > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ a, (a = a0 * (d : ℝ) ^ (-F.γ) ∨ a = a0 * (d : ℝ) ^ (-F.γ')) →
      cper * sq3 z - et ≤ (a ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a * z i) - (prm M F q μ m).p) ∧
      (a ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a * z i) - (prm M F q μ m).p) ≤ Cper * sq3 z + et) ∧
  ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d ∧
      Pd M q μ m d J (Fld.of z) (wd F d) ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d

/-! ## G.8 -/

/-- the wall of G.8: prescribed words, prescribed half-actions (records without caps), open or conditional exterior -/
def WallOk (Q : Box) (lam : Record) (ext : ExtM) : Prop := Unrestr Q lam ∧ ext.fits Q lam
/-- open unmarked kernel of `Q` with free pins at rate `z₀`, field `b`, reference potential at side `D` -/
def Zu (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (ext : ExtM) (Q : Box) (lam : Record) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  ZoF (prm M F q μ m) z0 b (Pref M F q μ D) ext Q lam f
/-- (G30) -/
def G30 (D κ' z0 : ℝ) : Prop := z0 = 0 ∨ (0 < z0 ∧ z0 ≤ Real.exp (-(D ^ κ')))

/-- inner cube of Lemma G.15: side `l`, time faces at half-integers, spatial faces on the grid, distance at least `eD/2` from the faces -/
def InnerOk (Q Q' : Box) (e : ℝ) : Prop := Q'.IsCube ∧ (Q'.L1 : ℝ) = Q'.s ∧ (1 - 3 * e) * Q.s ≤ Q'.s ∧ Q'.s ≤ (1 - 2 * e) * Q.s ∧
  (∃ k : ℤ, Q'.t0 = k + 1 / 2) ∧ (∃ k : ℤ, Q'.t1 = k + 1 / 2) ∧
  (∀ x ∈ Q'.sites, ∀ f, e * Q.s / 2 ≤ faceDepth Q f x Q'.t0 ∧ e * Q.s / 2 ≤ faceDepth Q f x Q'.t1) ∧ Q'.sites ⊆ Q.sites ∧
  (b₀ : ℤ) ∣ Q'.x1 - Q.x1 ∧ (b₀ : ℤ) ∣ Q'.x2 - Q.x2
/-- distance to `½ℤ` -/
def dh (v : ℝ) : ℝ := |v - round (2 * v) / 2|
open Classical in
/-- the event `𝓔` of Lemma G.15 in terms of the times of the lateral crossing moves; `q' = D^{-2}/C` -/
def EvE (Q' : Box) (D Cq Ce : ℝ) (fl : FreeList) : Prop :=
  let v := (halves Q' fl).map (·.t)
  (v.length : ℝ) ≤ Ce * D ^ 2 ∧
    ((gaps v).map fun g => logp (D ^ (-2 : ℝ) / Cq / g)).sum + (v.map fun x => logp (D ^ (-2 : ℝ) / Cq / dh x)).sum ≤ Ce * D ^ 2

open Classical in
/-- Lemma G.15 (l. 2948). `C` of `q'` microscopic; `C_e` on `e, C_a`. No threshold for `D` is stated in the text; here `D ≥ D₀(e,C_a)` (a side
in `[(1-3e)D,(1-2e)D]` on the grid needs it). -/
def G_15 : Prop := ∃ Cq > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ e, 0 < e → e ≤ 1 / 20 → ∀ Ca, ∃ Ce > 0, ∃ D0, ∀ q : Par, q.Ok F t →
  ∀ μ m (Q : Box) (lam : Record) (ext : ExtM) (b : Fin 3 → ℝ) (z0 : ℝ), D0 ≤ Q.s → Q.IsCube → WallOk Q lam ext → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 →
  InI M F q Q.s μ → PotOkM q.ε₀ (Pref M F q μ Q.s) → er (Real.exp (-(Ca * Q.s ^ 3))) ≤ Zu M F q μ m Q.s z0 b ext Q lam (fun _ => 1) →
  ∃ Q', InnerOk Q Q' e ∧ Zu M F q μ m Q.s z0 b ext Q lam (fun _ => 1) ≤
    2 * Zu M F q μ m Q.s z0 b ext Q lam (fun fl => if EvE Q' Q.s Cq Ce fl then 1 else 0)

/-- the crossing moves of `Q'`: exactly one end in `Q'` -/
def CrossEv (Q' : Box) : FreeEvent → Prop
  | .move x h a b a' b' => ordMove a b a' b' = true ∧ ¬ (x ∈ Q'.sites ↔ nbr x h ∈ Q'.sites)
  | .pin .. => False
open Classical in
/-- `∫_𝓔 dΠ(ξ) Z_{Q'}(ξ)` of (G32): sum over words at the two time faces, crossing moves with their rates and tilts (`Π`), times the open
core kernel with these data at rate `z₀` -/
def coreInt (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (Q' : Box) (E : FreeList → Prop) : ℝ≥0∞ := let P := prm M F q μ m
  ∑' ww : {w : Word × Word // ∀ x, x ∉ Q'.sites → w.1 x = .e ∧ w.2 x = .e}, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
    ∫⁻ ts in simplex Q' n, if (∀ i, CrossEv Q' (ev i)) ∧ E ⟨n, ts, ev⟩ then
      er ((∏ i, amplitude P 0 (ev i)) * Real.exp (b 0 * current P Q' ev 0 0 + b 1 * current P Q' ev 0 1)) *
        Zu M F q μ m D z0 b .open_ Q' ⟨ww.1.1, ww.1.2, halves Q' ⟨n, ts, ev⟩⟩ (fun _ => 1) else 0

/-- Theorem G.16 (l. 2957), (G32). `d = l + 2k₀b₀` even, torus of side and period `d`, hypotheses of Theorem G.9 at `d`. -/
def G_16 : Prop := ∀ Cq > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e → e ≤ 1 / 20 →
  ∀ Ce > 0, ∃ Ce' > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d →
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce))
    (tvol d d * Pd M q μ m d d (Fld.of b) (wd F d) + Ce' * D ^ (2 + F.κs) * Real.log (2 * D)) ∧
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce)) (tvol d d * Pp M F q μ m d d b + Ce' * D ^ (2 + F.κs) * Real.log (2 * D) + 1)

/-- S-prior(`D`) for every slope of the window (J1) **of each side** (F.0, ) -/
def SPrAll (t : Thr) (s₀ D : ℝ) : Prop := q.Ok F t ∧ (∀ s μ m, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D → InI M F q s μ → Sub M q.ε μ m →
  LocAt M F q rk μ m s) ∧ ∀ s μ m, 0 < s → InI M F q s μ → Sub M q.ε μ m → D4 F q (M := M) s₀ μ m
/-- hypotheses of Theorem G.14 on a torus of side `d` that are not part of S-prior: (G7), an anchor with Part H, `ε₂(R₀) ≤ ε₂^*` -/
def Hyp14 (h : HC) (e2s L₁ μ : ℝ) (d J : ℕ) : Prop := G7 F q L₁ ∧ (∃ R, AnchorHyp M F q h L₁ d R) ∧ ∃ e2 ≤ e2s, Eps2 M F q μ d J e2

/-- Theorem G.17 (l. 2974), (G34), (G35). `C_per` is the constant of G.14; `C_σ` depends on `σ` and the grading, `C` is microscopic. -/
def G_17 (h : HC) (Cper e2s : ℝ) : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0,
  (∀ e, 0 < e → e ≤ 1 / 20 → (C * e) ^ F.ξ ≤ 1 / 2 → ∃ Ce > 0, ∃ D0, ∀ q : Par, ∀ L₁ μ m (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ), D0 ≤ Q.s → SPrAll rk M F q t s₀ Q.s → InI M F q Q.s μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * Q.s ≤ d → (d : ℝ) ≤ (1 - e) * Q.s → Hyp14 M F q h e2s L₁ μ d d) →
    Q.IsCube → WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + (Cper + C * e * (1 + F.X.C₁)) * sq3 b * Q.vol +
      Cs * (1 + F.X.C₂) * e ^ F.σ * Q.s ^ (2 + F.σ) + Ce * Q.s ^ (2 + F.κs) * Real.log (2 * Q.s))) ∧
  (8 * Cper ≤ F.X.C₁ → ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ ∃ D0, ∀ q : Par, ∀ L₁ μ m (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ), D0 ≤ Q.s → SPrAll rk M F q t s₀ Q.s → InI M F q Q.s μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * Q.s ≤ d → (d : ℝ) ≤ (1 - e) * Q.s → Hyp14 M F q h e2s L₁ μ d d) →
    Q.IsCube → WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + F.X.C₁ / 4 * sq3 b * Q.vol +
      F.X.C₂ / 4 * Q.s ^ (2 + F.σ)))

/-! ## G.9: the density `q` -/

/-- one member of a sequence `R → ∞`: side, items 4–5, `L₁`, slope, subgradient -/
structure Mem where
  R : ℝ
  q : Par
  L₁ : ℝ
  μ : ℝ
  m : ℝ
def Mem.a (c : Mem) (F : Fix3) : ℝ := c.R ^ (-F.γ)
def Mem.P (c : Mem) (F : Fix3) (M : Model) : Params := prm M F c.q c.μ c.m
/-- sequences of G.9: S-prior(`R`), the slope in the window of `R`, and the hypotheses of Theorem G.14 at fixed fractions of `R` -/
structure SeqG (t : Thr) (h : HC) (e2s s₀ : ℝ) (c : ℕ → Mem) : Prop where
  top : Tendsto (fun n => (c n).R) atTop atTop
  pri : ∀ n, SPrAll rk M F (c n).q t s₀ (c n).R
  slope : ∀ n, InI M F (c n).q (c n).R (c n).μ ∧ Sub M (c n).q.ε (c n).μ (c n).m
  h14 : ∀ f, 0 < f → f < 1 → ∀ᶠ n in atTop, ∀ d J : ℕ, TorOk F d J → f * (c n).R ≤ d → (d : ℝ) ≤ (1 - F.X.cgap) * (c n).R →
    Hyp14 M F (c n).q h e2s (c n).L₁ (c n).μ d J

/-- `2^{-j}R` rounded down to the grid -/
def Dj (j : ℕ) (R : ℝ) : ℝ := b₀ * ⌊R / 2 ^ j / b₀⌋₊
/-- `sup_walls log Z_∅(·; b)|_{g=0} - p|Q|` over cubes of side `s`, open unmarked unpinned kernel, unrestricted walls -/
def supL (μ m R s : ℝ) (b : Fin 3 → ℝ) : EReal := ⨆ (Q : Box) (lam : Record) (_ : Q.IsCube ∧ Q.s = s ∧ (Q.L1 : ℝ) = s ∧ Unrestr Q lam),
  logZ (Zu M F q μ m R 0 b .open_ Q lam fun _ => 1) - ((prm M F q μ m).p * Q.vol : ℝ)
/-- the quotient in (G36) -/
def rat (c : Mem) (j : ℕ) (z : Fin 3 → ℝ) : EReal :=
  supL M F c.q c.μ c.m c.R (Dj j c.R) (fun i => c.a F * z i) / ((c.a F ^ 2 * Dj j c.R ^ 3 : ℝ) : EReal)
/-- (G36) along a sequence on which all limits exist: `q_j` for `j ≥ 1`, `q = lim q_j` -/
def QLim (c : ℕ → Mem) (qj : ℕ → (Fin 3 → ℝ) → ℝ) (qq : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ j ≥ 1, ∀ z, Tendsto (fun n => rat M F (c n) j z) atTop (𝓝 ((qj j z : ℝ) : EReal))) ∧ ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (qq z))

def Cvx (f : (Fin 3 → ℝ) → ℝ) : Prop := ConvexOn ℝ Set.univ f

/-- Lemma G.18 (l. 2993). `C₃` depends on `F` (it is the constant of (F7)). -/
def G_18 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∀ c, SeqG rk M F t h e2s s₀ c →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
    (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ ∀ z, qq z ≤ C3 * sq3 z

/-- Lemma G.19 (l. 2999): tori of side and period `d_n`, `d_n/R_n → κ ∈ (0,1)` -/
def G_19 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ c, SeqG rk M F t h e2s s₀ c → ∀ qj qq, QLim M F c qj qq →
  ∀ (d : ℕ → ℕ) κ, 0 < κ → κ < 1 → (∀ n, Even (d n)) → Tendsto (fun n => (d n : ℝ) / (c n).R) atTop (𝓝 κ) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop,
    Pp M F (c n).q (c n).μ (c n).m (d n) (d n) (fun i => (c n).a F * z i) ≤ ((c n).P F M).p + (c n).a F ^ 2 * (qq z + et)

/-- Theorem G.20 (l. 3003), (G37). Boxes with sides `ρ_i R` up to `O(b₀)`, `ρ_i ∈ (0,1]` fixed; walls of G.8, uniform. -/
def G_20 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ c, SeqG rk M F t h e2s s₀ c → ∀ qj qq, QLim M F c qj qq →
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c n).R| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c n).R| ≤ b₀ → |S.len - ρ 2 * (c n).R| ≤ b₀ → S.len ≤ (c n).R →
    (S.L1 : ℝ) ≤ (c n).R → (S.L2 : ℝ) ≤ (c n).R → WallOk S lam ext → 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) →
      upper (Zu M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) ext S lam fun _ => 1)
        (((c n).P F M).p * S.vol + (c n).a F ^ 2 * S.vol * (qq z + et))


end FHGR
#print axioms FHGR.AssertFv.of_old
#print axioms FHGR.IsL1_mono
