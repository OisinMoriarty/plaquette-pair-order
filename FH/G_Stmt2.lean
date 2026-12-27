/-
FH.G_Stmt2: Lemma G.7 to Corollary G.11 of the working text.md, (LC_j), Proposition F.19 in the form used by G.10, S-prior and the
definition of `L₁` (G.3), as propositions. A `def … : Prop` is a statement, not a theorem.
-/
import FH.G_Stmt1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG
open FH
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
local inputs at most `min(u, C_K H^{1/ξ₁})`. -/
def G_7 : Prop := ∃ Clow > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ C17c : ℝ, ∃ C' > 0, ∃ CK > 0, ∀ Cy > 0, ∃ d0, ∃ t : Thr,
  ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (g : ℝ) (y : Fld) (j : ℕ) (u : ℝ), d0 ≤ d → G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
  InI M F q d μ → j ≤ Jd F q d → s₀ ≤ u → u ≤ d / 2 → (u ≤ 2 * Rj F q j ∨ j = Jd F q d) →
  (∀ i < j, Rj F q i ≤ Real.log (2 + u) ^ F.M₀ → LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) →
  (∀ i < j, Real.log (2 + u) ^ F.M₀ < Rj F q i → C17 M F q C17c μ i y g ∧ C17 M F q C17c μ i Fld.zero g) →
  Inp rk M F q s₀ μ m (min u (CK * Real.log (1 / g) ^ (1 / F.ξ))) →
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = u → Admitted (prm M F q μ m) (Hof g) Q lam → ext.fits Q lam →
  (3 / 2 * q.Df ≤ u → ∀ (G : Graph) (Fl : List Flag) (e : Flag), lam.caps.Perm (capsOf rk Q G) → GraphOk Q G →
    (∀ i, q.Λ + 1 - u ^ (-F.X.P₀.δ) ≤ (G.edge i).charge) → FlagsOk (prm M F q μ m) q.r₀ u Q Fl → ∑' ph, e.law ph = 1 →
    Q.gdeep e.x (F.X.d * u) → (F.X.P₀.B : ℝ) ≤ e.r → F.X.P₀.K * e.r ≤ u → u ≤ 2 * F.X.P₀.K ^ 2 * e.r →
    Zwact rk M F q μ m j y g ext Q lam G Fl (fun fl => e.prob rk (prm M F q μ m) (Hof g) ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(1 / 2 * u ^ (-F.X.P₀.δ) * TT (prm M F q μ m) (Hof g) u))) * Zact M F q μ m j y g ext Q lam) ∧
  ((3 / 2 * q.Df ≤ u ∨ Real.log (1 / g) < cstar F.X.P₀ * u ^ F.ξ) →
    er (Real.exp (-(Clow * u ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zact M F q μ m j y g ext Q lam) ∧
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
    ext.fits Q lam → GraphOk Q G → (∀ i, q.Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P q.r₀ s Q Fl →
    ∑' ph, e.law ph = 1 → Q.gdeep e.x (s / 8) → 2 * P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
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

end FHG
#print axioms FHG.IsL1_eps
