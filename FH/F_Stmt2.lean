/-
FH.F_Stmt2: F.13–F.22 of Part F of the working text.md as Lean propositions, and local forms `Need_…` of the statements of Parts D
and G that F.21, F.22 name as hypotheses. Conventions as in F_Stmt.
-/
import FH.F_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (rk : RankRule) (X : Fixd)

/-! ## F.13–F.15: matrices between end words -/

/-- words on the sites of a box; extension by `e` -/
abbrev WordOn (Q : Box) := {x // x ∈ Q.sites} → Letter
open Classical in
def WordOn.ext {Q : Box} (w : WordOn Q) : Word := fun x => if h : x ∈ Q.sites then w ⟨x, h⟩ else .e
instance : Fintype Letter := ⟨{.e, .d, .c, .s}, fun x => by cases x <;> decide⟩
/-- the matrix of the column: open convention, zero field, no flags, prescribed actions `acts` and the nodes of `G` -/
def colMat (P : Params) (g : ℝ) (Φ : MPot) (Q : Box) (acts : List Action) (G : Graph) (w w' : WordOn Q) : ℝ≥0∞ :=
  ZG P g 0 Φ .open_ Q ⟨w.ext, w'.ext, acts⟩ G fun _ => 1
/-- `log ‖U‖ ≤ y` for the operator norm on `ℓ²`, input words restricted to `S`; for nonnegative entries nonnegative
vectors suffice -/
def LogNorm {Q : Box} (U : WordOn Q → WordOn Q → ℝ≥0∞) (S : Set (WordOn Q)) (y : ℝ) : Prop :=
  ∀ f k : WordOn Q → ℝ, (∀ w, 0 ≤ f w) → (∀ w, 0 ≤ k w) → (∀ w ∉ S, f w = 0) → ∑ w, f w ^ 2 ≤ 1 → ∑ w, k w ^ 2 ≤ 1 →
    ∑ w, ∑ w', er (f w) * U w w' * er (k w') ≤ er (Real.exp y)
/-- column of side `l` over a time interval of length `T'`; free actions in the lateral strip only -/
def Col (Q : Box) (l : ℕ) (T' : ℝ) (acts : List Action) : Prop := Q.L1 = l ∧ Q.L2 = l ∧ Q.len = T' ∧
  ∀ a ∈ acts, a.kind = .half ∧ a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∃ f : Face, f.temporal = false ∧ faceDepth Q f a.u.x a.t ≤ 16
open Classical in
/-- number of nodes in `Q` plus their edges -/
def nNode (Q : Box) (G : Graph) : ℕ := (Finset.univ.filter fun v => (G.node v).In Q ∧ (G.node v).isPhys).card +
  (Finset.univ.filter fun e => (G.node (G.edge e).tl).In Q ∨ (G.node (G.edge e).hd).In Q).card
/-- price of F.14: `H_act = ∞`, or at least `q D^{ξ₁}` -/
def Price (P : Params) (q D : ℝ) (Hact : ℝ≥0∞) : Prop := er (q * D ^ P.ξ₁) ≤ Hact

/-- Lemma F.13 (l. 3772), (F25). `q` is the constant `c` of `l ≤ cD` and of the price. -/
def F_13 : Prop := ∀ q > 0, ∃ C > 0, ∀ c, Sq rk X c → ∀ᶠ n in atTop, ∀ (Q : Box) (l : ℕ) (T' : ℝ) (acts : List Action) (G : Graph) (Hact : ℝ≥0∞),
  1 ≤ l → (l : ℝ) ≤ q * (c n).D → T' ≤ (c n).D → Col Q l T' acts → GraphOk Q G → Price (c n).P q (c n).D Hact →
  LogNorm (colMat (c n).P (gOf Hact) (c n).Φ Q acts G) Set.univ
    ((c n).P.p * l ^ 2 * T' + C * (l : ℝ) ^ (1 + (c n).P.σ) * T' + C * (c n).P.ε₀ * l ^ 2 + C * l +
      if Real.exp ((c n).Λ ^ 2) < (c n).D then C * (1 + (c n).Λ) * nNode Q G else 0)

/-- a checkerboard: only `c,s`, alternating (not mobile), or a density excess at least `cb·h₀·l²` -/
def Defect (P : Params) (cb : ℝ) (Q : Box) (w : Word) : Prop := ¬ Mobile Q.sites w ∨
  cb * P.h₀ * (Q.L1 : ℝ) ^ 2 ≤ |(count Q.sites w : ℝ) - P.ν * Q.sites.card|
/-- Lemma F.14 (l. 3798). Three different numbers are called `c` in the text: `q` (side and price) and `cb` (bias). -/
def F_14 : Prop := ∀ q > 0, ∀ cb > 0, cb ≤ 1 → ∃ t₀ > 0, ∃ c' > 0, ∃ C > 0, ∃ l₀ : ℕ, ∀ c, Sq rk X c → ∀ᶠ n in atTop,
  ∀ (Q : Box) (l : ℕ) (acts : List Action) (G : Graph) (Hact : ℝ≥0∞), l₀ ≤ l → (l : ℝ) ≤ q * (c n).D → Col Q l t₀ acts →
    GraphOk Q G → Price (c n).P q (c n).D Hact →
    LogNorm (colMat (c n).P (gOf Hact) (c n).Φ Q acts G) {w | Defect (c n).P cb Q w.ext}
      ((c n).P.p * l ^ 2 * t₀ - c' * l ^ 2 + C * (l + nNode Q G) + C * (c n).P.ε₀ * l ^ 2)

/-- word of a time tile of a candidate is bad: not mobile, or excess at least `h₀r²` -/
def badWord (P : Params) (h : MHist) (Q' : Box) (r : ℝ) (T : Tile) : Prop :=
  let w := h.word (if T.f = .tlo then Q'.t0 else Q'.t1)
  ¬ Mobile (T.sites Q') w ∨ P.h₀ * r ^ 2 ≤ |(NP Q' w T : ℝ) - P.ν * (T.sites Q').card|
/-- sequences of witnesses with constants that may depend on `ℓ, c_ρ`; helper for F.15–F.17 -/
def ForW (S : ℝ → Case → Wit → ℝ → RCand → Prop) : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∀ cρ, 0 < cρ → ∀ ℓ, ∃ C > 0,
  ∀ c w gg, WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ r : RCand, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → S C (c n) (w n) (gg n) r
open Classical in
/-- Proposition F.15 (l. 3813), (F26) -/
def F_15 : Prop := ForW rk X fun C c w g r => ∀ j ≤ lastLevel c.P.B r.u,
  w.EE rk c r (fun h Q' => er (∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal ∧ badWord c.P h Q' (r.u / 2 ^ j) T), (r.u / 2 ^ j) ^ 3)) ≤
    er (C * (c.D ^ (3 * c.P.δ) * (r.u / 2 ^ j) / c.D * w.A c g + c.D ^ 2 * (r.u / 2 ^ j) ^ c.P.σ))

/-! ## F.16–F.18 -/

/-- spatial tile bad by an initial or final segment -/
def badSeg (P : Params) (Q' : Box) (lam : Record) (T : Tile) : Prop := ∃ θ : ℝ,
  |(sumDn ((onTile Q' lam T).filter fun a => decide (a.t < θ)) : ℝ)| > P.h₀ * T.width Q' ^ 2 ∨
  |(sumDn ((onTile Q' lam T).filter fun a => decide (θ ≤ a.t)) : ℝ)| > P.h₀ * T.width Q' ^ 2
open Classical in
/-- Lemma F.16 (l. 3829), (F27), with the indicator that the shift is not excluded (F.11′) -/
def F_16 : Prop := ForW rk X fun C c w g r => ∀ j ≤ lastLevel c.P.B r.u,
  w.EE rk c r (fun h Q' => if NotExcluded Q' (candRec rk h Q') then
      er (∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = false ∧ badSeg c.P Q' (candRec rk h Q') T), (r.u / 2 ^ j) ^ 3) else 0) ≤
    er (C * Real.log c.D ^ 2 * (c.D ^ (3 * c.P.δ) * (r.u / 2 ^ j) / c.D * Ahat X c w g + c.D ^ (2 + 5 * c.P.σ)))

/-- all tests of B.D7 at `(u,H)` except test 5 -/
def PassNo5 (P : Params) (H : ℝ≥0∞) (Q : Box) (lam : Record) : Prop := test1 H Q lam ∧ test2 P (tol₀ P) Q lam ∧ test3 P Q lam ∧
  test4 P (tol₀ P) H Q lam ∧ (¬ Screened P H Q.s → test6 P (tol₀ P) H Q lam ∧ test7 P (tol₀ P) H Q lam)
open Classical in
/-- F.17, first claim: a set `Bad₀` of placements, chosen before the history, of measure `< 1/20`; outside it the tests
except 5 fail with probability `o(1)`. -/
def F_17a : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∀ cρ, 0 < cρ → ∀ ℓ c w gg, WSq rk X Cb CA cρ ℓ c w gg → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ r : RCand, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → ∃ Bad₀ : Box → Prop, r.avg (fun Q' => if Bad₀ Q' then 1 else 0) < 1 / 20 ∧
    (w n).EE rk (c n) r (fun h Q' => if ¬ Bad₀ Q' ∧ ¬ PassNo5 (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0) ≤ er e
/-- trace sum of test 5 over the tiles with `r_P ≤ t̄u`, divided by `T_u`, fluxes by the Convention of F.11′ -/
def trace (c : Case) (t : ℝ) (h : MHist) (Q' : Box) : ℝ :=
  (∑ T ∈ (allTiles c.P.B Q').filter (fun T => T.width Q' ≤ t * Q'.s), (Q'.s / T.width Q') ^ c.P.σ * T.width Q' ^ 3 *
    hfun (Fc rk c.P h Q' T / T.width Q' ^ 2)) / TT c.P c.H Q'.s
/-- (F28), `α = σ`; regular candidate, `0 < t̄ ≤ 1` -/
def F_17b : Prop := ForW rk X fun C c w g r => ¬ Screened c.P c.H r.u → ∀ t, 0 < t → t ≤ 1 →
  w.EE rk c r (fun h Q' => er (trace rk c t h Q')) ≤
    er (C * (t ^ (1 - c.P.σ) * Ahat X c w g / c.T + c.D ^ (2 + 2 * c.P.σ) / c.T))
open Classical in
/-- F.17, last claim: `A = o(T)` gives trace sum `→ 0` in mean and admission with probability `≥ 19/20 - o(1)` -/
def F_17c : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∀ cρ, 0 < cρ → ∀ ℓ c w gg, WSq rk X Cb CA cρ ℓ c w gg →
  Tendsto (fun n => (w n).A (c n) (gg n) / (c n).T) atTop (𝓝 0) → ∀ e > 0, ∀ᶠ n in atTop, ∀ r : RCand, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    (¬ Screened (c n).P (c n).H r.u → (w n).EE rk (c n) r (fun h Q' => er (trace rk (c n) 1 h Q')) ≤ er e) ∧
    er (19 / 20 - e) ≤ (w n).EE rk (c n) r fun h Q' => if Admitted (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0
def F_17 : Prop := F_17a rk X ∧ F_17b rk X ∧ F_17c rk X

/-- an extra test at side `D`: law, depth `≥ dep`, scales `K ≤ D/r ≤ 2K²`, `r ≥ r₀` -/
def ExtraOk (c : Case) (Q : Box) (dep : ℝ) (e : Flag) : Prop := ∑' ph, e.law ph = 1 ∧ Q.deep e.x dep ∧ c.r₀ ≤ e.r ∧
  c.P.K * e.r ≤ c.D ∧ c.D ≤ 2 * c.P.K ^ 2 * e.r
open Classical in
/-- Lemma F.18 (l. 3841). The witness is for the extra test: its restriction is the flag probability. The part on which at
least half of the placements are admitted has relative mass `o(1)`. -/
def F_18 : Prop := ∀ (Cb CA : ℝ), ∀ cρ, 0 < cρ → ∀ ℓ c w gg, WSq rk X Cb CA cρ ℓ c w gg → ∀ e : ℕ → Flag,
  (∀ n, ExtraOk (c n) (w n).Q (X.d * (c n).D) (e n)) → (∀ n fl, (w n).ev fl = (e n).prob rk (c n).P (c n).H ((w n).h fl)) →
  ∀ η' > 0, ∀ᶠ n in atTop, (w n).E rk (c n) (fun fl =>
    if 1 / 2 ≤ (e n).padm rk (c n).P (c n).H ((w n).h fl) then 1 else 0) ≤ er η'

/-! ## F.19, F.20 -/

/-- Proposition F.19 (l. 3848), (F29): `H = ∞`, `b = 0`, ratios `[2K, 2K²]`, depth `≥ s/8`. "For all `s ≥ s₀`" with `c`
fixed is the statement along sequences. The condition on `ε` other than through `Sq` does not occur in this encoding. -/
def F_19 : Prop := ∃ c₁ > 0, ∀ c, Sq rk X c → (∀ n, (c n).H = ⊤) → ∀ᶠ n in atTop,
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag), Q.IsCube → Q.s = (c n).D →
    Unrestr Q lam → ext.fits Q lam → GraphOk Q G → (∀ i, (c n).Λ - (c n).D ^ (-(c n).P.δ) ≤ (G.edge i).charge) →
    FlagsOk (c n).P (c n).r₀ (c n).D Q Fl → ExtraOk (c n) Q ((c n).D / 8) e → 2 * (c n).P.K * e.r ≤ (c n).D →
    upper (Zw rk (c n).P 0 0 (c n).Φ ext Q lam G ⊤ Fl fun fl => e.prob rk (c n).P ⊤ ⟨Q, lam, G, fl, false⟩)
      ((c n).P.p * Q.vol - c₁ * (c n).T)

/-- the fixed data with `d`, `c_gap`, `K`, `C₀` replaced: they are chosen after the exponents and `C₂`, in this order (0.8) -/
def Fixd.re (X : Fixd) (d cg : ℝ) (K : ℕ) (C₀ : ℝ) : Fixd := { X with d := d, cgap := cg, P₀ := { X.P₀ with K := K, C₀ := C₀ } }
/-- "for `d` small, then `K` large" -/
def SmallLarge (S : Fixd → Prop) : Prop := ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ → ∀ cg, ∃ K₀, ∀ K ≥ K₀, ∃ C0m, ∀ C₀ ≥ C0m,
  FixOk (X.re d cg K C₀) → S (X.re d cg K C₀)
/-- Theorem F.20 (l. 3857), exactly as in the text: the only hypothesis is S-prior(D). Its proof also uses Theorem G.17, whose
hypotheses are not in S-prior; see `F_Cite`. -/
def F_20 : Prop := SmallLarge X fun Y => ∀ c, Sq rk Y c → ∀ᶠ n in atTop, AssertP rk Y (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D

/-! ## Statements of Parts D and G named in F.21, F.22 -/

/-- Theorem D.17 (l. 3431), local form: near-cube of side `D` (perturbation at most `k₀`), `H = ∞`, class `𝒜(A₅)`, fluxes
converging to `ℓ` with total `0`. Any exterior. -/
def Need_D_17 (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (A₅ Csep k₀ : ℝ) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  (∀ n, (Q n).IsNearCube k₀ ∧ (Q n).s = (c n).D ∧ ClassA (c n).P A₅ Csep (Q n) (w n) ∧ CapsNear (Q n) (w n) ∧ (ext n).fits (Q n) (w n)) →
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) Q w l → l.Add → l.E14 (c 0).P.σ A₅ → l.tot = 0 →
  ∀ y : ℝ, Cost q ⊤ l < er y → ∀ᶠ n in atTop, lower ((c n).P.p * (Q n).vol - y * TT (c n).P ⊤ (c n).D) (Zo (c n).P 0 0 (c n).Φ (ext n) (Q n) (w n))
/-- Theorem D.19 (l. 3481), local form -/
def Need_D_19 (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (ℓ : ℝ≥0∞) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  ℓ ≠ 0 → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) →
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    (ext n).fits (Q n) (w n)) → FluxLim c Q w l → l.Add → l.E14 (c 0).P.σ 1 →
  ∀ y : ℝ, Cost q ℓ l < er y → ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)
/-- Lemma D.20 (l. 3509), local form; no density, no limit of fluxes -/
def Need_D_20 (c : ℕ → Case) : Prop := Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM),
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    (ext n).fits (Q n) (w n)) →
  ∀ y > 0, ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)
/-- Conclusion of Theorem G.20 (l. 3000) for the density `q`: fixed-ratio boxes, free pins of activity at most `e^{-R^{κ₁}}`,
all walls, all exteriors, no marks. F.21 quotes it "By Theorem G.20". -/
def Need_G_20 (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (ρ : ℝ) (z : Fin 3 → ℝ), 0 < ρ → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ (S : Box) (lam : Record) (ext : ExtM) (g : ℝ), ρ * (c n).D ≤ S.L1 → ρ * (c n).D ≤ S.L2 → ρ * (c n).D ≤ S.len → (S.L1 : ℝ) ≤ (c n).D →
    (S.L2 : ℝ) ≤ (c n).D → S.len ≤ (c n).D → 0 ≤ g → g ≤ Real.exp (-((c n).D ^ X.κ₁)) → Unrestr S lam → ext.fits S lam →
    upper (Zo (c n).P g (fun i => (c n).D ^ (-(c n).P.γ) * z i) (c n).Φ ext S lam)
      ((c n).P.p * S.vol + ((c n).D ^ (-(c n).P.γ)) ^ 2 * S.vol * (q z + e))

/-! ## F.21, F.22 -/

/-- product of the activities `ω(z, sign)` over all pins, free and prescribed (base activity `1`) -/
def pinAct (h : MHist) (om : V3 → ℤ → ℝ) : ℝ :=
  (∏ i, match h.fl.2.2 i with | .pin x a a' => om (x.1, x.2, h.fl.2.1 i) (a'.n - a.n) | .move .. => 1) *
    ∏ v, @ite _ ((h.G.node v).In h.Q ∧ (h.G.node v).src ≠ 0) (Classical.propDecidable _) (om (pt (h.G.node v)) (h.G.node v).src) 1
/-- step field with rational values on boxes with rational vertices is modelled by a field cut by finitely many planes
normal to the axes; the class is larger by irrational data -/
def axes : Finset V3 := {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
/-- Proposition F.21 (l. 3867), (F30), with the additional field and the additional factor. `H/(aR) → ℓ` uses the test parameter
`H`. MODEL: the additional field `o(a)`, whose class the text does not give, is taken cut by `N` planes. -/
def F_21 : Prop := ∀ c, Sq rk X c → LargeH c → (∀ n, (c n).a = (c n).D ^ (-(c n).P.γ)) → ∀ ℓ : ℝ≥0∞, ℓ ≠ 0 →
  Tendsto (fun n => (c n).H / er ((c n).a * (c n).D)) atTop (𝓝 ℓ) → ∀ q, IsDensity c q → Need_G_20 X c q →
  ∀ (N : ℕ) (M₀ : ℝ) (f₀ : V3 → Fin 3 → ℝ) (ψ : V3 → ℝ) (C ep : ℝ), PlaneField axes N M₀ f₀ → ContDiff ℝ (⊤ : ℕ∞) ψ → 0 < ep → 0 ≤ C →
  ∀ (Nm : Finset V3) (et : ℕ → ℝ), Tendsto et atTop (𝓝 0) → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (om : V3 → ℤ → ℝ) (f₁ : V3 → Fin 3 → ℝ),
    Q.IsCube → Q.s = (c n).D → Unrestr Q lam → ext.fits Q lam → GraphOk Q G → (∀ i, (c n).Λ - (c n).D ^ (-(c n).P.δ) ≤ (G.edge i).charge) →
    FlagsOk (c n).P (c n).r₀ (c n).D Q Fl → (∀ z s, 0 ≤ om z s ∧ om z s ≤ Real.exp (-(ep * (c n).a * (c n).D))) → PlaneField Nm N (et n) f₁ →
    upper (Zw rk (c n).P 1 0 (c n).Φ ext Q lam G (c n).H Fl fun fl =>
        let h : MHist := ⟨Q, lam, G, fl, false⟩
        er (pinAct h om * Real.exp ((c n).a * Xf (c n).P (c n).D h (fun z i => f₀ z i + grad3 ψ z i + f₁ z i) +
          C * (c n).a / (c n).D * (nMoves fl + nFull Q G + (c n).D ^ 3))))
      ((c n).P.p * Q.vol + (c n).T * (∫ z in cube01, q fun i => f₀ z i + grad3 ψ z i) + e * (c n).T)

/-- Theorem F.22 (l. 3879), as in the text: S-prior(D) and Theorems D.17, D.19, D.20 at D, for the density `q` of D.17. `K` large,
the threshold depending on everything fixed before it. The proof also needs `Need_G_20`; see `F_Cite`. -/
def F_22 : Prop := ∀ d cg, ∃ K₀, ∀ K ≥ K₀, ∃ C0m, ∀ C₀ ≥ C0m, let Y := X.re d cg K C₀; FixOk Y → ∀ c, Sq rk Y c →
  (∀ (s : ℕ → ℕ), StrictMono s → ∃ s', StrictMono s' ∧ ∃ q, IsDensity (c ∘ s ∘ s') q ∧ (∃ cq Cq, QOk q cq Cq) ∧
    ∀ c' : ℕ → Case, (∀ n, ∃ H Ha, c' n = { (c ∘ s ∘ s') n with H := H, Hact := Ha }) → Sq rk Y c' →
      Need_D_17 c' q ∧ Need_D_19 c' q ∧ Need_D_20 c') →
  ∀ᶠ n in atTop, AssertF rk Y (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D

/-! ## Vacuity checks -/
/-- the exponents of Lemma 0.2 are compatible with `FixOk`: see `F_Cite.fix_sat`. -/
theorem price_top (P : Params) (q D : ℝ) : Price P q D ⊤ := le_top
theorem range_top (c : Case) (h : c.H = ⊤) : Range c := by simp [Range, h]

end FH
