/-
FH.FR_Stmt2: F.13–F.22 of the working text.md after a second reading (see the head of FR_Stmt). No axioms, no `sorry`.
-/
import FH.FR_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (rk : RankRule) (X : Fixd)

/-! ## F.13–F.15 -/
/-- in the lateral strip, where the free actions live -/
def latStrip (Q : Box) (v : Node) : Prop := ∃ f : Face, f.temporal = false ∧ faceDepth Q f v.site v.time ≤ 16
/-- an edge that costs something in F.13: full in the column, or crossing one of its time faces (both sites in the column) -/
def costEdge (Q : Box) (G : Graph) (e : Fin G.E) : Prop := ((G.node (G.edge e).tl).In Q ∨ (G.node (G.edge e).hd).In Q) ∧
  (G.node (G.edge e).tl).site ∈ Q.sites ∧ (G.node (G.edge e).hd).site ∈ Q.sites
open Classical in
/-- `n` of F.13, F.14: "other prescribed nodes plus their edges", read as: physical nodes outside the lateral strip, and the edges that are full
or cross a time face. An edge crossing a lateral face stays loose, which P allows without cost, and is not counted. `F_Stmt2.nNode` counts
these edges and all nodes of the strip; the sum over the columns is then not bounded by `Ck` (`FR_Test.nNode_unbounded`), so F.15 does not follow. -/
def nIn (Q : Box) (G : Graph) : ℕ := (Finset.univ.filter fun v => (G.node v).In Q ∧ (G.node v).isPhys ∧ ¬ latStrip Q (G.node v)).card +
  (Finset.univ.filter (costEdge Q G)).card

/-- (F25). Two different numbers `c`: `q₁` for `l ≤ cD`, `q₂` for the price. -/
def F_13v : Prop := ∀ q₁ > 0, ∀ q₂ > 0, ∃ C > 0, ∃ Df0, ∀ c, Sqv rk X Df0 c → ∀ᶠ n in atTop, ∀ (Q : Box) (l : ℕ) (T' : ℝ) (acts : List Action) (G : Graph)
  (Hact : ℝ≥0∞), 1 ≤ l → (l : ℝ) ≤ q₁ * (c n).D → T' ≤ (c n).D → Col Q l T' acts → GraphOk Q G → Price (c n).P q₂ (c n).D Hact →
  LogNorm (colMat (c n).P (gOf Hact) (c n).Φ Q acts G) Set.univ
    ((c n).P.p * l ^ 2 * T' + C * (l : ℝ) ^ (1 + (c n).P.σ) * T' + C * (c n).P.ε₀ * l ^ 2 + C * l +
      if Real.exp ((c n).Λ ^ 2) < (c n).D then C * (1 + (c n).Λ) * nIn Q G else 0)
/-- (F8′), l. 3607: used in F.13, no numbered statement; matrix form of the bare bound, at `b = 0`. -/
def F_8'mat : Prop := ∃ C > 0, ∀ (P : Params) (Φ : MPot) (Q : Box) (l : ℕ) (T' : ℝ) (acts : List Action) (G : Graph) (Hact : ℝ≥0∞),
  SameP X.P₀ P → (|P.μ| ≤ X.Cst * P.ε₀ ∧ |P.ν - 1| ^ 2 ≤ X.Cst * P.ε₀ ∧ |P.p - X.pst| ≤ X.Cst * P.ε₀) → PotOkM P.ε₀ Φ → 1 ≤ l → Col Q l T' acts → GraphOk Q G →
  LogNorm (colMat P (gOf Hact) Φ Q acts G) Set.univ (P.p * l ^ 2 * T' + C * (P.ε₀ + gOf Hact) * (l ^ 2 * T') + C * l * T')
/-- Lemma F.14 -/
def F_14v : Prop := ∀ q₁ > 0, ∀ q₂ > 0, ∀ cb > 0, cb ≤ 1 → ∃ t₀ > 0, ∃ c' > 0, ∃ C > 0, ∃ l₀ : ℕ, ∃ Df0, ∀ c, Sqv rk X Df0 c → ∀ᶠ n in atTop,
  ∀ (Q : Box) (l : ℕ) (acts : List Action) (G : Graph) (Hact : ℝ≥0∞), l₀ ≤ l → (l : ℝ) ≤ q₁ * (c n).D → Col Q l t₀ acts →
    GraphOk Q G → Price (c n).P q₂ (c n).D Hact →
    LogNorm (colMat (c n).P (gOf Hact) (c n).Φ Q acts G) {w | Defect (c n).P cb Q w.ext}
      ((c n).P.p * l ^ 2 * t₀ - c' * l ^ 2 + C * (l + nIn Q G) + C * (c n).P.ε₀ * l ^ 2)
/-- constants that may depend on `ℓ, c_ρ` -/
def ForWv (S : ℝ → Case → Wit → ℝ → RCand → Prop) : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ C > 0,
  ∀ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop, ∀ r : RCand, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → S C (c n) (w n) (gg n) r
open Classical in
def F_15v : Prop := ForWv rk X fun C c w g r => ∀ j ≤ lastLevel c.P.B r.u,
  w.EE rk c r (fun h Q' => er (∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal ∧ badWord c.P h Q' (r.u / 2 ^ j) T), (r.u / 2 ^ j) ^ 3)) ≤
    er (C * (c.D ^ (3 * c.P.δ) * (r.u / 2 ^ j) / c.D * w.A c g + c.D ^ 2 * (r.u / 2 ^ j) ^ c.P.σ))
open Classical in
def F_16v : Prop := ForWv rk X fun C c w g r => ∀ j ≤ lastLevel c.P.B r.u,
  w.EE rk c r (fun h Q' => if NotExcluded Q' (candRec rk h Q') then
      er (∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = false ∧ badSeg c.P Q' (candRec rk h Q') T), (r.u / 2 ^ j) ^ 3) else 0) ≤
    er (C * Real.log c.D ^ 2 * (c.D ^ (3 * c.P.δ) * (r.u / 2 ^ j) / c.D * Ahat X c w g + c.D ^ (2 + 5 * c.P.σ)))

/-! ## Random candidates with fixed or random side; F.17 -/
/-- The trial cube of a flag or of the law of F.17: fixed side `r`, or side uniform in `[r,2r]` (B.D1), as one object. The old F.17 is stated for
each fixed side; to use it for a flag one must exchange the means over side and history. -/
structure Cnd where
  x : V3
  r : ℝ
  rnd : Bool
  law : Phase → ℝ≥0∞
  κ : ℝ
def Cnd.sides (r : Cnd) : Set ℝ := if r.rnd then Set.Icc r.r (2 * r.r) else {r.r}
def Cnd.avg (r : Cnd) (f : Box → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ph, r.law ph * if r.rnd then (er r.r)⁻¹ * ∫⁻ u in Set.Icc r.r (2 * r.r), placeE r.κ u fun v => f (cand ph r.x u v)
    else placeE r.κ r.r fun v => f (cand ph r.x r.r v)
def Cnd.Ok (P : Params) (D c₀ κ₀ : ℝ) (Q : Box) (r : Cnd) : Prop :=
  D / (2 * P.K ^ 2) ≤ r.r ∧ (∀ u ∈ r.sides, u ≤ D) ∧ ∑' ph, r.law ph = 1 ∧ κ₀ ≤ r.κ ∧ r.κ ≤ 1 / 8 ∧
  ∀ u ∈ r.sides, ∀ ph v, r.law ph ≠ 0 → v ∈ cubeS r.κ u → ∀ y ∈ (cand ph r.x u v).set, Q3 y (c₀ * D) ⊆ Q.set
def Wit.EC (rk : RankRule) (c : Case) (w : Wit) (r : Cnd) (f : MHist → Box → ℝ≥0∞) : ℝ≥0∞ := w.E rk c fun fl => r.avg fun Q' => f (w.h fl) Q'
/-- the candidate of a flag -/
def Flag.cnd (e : Flag) : Cnd := ⟨e.x, e.r, e.rnd, e.law, 1 / 8⟩
theorem Flag.avg_cnd (e : Flag) (f : Box → ℝ≥0∞) : e.avg f = e.cnd.avg f := rfl

/-- the excluded placements: a time face within `η` of an integer (B.D1) -/
def Excl (Q' : Box) : Prop := ∃ j : ℤ, |Q'.t0 - j| ≤ η ∨ |Q'.t1 - j| ≤ η
open Classical in
/-- F.17, first claim. The set "fixed in advance" is the set of excluded placements (test 1, Lemma B.1(4)). -/
def F_17av : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ r : Cnd, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → r.avg (fun Q' => if Excl Q' then 1 else 0) < 1 / 20 ∧
    (w n).EC rk (c n) r (fun h Q' => if ¬ Excl Q' ∧ ¬ PassNo5 (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0) ≤ er e
/-- (F28); the indicator of a regular side is inside the mean, since sides may be mixed -/
def F_17bv : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ C > 0, ∀ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop,
  ∀ r : Cnd, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → ∀ t, 0 < t → t ≤ 1 →
  (w n).EC rk (c n) r (fun h Q' => @ite _ (Screened (c n).P (c n).H Q'.s) (Classical.propDecidable _) 0 (er (trace rk (c n) t h Q'))) ≤
    er (C * (t ^ (1 - (c n).P.σ) * Ahat X (c n) (w n) (gg n) / (c n).T + (c n).D ^ (2 + 2 * (c n).P.σ) / (c n).T))
open Classical in
/-- F.17, last claim -/
def F_17cv : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg →
  Tendsto (fun n => (w n).A (c n) (gg n) / (c n).T) atTop (𝓝 0) → ∀ e > 0, ∀ᶠ n in atTop, ∀ r : Cnd, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    er (19 / 20 - e) ≤ (w n).EC rk (c n) r fun h Q' => if Admitted (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0

/-! ## F.18, F.19 -/
/-- an extra test at side `D` (B.D8): trial sides at least `𝖡` -/
def ExtraOkv (c : Case) (Q : Box) (dep : ℝ) (e : Flag) : Prop := ∑' ph, e.law ph = 1 ∧ Q.deep e.x dep ∧ (c.P.B : ℝ) ≤ e.r ∧
  c.P.K * e.r ≤ c.D ∧ c.D ≤ 2 * c.P.K ^ 2 * e.r
open Classical in
/-- Lemma F.18 -/
def F_18v : Prop := ∀ (Cb CA : ℝ), ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ e : ℕ → Flag,
  (∀ n, ExtraOkv (c n) (w n).Q (X.d * (c n).D) (e n)) → (∀ n fl, (w n).ev fl = (e n).prob rk (c n).P (c n).H ((w n).h fl)) →
  ∀ η' > 0, ∀ᶠ n in atTop, (w n).E rk (c n) (fun fl =>
    if 1 / 2 ≤ (e n).padm rk (c n).P (c n).H ((w n).h fl) then 1 else 0) ≤ er η'
/-- (F29) at one case -/
def F29at (c : Case) (c₁ : ℝ) : Prop :=
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag), Q.IsCube → Q.s = c.D →
    Unrestr Q lam → ext.fits Q lam → GraphOk Q G → CapBase G → (∀ i, c.Λ - c.D ^ (-c.P.δ) ≤ (G.edge i).charge) →
    FlagsOk c.P c.r₀ c.D Q Fl → ExtraOkv c Q (c.D / 8) e → 2 * c.P.K * e.r ≤ c.D →
    upper (Zw rk c.P 0 0 c.Φ ext Q lam G ⊤ Fl fun fl => e.prob rk c.P ⊤ ⟨Q, lam, G, fl, false⟩) (c.P.p * Q.vol - c₁ * c.T)
/-- Proposition F.19 along sequences: what the proof gives, `c₁` uniform in `D_f, Λ, r₀, ε₀`. -/
def F_19v : Prop := ∃ c₁ > 0, ∃ Df0, ∀ c, Sqv rk X Df0 c → (∀ n, (c n).H = ⊤) → ∀ᶠ n in atTop, F29at rk (c n) c₁
/-- Proposition F.19 as printed: "Fix the constants up to `R₀`. There are `c > 0` and `s₀` …": `c, s₀` may depend on `D_f, Λ, r₀, ε₀`. Follows from
`F_19v` (`FR_Cite.F_19fix_of_seq`). -/
def F_19fix : Prop := ∃ Df0, ∀ Df Λ r₀ ε₀, Df0 ≤ Df → ∃ c₁ > 0, ∃ s₀, ∀ c : Case, c.Df = Df → c.Λ = Λ → c.r₀ = r₀ → c.P.ε₀ = ε₀ → c.H = ⊤ → c.Hact = ⊤ →
  SPriorv rk X Df0 c → s₀ ≤ c.D → F29at rk c c₁

/-! ## F.20–F.22 -/
/-- Theorem F.20 -/
def F_20v : Prop := SmallLarge X fun Y => ∃ Df0, ∀ c, Sqv rk Y Df0 c → ∀ᶠ n in atTop, AssertP rk Y (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D
/-- Proposition F.21, v19: the additional field is constant (). At `H = ∞` all activities are zero. Without this the statement is false:
a pin of activity `e^{-εaR}` makes `m ≠ 0` for every placement around it, so at `H = ∞` test 1 fails and any flag there holds
(`FR_Test.prob_top_of_net`); one pin in each of `~(R/r)³` disjoint flags with `R^{2(1-γ)/3} ≪ r ≪ R^{4γ/3}`
costs `εaR ≪ r^{3/2}` per flag and the total gain `~R³r^{-3/2}` exceeds `T = R^{3-2γ}`. The proof evaluates added histories with `H'`. -/
def F_21v : Prop := ∃ Df0, ∀ c, Sqv rk X Df0 c → LargeH c → (∀ n, (c n).a = (c n).D ^ (-(c n).P.γ)) → ∀ ℓ : ℝ≥0∞, ℓ ≠ 0 →
  Tendsto (fun n => (c n).H / er ((c n).a * (c n).D)) atTop (𝓝 ℓ) → ∀ q, IsDensity c q → Need_G_20 X c q →
  ∀ (N : ℕ) (M₀ : ℝ) (f₀ : V3 → Fin 3 → ℝ) (ψ : V3 → ℝ) (C ep : ℝ), PlaneField axes N M₀ f₀ → ContDiff ℝ (⊤ : ℕ∞) ψ → 0 < ep → 0 ≤ C →
  ∀ (et : ℕ → ℝ), Tendsto et atTop (𝓝 0) → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (om : V3 → ℤ → ℝ) (f₁ : Fin 3 → ℝ),
    Q.IsCube → Q.s = (c n).D → Unrestr Q lam → ext.fits Q lam → GraphOk Q G → (∀ i, (c n).Λ - (c n).D ^ (-(c n).P.δ) ≤ (G.edge i).charge) →
    FlagsOk (c n).P (c n).r₀ (c n).D Q Fl → (∀ z s, 0 ≤ om z s ∧ om z s ≤ Real.exp (-(ep * (c n).a * (c n).D))) → ((c n).H = ⊤ → ∀ z s, om z s = 0) →
    n3 f₁ ≤ et n →
    upper (Zw rk (c n).P 1 0 (c n).Φ ext Q lam G (c n).H Fl fun fl =>
        let h : MHist := ⟨Q, lam, G, fl, false⟩
        er (pinAct h om * Real.exp ((c n).a * Xf (c n).P (c n).D h (fun z i => f₀ z i + grad3 ψ z i + f₁ i) +
          C * (c n).a / (c n).D * (nMoves fl + nFull Q G + (c n).D ^ 3))))
      ((c n).P.p * Q.vol + (c n).T * (∫ z in cube01, q fun i => f₀ z i + grad3 ψ z i) + e * (c n).T)
/-- "Theorems D.17, D.19, D.20 at D" with one density, (E1) with fixed constants -/
def AtD (rk : RankRule) (Y : Fixd) (Df0 cq Cq : ℝ) (c : ℕ → Case) : Prop :=
  ∀ (s : ℕ → ℕ), StrictMono s → ∃ s', StrictMono s' ∧ ∃ q, IsDensity (c ∘ s ∘ s') q ∧ QOk q cq Cq ∧
    ∀ c' : ℕ → Case, (∀ n, ∃ H Ha, c' n = { (c ∘ s ∘ s') n with H := H, Hact := Ha }) → Sqv rk Y Df0 c' →
      Need_D_17 c' q ∧ Need_D_19 c' q ∧ Need_D_20 c'
/-- Theorem F.22. DEFECT of `F_22`: the constants of (E1) were chosen after `K₀` and were not tied to `η₀`. The ratio `ω = C_q/c_q` is fixed before
`η₀` (0.8, item 3), `η₀` is its gain (Lemma 0.2: `3·10⁻¹⁶ω^{-9/2}`), and `K` depends on `ω` (step 5, (E13)). -/
def F_22v : Prop := ∀ cq Cq, 0 < cq → cq ≤ Cq → X.η₀ ≤ 3 * (10 : ℝ) ^ (-16 : ℤ) * (Cq / cq) ^ (-(9 / 2) : ℝ) →
  ∀ d cg, ∃ K₀, ∀ K ≥ K₀, ∃ C0m, ∀ C₀ ≥ C0m, let Y := X.re d cg K C₀; FixOk Y → ∃ Df0, ∀ c, Sqv rk Y Df0 c → AtD rk Y Df0 cq Cq c →
  ∀ᶠ n in atTop, AssertFv rk Y (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D
end FH
