/-
FH.F_Stmt: the numbered results of Part F of the working text.md, F.1–F.12, as Lean propositions. F.13–F.22 are in F_Stmt2.
Every `def F_n : Prop` is a statement, not a theorem. "For large D", `o(·)`: `∀ᶠ n` along every sequence `Sq` (F.0).
Quantifier order: constants are chosen after the fixed data `X : Fixd` (and `C_A, C_b, c_ρ, ℓ` where the text writes `C_λ`),
before the sequence; all statements are meant under `RankOk rk` and `FixOk X`; so they cannot depend on `Λ, r₀, ε₀, μ, ν, p, H, Φ`, the wall, graph, flags or exterior.
-/
import FH.F_Defs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (rk : RankRule) (X : Fixd)

/-! ## F.1–F.3 -/

/-- (F5) for the prices of the case `c`, all admitted walls, all exteriors, `b = 0`, loss `C·T`. -/
def LowerCase (c : Case) (C : ℝ) : Prop := ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = c.D →
  Adm c.P c.H Q lam → ext.fits Q lam →
  ((c.P.p * Q.vol - C * c.T : ℝ) : EReal) ≤ logZ (Zo c.P c.g 0 c.Φ ext Q lam) + (Hm c.Hact (netCount Q lam) : EReal)

/-- Lemma F.1 (l. 3570), first claim. `C` does not depend on the `C_adm` used at prior sides. The exterior, not
mentioned in F.1, is quantified as in B.D4. -/
def F_1a : Prop := ∃ C > 0, ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → LargeH c → ∀ᶠ n in atTop, LowerCase (c n) C
/-- F.1, second claim: `λ_D → 0` gives loss `o(T)`; third: in the band `H_act|m| = o(T)`. -/
def F_1b : Prop := ∀ c, Sq rk X c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ e > 0,
  ∀ᶠ n in atTop, LowerCase (c n) e
def F_1c : Prop := ∀ c, Sq rk X c → LargeH c → (∀ n, Screened (c n).P (c n).H (c n).D) → ∀ e > 0,
  ∀ᶠ n in atTop, ∀ Q lam, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam →
    Hm (c n).Hact (netCount Q lam) ≤ er (e * (c n).T)
def F_1 : Prop := F_1a rk X ∧ F_1b rk X ∧ F_1c rk X

/-- Lemma F.2 (l. 3585). Deterministic; `D ≥ 1`, `D ≥ 𝖡` are standing conventions. -/
def F_2 : Prop := ∃ C > 0, ∀ (P : Params) (H : ℝ≥0∞) (Q : Box) (lam : Record), SameP X.P₀ P →
  1 ≤ Q.s → (P.B : ℝ) ≤ Q.s → Q.IsCube → H ≠ 0 → Admitted P H Q lam →
  |(netCount Q lam : ℝ)| ≤ C * Q.s ^ (2 + 3 * P.σ) ∧
  (¬ Screened P H Q.s → |(netCount Q lam : ℝ)| ≤ 6 * amp P H Q.s * Q.s ^ 2)

/-- normalised law of `Z_∘(λ)` at `b = 0` -/
def E0 (c : Case) (ext : ExtM) (Q : Box) (lam : Record) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  ZoF c.P c.g 0 c.Φ ext Q lam f / Zo c.P c.g 0 c.Φ ext Q lam
/-- Lemma F.3 (l. 3591), (F6). -/
def F_3a : Prop := ∃ C > 0, ∀ c, Sq rk X c → LargeH c → (∀ n, (c n).H ≠ ⊤) → ∀ᶠ n in atTop,
  ∀ Q lam ext, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → ext.fits Q lam →
    E0 (c n) ext Q lam (fun fl => ((nPins fl - (netCount Q lam).natAbs : ℕ) : ℝ≥0∞)) ≤
      er (C * ((c n).T + (c n).D ^ (c n).P.ξ₁ * |(netCount Q lam : ℝ)|) / (c n).D ^ (c n).P.ξ₁)
def F_3b : Prop := ∀ c, Sq rk X c → LargeH c → (∀ n, (c n).H ≠ ⊤) → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ Q lam ext, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → ext.fits Q lam →
    E0 (c n) ext Q lam (fun fl => (nPins fl : ℝ≥0∞)) ≤ er (e * (c n).D ^ (-(c n).P.δ) * (c n).T)
def F_3 : Prop := F_3a rk X ∧ F_3b rk X

/-! ## F.4 -/

/-- parallelogram with corner `p` and orthogonal sides `u`, `v`: the cutting rectangles; diameter -/
structure Rect where
  p : V3
  u : V3
  v : V3
def dotV (u v : V3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def Rect.set (r : Rect) : Set V3 := {z | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = r.p + s • r.u + t • r.v}
def Rect.diam (r : Rect) : ℝ := Real.sqrt (dotV r.u r.u + dotV r.v r.v)
/-- orthogonal sides, normal to one of the directions of the fixed finite set `Nm` -/
def Rect.Ok (Nm : Finset V3) (r : Rect) : Prop := dotV r.u r.v = 0 ∧ ∃ n ∈ Nm, dotV n r.u = 0 ∧ dotV n r.v = 0 ∧ n ≠ 0
def Box.diam (Q : Box) : ℝ := Real.sqrt ((Q.L1 : ℝ) ^ 2 + Q.L2 ^ 2 + Q.len ^ 2)
/-- coordinates relative to the corner to absolute ones -/
def Box.abs (Q : Box) (z : V3) : V3 := (z.1 + Q.x1, z.2.1 + Q.x2, z.2.2 + Q.t0)
/-- the tilt `e^{X(β)}` for a field of absolute coordinates -/
def tilt (P : Params) (h : MHist) (β : V3 → Fin 3 → ℝ) : ℝ≥0∞ := er (Real.exp (Xf P 1 h fun z => β (h.Q.abs z)))

/-- Conclusion (F7) for one box. -/
def F7 (P : Params) (C₃ C₄ : ℝ) (R : Box) (rs : List Rect) (β : V3 → Fin 3 → ℝ) (w₁ : ℝ) (Z : ℝ≥0∞) : Prop :=
  upper Z (P.p * R.vol + C₃ * (∫ z in R.set, n3 (β z) ^ 2) +
    C₄ * (R.vol * w₁ ^ (-1 + P.σ) + ((rs.map fun r => r.diam ^ 2 * w₁ ^ P.σ).sum + 6 * R.diam ^ 2 * w₁ ^ P.σ)))

/-- Lemma F.4 (P+) (l. 3600). `q` bounds the ratios called `C, c` in the hypotheses, `Nm` holds the directions of the
cuts. "Constant on each piece": `β` agrees at the ends of every segment of `R` that meets no rectangle. The six faces are
counted (). Charges and rewards are those of P at the side `w₀`. Flags have `r_i ≤ D/K`. -/
def F_4 : Prop := ∀ (q bb : ℝ) (Nm : Finset V3), 1 ≤ q → 0 < bb → ∃ C₃ > 0, ∃ C₄ > 0,
  ∀ (P : Params) (Df Λ r₀ : ℝ) (Φ : MPot) (D w₀ w₁ : ℝ) (R : Box) (H Hact : ℝ≥0∞) (rs : List Rect)
    (β : V3 → Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag),
    SameP X.P₀ P →
    (|P.μ| ≤ X.Cst * P.ε₀ ∧ |P.ν - 1| ^ 2 ≤ X.Cst * P.ε₀ ∧ |P.p - X.pst| ≤ X.Cst * P.ε₀) →
    (1 ≤ Df ∧ Df ^ 4 ≤ Λ ∧ Real.exp (2 * Λ ^ 2) ≤ r₀ ∧ 0 ≤ P.ε₀ ∧ P.ε₀ ≤ Real.exp (-(4 * Λ ^ 2)) ∧ P.ε₀ * Df ≤ 1) →
    PotOkM P.ε₀ Φ → (∀ s, 3 / 2 * Df ≤ s → s ≤ w₀ → AssertP rk X P Λ r₀ Φ s) →
    1 ≤ D → D ≤ q * w₀ → 0 < w₁ → w₁ ≤ w₀ → w₁ ≤ q * R.diam → (∀ r ∈ rs, r.Ok Nm ∧ w₁ ≤ q * r.diam) →
    (R.L1 : ℝ) ≤ D → (R.L2 : ℝ) ≤ D → R.len ≤ D →
    er (cstar P * w₀ ^ P.ξ₁) ≤ H → er (q⁻¹ * D ^ P.ξ₁) ≤ Hact → B9 P w₀ H Hact →
    (∀ z, n3 (β z) ≤ bb) →
    (∀ y ∈ R.set, ∀ z ∈ R.set, (∀ r ∈ rs, Disjoint (segment ℝ y z) r.set) → β y = β z) →
    Unrestr R lam → ext.fits R lam → GraphOk R G → (∀ i, Λ - w₀ ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ D R (Fl.map fun F => { F with rho := 0 }) → (∀ F ∈ Fl, 0 ≤ F.rho ∧ F.rho ≤ 1 + w₀ ^ (-P.δ)) →
    F7 P C₃ C₄ R rs β w₁ (Zw rk P (gOf Hact) 0 Φ ext R lam G H Fl fun fl => tilt P ⟨R, lam, G, fl, false⟩ β)

/-! ## F.5–F.7 -/

/-- Lemma F.5 (l. 3621). (i) with an absolute constant; in the admitted case `H_act|m| = o(T)`. -/
def F_5i : Prop := ∀ Cb CA, ∃ C > 0, ∀ cρ ℓ c w gg, WSq rk X Cb CA cρ ℓ c w gg → (∀ n, gg n = 0) →
  (∀ n, (w n).adm = false ∨ ℓ = 0) →
  (∀ᶠ n in atTop, er (c n).Hs * (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) ≤
    er (C * (c n).D ^ (c n).P.δ * (w n).A (c n) (gg n))) ∧
  ∀ e > 0, ∀ᶠ n in atTop, (w n).adm = true → Hm (c n).Hact (w n).m ≤ er (e * (c n).T)
/-- sum of the pin signs of a history, free and prescribed -/
def MHist.signs (h : MHist) : ℤ := (∑ i, match h.fl.2.2 i with | .pin _ a a' => a'.n - a.n | .move .. => 0) + sSrc h.Q h.G
/-- (ii): `E_ν M ≤ C_λ a D²`, and the gauge extracts `e^{(H_act-2ρ)|m|}`: on every history of nonzero weight
`σ₀ ∑ς = |m|`. -/
def F_5ii : Prop := ∀ Cb CA cρ, 0 < cρ → ∀ ℓ, ℓ ≠ 0 → ∃ C > 0, ∀ c w gg, WSq rk X Cb CA cρ ℓ c w gg →
  (∀ n, (w n).adm = true ∧ (c n).H ≠ ⊤) →
  (∀ᶠ n in atTop, (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) ≤ er (C * (c n).a * (c n).D ^ 2)) ∧
  ∀ n f, (w n).mass rk (c n) (fun fl => er (Real.exp (((c n).Hact.toReal - 2 * cρ * (c n).a * (c n).D) *
      ((w n).m.sign * ((w n).h fl).signs))) * f fl) =
    er (Real.exp (((c n).Hact.toReal - 2 * cρ * (c n).a * (c n).D) * |((w n).m : ℝ)|)) * (w n).mass rk (c n) f
/-- (iii) -/
def F_5iii : Prop := ∀ Cb CA cρ ℓ c w gg, WSq rk X Cb CA cρ ℓ c w gg → ∀ n, (c n).H = ⊤ →
  (w n).m = 0 ∧ (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) = 0
def F_5 : Prop := F_5i rk X ∧ F_5ii rk X ∧ F_5iii rk X

/-- Lemma F.6 (l. 3641). -/
def F_6 : Prop := ∀ ℓ, ∃ C > 0, ∀ c, Sq rk X c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) →
  ∀ᶠ n in atTop, ∀ Q lam ext b, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → ext.fits Q lam →
    B10 (c n).P (c n).D (c n).H b →
    logZ (Zo (c n).P (c n).g 0 (c n).Φ ext Q lam) - ((C * (c n).D ^ (-(c n).P.δ / 2) * (c n).T : ℝ) : EReal) ≤
      logZ (Zo (c n).P (c n).g b (c n).Φ ext Q lam)

/-- Lemma F.7 (l. 3645). -/
def F_7 : Prop := ∀ Cb CA, ∃ C > 0, ∀ cρ ℓ c w gg, 0 < cρ → WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop,
  (nFull (w n).Q (w n).G : ℝ) + ((w n).Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum ≤
    C * (c n).D ^ (c n).P.δ * (w n).A (c n) (gg n)

/-! ## F.8 -/

/-- all possible cap times of trial cubes of sides in `[D/(2K²), D]` in the time window of `Q`, both conventions -/
def capList (P : Params) (D : ℝ) (Q : Box) : Set ℝ := {t | ∃ (j : ℤ) (u : ℝ) (l : ℕ) (e : ℝ), Q.t0 - 1 ≤ j ∧ j ≤ Q.t1 + 1 ∧
  D / (2 * P.K ^ 2) ≤ u ∧ u ≤ D ∧ 1 ≤ l ∧ l ≤ Ms u ∧ (e = 1 ∨ e = -1) ∧ t = j + e * (η * l / (2 * (Ms u + 1)))}
/-- `q' = exp(-(2K²)^{-4σ} D^{4σ})` -/
def qp (P : Params) (D : ℝ) : ℝ := Real.exp (-((2 * (P.K : ℝ) ^ 2) ^ (-4 * P.σ) * D ^ (4 * P.σ)))
/-- times of the ordinary moves -/
def moveTimes (fl : FreeList) : List ℝ := ((List.finRange fl.1).filter fun i => !(fl.2.2 i).isPin).map fl.2.1
/-- Lemma F.8 (l. 3651): `E K_o ≤ CD³`, (F11), (F12). -/
def F_8 : Prop := ∀ Cb CA, ∃ C > 0, ∀ cρ ℓ c w gg, 0 < cρ → WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop,
  (w n).E rk (c n) (fun fl => (nMoves fl : ℝ≥0∞)) ≤ er (C * (c n).D ^ 3) ∧
  (w n).E rk (c n) (fun fl => ∑' z : Cell, if (c n).D ^ (2 * (c n).P.σ) < nCell fl z then
      er (nCell fl z * Real.log (nCell fl z)) else 0) ≤ er (C * (c n).D ^ (2 * (c n).P.δ) * (w n).A (c n) (gg n)) ∧
  (w n).E rk (c n) (fun fl => er (((gaps (moveTimes fl)).map fun g => logp (qp (c n).P (c n).D / g)).sum +
      ((moveTimes fl).map fun t => logp (qp (c n).P (c n).D / Metric.infDist t (capList (c n).P (c n).D (w n).Q))).sum)) ≤
    er (C * (c n).D ^ (2 * (c n).P.δ) * (w n).A (c n) (gg n))

/-! ## F.9, F.10 -/

/-- `e` is constant on the cells cut by `N` planes with normals in `Nm`, and `|e| ≤ M₀` -/
def PlaneField (Nm : Finset V3) (N : ℕ) (M₀ : ℝ) (e : V3 → Fin 3 → ℝ) : Prop :=
  (∀ z, n3 (e z) ≤ M₀) ∧ ∃ pl : Fin N → V3 × ℝ, (∀ i, (pl i).1 ∈ Nm) ∧
    ∀ y z, (∀ i, dotV (pl i).1 y < (pl i).2 ↔ dotV (pl i).1 z < (pl i).2) → e y = e z
/-- a piece: at most `m` plane faces with normals in `Nm`, diameter at most `a` -/
def Piece (Nm : Finset V3) (m : ℕ) (a : ℝ) (S : Set V3) : Prop := Metric.diam S ≤ a ∧ Bornology.IsBounded S ∧
  ∃ pl : Fin m → V3 × ℝ, (∀ i, (pl i).1 ∈ Nm) ∧ S = {z | ∀ i, dotV (pl i).1 z < (pl i).2}
/-- every cube of side `v` meets at most `m` members -/
def Mult (m : ℕ) (v : ℝ) (L : List (Set V3)) : Prop := ∀ z, ∃ M : List (Set V3), M.length ≤ m ∧
  ∀ i : Fin L.length, (L.get i ∩ Q3 z (v / 2)).Nonempty → L.get i ∈ M ∧ (L.filter fun S => @decide _ (Classical.propDecidable (S = L.get i))).length ≤ m
/-- `v³ h(|J(S)|/v³)` -/
def vh (v : ℝ) (J : Fin 3 → ℝ) : ℝ := v ^ 3 * hfun (n3 J / v ^ 3)

/-- Lemma F.9(a) (l. 3670), (F14). `e` may depend on the placement, which is independent of the history: the bound is
uniform over all `e` of the class. -/
def F_9a : Prop := ∀ Cb CA, ∃ C > 0, ∀ (Nm : Finset V3) (N : ℕ) (M₀ s : ℝ), ∃ CN > 0, ∀ cρ ℓ c w gg, 0 < cρ →
  WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ e, PlaneField Nm N M₀ e →
    upper ((w n).E rk (c n) fun fl => er (Real.exp (s * (c n).a * Xf (c n).P (c n).D ((w n).h fl) e)))
      (C * ((w n).A (c n) (gg n) + s ^ 2 * (c n).a ^ 2 * (∫ z in cube01, n3 (e z) ^ 2) * (c n).D ^ 3) + CN * (c n).D ^ (2 + (c n).P.σ))
/-- F.9(b), (F15). `m` bounds faces and multiplicity. -/
def F_9b : Prop := ∀ Cb CA (Nm : Finset V3) (m : ℕ) (q : ℝ), ∃ C > 0, ∀ cρ ℓ c w gg, 0 < cρ → WSq rk X Cb CA cρ ℓ c w gg →
  ∀ᶠ n in atTop, ∀ (v : ℝ) (L : List (Set V3)), 0 < v → v ≤ (c n).D → (∀ S ∈ L, Piece Nm m (q * v) S) → Mult m v L →
    (w n).E rk (c n) (fun fl => er ((L.map fun S => vh v (Jof (c n).P ((w n).h fl) S)).sum)) ≤
      er (C * ((w n).A (c n) (gg n) + (c n).D ^ 3 * v ^ (-1 + (c n).P.σ)))
def F_9 : Prop := F_9a rk X ∧ F_9b rk X

/-- absolute coordinates of points of a tile's relative boundary -/
def patchEdge (Q : Box) (T : Tile) : Set V3 := {z | nrm T.f z = facePlane Q T.f ∧ tang T.f z ∈ frontier (T.region Q)}
/-- a set given relative to the corner of the candidate, in coordinates relative to the corner of `Q` -/
def shiftS (Q Q' : Box) (S : Set V3) : Set V3 :=
  {z | ((z.1 + Q.x1 - Q'.x1, z.2.1 + Q.x2 - Q'.x2, z.2.2 + Q.t0 - Q'.t0) : V3) ∈ S}
/-- Hypotheses of F.10 on the lists of pieces, one list per phase and patch, given relative to the corner, so that they
move rigidly. At most `q r/v` pieces of diameter `≤ qv` in the `qv`-neighbourhood of `∂P`, disjoint, bounded multiplicity.
`near = false` is the last variant: at most `q` pieces of diameter `≤ qr`, `v = r`, anywhere over `P`. -/
def LayOk (Nm : Finset V3) (m : ℕ) (q v rr : ℝ) (j : ℕ) (near : Bool) (r : RCand) (Lay : Phase → Tile → List (Set V3)) : Prop :=
  ∀ ph, r.law ph ≠ 0 → ∀ T ∈ tilesAt j,
    ((Lay ph T).length : ℝ) ≤ q * rr / v ∧ (∀ S ∈ Lay ph T, Piece Nm m (q * v) S) ∧
    (Lay ph T).Pairwise (fun S S' => Disjoint (interior S) (interior S')) ∧ Mult m v (Lay ph T) ∧
    (if near then ∀ S ∈ Lay ph T, ∀ y ∈ cubeS r.κ r.u,
      {z | ((z.1 - (cand ph r.x r.u y).x1, z.2.1 - (cand ph r.x r.u y).x2, z.2.2 - (cand ph r.x r.u y).t0) : V3) ∈ S} ⊆
        Metric.cthickening (q * v) (patchEdge (cand ph r.x r.u y) T) else v = rr)
/-- current in a piece of the candidate `Q'` -/
def Jc (P : Params) (h : MHist) (Q' : Box) (S : Set V3) : Fin 3 → ℝ := Jof P h (shiftS h.Q Q' S)
open Classical in
/-- `F^{sm}_{P,v}` (`big = false`) and `F^{la}_{P,v}` -/
def Fpart (P : Params) (h : MHist) (Q' : Box) (v : ℝ) (big : Bool) (L : List (Set V3)) (gs : Set V3 → Fin 3 → ℝ) : ℝ :=
  (L.map fun S => if (n3 (Jc P h Q' S) ≤ v ^ 3) ↔ big = false then dot3 (gs S) (Jc P h Q' S) else 0).sum

/-- Proposition F.10 (l. 3680): (F16), (F17) and the variant `v = r`. `r = u/2^j`. The slopes `g_S` are fixed per piece. -/
def F_10 : Prop := ∀ (Cb CA c₀ κ₀ : ℝ) (Nm : Finset V3) (m : ℕ) (q : ℝ), 0 < c₀ → 0 < κ₀ → ∃ C > 0, ∀ cρ ℓ c w gg, 0 < cρ →
  WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ) (v : ℝ) (near : Bool) (Lay : Phase → Tile → List (Set V3))
    (gs : Phase → Tile → Set V3 → Fin 3 → ℝ),
    r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → j ≤ lastLevel (c n).P.B r.u → 0 < v → v ≤ r.u / 2 ^ j →
    LayOk Nm m q v (r.u / 2 ^ j) j near r Lay → (∀ ph T S, n3 (gs ph T S) ≤ q / v) →
    (w n).EE rk (c n) r (fun h Q' => er (∑ T ∈ tilesAt j, ((Lay Q'.ph T).map fun S => vh v (Jc (c n).P h Q' S)).sum)) ≤
      er (C * v ^ 2 / ((c n).D * (r.u / 2 ^ j)) * ((w n).A (c n) (gg n) + (c n).D ^ 3 * v ^ (-1 + (c n).P.σ))) ∧
    (w n).EE rk (c n) r (fun h Q' => er (∑ T ∈ tilesAt j,
        (Fpart (c n).P h Q' v false (Lay Q'.ph T) (gs Q'.ph T) ^ 2 / (r.u / 2 ^ j) +
          r.u / 2 ^ j * |Fpart (c n).P h Q' v true (Lay Q'.ph T) (gs Q'.ph T)|))) ≤
      er (C * (v / (c n).D * (w n).A (c n) (gg n) + (c n).D ^ 2 * v ^ (c n).P.σ))

/-! ## F.11, F.11′ -/

def ramp (x : ℝ) : ℝ := min (max (x - 1) 0) 1
/-- tangential distance to the complement of the patch, inward normal coordinate (`0` = first interior layer on a
spatial face) -/
def pdist (Q : Box) (T : Tile) (z : V3) : ℝ := Metric.infDist (tang T.f z) (T.region Q)ᶜ
def depthz (Q : Box) (T : Tile) (z : V3) : ℝ :=
  max 0 (inw T.f * (nrm T.f z - facePlane Q T.f) - if T.f.temporal then 0 else 1 / 2)
/-- `φ_v` and `φ^{last}` of (F18) -/
def phiv (Q : Box) (T : Tile) (v : ℝ) (z : V3) : ℝ :=
  min (ramp (pdist Q T z / v) - ramp (pdist Q T z / (2 * v))) (max 0 (1 - depthz Q T z / v))
def philast (Q : Box) (T : Tile) (s : ℝ) (z : V3) : ℝ := min (ramp (pdist Q T z / s)) (max 0 (1 - depthz Q T z / s))
/-- `∑ ς φ` over pins, free and prescribed -/
def pinSum (h : MHist) (φ : V3 → ℝ) : ℝ :=
  (∑ i, match h.fl.2.2 i with | .pin x a a' => ((a'.n - a.n : ℤ) : ℝ) * φ (x.1, x.2, h.fl.2.1 i) | .move .. => 0) +
    ∑ v, @ite _ ((h.G.node v).In h.Q) (Classical.propDecidable _) (((h.G.node v).src : ℝ) * φ (pt (h.G.node v))) 0
/-- slopes times integrated currents: `∫ ∇φ·dJ`, gradient at the origin of a move, location of an edge -/
def slopeX (P : Params) (h : MHist) (φ : V3 → ℝ) : ℝ := Xf P 1 h fun z => grad3 φ (h.Q.abs z)
/-- number of moves and edges within `q` of the two end planes of the central prism `P_s^{int} × [0,s]` -/
def nearEnds (h : MHist) (Q' : Box) (T : Tile) (s q : ℝ) : ℕ :=
  let S : Set V3 := {z | 2 * s - q ≤ pdist Q' T z ∧ (depthz Q' T z ≤ q ∨ |depthz Q' T z - s| ≤ q) ∧
    tang T.f z ∈ T.region Q' ∧ -q ≤ inw T.f * (nrm T.f z - facePlane Q' T.f)}
  @Finset.card _ (@Finset.filter _ (fun i => ∃ x y, moveOrigin (h.fl.2.2 i) = some (x, y) ∧ (((x.1 : ℝ), (x.2 : ℝ), h.fl.2.1 i) : V3) ∈ S)
    (Classical.decPred _) Finset.univ) +
  @Finset.card _ (@Finset.filter _ (fun e => Full h.Q h.G e ∧ pt (h.G.node (h.G.edge e).tl) ∈ S) (Classical.decPred _) Finset.univ)
/-- the sum of the terms of F.11 for depth `s = v₀ 2^i` -/
def F11sum (P : Params) (h : MHist) (Q' : Box) (T : Tile) (v₀ : ℝ) (i : ℕ) : ℝ :=
  (∑ k ∈ Finset.range i, (slopeX P h (phiv Q' T (v₀ * 2 ^ k)) + pinSum h (phiv Q' T (v₀ * 2 ^ k)))) +
    slopeX P h (philast Q' T (v₀ * 2 ^ i)) + pinSum h (philast Q' T (v₀ * 2 ^ i))
/-- The formula, items 3 and 4, for a flux `Fl`. The registration error `reg` does not depend on the depth `s`, which
may be chosen from patch and history. `sg` is the fixed sign convention. -/
def F11for (Fl : Params → MHist → Box → Tile → ℝ) : Prop := ∀ (Cb CA c₀ κ₀ v₀ : ℝ), 0 < c₀ → 0 < κ₀ → 1 ≤ v₀ → ∃ C > 0, ∃ sg : ℝ,
  (sg = 1 ∨ sg = -1) ∧ ∀ cρ ℓ c w gg, 0 < cρ → WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ),
    r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → j ≤ lastLevel (c n).P.B r.u → ∃ reg : MHist → Box → Tile → ℝ≥0∞,
      (∀ h Q' T (i : ℕ), h.Q = (w n).Q → T ∈ tilesAt j → v₀ * 2 ^ i ≤ r.u / 2 ^ j / 16 →
        er |Fl (c n).P h Q' T - sg * F11sum (c n).P h Q' T v₀ i| ≤ reg h Q' T + er (C / (v₀ * 2 ^ i) * nearEnds h Q' T (v₀ * 2 ^ i) C)) ∧
      (w n).EE rk (c n) r (fun h Q' => ∑ T ∈ tilesAt j, reg h Q' T) ≤
        er (C * (c n).D ^ 2 * (r.u / 2 ^ j) ^ (c n).P.σ / (r.u / 2 ^ j))
/-- F.11 items 1 and 2, deterministic: supports, slope bound, `∑φ_v + φ^{last} ≤ 1` on `z ≥ 0`. The count of the pieces of
linearity is not encoded. -/
def F11geom : Prop := ∀ (Q : Box) (T : Tile) (v₀ : ℝ) (z : V3), 1 ≤ v₀ → (∀ v ≥ v₀, phiv Q T v z ≠ 0 →
    v ≤ pdist Q T z ∧ pdist Q T z ≤ 4 * v ∧ depthz Q T z ≤ v) ∧
  (∀ i : ℕ, 0 ≤ philast Q T (v₀ * 2 ^ i) z ∧ (∑ k ∈ Finset.range i, phiv Q T (v₀ * 2 ^ k) z) + philast Q T (v₀ * 2 ^ i) z ≤ 1)
/-- Lemma F.11 (l. 3697), with `F_P` read by the Convention of F.11′. The last paragraph (hypothesis (iv) of E.19) follows
from items 3, 4 and is not stated separately. -/
def F_11 : Prop := F11for rk X (fun P h Q' T => Fc rk P h Q' T) ∧ F11geom
/-- Lemma F.11′ (l. 3712): item 1 for `F_P^geo`; item 2: at shifts that are not excluded the two fluxes differ by terms
of mean at most `CD²/r`. -/
def F_11' : Prop := F11for rk X geoFlux ∧ ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ C > 0, ∀ cρ ℓ c w gg, 0 < cρ →
  WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ), r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    j ≤ lastLevel (c n).P.B r.u → (w n).EE rk (c n) r (fun h Q' => ∑ T ∈ tilesAt j,
      er |Fc rk (c n).P h Q' T - geoFlux (c n).P h Q' T|) ≤ er (C * (c n).D ^ 2 / (r.u / 2 ^ j))

/-! ## F.12 -/

/-- `Â = A + D^{-κ_d/2} T` -/
def Ahat (c : Case) (w : Wit) (g : ℝ) : ℝ := w.A c g + c.D ^ (-(X.κd) / 2) * c.T
/-- (F19) for one candidate and level, with the given `Â` -/
def F19 (c : Case) (w : Wit) (C Ah : ℝ) (r : RCand) (j : ℕ) : Prop :=
  w.EE rk c r (fun h Q' => er (∑ T ∈ tilesAt j, (r.u / 2 ^ j) ^ 3 * hfun (|Fc rk c.P h Q' T| / (r.u / 2 ^ j) ^ 2))) ≤
    er (C * (r.u / 2 ^ j / c.D * Ah + c.D ^ 2 * (r.u / 2 ^ j) ^ c.P.σ))
/-- Proposition F.12 (l. 3736). The constant may depend on the limit `ℓ` and on `c_ρ`; it is absolute if there is no gauge;
if `M = 0` (`H = ∞`) then `Â = A`. -/
def F_12 : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Cabs > 0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ Cl > 0, ∀ c w gg,
  WSq rk X Cb CA cρ ℓ c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ), r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    j ≤ lastLevel (c n).P.B r.u →
    F19 rk (c n) (w n) Cl (Ahat X (c n) (w n) (gg n)) r j ∧
    ((∀ k, gg k = 0) → F19 rk (c n) (w n) Cabs (Ahat X (c n) (w n) (gg n)) r j) ∧
    ((c n).H = ⊤ → F19 rk (c n) (w n) Cl ((w n).A (c n) (gg n)) r j)

end FH
