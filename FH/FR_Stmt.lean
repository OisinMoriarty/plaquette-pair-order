/-
FH.FR_Stmt: Part F of the working text.md (l. 3533–3929), second reading of F_Defs, F_Stmt, F_Stmt2. Only the statements that had to be changed are
restated here, with the suffix `v`. Each docstring says what was changed and why. No axioms, no `sorry`.
Common changes: (1) S-prior of v19 contains "the largeness conditions of 0.8": a threshold `Df0`, chosen after the fixed data, bounds `D_f` below.
(2) An extra test may have any scale with trial sides at least `𝖡` (B.D8, l. 606); `F_Defs.AssertF` and `ExtraOk` ask `r₀ ≤ r`.
(3) `A` of (F9): for an admitted witness with `λ_D → 0`, `B` includes `H_act|m|` (F.5(i), l. 3624); `F_Defs.WSq` leaves it out.
(5) Caps lie near their base (`CapBase`).
(4) The restriction of a witness is a measurable event.
NOT ENCODED: the standing assumption  (hypotheses of Theorem G.14) for F.1, F.20–F.22. In that respect F_1, F_20v, F_21v, F_22v say more than the text.
-/
import FH.F_Cite5
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (rk : RankRule) (X : Fixd)

/-! ## Assertion F, S-prior, sequences -/

/-- A cap based at `j` sits in a slot of `j` (B3), so within `η/2` of it. `F_Defs.GraphOk` does not relate the base of a cap to its time, so it allows
"graphs" that no sequence of cuts produces. (S-prior still asks P for them; there the base enters only through the caps read by the flags.) -/
def CapBase (G : Graph) : Prop := ∀ v x u a a' s j, G.node v = .phys x u a a' s (some j) → |u - (j : ℝ)| ≤ η / 2
/-- (F3) with the extra test of B.D8: trial sides at least `𝖡`, no condition `r₀ ≤ r`. -/
def AssertFv (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ext.fits Q lam → GraphOk Q G → CapBase G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (X.d * s) → (P.B : ℝ) ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam

/-- S-prior(D) of v19: `F_Defs.SPrior`, assertion F for all extra tests, and `D_f` above a threshold (in the statements the threshold
never depends on `c_ρ, ℓ`, since `D_f` is fixed before the sequence). -/
structure SPriorv (rk : RankRule) (X : Fixd) (Df0 : ℝ) (c : Case) : Prop where
  old : SPrior rk X c
  F : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertFv rk X c.P c.Λ c.r₀ c.Φ s
  df : Df0 ≤ c.Df
structure Sqv (rk : RankRule) (X : Fixd) (Df0 : ℝ) (c : ℕ → Case) : Prop where
  old : Sq rk X c
  pri : ∀ n, SPriorv rk X Df0 (c n)

/-! ## F.4 -/
/-- Lemma F.4, v19: `|b_S| ≤ 1` () -/
def F_4v : Prop := ∀ (q : ℝ) (Nm : Finset V3), 1 ≤ q → ∃ C₃ > 0, ∃ C₄ > 0,
  ∀ (P : Params) (Df Λ r₀ : ℝ) (Φ : MPot) (D w₀ w₁ : ℝ) (R : Box) (H Hact : ℝ≥0∞) (rs : List Rect)
    (β : V3 → Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag),
    SameP X.P₀ P →
    (|P.μ| ≤ X.Cst * P.ε₀ ∧ |P.ν - 1| ^ 2 ≤ X.Cst * P.ε₀ ∧ |P.p - X.pst| ≤ X.Cst * P.ε₀) →
    (1 ≤ Df ∧ Df ^ 4 ≤ Λ ∧ Real.exp (2 * Λ ^ 2) ≤ r₀ ∧ 0 ≤ P.ε₀ ∧ P.ε₀ ≤ Real.exp (-(4 * Λ ^ 2)) ∧ P.ε₀ * Df ≤ 1) →
    PotOkM P.ε₀ Φ → (∀ s, 3 / 2 * Df ≤ s → s ≤ w₀ → AssertP rk X P Λ r₀ Φ s) →
    1 ≤ D → D ≤ q * w₀ → 0 < w₁ → w₁ ≤ w₀ → w₁ ≤ q * R.diam → (∀ r ∈ rs, r.Ok Nm ∧ w₁ ≤ q * r.diam) →
    (R.L1 : ℝ) ≤ D → (R.L2 : ℝ) ≤ D → R.len ≤ D →
    er (cstar P * w₀ ^ P.ξ₁) ≤ H → er (q⁻¹ * D ^ P.ξ₁) ≤ Hact → B9 P w₀ H Hact →
    (∀ z, n3 (β z) ≤ 1) →
    (∀ y ∈ R.set, ∀ z ∈ R.set, (∀ r ∈ rs, Disjoint (segment ℝ y z) r.set) → β y = β z) →
    Unrestr R lam → ext.fits R lam → GraphOk R G → (∀ i, Λ - w₀ ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ D R (Fl.map fun F => { F with rho := 0 }) → (∀ F ∈ Fl, 0 ≤ F.rho ∧ F.rho ≤ 1 + w₀ ^ (-P.δ)) →
    F7 P C₃ C₄ R rs β w₁ (Zw rk P (gOf Hact) 0 Φ ext R lam G H Fl fun fl => tilt P ⟨R, lam, G, fl, false⟩ β)

/-! ## Witnesses (F.3, F.5) -/

/-- the cases of F.5: free; admitted with `λ_D → 0`; admitted with `λ_D → λ > 0`, `H < ∞`; admitted with `H = ∞` -/
inductive Mode | free | zero | pos | top
  deriving DecidableEq
/-- what is added to `A`: nothing; `H_act|m|` ("included in `B`"); `2ρ|m|`; nothing -/
def Mode.Ok (md : Mode) (cρ : ℝ) (ℓ : ℝ≥0∞) (c : ℕ → Case) (w : ℕ → Wit) (gg : ℕ → ℝ) : Prop := match md with
  | .free => ∀ n, (w n).adm = false ∧ gg n = 0
  | .zero => ℓ = 0 ∧ ∀ n, (w n).adm = true ∧ (c n).H ≠ ⊤ ∧ gg n = (Hm (c n).Hact (w n).m).toReal
  | .pos => ℓ ≠ 0 ∧ ∀ n, (w n).adm = true ∧ (c n).H ≠ ⊤ ∧ er (4 * cρ * (c n).a * (c n).D) ≤ (c n).Hact ∧
      gg n = 2 * cρ * (c n).a * (c n).D * |((w n).m : ℝ)|
  | .top => ∀ n, (w n).adm = true ∧ (c n).H = ⊤ ∧ gg n = 0

/-- Sequence of witnesses with `A ≤ C_A T`. -/
structure WSqv (rk : RankRule) (X : Fixd) (Df0 Cb CA cρ : ℝ) (ℓ : ℝ≥0∞) (md : Mode) (c : ℕ → Case) (w : ℕ → Wit) (gg : ℕ → ℝ) : Prop where
  sq : Sqv rk X Df0 c
  rng : LargeH c
  ok : ∀ n, (w n).Ok rk (c n) Cb
  capb : ∀ n, CapBase (w n).G
  evm : ∀ n k (ev : Fin k → FreeEvent), Measurable fun ts : Fin k → ℝ => (w n).ev ⟨k, ts, ev⟩
  lim : Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ)
  gauge : md.Ok cρ ℓ c w gg
  small : ∀ n, (w n).A (c n) (gg n) ≤ CA * (c n).T

/-- Lemma F.5(i). The old `F_5i` bounds `H_* EM` by `D^δ(B₊+…)` without `H_act|m|`. As `M ≥ |m|`, that asks every admitted wall with
`H_*|m| ≫ D^δ(B₊+D^{2+σ})` not to exist (`FR_Test.F5i_forces`), which the text never claims. -/
def F_5iv : Prop := ∀ Cb CA, ∃ C > 0, ∃ Df0, ∀ cρ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → (md = .free ∨ md = .zero) →
  (∀ᶠ n in atTop, er (c n).Hs * (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) ≤
    er (C * (c n).D ^ (c n).P.δ * (w n).A (c n) (gg n))) ∧
  (md = .zero → ∀ e > 0, ∀ᶠ n in atTop, Hm (c n).Hact (w n).m ≤ er (e * (c n).T))
/-- `σ₀ = sgn m`, `1` if `m = 0` (v19) -/
def sg0 (m : ℤ) : ℤ := if 0 ≤ m then 1 else -1
/-- Lemma F.5(ii), v19: `σ₀ = 1` for `m = 0`, so the exact extraction also says `∑ς = 0` then (the old statement was trivial for `m = 0`). -/
def F_5iiv : Prop := ∀ Cb CA, ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ C > 0, ∀ c w gg, WSqv rk X Df0 Cb CA cρ ℓ .pos c w gg →
  (∀ᶠ n in atTop, (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) ≤ er (C * (c n).a * (c n).D ^ 2)) ∧
  ∀ n f, (w n).mass rk (c n) (fun fl => er (Real.exp (((c n).Hact.toReal - 2 * cρ * (c n).a * (c n).D) *
      (sg0 (w n).m * ((w n).h fl).signs))) * f fl) =
    er (Real.exp (((c n).Hact.toReal - 2 * cρ * (c n).a * (c n).D) * |((w n).m : ℝ)|)) * (w n).mass rk (c n) f
/-- F.5(ii), last sentence, missing in `F_5ii`: the upper bounds of F.2 for the gauged weights. All pins, free and prescribed, may have any
activities at most `e^{-ρ}`; flags are still tested with `H`. -/
def F_5gauge : Prop := ∀ Cb CA (q : ℝ) (Nm : Finset V3), 1 ≤ q → ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ C₃ > 0, ∃ C₄ > 0, ∀ c w gg, WSqv rk X Df0 Cb CA cρ ℓ .pos c w gg →
  ∀ᶠ n in atTop, ∀ (rs : List Rect) (β : V3 → Fin 3 → ℝ) (w₁ : ℝ) (om : V3 → ℤ → ℝ), 0 < w₁ → w₁ ≤ 3 / 4 * (c n).D →
    (∀ r ∈ rs, r.Ok Nm ∧ w₁ ≤ q * r.diam) → (∀ z, n3 (β z) ≤ 1) →
    (∀ y ∈ (w n).Q.set, ∀ z ∈ (w n).Q.set, (∀ r ∈ rs, Disjoint (segment ℝ y z) r.set) → β y = β z) →
    (∀ z s, 0 ≤ om z s ∧ om z s ≤ Real.exp (-(cρ * (c n).a * (c n).D))) →
    F7 (c n).P C₃ C₄ (w n).Q rs β w₁ (Zw rk (c n).P 1 0 (c n).Φ (w n).ext (w n).Q (w n).wall (w n).G (c n).H (w n).Fl
      fun fl => tilt (c n).P ((w n).h fl) β * er (pinAct ((w n).h fl) om))
/-- F.5(iii). `m = 0` only for admitted witnesses: a free wall carries no proposed caps, so its `netCount` omits the loose edges and need not
vanish. For large `n`: (B9) at a side `D ≤ 1` does not force `H_act = ∞`. -/
def F_5iiiv : Prop := ∀ Cb CA, ∃ Df0, ∀ cρ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → (∀ n, (c n).H = ⊤) → ∀ᶠ n in atTop,
  ((w n).adm = true → (w n).m = 0) ∧ (w n).E rk (c n) (fun fl => (((w n).h fl).M : ℝ≥0∞)) = 0
def F_5v : Prop := F_5iv rk X ∧ F_5iiv rk X ∧ F_5gauge rk X ∧ F_5iiiv rk X

/-! ## F.7, F.8 -/
def F_7v : Prop := ∀ Cb CA, ∃ C > 0, ∃ Df0, ∀ cρ ℓ md c w gg, 0 < cρ → WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop,
  (nFull (w n).Q (w n).G : ℝ) + ((w n).Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum ≤ C * (c n).D ^ (c n).P.δ * (w n).A (c n) (gg n)
def F_8v : Prop := ∀ Cb CA, ∃ C > 0, ∃ Df0, ∀ cρ ℓ md c w gg, 0 < cρ → WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop,
  (w n).E rk (c n) (fun fl => (nMoves fl : ℝ≥0∞)) ≤ er (C * (c n).D ^ 3) ∧
  (w n).E rk (c n) (fun fl => ∑' z : Cell, if (c n).D ^ (2 * (c n).P.σ) < nCell fl z then
      er (nCell fl z * Real.log (nCell fl z)) else 0) ≤ er (C * (c n).D ^ (2 * (c n).P.δ) * (w n).A (c n) (gg n)) ∧
  (w n).E rk (c n) (fun fl => er (((gaps (moveTimes fl)).map fun g => logp (qp (c n).P (c n).D / g)).sum +
      ((moveTimes fl).map fun t => logp (qp (c n).P (c n).D / Metric.infDist t (capList (c n).P (c n).D (w n).Q))).sum)) ≤
    er (C * (c n).D ^ (2 * (c n).P.δ) * (w n).A (c n) (gg n))

/-! ## F.9, F.10 -/
/-- (F14). `C_N` depends on `N` and the directions only, not on `M₀, s` (the old order allowed it). -/
def F_9av : Prop := ∀ Cb CA, ∃ C > 0, ∃ Df0, ∀ (Nm : Finset V3) (N : ℕ), ∃ CN > 0, ∀ (M₀ s : ℝ) cρ ℓ md c w gg, 0 < cρ →
  WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop, ∀ e, PlaneField Nm N M₀ e →
    upper ((w n).E rk (c n) fun fl => er (Real.exp (s * (c n).a * Xf (c n).P (c n).D ((w n).h fl) e)))
      (C * ((w n).A (c n) (gg n) + s ^ 2 * (c n).a ^ 2 * (∫ z in cube01, n3 (e z) ^ 2) * (c n).D ^ 3) + CN * (c n).D ^ (2 + (c n).P.σ))
/-- (F15), v19: `1 ≤ v` -/
def F_9bv : Prop := ∀ Cb CA (Nm : Finset V3) (m : ℕ) (q : ℝ), ∃ C > 0, ∃ Df0, ∀ cρ ℓ md c w gg, 0 < cρ → WSqv rk X Df0 Cb CA cρ ℓ md c w gg →
  ∀ᶠ n in atTop, ∀ (v : ℝ) (L : List (Set V3)), 1 ≤ v → v ≤ (c n).D → (∀ S ∈ L, Piece Nm m (q * v) S) → Mult m v L →
    (w n).E rk (c n) (fun fl => er ((L.map fun S => vh v (Jof (c n).P ((w n).h fl) S)).sum)) ≤
      er (C * ((w n).A (c n) (gg n) + (c n).D ^ 3 * v ^ (-1 + (c n).P.σ)))
def F_9v : Prop := F_9av rk X ∧ F_9bv rk X

open Classical in
/-- `∑_{S⊂P} |g_S·J(S)|` over the pieces with `|J(S)| ≤ v³` (`big = false`) or not -/
def FpartAbs (P : Params) (h : MHist) (Q' : Box) (v : ℝ) (big : Bool) (L : List (Set V3)) (gs : Set V3 → Fin 3 → ℝ) : ℝ :=
  (L.map fun S => if (n3 (Jc P h Q' S) ≤ v ^ 3) ↔ big = false then |dot3 (gs S) (Jc P h Q' S)| else 0).sum
/-- Proposition F.10, v19: `1 ≤ v` (for `v < 1` a spatial face has a point mass `~1/D` per grain, not a density times `v`, and the factor
`v²/(Dr)` is wrong, so the old statement with `0 < v` claims too much), and the slopes may be chosen after the history, with absolute values inside. -/
def F_10v : Prop := ∀ (Cb CA c₀ κ₀ : ℝ) (Nm : Finset V3) (m : ℕ) (q : ℝ), 0 < c₀ → 0 < κ₀ → ∃ C > 0, ∃ Df0, ∀ cρ ℓ md c w gg, 0 < cρ →
  WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ) (v : ℝ) (near : Bool) (Lay : Phase → Tile → List (Set V3))
    (gs : MHist → Box → Tile → Set V3 → Fin 3 → ℝ),
    r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → j ≤ lastLevel (c n).P.B r.u → 1 ≤ v → v ≤ r.u / 2 ^ j →
    LayOk Nm m q v (r.u / 2 ^ j) j near r Lay → (∀ h Q' T S, n3 (gs h Q' T S) ≤ q / v) →
    (w n).EE rk (c n) r (fun h Q' => er (∑ T ∈ tilesAt j, ((Lay Q'.ph T).map fun S => vh v (Jc (c n).P h Q' S)).sum)) ≤
      er (C * v ^ 2 / ((c n).D * (r.u / 2 ^ j)) * ((w n).A (c n) (gg n) + (c n).D ^ 3 * v ^ (-1 + (c n).P.σ))) ∧
    (w n).EE rk (c n) r (fun h Q' => er (∑ T ∈ tilesAt j,
        (FpartAbs (c n).P h Q' v false (Lay Q'.ph T) (gs h Q' T) ^ 2 / (r.u / 2 ^ j) +
          r.u / 2 ^ j * FpartAbs (c n).P h Q' v true (Lay Q'.ph T) (gs h Q' T)))) ≤
      er (C * (v / (c n).D * (w n).A (c n) (gg n) + (c n).D ^ 2 * v ^ (c n).P.σ))

/-! ## F.11, F.11′, F.12 -/
/-- on the inner side of the plane of the face (the first interior layer of a spatial face has value `1/2`) -/
def innerS (Q : Box) (f : Face) (z : V3) : Prop := 0 ≤ inw f * (nrm f z - facePlane Q f)
/-- inward normal coordinate `z`, `0` on the first interior layer of a spatial face, not clipped -/
def depu (Q : Box) (f : Face) (z : V3) : ℝ := inw f * (nrm f z - facePlane Q f) - if f.temporal then 0 else 1 / 2
/-- (F18), to be used on the inner side only -/
def phivI (Q : Box) (T : Tile) (v : ℝ) (z : V3) : ℝ :=
  min (ramp (pdist Q T z / v) - ramp (pdist Q T z / (2 * v))) (max 0 (1 - depu Q T.f z / v))
def philastI (Q : Box) (T : Tile) (s : ℝ) (z : V3) : ℝ := min (ramp (pdist Q T z / s)) (max 0 (1 - depu Q T.f z / s))
/-- slopes times integrated currents, inner side only -/
def slopeI (P : Params) (h : MHist) (Q' : Box) (f : Face) (φ : V3 → ℝ) : ℝ :=
  Xf P 1 h fun z => @ite _ (innerS Q' f (h.Q.abs z)) (Classical.propDecidable _) (grad3 φ (h.Q.abs z)) 0
/-- `∑ςφ` over the pins on the inner side -/
def pinI (h : MHist) (Q' : Box) (f : Face) (φ : V3 → ℝ) : ℝ := pinSum h fun z => @ite _ (innerS Q' f z) (Classical.propDecidable _) (φ z) 0
/-- The terms of F.11 for depth `s = v₀2^i`. DEFECT of `F11sum`: `phiv`, `philast` do not vanish outside the candidate (`depthz` is clipped at `0`),
and `slopeX`, `pinSum` run over the whole parent, so the old formula also counts all pins and currents outside the candidate that project to
the patch (`FR_Test.philast_outside`); with it F.11, F.11′ are false. The text sums "over the pins there", on the inner side (l. 3710). -/
def F11sumI (P : Params) (h : MHist) (Q' : Box) (T : Tile) (v₀ : ℝ) (i : ℕ) : ℝ :=
  (∑ k ∈ Finset.range i, (slopeI P h Q' T.f (phivI Q' T (v₀ * 2 ^ k)) + pinI h Q' T.f (phivI Q' T (v₀ * 2 ^ k)))) +
    slopeI P h Q' T.f (philastI Q' T (v₀ * 2 ^ i)) + pinI h Q' T.f (philastI Q' T (v₀ * 2 ^ i))
/-- The formula with items 3, 4. v19: `v₀` may depend on `D` inside a fixed interval `[v_*, 2v_*]`, `v_* ≥ 1`. -/
def F11forv (Fl : Params → MHist → Box → Tile → ℝ) : Prop := ∀ (Cb CA c₀ κ₀ vs : ℝ), 0 < c₀ → 0 < κ₀ → 1 ≤ vs → ∃ C > 0, ∃ Df0, ∃ sg : ℝ,
  (sg = 1 ∨ sg = -1) ∧ ∀ cρ ℓ md c w gg, 0 < cρ → WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ v₀ : ℕ → ℝ, (∀ n, vs ≤ v₀ n ∧ v₀ n ≤ 2 * vs) →
  ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ),
    r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → j ≤ lastLevel (c n).P.B r.u → ∃ reg : MHist → Box → Tile → ℝ≥0∞,
      (∀ h Q' T (i : ℕ), h.Q = (w n).Q → T ∈ tilesAt j → v₀ n * 2 ^ i ≤ r.u / 2 ^ j / 16 →
        er |Fl (c n).P h Q' T - sg * F11sumI (c n).P h Q' T (v₀ n) i| ≤ reg h Q' T + er (C / (v₀ n * 2 ^ i) * nearEnds h Q' T (v₀ n * 2 ^ i) C)) ∧
      (w n).EE rk (c n) r (fun h Q' => ∑ T ∈ tilesAt j, reg h Q' T) ≤ er (C * (c n).D ^ 2 * (r.u / 2 ^ j) ^ (c n).P.σ / (r.u / 2 ^ j))
/-- the pin lies over the candidate side of the face, at normal distance at most `y` -/
def pinNear (Q' : Box) (f : Face) (y : ℝ) (z : V3) : Prop := innerS Q' f z ∧ depu Q' f z ≤ y
/-- number of pins, free and prescribed, at normal distance at most `y` -/
def nPinNear (h : MHist) (Q' : Box) (f : Face) (y : ℝ) : ℕ :=
  @Finset.card _ (@Finset.filter _ (fun i => ∃ x a a', h.fl.2.2 i = .pin x a a' ∧ pinNear Q' f y (x.1, x.2, h.fl.2.1 i)) (Classical.decPred _) Finset.univ) +
  @Finset.card _ (@Finset.filter _ (fun v => (h.G.node v).In h.Q ∧ (h.G.node v).src ≠ 0 ∧ pinNear Q' f y (pt (h.G.node v))) (Classical.decPred _) Finset.univ)
/-- F.11, last paragraph: hypothesis (iv) of Lemma E.19(b), left out in `F_11`. Levels `≤ j₀`, depth `s = tD`: apart from the current terms, the
error is the pins within normal distance `tD` (weight at most one, item 2) and a remainder of mean at most `C_t(D^δT/D + D)`. -/
def F_11iv (Fl : Params → MHist → Box → Tile → ℝ) : Prop := ∀ (Cb CA c₀ κ₀ vs t : ℝ) (j₀ : ℕ), 0 < c₀ → 0 < κ₀ → 1 ≤ vs → 0 < t →
  t ≤ 1 / (32 * (X.P₀.K : ℝ) ^ 2 * 2 ^ j₀) → ∃ C > 0, ∃ Df0, ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ ∀ cρ ℓ md c w gg, 0 < cρ → WSqv rk X Df0 Cb CA cρ ℓ md c w gg →
  ∀ (v₀ : ℕ → ℝ) (i : ℕ → ℕ), (∀ n, vs ≤ v₀ n ∧ v₀ n ≤ 2 * vs ∧ v₀ n * 2 ^ i n = t * (c n).D) → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ), j ≤ j₀ →
    r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q → ∃ rem : MHist → Box → Tile → ℝ≥0∞,
      (∀ h Q' T, h.Q = (w n).Q → T ∈ tilesAt j →
        er |Fl (c n).P h Q' T - sg * ((∑ k ∈ Finset.range (i n), slopeI (c n).P h Q' T.f (phivI Q' T (v₀ n * 2 ^ k))) +
            slopeI (c n).P h Q' T.f (philastI Q' T (t * (c n).D)))| ≤ rem h Q' T + nPinNear h Q' T.f (t * (c n).D)) ∧
      (w n).EE rk (c n) r (fun h Q' => ∑ T ∈ tilesAt j, rem h Q' T) ≤ er (C * ((c n).D ^ (c n).P.δ * (c n).T / (c n).D + (c n).D))
/-- items 1 and 2 of F.11 on the inner side; the count of the pieces of linearity is still not encoded -/
def F11geomv : Prop := ∀ (Q : Box) (T : Tile) (v₀ : ℝ) (z : V3), 1 ≤ v₀ → 0 ≤ depu Q T.f z → (∀ v ≥ v₀, phivI Q T v z ≠ 0 →
    v ≤ pdist Q T z ∧ pdist Q T z ≤ 4 * v ∧ depu Q T.f z ≤ v) ∧
  (∀ i : ℕ, 0 ≤ philastI Q T (v₀ * 2 ^ i) z ∧ (∑ k ∈ Finset.range i, phivI Q T (v₀ * 2 ^ k) z) + philastI Q T (v₀ * 2 ^ i) z ≤ 1)
def F_11v : Prop := F11forv rk X (fun P h Q' T => Fc rk P h Q' T) ∧ F_11iv rk X (fun P h Q' T => Fc rk P h Q' T) ∧ F11geomv
/-- Lemma F.11′. NOT ENCODED: the version for one fixed history, with its own number of segments. -/
def F_11'v : Prop := F11forv rk X geoFlux ∧ F_11iv rk X geoFlux ∧ ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ C > 0, ∃ Df0, ∀ cρ ℓ md c w gg, 0 < cρ →
  WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ), r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    j ≤ lastLevel (c n).P.B r.u → (w n).EE rk (c n) r (fun h Q' => ∑ T ∈ tilesAt j,
      er |Fc rk (c n).P h Q' T - geoFlux (c n).P h Q' T|) ≤ er (C * (c n).D ^ 2 / (r.u / 2 ^ j))
/-- Proposition F.12: absolute constant except in mode `pos`; `Â = A` at `H = ∞`. -/
def F_12v : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Cabs > 0, ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ Cl > 0, ∀ md c w gg,
  WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ), r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    j ≤ lastLevel (c n).P.B r.u → let C := if md = .pos then Cl else Cabs
    F19 rk (c n) (w n) C (Ahat X (c n) (w n) (gg n)) r j ∧ ((c n).H = ⊤ → F19 rk (c n) (w n) C ((w n).A (c n) (gg n)) r j)
end FH
