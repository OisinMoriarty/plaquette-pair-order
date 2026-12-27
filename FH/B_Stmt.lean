/-
FH.B_Stmt: the numbered statements of Part B (the working text.md, l. 454–950) as `Prop`s. 
Conventions. `P₀` carries the fields on which constants may depend (B1, exponents, 𝖡, K, h₀, C₀, τ); `μ, ν, p, ε₀` of `P` are free
and restricted by `Stand Cμ P`. A graph is given with every wall: `CapsMatch` says the caps of `λ` are those of the crossing
edges. Not encoded: tori; Lemma B.2 as a statement about components of Part A; B.7(3).
Proved elsewhere: B.3 (B_Graph), B.4 (Fin_Tiles, B_Rank), B.5 (B_Count, B_Work), B11 (Fin_Tiles), B.15 (B_Fin).
-/
import FH.B_Defs
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.B
open FH FH.Fin Classical

/-- wall, graph and exterior belong together at the box `Q` -/
structure Wall (rk : RankRule) (Q : Box) (lam : Record) (G : Graph) (ext : ExtB) : Prop where
  wf : WellFormed Q lam
  graph : GraphOk (fun v => v.In Q) G
  caps : CapsMatch rk Q G lam
  fits : ext.fits Q lam

/-! ## Lemma B.1 (l. 638) -/

/-- item 1, for each phase; "r large" is a threshold independent of phase and point -/
def B_1_1 : Prop :=
  (∀ (ph : Phase) (x v : V3) (u : ℝ), 2 ^ 12 ≤ u → v ∈ shifts u →
    boxSet (cand ph x u v) ⊆ ball x (5 / 8 * u + 2 * b₀) ∧ ball x (3 / 8 * u - 2 * b₀) ⊆ boxSet (cand ph x u v)) ∧
  ∃ r₁ : ℝ, ∀ (ph : Phase) (x v : V3) (u r : ℝ), r₁ ≤ r → 2 ^ 12 ≤ u → u ≤ 2 * r → v ∈ shifts u →
    boxSet (cand ph x u v) ⊆ ball x (1.3 * r)
/-- item 2; independence of the axes is built into `placeE` (product measure) -/
def B_1_2 : Prop := ∀ (ph : Phase) (x : V3) (u : ℝ), 2 ^ 12 ≤ u →
  (∀ z : ℤ, placeE u (fun v => if (cand ph x u v).x1 = z then 1 else 0) ≤ er (4 * b₀ / u) ∧
    placeE u (fun v => if (cand ph x u v).x2 = z then 1 else 0) ≤ er (4 * b₀ / u)) ∧
  ∀ (θ : ℝ) (A : Set ℝ), MeasurableSet A →
    placeE u (fun v => if (cand ph x u v).t0 + θ * u ∈ A then 1 else 0) ≤ er (4 / u) * volume A
/-- item 3. A move is a bond `(y, hor)` at a time `t`; an edge is one of a graph of B.D3, possibly after cuts. -/
def B_1_3 : Prop := ∃ C : ℝ, ∀ (ph : Phase) (x : V3) (u : ℝ), 2 ^ 12 ≤ u →
  (∀ (y : Site) (hor : Bool) (t : ℝ), placeE u (fun v => let Q := cand ph x u v
      if inT Q t ∧ ¬ (y ∈ Q.sites ↔ nbr y hor ∈ Q.sites) then 1 else 0) ≤ er (C / u)) ∧
  ∀ (R : Node → Prop) (G : Graph), GraphOk R G → ∀ e ∈ G.E,
    placeE u (fun v => if G.Crossing (cand ph x u v) e then 1 else 0) ≤ er (C / u)
def B_1_4 : Prop := ∀ (ph : Phase) (x : V3) (u : ℝ), 2 ^ 12 ≤ u →
  placeE u (fun v => if ¬ Excl (cand ph x u v) then 1 else 0) < 1 / 20 ∧
  ∀ F : Finset ℝ, placeE u (fun v => if (cand ph x u v).t0 ∈ F ∨ (cand ph x u v).t1 ∈ F then 1 else 0) = 0

/-! ## Lemma B.6 (l. 710), exact rejoining -/

abbrev EvList := List (ℝ × FreeEvent)
def toL (fl : FreeList) : EvList := List.ofFn fun i => (fl.2.1 i, fl.2.2 i)
/-- interior event: all its sites and its time in `Q` -/
def evIn (Q : Box) (a : ℝ × FreeEvent) : Prop := inT Q a.1 ∧ ∀ u ∈ a.2.units, u.x ∈ Q.sites
def innerL (Q : Box) (fl : FreeList) : EvList := (toL fl).filter fun a => evIn Q a
def outerL (Q : Box) (fl : FreeList) : EvList := (toL fl).filter fun a => ¬ evIn Q a
/-- displacement, against `b`, of the crossing edges of `Q` that are FULL in the domain `R`. The text says "the crossing
edges"; an edge of `Q` that is loose in `R` carries no displacement on the left side of (B13). -/
def Xcr (G : Graph) (Q R : Box) (b : Fin 3 → ℝ) : ℝ :=
  ∑ e ∈ (G.crossing Q).filter (fun e => G.Full R e), (G.ne e : ℝ) *
    ((((G.node (G.hd e)).site.1 - (G.node (G.tl e)).site.1 : ℤ) : ℝ) * b 0 +
     (((G.node (G.hd e)).site.2 - (G.node (G.tl e)).site.2 : ℤ) : ℝ) * b 1 +
      ((G.node (G.hd e)).time - (G.node (G.tl e)).time) * b 2)
/-- record of `Q` induced by a history of the domain with graph `G'`; half-actions of the wall of `R` that lie in `Q` are kept;
the caps are always those of the ORIGINAL graph `G` (the text uses one `λ_Q` for `G` and `G_Q`) -/
def recIn (rk : RankRule) (R Q : Box) (lam : Record) (G G' : Graph) (fl : FreeList) : Record :=
  let r := candRec rk ⟨R, lam, G', fl, false⟩ Q
  ⟨r.wlo, r.whi, halves Q fl ++ (lam.acts.filter fun a => a.kind = .half ∧ a.u.x ∈ Q.sites ∧ inT Q a.t) ++ capsOf rk Q G⟩
/-- The outside data are a measured type `X`; `out ξ` is the list of outer events, `lamQ ξ`, `extQ ξ` the wall and the exterior
of `Q`. One measure `Ξ` serves both graphs and does not see the functionals. The domain has a fixed (conditional) exterior. -/
def B_6 (rk : RankRule) : Prop :=
  ∀ (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (R Q : Box) (lam : Record) (G : Graph) (h₀ : History) (m₀ : Marks),
    0 ≤ g → PotOkB P.ε₀ Φ → Wall rk R lam G (.cond h₀ m₀) → Q.IsCube → Excl Q → (G.crossing Q).card ≤ Ms Q.s →
    (∀ v ∈ G.V, (G.node v).isPhys = true → (G.node v).time ≠ Q.t0 ∧ (G.node v).time ≠ Q.t1) →
    Q.sites ⊆ R.sites → R.t0 ≤ Q.t0 → Q.t1 ≤ R.t1 → (∀ a ∈ lam.acts, a.t ≠ Q.t0 ∧ a.t ≠ Q.t1) →
    (∃ (X : Type) (_ : MeasurableSpace X) (Ξ : Measure X) (out : X → EvList) (lamQ : X → Record) (extQ : X → ExtB),
      ∀ (Ein Eout : Record → EvList → ℝ≥0∞),
        (∀ G' ∈ ({G, recut rk Q G} : Set Graph), ∀ (n : ℕ) (ev : Fin n → FreeEvent),
          Measurable (fun ts : Fin n → ℝ => Ein (recIn rk R Q lam G G' ⟨n, ts, ev⟩) (innerL Q ⟨n, ts, ev⟩)) ∧
          Measurable fun ts : Fin n → ℝ => Eout (recIn rk R Q lam G G' ⟨n, ts, ev⟩) (outerL Q ⟨n, ts, ev⟩)) →
        ZG P g b Φ (.cond h₀ m₀) R lam G (fun fl => Ein (recIn rk R Q lam G G fl) (innerL Q fl) *
            Eout (recIn rk R Q lam G G fl) (outerL Q fl)) =
          ∫⁻ ξ, Eout (lamQ ξ) (out ξ) * er (Real.exp (Xcr G Q R b)) *
            ZG P g b Φ (extQ ξ) Q (lamQ ξ) G (fun fl => Ein (lamQ ξ) (toL fl)) ∂Ξ ∧
        ZG P g b Φ (.cond h₀ m₀) R lam (recut rk Q G) (fun fl => Ein (recIn rk R Q lam G (recut rk Q G) fl) (innerL Q fl) *
            Eout (recIn rk R Q lam G (recut rk Q G) fl) (outerL Q fl)) =
          ∫⁻ ξ, Eout (lamQ ξ) (out ξ) * er (Real.exp (Xcr (recut rk Q G) Q R b)) *
            Zo P g b Φ (extQ ξ) Q (lamQ ξ) (fun fl => Ein (lamQ ξ) (toL fl)) ∂Ξ) ∧
    |Xcr G Q R b - Xcr (recut rk Q G) Q R b| ≤ 8 * (|b 0| + |b 1| + |b 2|) * (G.crossing Q).card

/-! ## Lemma B.7 (l. 719), seams -/

def bArea (Q : Box) : ℝ := 2 * ((Q.L1 : ℝ) * Q.L2 + (Q.L1 + Q.L2) * Q.len)
/-- `T` tiles the box `R`: the boxes have disjoint interiors and cover it -/
structure Tiling (R : Box) (T : List Box) : Prop where
  sub : ∀ P ∈ T, P.sites ⊆ R.sites ∧ R.t0 ≤ P.t0 ∧ P.t1 ≤ R.t1 ∧ 1 ≤ P.L1 ∧ 1 ≤ P.L2 ∧ 1 ≤ P.len
  disj : T.Pairwise fun P P' => ∀ x t, ¬ ((x ∈ P.sites ∧ inT P t) ∧ x ∈ P'.sites ∧ inT P' t)
  cover : ∀ x ∈ R.sites, ∀ t ∈ Set.Icc R.t0 R.t1, ∃ P ∈ T, x ∈ P.sites ∧ t ∈ Set.Icc P.t0 P.t1
/-- item 1: the histories may differ from term to term, so this is a sum of sup norms -/
def B_7_1 : Prop := ∃ C : ℝ, ∀ (ε₀ : ℝ) (Φ : MPot) (R : Box) (T : List Box), PotOkB ε₀ Φ → Tiling R T →
  ∀ (S : Finset (Finset Cell)) (h : Finset Cell → History) (m : Finset Cell → Marks),
    (∀ X ∈ S, ∃ P ∈ T, ∃ P' ∈ T, P ≠ P' ∧ P.meets X ∧ P'.meets X) →
      ∑ X ∈ S, |Φ X (h X) (m X)| ≤ C * ε₀ * (T.map bArea).sum
/-- area of the internal faces: half of (sum of the box boundaries minus the boundary of the domain) -/
def seamArea (R : Box) (T : List Box) : ℝ := ((T.map bArea).sum - bArea R) / 2
/-- item 2. MODEL: one constant field for all boxes (the text allows one per box). `E P` reads the events in `P` only. The
suprema are over unrestricted walls, that is, all words and half-actions in a strip of width 16. `n_cr` counts edges that cross some box. -/
def B_7_2 (rk : RankRule) : Prop := ∀ (P₀ : Params) (Cμ : ℝ), ∃ C : ℝ, ∀ P, SameFix P₀ P → Stand Cμ P →
  ∀ (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (R : Box) (T : List Box) (lam : Record) (G : Graph) (E : Box → EvList → ℝ≥0∞),
    0 ≤ g → g ≤ 1 → n3 b ≤ 1 → PotOkB P.ε₀ Φ → Wall rk R lam G .open_ → Unrestr 16 R lam → Tiling R T →
    (∀ p (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => E p (List.ofFn fun i => (ts i, ev i))) →
    ZG P g b Φ .open_ R lam G (fun fl => (T.map fun p => E p (innerL p fl)).prod) ≤
      er (Real.exp (C * seamArea R T + C * P.ε₀ * (T.map bArea).sum +
        C * n3 b * (G.E.filter fun e => ∃ p ∈ T, G.Crossing p e).card)) *
      (T.map fun p => ⨆ lamP : {l : Record // Unrestr 16 p l},
        ZG P g b Φ .open_ p lamP G fun fl => E p (toL fl)).prod

/-! ## Lemma B.8 (l. 735), domination by free events -/

/-- rate of a label per unit of RESCALED time; it carries `τ` -/
def rate (P : Params) (b : Fin 3 → ℝ) : FreeEvent → ℝ
  | .move .. => P.τ * Real.exp (n3 b) / 2 | .pin .. => Real.sqrt 2 * P.τ
def okRate (P : Params) (b : Fin 3 → ℝ) (Q : Box) (ev : FreeEvent) : ℝ := if ev.ok Q.sites then rate P b ev else 0
def totRate (P : Params) (b : Fin 3 → ℝ) (Q : Box) : ℝ := ∑' ev, okRate P b Q ev
/-- expectation over the Poisson process of labelled times in `Q` -/
def EPi (P : Params) (b : Fin 3 → ℝ) (Q : Box) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  er (Real.exp (-(totRate P b Q * Q.len))) *
    ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, er (∏ i, okRate P b Q (ev i)) * ∫⁻ ts in simplex Q n, f ⟨n, ts, ev⟩
/-- `Q` has side `s ≥ 1` in the sense `L ≤ s + b₀/2`, `len = s`. Torus version not encoded. -/
def B_8 (rk : RankRule) : Prop := ∀ (P₀ : Params) (Cμ : ℝ), ∃ C : ℝ, ∀ P, SameFix P₀ P → Stand Cμ P →
  ∀ (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (Q : Box) (lam : Record) (G : Graph) (ext : ExtB),
    0 ≤ g → g ≤ 1 → n3 b ≤ 1 → PotOkB P.ε₀ Φ → 1 ≤ Q.s → Q.IsCube → GraphOk (fun v => v.In Q) G →
    ext.fits Q lam → WellFormed Q lam →
    totRate P b Q ≤ C * Q.s ^ 2 ∧
    ∀ f : FreeList → ℝ≥0∞, (∀ (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => f ⟨n, ts, ev⟩) →
      (CapsMatch rk Q G lam → (g = 0 → netCount Q lam = 0) → gPow g (netCount Q lam) * ZG P g b Φ ext Q lam G f ≤
        er (Real.exp (C * Q.vol + C * n3 b * (G.full Q).card)) * EPi P b Q f) ∧
      ZG P g b Φ ext Q lam G f ≤ er (Real.exp (C * Q.vol + C * n3 b * (G.full Q).card)) * EPi P b Q f
/-- (B16). `Λ` is any lower bound of the charges up to `D^{-δ} ≤ 1`. -/
def B_16 (rk : RankRule) : Prop := ∀ (P₀ : Params) (Cμ : ℝ), ∃ C : ℝ, ∀ P, SameFix P₀ P → Stand Cμ P →
  ∀ (H : ℝ≥0∞) (g Λ r₀ : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (Q : Box) (lam : Record) (G : Graph) (ext : ExtB) (Fl : List Flag),
    0 ≤ g → g ≤ 1 → n3 b ≤ 1 → PotOkB P.ε₀ Φ → 1 ≤ Q.s → Q.IsCube → 1 ≤ r₀ → Wall rk Q lam G ext →
    (g = 0 → netCount Q lam = 0) → FlagsOk P r₀ Q.s Q Fl → (∀ e ∈ G.full Q, Λ - Q.s ^ (-P.δ) ≤ G.charge e) →
    gPow g (netCount Q lam) * Zw rk P g b Φ ext Q lam G H Fl (fun _ => 1) ≤
      er (Real.exp (C * Q.vol - (Λ - C) * (G.full Q).card))

/-! ## Lemma B.9 (l. 757), packing -/

def minW (Q : Box) : ℝ := min (min (Q.L1 : ℝ) Q.L2) Q.len
def maxW (Q : Box) : ℝ := max (max (Q.L1 : ℝ) Q.L2) Q.len
/-- sup distance of two boxes -/
def boxDist (Q Q' : Box) : ℝ := sInf {a | 0 ≤ a ∧ ∃ y ∈ boxSet Q, ∃ z ∈ boxSet Q', z ∈ ball y a}
/-- item 1. The region is the union of the cells `T`. -/
def B_9_1 : Prop := ∀ A K : ℝ, 1 ≤ A → 2 ≤ K → ∃ C : ℝ, ∀ (r₀ : ℝ) (T : List Box) (Fl : List Flag), 1 ≤ r₀ →
  (∀ P ∈ T, 1 ≤ P.L1 ∧ 1 ≤ P.L2 ∧ maxW P ≤ A * minW P) →
  (∀ P ∈ T, ∀ P' ∈ T, minW P' ≤ A * (minW P + boxDist P P')) →
  (T.Pairwise fun P P' => ∀ x t, ¬ ((x ∈ P.sites ∧ inT P t) ∧ x ∈ P'.sites ∧ inT P' t)) →
  (∀ F ∈ Fl, r₀ ≤ F.r ∧ 0 ≤ F.rho ∧ F.rho ≤ 2 ∧ ball F.x (16 * F.r) ⊆ ⋃ P ∈ T, boxSet P) →
  (Fl.Pairwise fun F F' => Disjoint (ball F.x (16 * F.r)) (ball F'.x (16 * F'.r))) →
  ((Fl.filter fun F => ¬ ∃ P ∈ T, ball F.x (16 * F.r) ⊆ boxSet P ∧ F.r ≤ minW P / K).map
    fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum ≤ C * r₀ ^ (-(1 / 2) : ℝ) * (T.map bArea).sum
/-- `Q⁺`: `Q` enlarged by `8` -/
def boxPlus (Q : Box) : Set V3 := {y | (Q.x1 : ℝ) - 1 / 2 - 8 ≤ y.1 ∧ y.1 ≤ Q.x1 + Q.L1 - 1 / 2 + 8 ∧
  (Q.x2 : ℝ) - 1 / 2 - 8 ≤ y.2.1 ∧ y.2.1 ≤ Q.x2 + Q.L2 - 1 / 2 + 8 ∧ Q.t0 - 8 ≤ y.2.2 ∧ y.2.2 ≤ Q.t1 + 8}
/-- types (i) and (ii) of item 2 -/
def keepIn (K : ℝ) (Q : Box) (F : Flag) : Prop := ball F.x (16 * F.r) ⊆ boxSet Q ∧ F.r ≤ Q.s / K
def keepOut (Q : Box) (F : Flag) : Prop := Disjoint (ball F.x (4 * F.r)) (boxPlus Q)
def B_9_2 : Prop := ∀ K : ℝ, 2 ≤ K → ∃ C : ℝ, ∀ (r₀ : ℝ) (ph : Phase) (x v : V3) (s r : ℝ) (Fl : List Flag),
  1 ≤ r₀ → 2 ^ 13 ≤ s → v ∈ shifts s → 0 < r → r ≤ s / K →
  (∀ F ∈ Fl, r₀ ≤ F.r ∧ 0 ≤ F.rho ∧ F.rho ≤ 2 ∧
    16 * (F.r + r) ≤ max |F.x.1 - x.1| (max |F.x.2.1 - x.2.1| |F.x.2.2 - x.2.2|)) →
  (Fl.Pairwise fun F F' => Disjoint (ball F.x (16 * F.r)) (ball F'.x (16 * F'.r))) →
  let Q := cand ph x s v
  let gone := Fl.filter fun F => ¬ (keepIn K Q F ∨ keepOut Q F)
  (gone.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum + (if r₀ ≤ r then 2 * r ^ (3 / 2 : ℝ) else 0) ≤
      C * r₀ ^ (-(1 / 2) : ℝ) * s ^ 2 ∧ ∀ F ∈ gone, F.r ≤ s / 16

/-! ## (F), (T), Theorem B.10, Corollary B.11 (l. 786–855) -/

/-- Assertion F at side `s` = (B17). Arbitrary laws of phases; loose edges; the extra test `e` has no reward, no separation. -/
def AssertF (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Wall rk Q lam G ext → Admitted P H Q lam →
    (∀ i ∈ G.full Q, Λ - s ^ (-P.δ) ≤ G.charge i) → FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 →
    Deep Q e.x (d * s) → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam fun _ => 1
/-- (T) at side `s`, constant `C'`, terminal size `Df` -/
def AssertT (rk : RankRule) (C' Df : ℝ) (P : Params) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Wall rk Q lam G ext → Admitted P H Q lam →
    er (Real.exp (-(C' * Df ^ (3 + 7 * P.σ)))) ≤ gPow (gOf Hact) (netCount Q lam) * Zo P (gOf Hact) b Φ ext Q lam fun _ => 1

/-- hypotheses of B.10 at a side `D`; `D` is the side of `Q` -/
structure ClearHyp (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (D : ℝ) (Q : Box) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph) (Fl : List Flag) : Prop where
  cube : Q.IsCube
  side : Q.s = D
  h0 : H ≠ 0
  r9 : B9 P D H Hact
  r10 : B10 P D H b
  wall : Wall rk Q lam G ext
  adm : Admitted P H Q lam
  charge : ∀ i ∈ G.full Q, Λ - D ^ (-P.δ) ≤ G.charge i
  flags : FlagsOk P r₀ D Q Fl

/-- item 1, (B18). The measure and the maps `G', F'` are chosen from `G, ℱ, H` and the box, BEFORE `λ`, the exterior, the
field and the potential. -/
def Clear1 (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (good : MPot → Prop) (D : ℝ) : Prop :=
  ∀ (Q : Box) (H : ℝ≥0∞) (G : Graph) (Fl : List Flag),
    ∃ (I : Type) (_ : MeasurableSpace I) (m : Measure I) (G' : I → Graph) (Fl' : I → List Flag), m Set.univ ≤ 1 ∧
      (∀ i, (G' i).crossing Q = G.crossing Q ∧ (∀ e ∈ G.crossing Q, (G' i).outer Q e = G.outer Q e) ∧
        (∀ e ∈ (G' i).full Q, ¬ Deep Q ((G' i).loc e).pt (3 * d * D)) ∧
        (Fl' i).Sublist Fl ∧ ∀ F ∈ Fl' i, ¬ Deep Q F.x (d * D)) ∧
      ∀ (Φ : MPot) (Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB), good Φ →
        ClearHyp rk d P Λ r₀ Φ D Q H Hact b lam ext G Fl →
        Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun _ => 1) ≤
          ∫⁻ i, Zw rk P (gOf Hact) b Φ ext Q lam (G' i) H (Fl' i) (fun _ => 1) ∂m
/-- item 2, (B19) -/
def Clear2 (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (D : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (G : Graph) (Fl : List Flag),
    ClearHyp rk d P Λ r₀ Φ D Q H Hact b lam ext { G with charge := fun _ => Λ } (Fl.map fun F => { F with rho := 1 }) →
    G.crossing Q = ∅ → (∀ e ∈ G.E, Deep Q (G.loc e).pt (3 * d * D)) → (∀ F ∈ Fl, Deep Q F.x (d * D)) →
    ZG P (gOf Hact) b Φ ext Q lam G (fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod) ≤
      er (Real.exp (Λ * (G.full Q).card - (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum)) *
        ZG P (gOf Hact) b Φ ext Q lam Graph.empty fun _ => 1
/-- admissible parameters of section V -/
def ClearPar (P₀ : Params) (d : ℝ) : Prop := ExpOk P₀ ∧ 0 < d ∧ d < 1 / 10 ∧ 8 / d ≤ P₀.K ∧ (∃ n, P₀.K = 2 ^ n) ∧
  b₀ ∣ P₀.B ∧ 0 < P₀.B ∧ 0 < P₀.h₀ ∧ 0 < P₀.C₀
/-- **Theorem B.10.** Order: `d, K` and the constant `C'` of (T); then `D_f`; then `Λ ≥ D_f⁴`; then `r₀ ≥ D_f`. The thresholds
do not see `μ, ν, p, ε₀, Φ, S, D`. MODEL: one potential at all sides; the tails of B.D5 are not split off. -/
def B_10 (rk : RankRule) : Prop := ∀ (P₀ : Params) (d C' Cμ : ℝ), ClearPar P₀ d → RankOk P₀.B rk →
  ∃ Df₀ : ℝ, ∀ Df, Df₀ ≤ Df → ∀ Λ, Df ^ 4 ≤ Λ → ∃ r₁ : ℝ, ∀ r₀, r₁ ≤ r₀ → Df ≤ r₀ →
    ∀ P, SameFix P₀ P → Stand Cμ P → ∀ S, 3 / 2 * Df ≤ S →
      let good : MPot → Prop := fun Φ => PotOkB P.ε₀ Φ ∧
        (∀ s, 3 / 2 * Df ≤ s → s ≤ S → AssertF rk d P Λ r₀ Φ s) ∧
        ∀ s, 3 / 2 * Df / P.K ≤ s → s ≤ 3 * Df → AssertT rk C' Df P Φ s
      ∀ D, 3 / 2 * Df / P.K ≤ D → D ≤ S → Clear1 rk d P Λ r₀ good D ∧ ∀ Φ, good Φ → Clear2 rk d P Λ r₀ Φ D

/-- **Corollary B.11**, for a record WITHOUT crossing edges (needed: (B19) is stated without loose edges; the text says only
"the hypotheses of Theorem B.10"). Expectation of `∏ (1 + (e^{r^{3/2}/2}-1) P(F_i))` = left side of (B23), the lists being
independent. Written with `Z` instead of a normalised law. -/
def B_11 (rk : RankRule) (d : ℝ) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (D : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtB) (Fl : List Flag),
    ClearHyp rk d P Λ r₀ Φ D Q H Hact b lam ext Graph.empty (Fl.map fun F => { F with rho := 1 }) →
    (∀ F ∈ Fl, Deep Q F.x (d * D)) →
    let Z := ZG P (gOf Hact) b Φ ext Q lam Graph.empty
    let pr := fun (F : Flag) fl => F.prob rk P H ⟨Q, lam, Graph.empty, fl, false⟩
    Z (fun fl => (Fl.map fun F => pr F fl).prod) ≤ er (Real.exp (-(Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum)) * Z (fun _ => 1) ∧
    Z (fun fl => (Fl.map fun F => 1 + er (Real.exp (1 / 2 * F.r ^ (3 / 2 : ℝ)) - 1) * pr F fl).prod) ≤
      (Fl.map fun F => 1 + er (Real.exp (-(1 / 2 * F.r ^ (3 / 2 : ℝ))))).prod * Z fun _ => 1

/-! ## Lemma B.12, Theorem B.13 (l. 857–921) -/

/-- union of the elementary cells of `Q` that do not touch `∂Q` (B a grain, `2^J ≥ 4`) -/
def coreBox (B : ℕ) (Q : Box) : Box :=
  let J := lastLevel B Q.s
  let p1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J
  let p2 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J
  { x1 := p1 1, x2 := p2 1, L1 := (p1 (2 ^ J - 1) - p1 1).toNat, L2 := (p2 (2 ^ J - 1) - p2 1).toNat
    t0 := tplane Q J 1, len := if 4 ≤ 2 ^ J then Q.len * (2 ^ J - 2) / 2 ^ J else 1, s := Q.s, ph := Q.ph
    hlen := by
      split
      · next h =>
        have := Q.hlen
        have h2 : (4 : ℝ) ≤ 2 ^ (lastLevel B Q.s) := by exact_mod_cast h
        exact div_pos (mul_pos this (by linarith)) (by positivity)
      · exact one_pos }
/-- the bracket of (B24) without its last term -/
def shellCost (P : Params) (s Ha : ℝ) : ℝ := s ^ (2 + 3 * P.σ) * (Ha + s ^ (4 * P.σ) + Real.log s) + s ^ (2 + P.σ)
/-- **Lemma B.12.** `Admitted` at a screened side is tests 1–4. Second claim: `w₁, w₂` are end words of the core, even on each
elementary tile of `Q`; the kernel of the core has no lateral move across its spatial faces, no caps, open potential. -/
def B_12 (rk : RankRule) : Prop := ∀ (P₀ : Params) (Cμ : ℝ), ExpOk P₀ → b₀ ∣ P₀.B → 0 < P₀.B → ∃ C C' s₀ : ℝ,
  ∀ P, SameFix P₀ P → Stand Cμ P → ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (Φ : MPot) (lam : Record) (ext : ExtB) (G : Graph),
    PotOkB P.ε₀ Φ → Q.IsCube → s₀ ≤ Q.s → H ≠ 0 → H ≤ er (Q.s ^ P.ξ₁) → Hact ≤ H → n3 b ≤ 1 →
    Wall rk Q lam G ext → Admitted P H Q lam →
    let z := logZ (Zo P (gOf Hact) b Φ ext Q lam fun _ => 1)
    ((-(C * (shellCost P Q.s Hact.toReal + (P.ε₀ + n3 b) * Q.s ^ 3)) : ℝ) : EReal) ≤ z ∧
    ((-(C' * Q.s ^ 3) : ℝ) : EReal) ≤ z ∧
    ∀ w₁ w₂ : Word, (∀ T ∈ tilesAt (lastLevel P.B Q.s), T.f = .tlo →
        parity (T.sites Q ∩ (coreBox P.B Q).sites) w₁ = 0 ∧ parity (T.sites Q ∩ (coreBox P.B Q).sites) w₂ = 0) →
      logZ (ZG P (gOf Hact) b Φ .open_ (coreBox P.B Q) ⟨w₁, w₂, []⟩ Graph.empty fun _ => 1) ≤
        z + ((C * (shellCost P Q.s Hact.toReal + Q.s ^ 2) : ℝ) : EReal)

/-- **Theorem B.13**, cube with an unrestricted wall or conditional exterior (torus not encoded). `r ≥ D/(2K²)`, (B25); all
placements lie in the domain at depth at least `16`. `Λ₀` is the constant `C₀` of the text. The last claim is (B17) with the exponent of (B17). -/
def B_13 (rk : RankRule) : Prop := ∀ (P₀ : Params) (Cμ : ℝ), ExpOk P₀ → 2 ≤ P₀.K → RankOk P₀.B rk → b₀ ∣ P₀.B → 0 < P₀.B →
  ∃ c Λ₀ D₀ : ℝ, 0 < c ∧ ∀ P, SameFix P₀ P → Stand Cμ P →
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (Φ : MPot) (lam : Record) (ext : ExtB) (G : Graph) (Fl : List Flag) (Λ r₀ : ℝ) (e : Flag),
    PotOkB P.ε₀ Φ → Q.IsCube → D₀ ≤ Q.s → H ≠ 0 → Q.s / (2 * P.K ^ 2) ≤ e.r → H ≤ er (e.r ^ P.ξ₁) → B9 P Q.s H Hact → n3 b ≤ 1 →
    WellFormed Q lam → GraphOk (fun v => v.In Q) G → ext.fits Q lam →
    (Unrestr 16 Q lam ∨ CapsMatch rk Q G lam) → Λ₀ ≤ Λ → 1 ≤ r₀ → (∀ i ∈ G.full Q, Λ - Q.s ^ (-P.δ) ≤ G.charge i) →
    FlagsOk P r₀ Q.s Q Fl → ∑' ph, e.law ph = 1 → Deep Q e.x (1.3 * e.r + 17) →
    let z := Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩)
    z ≤ er (Real.exp (-(c * Q.s ^ (3 + P.σ)))) ∧
    (CapsMatch rk Q G lam → Admitted P H Q lam →
      z ≤ er (Real.exp (-(1 / 2 * c * Q.s ^ (3 + P.σ)))) * (Zo P (gOf Hact) b Φ ext Q lam fun _ => 1) ∧
      z ≤ er (Real.exp (-(Q.s ^ (-P.δ) * TT P H Q.s))) * Zo P (gOf Hact) b Φ ext Q lam fun _ => 1)

/-! ## Lemma B.14 (l. 928) -/

/-- one ordinary move with both sites in `R` -/
def Step (R : Finset Site) (w w' : Word) : Prop := ∃ (x : Site) (h : Bool) (a b a' b' : Letter),
  (FreeEvent.move x h a b a' b').ok R ∧ runUnits (FreeEvent.move x h a b a' b').units w = some w'
inductive Steps (R : Finset Site) : ℕ → Word → Word → Prop
  | refl (n w) : Steps R n w w
  | step {n w w' w''} : Step R w w' → Steps R n w' w'' → Steps R (n + 1) w w''
/-- rectangle of `m₁ × m₂` squares of side 8, corner at the origin; reserved positions `(3,3)`, `(5,5)` in coordinates `1..8` -/
def rect8 (m₁ m₂ : ℕ) : Finset Site := Finset.Ico (0 : ℤ) (8 * m₁) ×ˢ Finset.Ico (0 : ℤ) (8 * m₂)
def reserved (x : Site) : Prop := (x.1 % 8 = 2 ∧ x.2 % 8 = 2) ∨ (x.1 % 8 = 4 ∧ x.2 % 8 = 4)
def sameSq (x y : Site) : Prop := x.1 / 8 = y.1 / 8 ∧ x.2 / 8 = y.2 / 8
def Stocked (R : Finset Site) (w : Word) : Prop := ∀ x ∈ R, reserved x → w x = .e
def swapAt (w : Word) (x y : Site) : Word := fun z => if z = x then w y else if z = y then w x else w z
def sdist (x y : Site) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs
def B_14 : Prop := ∃ C : ℕ, ∀ (m₁ m₂ : ℕ) (w : Word), Stocked (rect8 m₁ m₂) w →
  (∀ x ∈ rect8 m₁ m₂, ∀ y ∈ rect8 m₁ m₂, ¬ reserved x → ¬ reserved y → adjacent x y →
    Steps ((rect8 m₁ m₂).filter fun z => sameSq z x ∨ sameSq z y) C w (swapAt w x y)) ∧
  (∀ x ∈ rect8 m₁ m₂, ∀ y ∈ rect8 m₁ m₂, ¬ reserved x → ¬ reserved y →
    Steps (rect8 m₁ m₂) (C * (sdist x y + 1)) w (swapAt w x y)) ∧
  ∀ z ∈ rect8 m₁ m₂, ∀ y ∈ rect8 m₁ m₂, ¬ reserved y → ∀ a' : Letter,
    ∃ w₁ w₂ w₃ : Word, Steps (rect8 m₁ m₂) (C * (sdist y z + 1)) w w₁ ∧ Unit1.app ⟨z, w y, a'⟩ w₁ = some w₂ ∧
      Steps (rect8 m₁ m₂) 2 w₂ w₃ ∧ Stocked (rect8 m₁ m₂) w₃

end FH.B
