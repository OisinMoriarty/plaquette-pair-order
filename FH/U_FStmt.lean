/-
FH.U_FStmt: Part F with the encoding faults of an earlier version repaired. S-prior is the one the induction supplies (loss 1/100 at every prior side, no old
assertion F); graphs without isolated nodes; exteriors that can occur, with markers outside the cube; D.17 for near-cubes with constant `≤ k_max`; one
density for D.17, D.19 and G.20. `F_19fix`, `F_17av`, … are the texts of FH.FR_Stmt2 for these notions.
No axioms, no `sorry`.
-/
import FH.T_Tail
import FH.U_Base
import FH.DR_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U
open FH
/-- REPAIRED (as `FHGR.U.PotOkM`): no term of empty support, connected supports -/
structure PotOkM (ε₀ : ℝ) (Φ : MPot) : Prop extends FH.PotOkM ε₀ Φ where
  empty : ∀ h mk, Φ ∅ h mk = 0
  conn : ∀ X, ¬ FH.B.Conn X → ∀ h mk, Φ X h mk = 0
/-- every node has an edge -/
def NoIso (G : Graph) : Prop := ∀ v, ∃ e, (G.edge e).tl = v ∨ (G.edge e).hd = v
/-- R7: relation of a present end to the original one (Lemma B.3(1), `FH.B.EndOk`): an uncut end is the original point, a cap is based at the original integer or at the floor or ceiling of an original physical
time. `ends` says only "within `1+η/2`", which allows graphs that no sequence of cuts produces; for these the inner ends on one time face have several bases, Lemma B.3(3) and with it Lemma B.4 fail -/
def EndH (v : Node) (o : Site × ℝ) : Prop := match v with
  | .station _ j => o.2 = j
  | .phys _ u _ _ _ none => o.2 = u
  | .phys _ _ _ _ _ (some j) => j = ⌊o.2⌋ ∨ j = ⌈o.2⌉
def Hist (G : Graph) : Prop := ∀ e, EndH (G.node (G.edge e).tl) (G.edge e).tl₀ ∧ EndH (G.node (G.edge e).hd) (G.edge e).hd₀
/-- REPAIRED: graph of B.D3 in which every node has an edge -/
structure GraphOk (Q : Box) (G : Graph) : Prop extends FH.GraphOk Q G where
  noiso : NoIso G
  base : CapBase G
  hist : Hist G
/-- REPAIRED: the exterior can occur and its markers lie outside `Q` (as `FHGR.U.ExtOk`) -/
def ExtOk : ExtM → Box → Record → Prop
  | .open_, _, _ => True
  | .cond h m, Q, lam => ExtFits Q lam h ∧ ExtV Q lam h ∧ ∀ p ∈ m, ¬ (p.1 ∈ Q.sites ∧ Q.t0 ≤ p.2 ∧ p.2 ≤ Q.t1)
/-- loss `1/100` of B.D5 (l. 566) -/
def τc : ℝ → ℝ := fun _ => 1 / 100
/-- assertion P at side `s` (F4). Unrestricted wall without caps, or conditional exterior; `Q` may
start at any time. -/
def AssertP (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag),
    Q.IsCube → Q.s = s → er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → B10 P s H b → Unrestr Q lam →
    ExtOk ext Q lam → GraphOk Q G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P r₀ s Q Fl →
    upper (Zw rk P (gOf Hact) b Φ ext Q lam G H Fl fun _ => 1)
      (P.p * Q.vol + X.C₁ * n3 b ^ 2 * Q.vol + X.C₂ * s ^ (2 + P.σ))

/-- (F5) at side `s` with constant `C` (a prior-side form of Lemma F.1) -/
def LowerAt (P : Params) (Φ : MPot) (C s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = s →
    er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → Adm P H Q lam → ExtOk ext Q lam →
    ((P.p * Q.vol - C * TT P H s : ℝ) : EReal) ≤
      logZ (Zo P (gOf Hact) 0 Φ ext Q lam) + (Hm Hact (netCount Q lam) : EReal)

/-- (D6), Theorem D.4 at side `s` -/
def TermAt (P : Params) (Φ : MPot) (C s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = s → H ≠ 0 →
    B9 P s H Hact → B10 P s H b → Adm P H Q lam → ExtOk ext Q lam →
    ((-(C * s ^ (3 + 7 * P.σ)) : ℝ) : EReal) ≤
      logZ (Zo P (gOf Hact) b Φ ext Q lam) + (Hm Hact (netCount Q lam) : EReal)

/-- (F3) with exponent `s^{-δ}T_s - 2τ` -/
def AssertFt (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (τ s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ExtOk ext Q lam → GraphOk Q G → CapBase G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (X.d * s) → (P.B : ℝ) ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s) + 2 * τ)) * Zo P (gOf Hact) b Φ ext Q lam
/-- (F4) plus `τ` -/
def AssertPt (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (τ s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag),
    Q.IsCube → Q.s = s → er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → B10 P s H b → Unrestr Q lam →
    ExtOk ext Q lam → GraphOk Q G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P r₀ s Q Fl →
    upper (Zw rk P (gOf Hact) b Φ ext Q lam G H Fl fun _ => 1)
      (P.p * Q.vol + X.C₁ * n3 b ^ 2 * Q.vol + X.C₂ * s ^ (2 + P.σ) + τ)
/-- (F5) minus `τ` -/
def LowerAtt (P : Params) (Φ : MPot) (τ s C : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = s →
    er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → Adm P H Q lam → ExtOk ext Q lam →
    ((P.p * Q.vol - C * TT P H s - τ : ℝ) : EReal) ≤ logZ (Zo P (gOf Hact) 0 Φ ext Q lam) + (Hm Hact (netCount Q lam) : EReal)
/-- S-prior(D) as the induction supplies it: the assertions of each side hold for the prefix of that side; read with the prefix of `D` they have the loss
`τ = 1/100` of B.D5. No old assertion F. -/
structure SPrior (rk : RankRule) (X : Fixd) (c : Case) : Prop where
  same : SameP X.P₀ c.P
  std : |c.P.μ| ≤ X.Cst * c.P.ε₀ ∧ |c.P.ν - 1| ^ 2 ≤ X.Cst * c.P.ε₀ ∧ |c.P.p - X.pst| ≤ X.Cst * c.P.ε₀
  par : 1 ≤ c.Df ∧ c.Df ^ 4 ≤ c.Λ ∧ Real.exp (2 * c.Λ ^ 2) ≤ c.r₀ ∧ 0 ≤ c.P.ε₀ ∧
    c.P.ε₀ ≤ Real.exp (-(4 * c.Λ ^ 2)) ∧ c.P.ε₀ * c.Df ≤ 1
  c11 : PotOkM c.P.ε₀ c.Φ
  F : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertFt rk X c.P c.Λ c.r₀ c.Φ (τc s) s
  P : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertPt rk X c.P c.Λ c.r₀ c.Φ (τc s) s
  L : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → LowerAtt c.P c.Φ (τc s) s X.Cadm
  d4 : ∀ s, 3 / 2 * c.Df / c.P.K ≤ s → s ≤ (1 - X.cgap) * c.D → TermAt c.P c.Φ X.C4 s

/-- A sequence `D → ∞` with S-prior, rates (B9), `H ≠ 0`. "For large D" and `o(·)` mean along such a sequence. -/
structure Sq (rk : RankRule) (X : Fixd) (c : ℕ → Case) : Prop where
  top : Tendsto (fun n => (c n).D) atTop atTop
  pri : ∀ n, SPrior rk X (c n)
  rate : ∀ n, B9 (c n).P (c n).D (c n).H (c n).Hact
  pos : ∀ n, (c n).H ≠ 0
/-- `FH.Wit.Ok` for graphs without isolated nodes and exteriors that can occur -/
structure WitOk (rk : RankRule) (w : Wit) (c : Case) (Cb : ℝ) : Prop where
  cube : w.Q.IsCube ∧ w.Q.s = c.D
  fld : n3 w.b ≤ Cb * c.a
  graph : GraphOk w.Q w.G
  ch : ∀ i, c.Λ - c.D ^ (-c.P.δ) ≤ (w.G.edge i).charge
  flags : FlagsOk c.P c.r₀ c.D w.Q w.Fl
  ext : ExtOk w.ext w.Q w.wall
  ev1 : ∀ fl, w.ev fl ≤ 1
  wall : if w.adm then Admitted c.P c.H w.Q w.wall ∧ w.wall.caps.Perm (capsOf rk w.Q w.G)
    else Unrestr w.Q w.wall
  big : ((c.P.p * w.Q.vol - w.B : ℝ) : EReal) ≤ logZ (w.mass rk c fun _ => 1) +
    (if w.adm then (Hm c.Hact w.m : EReal) else 0)

variable (rk : RankRule) (X : Fixd)
/-- (F5) for the prices of the case `c`, all admitted walls, all exteriors, `b = 0`, loss `C·T`. -/
def LowerCase (c : Case) (C : ℝ) : Prop := ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = c.D →
  Adm c.P c.H Q lam → ExtOk ext Q lam →
  ((c.P.p * Q.vol - C * c.T : ℝ) : EReal) ≤ logZ (Zo c.P c.g 0 c.Φ ext Q lam) + (Hm c.Hact (netCount Q lam) : EReal)
/-- Theorem D.17 (l. 3431), local form: near-cube of side `D` (perturbation at most `k₀`), `H = ∞`, class `𝒜(A₅)`, fluxes
converging to `ℓ` with total `0`. Any exterior. -/
def Need_D_17 (kmax : ℝ) (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (A₅ Csep k₀ : ℝ) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  k₀ ≤ kmax → (∀ n, (Q n).IsNearCube k₀ ∧ (Q n).s = (c n).D ∧ ClassA (c n).P A₅ Csep (Q n) (w n) ∧ CapsNear (Q n) (w n) ∧ ExtOk (ext n) (Q n) (w n)) →
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) Q w l → l.Add → l.E14 (c 0).P.σ A₅ → l.tot = 0 →
  ∀ y : ℝ, Cost q ⊤ l < er y → ∀ᶠ n in atTop, lower ((c n).P.p * (Q n).vol - y * TT (c n).P ⊤ (c n).D) (Zo (c n).P 0 0 (c n).Φ (ext n) (Q n) (w n))
/-- Theorem D.19 (l. 3481), local form -/
def Need_D_19 (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (ℓ : ℝ≥0∞) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  ℓ ≠ 0 → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) →
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    ExtOk (ext n) (Q n) (w n)) → FluxLim c Q w l → l.Add → l.E14 (c 0).P.σ 1 →
  ∀ y : ℝ, Cost q ℓ l < er y → ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)
/-- Lemma D.20 (l. 3509), local form; no density, no limit of fluxes -/
def Need_D_20 (c : ℕ → Case) : Prop := Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM),
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    ExtOk (ext n) (Q n) (w n)) →
  ∀ y > 0, ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)
/-- "Theorems D.17, D.19, D.20 at `D`": along a subsequence of every subsequence a density exists for which the three statements hold on all further
subsequences, at all prices (B9). -/
def AtDs (kmax cq Cq : ℝ) (c : ℕ → Case) : Prop := ∀ φ : ℕ → ℕ, StrictMono φ → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, QOk q cq Cq ∧
  ∀ s' : ℕ → ℕ, StrictMono s' → ∀ c' : ℕ → Case, (∀ n, ∃ H Ha, c' n = { c (φ (s (s' n))) with H := H, Hact := Ha } ∧ H ≠ 0 ∧ B9 (c' n).P (c' n).D H Ha) →
    Need_D_17 kmax c' q ∧ Need_D_19 c' q ∧ Need_D_20 c'
/-- conclusion (G37) of Theorem G.20 along `c` for the density `q`: boxes with fixed ratios (`Need_G_20` was uniform in the ratios) -/
def GAt (X : Fixd) (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c n).D| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c n).D| ≤ b₀ → |S.len - ρ 2 * (c n).D| ≤ b₀ → S.len ≤ (c n).D →
    (S.L1 : ℝ) ≤ (c n).D → (S.L2 : ℝ) ≤ (c n).D → Unrestr S lam → ExtOk ext S lam → 0 ≤ z0 → z0 ≤ Real.exp (-((c n).D ^ X.κ₁)) →
      upper (Zo (c n).P z0 (fun i => (c n).D ^ (-X.P₀.γ) * z i) (c n).Φ ext S lam)
        ((c n).P.p * S.vol + ((c n).D ^ (-X.P₀.γ)) ^ 2 * S.vol * (q z + et))
/-- the same with (G37) for the same density: what Theorem F.22 uses -/
def AtDG (X : Fixd) (kmax cq Cq : ℝ) (c : ℕ → Case) : Prop := ∀ φ : ℕ → ℕ, StrictMono φ → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, QOk q cq Cq ∧ GAt X (c ∘ φ ∘ s) q ∧
  ∀ s' : ℕ → ℕ, StrictMono s' → ∀ c' : ℕ → Case, (∀ n, ∃ H Ha, c' n = { c (φ (s (s' n))) with H := H, Hact := Ha } ∧ H ≠ 0 ∧ B9 (c' n).P (c' n).D H Ha) →
    Need_D_17 kmax c' q ∧ Need_D_19 c' q ∧ Need_D_20 c'
theorem AtDG.toDs {X : Fixd} {kmax cq Cq : ℝ} {c : ℕ → Case} (h : AtDG X kmax cq Cq c) : AtDs kmax cq Cq c := fun φ hφ => by
  obtain ⟨s, a, q, b, -, d⟩ := h φ hφ; exact ⟨s, a, q, b, d⟩
/-- Lemma F.1 (l. 3576), first claim, with its constant: `C = K₁N²/c_q + 1` is chosen before the side, before `C_adm` and before `d, K, C₀` -/
def F_1a (kmax cq Cq C : ℝ) : Prop := ∀ c, Sq rk X c → LargeH c → AtDs kmax cq Cq c → ∀ᶠ n in atTop, LowerCase (c n) C
/-- F.1, second claim: `λ_D → 0` gives loss `o(T)`; third: in the band `H_act|m| = o(T)`. -/
def F_1b (kmax cq Cq : ℝ) : Prop := ∀ c, Sq rk X c → LargeH c → AtDs kmax cq Cq c → Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ e > 0,
  ∀ᶠ n in atTop, LowerCase (c n) e
/-- (F3) with the extra test of B.D8: trial sides at least `𝖡`, no condition `r₀ ≤ r`. -/
def AssertFv (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ExtOk ext Q lam → GraphOk Q G → CapBase G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (X.d * s) → (P.B : ℝ) ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam
/-- S-prior(D) of v19: `F_Defs.SPrior`, assertion F for all extra tests, and `D_f` above a threshold (in the statements the threshold
never depends on `c_ρ, ℓ`, since `D_f` is fixed before the sequence). -/
structure SPriorv (rk : RankRule) (X : Fixd) (Df0 : ℝ) (c : Case) : Prop where
  old : SPrior rk X c
  F : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertFt rk X c.P c.Λ c.r₀ c.Φ (τc s) s
  df : Df0 ≤ c.Df
structure Sqv (rk : RankRule) (X : Fixd) (Df0 : ℝ) (c : ℕ → Case) : Prop where
  old : Sq rk X c
  pri : ∀ n, SPriorv rk X Df0 (c n)
/-- Lemma F.6 (l. 3641), S-prior with a threshold for `D_f` (0.8). -/
def F_6 : Prop := ∃ Df0, ∀ ℓ, ∃ C > 0, ∀ c, Sqv rk X Df0 c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) →
  ∀ᶠ n in atTop, ∀ Q lam ext b, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → ExtOk ext Q lam →
    B10 (c n).P (c n).D (c n).H b →
    logZ (Zo (c n).P (c n).g 0 (c n).Φ ext Q lam) - ((C * (c n).D ^ (-(c n).P.δ / 2) * (c n).T : ℝ) : EReal) ≤
      logZ (Zo (c n).P (c n).g b (c n).Φ ext Q lam)
/-- Sequence of witnesses with `A ≤ C_A T`. -/
structure WSqv (rk : RankRule) (X : Fixd) (Df0 Cb CA cρ : ℝ) (ℓ : ℝ≥0∞) (md : Mode) (c : ℕ → Case) (w : ℕ → Wit) (gg : ℕ → ℝ) : Prop where
  sq : Sqv rk X Df0 c
  rng : LargeH c
  ok : ∀ n, WitOk rk (w n) (c n) Cb
  capb : ∀ n, CapBase (w n).G
  evm : ∀ n k (ev : Fin k → FreeEvent), Measurable fun ts : Fin k → ℝ => (w n).ev ⟨k, ts, ev⟩
  lim : Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ)
  gauge : md.Ok cρ ℓ c w gg
  small : ∀ n, (w n).A (c n) (gg n) ≤ CA * (c n).T
/-- Proposition F.12: absolute constant except in mode `pos`; `Â = A` at `H = ∞`. -/
def F_12v : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Cabs > 0, ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ, ∃ Cl > 0, ∀ md c w gg,
  WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ᶠ n in atTop, ∀ (r : RCand) (j : ℕ), r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    j ≤ lastLevel (c n).P.B r.u → let C := if md = .pos then Cl else Cabs
    F19 rk (c n) (w n) C (Ahat X (c n) (w n) (gg n)) r j ∧ ((c n).H = ⊤ → F19 rk (c n) (w n) C ((w n).A (c n) (gg n)) r j)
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
open Classical in
/-- Lemma F.18 -/
def F_18v : Prop := ∀ (Cb CA : ℝ), ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ e : ℕ → Flag,
  (∀ n, ExtraOkv (c n) (w n).Q (X.d * (c n).D) (e n)) → (∀ n fl, (w n).ev fl = (e n).prob rk (c n).P (c n).H ((w n).h fl)) →
  ∀ η' > 0, ∀ᶠ n in atTop, (w n).E rk (c n) (fun fl =>
    if 1 / 2 ≤ (e n).padm rk (c n).P (c n).H ((w n).h fl) then 1 else 0) ≤ er η'
/-- (F29) at one case -/
def F29at (c : Case) (c₁ : ℝ) : Prop :=
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag), Q.IsCube → Q.s = c.D →
    Unrestr Q lam → ExtOk ext Q lam → GraphOk Q G → CapBase G → (∀ i, c.Λ - c.D ^ (-c.P.δ) ≤ (G.edge i).charge) →
    FlagsOk c.P c.r₀ c.D Q Fl → ExtraOkv c Q (c.D / 8) e → 2 * c.P.K * e.r ≤ c.D →
    upper (Zw rk c.P 0 0 c.Φ ext Q lam G ⊤ Fl fun fl => e.prob rk c.P ⊤ ⟨Q, lam, G, fl, false⟩) (c.P.p * Q.vol - c₁ * c.T)
/-- Proposition F.19 along sequences: what the proof gives, `c₁` uniform in `D_f, Λ, r₀, ε₀`. -/
def F_19v : Prop := ∃ c₁ > 0, ∃ Df0, ∀ c, Sqv rk X Df0 c → (∀ n, (c n).H = ⊤) → ∀ᶠ n in atTop, F29at rk (c n) c₁
/-- Proposition F.19 as printed: "Fix the constants up to `R₀`. There are `c > 0` and `s₀` …": `c, s₀` may depend on `D_f, Λ, r₀, ε₀`. Follows from
`F_19v` (`FR_Cite.F_19fix_of_seq`). -/
def F_19fix : Prop := ∃ Df0, ∀ Df Λ r₀ ε₀, Df0 ≤ Df → ∃ c₁ > 0, ∃ s₀, ∀ c : Case, c.Df = Df → c.Λ = Λ → c.r₀ = r₀ → c.P.ε₀ = ε₀ → c.H = ⊤ → c.Hact = ⊤ →
  SPriorv rk X Df0 c → s₀ ≤ c.D → F29at rk c c₁
def F_1c : Prop := ∀ c, Sq rk X c → LargeH c → (∀ n, Screened (c n).P (c n).H (c n).D) → ∀ e > 0,
  ∀ᶠ n in atTop, ∀ Q lam, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam →
    Hm (c n).Hact (netCount Q lam) ≤ er (e * (c n).T)

theorem extV_iff {Q : Box} {lam : Record} {h : History} : ExtV Q lam h ↔ ExtValid Q lam h := Iff.rfl

end FH.U
#print axioms FH.U.extV_iff
