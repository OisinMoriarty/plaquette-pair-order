/-
FH.U_GStmt: the statements G.7-G.20 (FH.GR_Stmt) with the encoding faults of an earlier version repaired: `SPrAll` (D.4 for sides `≥ 1` only), graphs without
isolated nodes (`GraphOk`, `GraphOkT`, so also `LC`, `C25`, assertion F), `G_15` for `m ∈ ∂p_∞(μ)`.
No axioms, no `sorry`.
-/
import FH.GR_Stmt
import FH.U_Base
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
/-- REPAIRED: (A1) with no term of empty support (as `FH.BR.PotOkR`): `norm` says nothing on `Φ ∅`, and `∅` is inside every cube -/
structure PotOkM (ε₀ : ℝ) (Φ : MPot) : Prop extends FHG.PotOkM ε₀ Φ where
  empty : ∀ h mk, Φ ∅ h mk = 0
  /-- supports are connected (they are balls, C.7), as in `FH.B.PotOkB`; used for B.7(1) -/
  conn : ∀ X, ¬ FH.B.Conn X → ∀ h mk, Φ X h mk = 0
/-- every node, station or physical, has an edge (`FH.BR.isolated_marks`): `Φ` reads the marker of an isolated station and no charge pays for it -/
def NoIso (G : Graph) : Prop := ∀ v, ∃ e, (G.edge e).tl = v ∨ (G.edge e).hd = v
/-- R7: relation of a present end to the original one (Lemma B.3(1), `FH.B.EndOk`): an uncut end is the original point, a cap is based at the original integer or at the floor or ceiling of an original physical
time. `ends` says only "within `1+η/2`", which allows graphs that no sequence of cuts produces; for these the inner ends on one time face have several bases, Lemma B.3(3) and with it Lemma B.4 fail -/
def EndH (v : Node) (o : Site × ℝ) : Prop := match v with
  | .station _ j => o.2 = j
  | .phys _ u _ _ _ none => o.2 = u
  | .phys _ _ _ _ _ (some j) => j = ⌊o.2⌋ ∨ j = ⌈o.2⌉
def Hist (G : Graph) : Prop := ∀ e, EndH (G.node (G.edge e).tl) (G.edge e).tl₀ ∧ EndH (G.node (G.edge e).hd) (G.edge e).hd₀
/-- REPAIRED: graph of B.D3 in which every node has an edge -/
structure GraphOk (Q : Box) (G : Graph) : Prop extends FHG.GraphOk Q G where
  noiso : NoIso G
  base : FHGR.CapBase G
  hist : Hist G
/-- REPAIRED: the same on the torus -/
structure GraphOkT (d J : ℕ) (G : Graph) : Prop extends FHG.GraphOkT d J G where
  noiso : NoIso G
  base : FHGR.CapBase G
/-- (C25) for the graphs above -/
def C25 (rk : RankRule) (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : Fld) (Φ : MPot) (r₀ rm Ct ct : ℝ) (d J : ℕ) : Prop :=
  ∀ (G : Graph) (Fl : List Flag), GraphOkT d J G → FlagsOkT r₀ rm d J Fl →
    ZT P g y Φ d J G (fun h => (Fl.map fun F => F.probR P H (h.rec' rk)).prod) ≤
      er (Real.exp (Ct * G.E - ct * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum)) * Zper P g y Φ d J/-- REPAIRED: the exterior can occur: it fits, every inner history from `w_lo` to `w_hi` merges with it to a history without zero matrix element
(as `FH.Ext.ok` of FH.DR_Stmt; with `ExtFits` alone an impossible outer action switches the word off and `Φ` reads garbage in all of `Q`), and its
markers lie outside `Q` -/
def ExtOk : ExtM → Box → Record → Prop
  | .open_, _, _ => True
  | .cond h m, Q, lam => ExtFits Q lam h ∧ ExtV Q lam h ∧ ∀ p ∈ m, ¬ (p.1 ∈ Q.sites ∧ Q.t0 ≤ p.2 ∧ p.2 ≤ Q.t1)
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


/-- Theorem D.4 at all sides `≥ s₀`, for every potential with (A1) -/
def D4 {M : Model} (F : Fix3) (q : Par) (s₀ μ m : ℝ) : Prop := ∀ Φ, PotOkM q.ε₀ Φ → ∀ s, s₀ ≤ s → TermAt (prm M F q μ m) Φ F.X.C4 s

/-- item 3 of 0.8: which lists of constants fixed before `D_f` are admitted. The statements below are asked only for these (`Fix3.Ok` has the inequalities
used in Parts F, G; the text asks more, e.g. `ϱ ≥ max(134/b_*, K, …)` in C.0, `h_0, 𝖡` in (D1), `C_0 = C_0(K)`). Data, not a hypothesis. -/
class Item3 where
  good : Fix3 → Prop
  ok : ∀ F, good F → F.Ok
variable [Item3]
/-- `F` is an admitted list of constants -/
@[irreducible] def Adm3 (F : Fix3) : Prop := Item3.good F
section
variable {F : Fix3} (h : Adm3 F)
include h
theorem Adm3.ok : F.Ok := by unfold Adm3 at h; exact Item3.ok F h
def Adm3.x := (Adm3.ok h).x
def Adm3.θ := (Adm3.ok h).θ
def Adm3.cp := (Adm3.ok h).cp
def Adm3.g2 := (Adm3.ok h).g2
def Adm3.s := (Adm3.ok h).s
end
instance {F : Fix3} : CoeOut (Adm3 F) F.Ok := ⟨Adm3.ok⟩
/-- (F3), as `FH.AssertFv` of FR_Stmt -/
def AssertFv (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ExtOk ext Q lam → GraphOk Q G → CapBase G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.gdeep e.x (X.d * s) → (P.B : ℝ) ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam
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
/-- (LC_j) = (C12), (C13), at rate `g`, `y = 0`, potential `Φ^{[j],0,g}`. "Contains no crossing edge and no cap": the record has only
half-actions. All edges are full; the marks and flags have distance at least `s/6` from the faces; flags are not weighted. -/
def LC (μ m : ℝ) (j : ℕ) (g Ccl ccl Clow : ℝ) : Prop :=
  let P := prm M F q μ m
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Rj F q j ≤ Q.s → Q.s ≤ 2 * Rj F q j → Admitted P (Hof g) Q lam →
    (∀ a ∈ lam.acts, a.kind = .half) → ExtOk ext Q lam →
    (∀ (G : Graph) (Fl : List Flag), GraphOk Q G → (∀ e, Full Q G e) → (∀ v, Q.gdeep (pt (G.node v)) (Q.s / 6)) →
      FlagsOk P q.r₀ Q.s Q Fl → (∀ f ∈ Fl, Q.gdeep f.x (Q.s / 6)) →
      ZG P g 0 (M.pref F q μ j Fld.zero g) ext Q lam G (fun fl => (Fl.map fun f => f.prob rk P (Hof g) ⟨Q, lam, G, fl, false⟩).prod) ≤
        er (Real.exp (Ccl * G.E - ccl * (Fl.map fun f => f.r ^ (3 / 2 : ℝ)).sum)) *
          Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam) ∧
    er (Real.exp (-(Clow * Q.s ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam
/-- F, P, Lemma F.1, prefix at sides `[3D_f/2, S]` and Theorem D.4 at sides `≥ s₀`: the local inputs of G.7–G.10 -/
def Inp (s₀ μ m S : ℝ) : Prop := Loc M F q rk μ m S ∧ D4 F q (M := M) s₀ μ m
/-- Theorem G.8 (l. 2793), (G17). The text gives no threshold for `d`; `j < J(d)` forces `d` large in terms of `R₀`. -/
def G_8 : Prop := ∃ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t →
  ∀ μ m (d : ℕ) (g : ℝ), InI M F q d μ → (G11 F d g ∨ g = 0) → Inp rk M F q s₀ μ m (2 * Real.log (2 + d) ^ F.M) →
  ∀ j < Jd F q d, LC rk M F q μ m j g (q.Λ + 1) 1 Clow
/-- the local inputs of Theorem G.9 at `d` -/
def Hyp9 (s₀ CK μ m : ℝ) (d J : ℕ) : Prop := TorOk F d J ∧ InI M F q d μ ∧ Sub M q.ε μ m ∧
  Inp rk M F q s₀ μ m (CK * (d : ℝ) ^ (F.κs / F.ξ))
/-- Theorem G.9 (l. 2810). `C` microscopic (times `C_p`, the ratio of the periods). MODEL: the threshold `d₀` is put before `q`: it does
not depend on `D_f, Λ, r₀, ε₀, R₀, ε`. The text says only "`d` large"; Theorem G.14 needs this form (see report). -/
def G_9 : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0,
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
/-- Proposition F.19 (l. 3836) at one side `s` with constant `c`: `H = ∞`, `b = 0`, ratios `s/r ∈ [2K,2K²]`, depth `≥ s/8`,
every unrestricted wall, graph and flag family -/
def F19At (μ m c s : ℝ) : Prop := let P := prm M F q μ m
  ∀ (Q : Box) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag), Q.IsCube → Q.s = s → Unrestr Q lam →
    ExtOk ext Q lam → GraphOk Q G → CapBase G → (∀ i, q.Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P q.r₀ s Q Fl →
    ∑' ph, e.law ph = 1 → Q.gdeep e.x (s / 8) → (P.B : ℝ) ≤ e.r → 2 * P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    upper (Zw rk P 0 0 (Pref M F q μ s) ext Q lam G ⊤ Fl fun fl => e.prob rk P ⊤ ⟨Q, lam, G, fl, false⟩) (P.p * Q.vol - c * TT P ⊤ s)
/-- S-prior(`D`) at one slope (F.0): all sides in `[3D_f/2, (1-c_gap)D]`, Theorem D.4, and 0.5 without the bound with `L₁` -/
def SPr (t : Thr) (s₀ μ m D : ℝ) : Prop := q.Ok F t ∧ Inp rk M F q s₀ μ m ((1 - F.X.cgap) * D)
/-- Proposition F.19 (l. 3836). Order: the constants up to `R₀` fixed (`q` without `ε`), then `c, s₀`, then side, `ε`, slope. -/
def F_19 : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, ∃ c > 0, ∃ s1, ∀ s, s1 ≤ s → ∀ ε,
  ∀ μ m, InI M F { q with ε := ε } s μ → Sub M ε μ m → SPr rk M F { q with ε := ε } t s₀ μ m s →
    F19At rk M F { q with ε := ε } μ m c s
/-- conclusion of G.10 at `L` for all allowed `𝖩`: Corollary G.11, first sentence -/
def Top10 (μ m : ℝ) (L : ℕ) : Prop := ∀ J : ℕ, 2 * L ∣ J → 0 < J →
  C25 rk (prm M F q μ m) ⊤ 0 Fld.zero (Pref M F q μ L) q.r₀ (topR F q L) q.Λ 1 L J
/-- "`L₁` is chosen so that for every `ε` below the other bounds of 0.5, every slope of the window and every `R ≥ L₁` for which the
assertions hold at all sides `≤ R/2`, the conclusions of Theorem G.10 and Part H hold at `R`." The window is read as `I_R`.
The predicate reads the constants up to `R₀` only: `q.ε` is replaced and `L₁` occurs only in `L₁ ≤ R`. -/
def IsL1 (t : Thr) (h : HC) (s₀ : ℝ) (L₁ : ℝ) : Prop := ∀ ε, Par.Ok F t { q with ε := ε } → ∀ R : ℕ, Even R → L₁ ≤ R →
  (∀ μ m, InI M F q R μ → Sub M ε μ m → Inp rk M F { q with ε := ε } s₀ μ m (R / 2)) →
  (∀ μ m, InI M F q R μ → Sub M ε μ m → Top10 rk M F { q with ε := ε } μ m R) ∧
  ∀ β, (R : ℝ) ^ 2 ≤ β → β ≤ 2 * (R : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * R * k) → PartH M F { q with ε := ε } h R β
/-- and it is monotone: a larger `L₁` also works -/
theorem IsL1_mono {t : Thr} {h : HC} {s₀ L L' : ℝ} (hL : L ≤ L') (H : IsL1 rk M F q t h s₀ L) : IsL1 rk M F q t h s₀ L' :=
  fun ε he R hR hr => H ε he R hR (hL.trans hr)
/-- Part H (Theorems H.1–H.16, H.14, Lemma H.19, Corollary H.22(b)) as Part G uses it: microscopic constants, threshold on the constants
up to `R₀`, uniform in `ε` and the slope; hypothesis: Theorem G.10 at the circumference for all slopes of `I_R`, and the prefix. -/
def PartH_all : Prop := ∃ h : HC, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L0 : ℝ, ∀ ε, Par.Ok F t { q with ε := ε } →
  ∀ R : ℕ, L0 ≤ R → Even R → (∀ μ m, InI M F q R μ → Sub M ε μ m → Top10 rk M F { q with ε := ε } μ m R ∧
      PotOkM q.ε₀ (Pref M F { q with ε := ε } μ R)) →
  ∀ β, (R : ℝ) ^ 2 ≤ β → β ≤ 2 * (R : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * R * k) → PartH M F { q with ε := ε } h R β
/-- the standing data of G.12–G.14 for one torus -/
def Set14 (h : HC) (s₀ CK L₁ μ m : ℝ) (d J R : ℕ) : Prop :=
  4 ≤ d ∧ G7 F q L₁ ∧ Hyp9 rk M F q s₀ CK μ m d J ∧ AnchorHyp M F q h L₁ d R
/-- Lemma G.13 (l. 2904), (G26), (G27). Hypotheses of Theorem G.9 at `d` added (the proof uses G.9(b); the text does not say so). -/
def G_13 : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0,
  ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d → Hyp9 rk M F q s₀ CK μ m d J → ∀ e2, Eps2 M F q μ d J e2 →
  ∀ e hor b g s, UE e hor → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
    let P := fun b s => Pd M q μ m d J (fe e hor b s) g
    P 0 0 - C * e2 * b ^ 2 - (d : ℝ) ^ (-(n : ℝ)) ≤ P b 0 ∧
    P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C * s ^ 2 + C * e2 * (b ^ 2 + s ^ 2) + (d : ℝ) ^ (-(n : ℝ))
/-- Theorem G.14 (l. 2910). `c_per, C_per, ε₂^*` microscopic, before `θ`, the exponents and `a₀`. The threshold `d₀` for error `η` is chosen
after items 1–3 (`F`), `a₀`, `z = (z,ζ)`, before `D_f, Λ, r₀, ε₀, R₀, ε, L₁` and the slope. In (G29) the threshold depends on `C_y`. -/
def G_14 : Prop := ∀ h : HC, ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0, ∀ F : Fix3, Adm3 F → F.θ = θ →
  F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr,
  (∀ a0 > 0, ∀ z : Fin 3 → ℝ, ∀ et > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ a, (a = a0 * (d : ℝ) ^ (-F.γ) ∨ a = a0 * (d : ℝ) ^ (-F.γ')) →
      cper * sq3 z - et ≤ (a ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a * z i) - (prm M F q μ m).p) ∧
      (a ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a * z i) - (prm M F q μ m).p) ≤ Cper * sq3 z + et) ∧
  ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d ∧
      Pd M q μ m d J (Fld.of z) (wd F d) ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d
/-- the wall of G.8: prescribed words, prescribed half-actions (records without caps), open or conditional exterior -/
def WallOk (Q : Box) (lam : Record) (ext : ExtM) : Prop := Unrestr Q lam ∧ ExtOk ext Q lam
open Classical in
/-- Lemma G.15 (l. 2948). `C` of `q'` microscopic; `C_e` on `e, C_a`. No threshold for `D` is stated in the text; here `D ≥ D₀(e,C_a)` (a side
in `[(1-3e)D,(1-2e)D]` on the grid needs it). -/
def G_15 : Prop := ∃ Cq > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ e, 0 < e → e ≤ 1 / 20 → ∀ Ca, ∃ Ce > 0, ∃ D0, ∀ q : Par, q.Ok F t →
  ∀ μ m (Q : Box) (lam : Record) (ext : ExtM) (b : Fin 3 → ℝ) (z0 : ℝ), D0 ≤ Q.s → Q.IsCube → WallOk Q lam ext → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 →
  InI M F q Q.s μ → Sub M q.ε μ m → PotOkM q.ε₀ (Pref M F q μ Q.s) → er (Real.exp (-(Ca * Q.s ^ 3))) ≤ Zu M F q μ m Q.s z0 b ext Q lam (fun _ => 1) →
  ∃ Q', InnerOk Q Q' e ∧ Zu M F q μ m Q.s z0 b ext Q lam (fun _ => 1) ≤
    2 * Zu M F q μ m Q.s z0 b ext Q lam (fun fl => if EvE Q' Q.s Cq Ce fl then 1 else 0)
/-- Theorem G.16 (l. 2957), (G32). `d = l + 2k₀b₀` even, torus of side and period `d`, hypotheses of Theorem G.9 at `d`. -/
def G_16 : Prop := ∀ Cq > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e → e ≤ 1 / 20 →
  ∀ Ce > 0, ∃ Ce' > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d →
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce))
    (tvol d d * Pd M q μ m d d (Fld.of b) (wd F d) + Ce' * D ^ (2 + F.κs) * Real.log (2 * D)) ∧
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce)) (tvol d d * Pp M F q μ m d d b + Ce' * D ^ (2 + F.κs) * Real.log (2 * D) + 1)
/-- REPAIRED: Theorem D.4 at the slopes of `I_s` for `s ≥ 1` only (`I_s` fills `ℝ` as `s → 0`). S-prior(`D`) for every slope of the window (J1) **of each side** (F.0, ) -/
def SPrAll (t : Thr) (s₀ D : ℝ) : Prop := q.Ok F t ∧ (∀ s μ m, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D → InI M F q s μ → Sub M q.ε μ m →
  LocAt M F q rk μ m s) ∧ ∀ s μ m, 1 ≤ s → InI M F q s μ → Sub M q.ε μ m → D4 F q (M := M) s₀ μ m
/-- Theorem G.17 (l. 2974), (G34), (G35). `C_per` is the constant of G.14; `C_σ` depends on `σ` and the grading, `C` is microscopic. -/
def G_17 (h : HC) (Cper e2s : ℝ) : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0,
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
/-- sequences of G.9: S-prior(`R`), the slope in the window of `R`, and the hypotheses of Theorem G.14 at fixed fractions of `R` -/
structure SeqG (t : Thr) (h : HC) (e2s s₀ : ℝ) (c : ℕ → Mem) : Prop where
  top : Tendsto (fun n => (c n).R) atTop atTop
  pri : ∀ n, SPrAll rk M F (c n).q t s₀ (c n).R
  slope : ∀ n, InI M F (c n).q (c n).R (c n).μ ∧ Sub M (c n).q.ε (c n).μ (c n).m
  h14 : ∀ f, 0 < f → f < 1 → ∀ᶠ n in atTop, ∀ d J : ℕ, TorOk F d J → f * (c n).R ≤ d → (d : ℝ) ≤ (1 - F.X.cgap) * (c n).R →
    Hyp14 M F (c n).q h e2s (c n).L₁ (c n).μ d J
/-- Lemma G.18 (l. 2993). `C₃` depends on `F` (it is the constant of (F7)). -/
def G_18 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∀ c, SeqG rk M F t h e2s s₀ c →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
    (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ ∀ z, qq z ≤ C3 * sq3 z
/-- Lemma G.19 (l. 2999): tori of side and period `d_n`, `d_n/R_n → κ ∈ (0,1)` -/
def G_19 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ c, SeqG rk M F t h e2s s₀ c → ∀ qj qq, QLim M F c qj qq →
  ∀ (d : ℕ → ℕ) κ, 0 < κ → κ < 1 → (∀ n, Even (d n)) → Tendsto (fun n => (d n : ℝ) / (c n).R) atTop (𝓝 κ) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop,
    Pp M F (c n).q (c n).μ (c n).m (d n) (d n) (fun i => (c n).a F * z i) ≤ ((c n).P F M).p + (c n).a F ^ 2 * (qq z + et)
/-- Theorem G.20 (l. 3003), (G37). Boxes with sides `ρ_i R` up to `O(b₀)`, `ρ_i ∈ (0,1]` fixed; walls of G.8, uniform. -/
def G_20 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ c, SeqG rk M F t h e2s s₀ c → ∀ qj qq, QLim M F c qj qq →
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c n).R| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c n).R| ≤ b₀ → |S.len - ρ 2 * (c n).R| ≤ b₀ → S.len ≤ (c n).R →
    (S.L1 : ℝ) ≤ (c n).R → (S.L2 : ℝ) ≤ (c n).R → WallOk S lam ext → 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) →
      upper (Zu M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) ext S lam fun _ => 1)
        (((c n).P F M).p * S.vol + (c n).a F ^ 2 * S.vol * (qq z + et))

end FHGR.U
#print axioms FHGR.U.IsL1_mono
