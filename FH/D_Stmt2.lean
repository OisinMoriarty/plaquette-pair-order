/-
FH.D_Stmt2: statements D.7, D.8, D.8′, Operation A (D12), D.15, and the inputs (GP), (D2) of the working text.md as Props.
Same conventions as FH.D_Stmt1.
NOT ENCODED: D.9, D.10, D.11, D.12, D.13, Operation B (D13): they are about laws on the torus, cut boxes at random
placements and the records produced there (Part F objects F.8-F.17 for torus laws); the second sentence of D.16(ii).
-/
import FH.D_Stmt1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette)

/-- **Lemma D.7 (elementary cell and coarse lower)**, line 3179. `h_*, 𝖡₀` first, then every grain `𝖡 ≥ 𝖡₀`, then
`C_𝖡`. The record ranges over all crossing times in the slots. Item 1 is for nominal sides in `[𝖡, 2𝖡]` as in the text
(at side exactly `2𝖡` the last level is 1, so the box is not elementary in the sense of B.D1). Only the standing
conventions `StateOk` are assumed, no S-prior. -/
def D_7 : Prop := ∃ hs > 0, ∃ B₀ : ℕ, ∀ (P₀ : Params) (c : DConst) (Pal : Palette),
  B₀ ≤ P₀.B → c.hstar ≤ hs → Pal.Fits P₀.B → ∃ CB : ℝ, ∀ (S : State), StateOk P₀ c S →
  ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near c Q → ext.fits Q lam →
    Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → (S.P.B : ℝ) ≤ Q.s →
    (Q.s ≤ 2 * S.P.B → J ≤ 2 * c.hstar → lower (-CB) (Zfree S 0 ext Q lam)) ∧
    (J ≤ c.hstar → lower (-CB * Q.s ^ 3) (Zfree S 0 ext Q lam))

/-! ## Raw faces -/

/-- wall data of a node or of the box `W` of D.8: raw faces `I`, standard faces with anchors `v`. -/
structure RawBox (Pal : Palette) (P : Params) (h : ℝ) (Q : Box) (lam : Record) (I : Finset Face)
    (v : Face → ℝ) : Prop where
  wf : WellFormed Q lam
  std : ∀ f ∉ I, RegFace Pal P Q lam f (v f)
  net : netCount Q lam = 0
  par : netParity Q lam = 0
  opp : ¬ (.x1lo ∈ I ∧ .x1hi ∈ I) ∧ ¬ (.x2lo ∈ I ∧ .x2hi ∈ I) ∧ ¬ (.tlo ∈ I ∧ .thi ∈ I)
  root : ∀ T ∈ tilesAt 0, T.f ∈ I → ¬ Bad P h Q lam T

def Face.opp : Face → Face
  | .x1lo => .x1hi | .x1hi => .x1lo | .x2lo => .x2hi | .x2hi => .x2lo | .tlo => .thi | .thi => .tlo

/-- A decomposition as in D.8: `m` new crossing times with slots `[lo i, hi i]`, regular boxes `U` with records that
depend on the new times, terminal boxes `T`. -/
structure RawDec where
  m : ℕ
  lo : Fin m → ℝ
  hi : Fin m → ℝ
  nU : ℕ
  U : Fin nU → Box
  recU : Fin nU → (Fin m → ℝ) → Record
  vU : Fin nU → Face → ℝ
  nT : ℕ
  T : Fin nT → Box
  recT : Fin nT → (Fin m → ℝ) → Record
  rawT : Fin nT → Finset Face

def RawDec.slots (R : RawDec) : Set (Fin R.m → ℝ) := {t | ∀ i, t i ∈ Set.Icc (R.lo i) (R.hi i)}

/-- conclusions (a), (b), (c) of D.8 and the combinatorial part of the decomposition -/
structure RawDecOk (Pal : Palette) (P : Params) (c : DConst) (h rs C Cρ : ℝ) (W : Box) (lamW : Record)
    (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 : ℝ) (R : RawDec) : Prop where
  slot : ∀ i, R.lo i < R.hi i
  volume : (∑ i, (R.U i).vol) + ∑ i, (R.T i).vol = W.vol
  reg : ∀ i, Near c (R.U i) ∧ (P.B : ℝ) ≤ (R.U i).s ∧ (R.U i).s ≤ W.s ∧
    ∀ t ∈ R.slots, Regular Pal P (R.U i) (R.recU i t) (R.vU i)
  termNear : ∀ i, Near c (R.T i) ∧ (P.B : ℝ) ≤ (R.T i).s ∧ (R.T i).s ≤ W.s
  a : ∀ i f, |R.vU i f| ≤ c.Cra * (Ha + h + ((P.B : ℝ) ^ 2)⁻¹)
  /-- the visited good raw tiles -/
  b : ∃ vis ⊆ (allTiles P.B W), (∀ T ∈ vis, T.f ∈ I ∧ ¬ Bad P h W lamW T) ∧
    ∃ J : Fin R.nU → ℝ, (∀ i f, |R.vU i f| ≤ J i) ∧
      ∑ i, J i ^ 2 * (R.U i).s ^ 3 ≤ C * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 +
        ∑ T ∈ vis, flux P W lamW T ^ 2 / T.width W)
  b2 : ∑ i, (R.U i).s ^ (2 + 20 * P.σ) ≤ Cρ * W.s ^ (2 + 20 * P.σ)
  c1 : ∃ bad : Fin R.nT → Tile, (∀ i, rs < (R.T i).s → bad i ∈ allTiles P.B W ∧ (bad i).f ∈ I ∧
      Bad P h W lamW (bad i) ∧ (bad i).width W = (R.T i).s / 2) ∧
    ∀ i j, rs < (R.T i).s → rs < (R.T j).s → bad i = bad j → i = j
  c2 : ((Finset.univ.filter fun i => (R.T i).s ≤ rs).card : ℝ) ≤ C * (W.s / rs) ^ 2
  c3 : ∀ i, ((R.rawT i).filter fun f => f.temporal = true).card ≤ 1 ∧
    ((R.rawT i).filter fun f => f.temporal = false).card ≤ 2 ∧ R.rawT i ⊆ I

/-- conclusion (d) of D.8: "given the crossing times on all new faces" means: any lower bound for the sum that holds
for all times in the slots passes to `W`. (Read for a single choice of times (d) would be false.) -/
def GlueD (S : State) (CB C : ℝ) (W : Box) (lamW : Record) (ext : Ext) (R : RawDec) : Prop :=
  ∀ (x : Fin R.nU → ℝ) (y : Fin R.nT → ℝ),
    (∀ t ∈ R.slots, (∀ i, ∀ e : Ext, e.fits (R.U i) (R.recU i t) → lower (x i) (Zfree S 0 e (R.U i) (R.recU i t))) ∧
      (∀ i, ∀ e : Ext, e.fits (R.T i) (R.recT i t) → lower (y i) (Zfree S 0 e (R.T i) (R.recT i t)))) →
    lower (∑ i, x i + ∑ i, y i - (CB + C * S.P.ε₀) * W.s ^ 2 * Real.log W.s) (Zfree S 0 ext W lamW)

/-- **Lemma D.8 (raw-face recursion)**, line 3194. `h` is the tolerance of "good": `h₀`, or `2h₀` as Theorem D.17 needs
(sentence after (D1)). `r_* ≥ 2𝖡`. Deviations: `1 ≤ |I|`, no two opposite, so `|I| ≤ 3`. HYPOTHESIS ADDED: `Ha ≤ cH`
with a constant `cH > 0`; the text puts no bound on `H_a`, but a standard port has at most as many exchanges as the
palette has room for. `c.Cra` is the absolute constant `C_ra`: the statement is about a `c` in which it is large enough. The generic constant `C` depends on the grain only, `C_ρ` on `ρ` also. -/
def D_8 : Prop := ∃ cH > 0, ∃ C Cρ : ℝ, ∀ rs : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB : ℝ, ∀ (S : State), StateOk P₀ c S →
  ∀ (h : ℝ) (W : Box) (lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → Near c W → (S.P.B : ℝ) ≤ W.s → ext.fits W lamW → I.Nonempty →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P c h rs C Cρ W lamW I v Ha T0 N0 R ∧ GlueD S CB C W lamW ext R

/-- the raw faces of `W` are parts of the faces of the root box `Q` with record `lam`: every raw tile of `W` is a tile
of `Q` with the same region, width, actions and word. R4: sites and words are compared on TEMPORAL tiles only, where the coordinates of the region are `(x₁,x₂)`; on a lateral tile they are
`(x₂,t)` or `(x₁,t)`, and `Tile.sites` has no meaning. On the bottom only the lower word is compared, on the top only the upper word: the other word of the cell is data of another face. -/
def RawFrom (B : ℕ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) : Prop :=
  ∀ T ∈ allTiles B W, T.f ∈ I → ∃ T' ∈ allTiles B Q, T'.f = T.f ∧ T'.region Q = T.region W ∧
    T'.width Q = T.width W ∧ onTile Q lam T' = onTile W lamW T ∧ (T.f.temporal = true → T'.sites Q = T.sites W) ∧
    ∀ x ∈ T.sites W, (T.f = .tlo → lam.wlo x = lamW.wlo x) ∧ (T.f = .thi → lam.whi x = lamW.whi x)

open Classical in
/-- hypotheses of D.8′ on the root record: tests 2, 3, 4, 7 with exponent `ζ₀`, allowance `EL`, `Ttest`; `mult`
multiplies the allowances of tests 2, 4 (1 in the statement, 2 in the class of D.17). -/
def RootTests (P : Params) (mult C ζ₀ EL Ttest : ℝ) (Q : Box) (lam : Record) : Prop :=
  test2 P ⟨mult, 0, 0, 0⟩ Q lam ∧ test3 P Q lam ∧
  ((gaps lam.clock).map fun g => logp (qAp P Q.s / g)).sum ≤ mult * Q.s ^ P.σ * Ttest / Q.s ∧
  ∑ T ∈ (allTiles P.B Q).filter (fun T => T.width Q ≤ 3 * Q.s ^ ζ₀),
    T.width Q * max 0 (KP Q lam T - C * Q.s ^ (2 * P.σ) * T.width Q ^ 2) ≤ EL

/-- the times on the standard faces of `W` are at distance `L^{-Csep}` from the raw clock list, from the elementary time
planes of `W` and from each other (line 3248, "Which slots"). -/
def SepStd (P : Params) (Csep : ℝ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) : Prop :=
  (∀ a ∈ lamW.acts, a.f ∉ I → (∀ r ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - r|) ∧
    ∀ k ≤ 2 ^ lastLevel P.B W.s, Q.s ^ (-Csep) ≤ |a.t - tplane W (lastLevel P.B W.s) k|) ∧
  lamW.acts.Pairwise fun a b => a.f ∉ I → b.f ∉ I → Q.s ^ (-Csep) ≤ |a.t - b.t|

open Classical in
/-- **Lemma D.8′ (terminal cost along a raw face), (A5)**, line 3239. The decomposition of D.8 can be chosen with new
slots such that also the terminals satisfy (A5). `h` and `mult` as in D.8 (`h₀`,1 literally; `2h₀`,2 for Theorem D.17,
whose record also has added actions: (Q) is then assumed). HYPOTHESES ADDED: `Ha ≤ cH` (the smallness list of the text
omits `H_a`), and no bad raw tile of width `> L^{ζ₀}` ("test 6 with exponent ζ₀", used for `r ≤ 2L^{ζ₀}`; the text
lists tests 2, 3, 4, 7 but speaks of the allowance "in tests 6–7"); `SepStd`: the statement lets one choose only "all
new slots incident to terminals", but the standard faces of `W` itself can touch terminals of side `> r_*`, and their
times are given. `C` may depend on `r_*` and on the separation exponent `Csep`. -/
def D_8' : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB C L₀ : ℝ, ∀ (S : State),
  StateOk P₀ c S → ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ)
    (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Near c Q → Near c W →
    (S.P.B : ℝ) ≤ W.s → ext.fits W lamW → I.Nonempty →
    (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
    RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
    CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
    SepStd S.P Csep Q lam W lamW I →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P c h rs C₁ Cρ W lamW I v Ha T0 N0 R ∧ GlueD S CB C₁ W lamW ext R ∧
      ∃ y : Fin R.nT → ℝ, (∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.fits (R.T i) (R.recT i t) →
          lower (y i) (Zfree S 0 e (R.T i) (R.recT i t))) ∧
        -∑ i, y i ≤ C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
            ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
          C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s

/-- standard ports on all six faces of the box's OWN elementary tiles, balance and parity: `Regular` without (R1). -/
structure StdPorts (Pal : Palette) (P : Params) (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  half : ∀ a ∈ lam.acts, a.kind = .half
  lat : ∀ T ∈ tilesAt (lastLevel P.B Q.s), T.f.temporal = false → StdLateral Pal Q lam T
  tem : ∀ T ∈ tilesAt (lastLevel P.B Q.s), T.f.temporal = true →
    StdTemporal Pal Q (if T.f = .tlo then lam.wlo else lam.whi) T
  site : lam.acts.Pairwise fun a b => a.u.x = b.u.x → Pal.gap ≤ |a.t - b.t|
  net : netCount Q lam = 0
  par : netParity Q lam = 0

/-- "`L` bounds the ratio in (P5) for all regular boxes of side `< w`" -/
def RatioBelow (c : DConst) (Pal : Palette) (S : State) (L w : ℝ) : Prop :=
  ∀ (Q' : Box) (lam' : Record) (v' : Face → ℝ) (J : ℝ) (e : Ext), Near c Q' → (S.P.B : ℝ) ≤ Q'.s → Q'.s < w →
    e.fits Q' lam' → Regular Pal S.P Q' lam' v' → (∀ f, |v' f| ≤ J) → J ≤ c.hstar →
    lower (S.P.p * Q'.vol - L * Wc S.P Q'.s J) (Zfree S 0 e Q' lam')

/-- the deficit in (D12); `(1 + log w)` for `log w` -/
def errA (P : Params) (C' C'' O L a w : ℝ) : ℝ :=
  C' * L * (a ^ 2 * w ^ 3 + w ^ (2 + 20 * P.σ) + C'' * w ^ 2) + O * (w ^ 2 * (1 + Real.log w) ^ 2)

/-- **Operation A, (D12)**, line 3334, as a statement, literally: the ports are standard on the box's own grid. `Cm` may
depend on the mesh, `C'` does not; `r_*` is chosen after `Cm`. ADDED: `a ≤ cA` ("once `h_*` is small"). -/
def OpA : Prop := ∃ C' > 0, ∃ cA > 0, ∀ Cm : ℝ, 0 ≤ Cm → ∃ C'' O : ℝ, ∀ (S : State), StateOk P₀ c S →
  ∀ (Q : Box) (lam : Record) (a L : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → ext.fits Q lam →
    StdPorts Pal S.P Q lam → 0 ≤ a → a ≤ cA → 0 < L →
    (∀ T ∈ allTiles S.P.B Q, |flux S.P Q lam T| ≤ a * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))) →
    RatioBelow c Pal S L Q.s →
    lower (S.P.p * Q.vol - errA S.P C' C'' O L a Q.s) (Zfree S 0 ext Q lam)

/-- What is known about an INHERITED face, whose ports are standard on another, displaced grid (Lemma D.13.4 and
): fluxes, unsigned counts, mobility at widths `≥ Cm`, times at distance `s^{-Cm}` from the box's own elementary
planes, and two actions at one site at that distance from each other. -/
structure InhPorts (P : Params) (Cm a : ℝ) (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  half : ∀ b ∈ lam.acts, b.kind = .half
  net : netCount Q lam = 0
  par : netParity Q lam = 0
  fl : ∀ T ∈ allTiles P.B Q, |flux P Q lam T| ≤ a * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
  cnt : ∀ T ∈ allTiles P.B Q, T.f.temporal = false →
    (KP Q lam T : ℝ) ≤ (a + 6 * ((P.B : ℝ) ^ 2)⁻¹) * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
  mob : ∀ T ∈ allTiles P.B Q, Cm ≤ T.width Q → T.f.temporal = true →
    Mobile (T.sites Q) (if T.f = .tlo then lam.wlo else lam.whi)
  plane : ∀ b ∈ lam.acts, ∀ k ≤ 2 ^ lastLevel P.B Q.s, Q.s ^ (-Cm) ≤ |b.t - tplane Q (lastLevel P.B Q.s) k|
  site : lam.acts.Pairwise fun b b' => b.u.x = b'.u.x → Q.s ^ (-Cm) ≤ |b.t - b'.t|

/-- **Operation A as it is USED** (lines 3360, 3429, 3456): for boxes some of whose faces are inherited and carry ports of a
displaced grid. NOT the statement of the text, which says "standard ports on all faces"; the proof treats the faces of
the box as raw and so needs only `InhPorts`. -/
def OpA' : Prop := ∃ C' > 0, ∃ cA > 0, ∀ Cm : ℝ, 0 ≤ Cm → ∃ C'' O : ℝ, ∀ (S : State), StateOk P₀ c S →
  ∀ (Q : Box) (lam : Record) (a L : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → ext.fits Q lam →
    InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ cA → 0 < L → RatioBelow c Pal S L Q.s →
    lower (S.P.p * Q.vol - errA S.P C' C'' O L a Q.s) (Zfree S 0 ext Q lam)

/-! ## Lemma D.15 -/

/-- dyadic cube of the unit cube, width `2^{-j}` -/
def dyCube (q : ℕ × ℕ × ℕ × ℕ) : Set V3_D := Set.univ.pi fun i =>
  Set.Ico (((![q.2.1, q.2.2.1, q.2.2.2] : Fin 3 → ℕ) i : ℝ) / 2 ^ q.1)
    (((![q.2.1, q.2.2.1, q.2.2.2] : Fin 3 → ℕ) i + 1 : ℝ) / 2 ^ q.1)

/-- **Lemma D.15 (macroscopic field)**, line 3343. The constant normal trace is the flux system `ℓ(P) = g_f |P|`.
The last sentence of the statement (widths and number of cubes fixed before the vectors are chosen) is the
quantifier `∃ jmax N` before `w`. `ρ = 20σ > 0`. -/
def D_15 (ρ : ℝ) : Prop := ∃ Ctet C : ℝ, ∀ (gbar Hv : ℝ), 0 ≤ gbar → Ctet * gbar < Hv → ∀ ηη > 0, ∃ jmax N : ℕ,
  ∀ (n : ℕ) (w : Fin n → V3_D), {x : V3_D | V3_D.sq x ≤ Hv ^ 2} ⊆ convexHull ℝ (Set.range w) →
  ∀ g : Face → ℝ, (∀ f, |g f| ≤ gbar) → ∑ f, g f = 0 → ∀ M : ℝ, (∀ k, Real.sqrt (V3_D.sq (w k)) ≤ M) →
  ∃ U : V3_D → V3_D, L2 U ∧ IsNormal U (fun T => g T.f / 4 ^ T.j) ∧ (∀ x, Real.sqrt (V3_D.sq (U x)) ≤ C * (gbar + M)) ∧
    ∃ (pure exc : Finset (ℕ × ℕ × ℕ × ℕ)), pure.card + exc.card ≤ N ∧
      (∀ q ∈ pure ∪ exc, q.1 ≤ jmax ∧ q.2.1 < 2 ^ q.1 ∧ q.2.2.1 < 2 ^ q.1 ∧ q.2.2.2 < 2 ^ q.1) ∧
      (∀ x ∈ cube, ∃! q, q ∈ pure ∪ exc ∧ x ∈ dyCube q) ∧ Disjoint pure exc ∧
      (∀ q ∈ pure, ∃ k, ∀ x ∈ dyCube q, U x = w k) ∧
      ∑ q ∈ exc, ((2 : ℝ) ^ q.1)⁻¹ ^ (2 + ρ) < ηη ∧
      ∀ q ∈ pure ∪ exc, (∃ i : Fin 3, (![q.2.1, q.2.2.1, q.2.2.2] : Fin 3 → ℕ) i = 0 ∨
        (![q.2.1, q.2.2.1, q.2.2.2] : Fin 3 → ℕ) i = 2 ^ q.1 - 1) → q ∈ exc

/-! ## Torus: (GP) and (D2) -/

/-- named so as not to clash with other files -/
instance instFintypeLetterD : Fintype Letter := ⟨{.e, .d, .c, .s}, by intro x; cases x <;> simp⟩

/-- neighbour on the torus of side `m` (sites `[0,m)²`) -/
def nbrT (m : ℕ) (x : Site) (hor : Bool) : Site := ((nbr x hor).1 % m, (nbr x hor).2 % m)
def unitsT (m : ℕ) : FreeEvent → List Unit1
  | .move x h a b a' b' => [⟨x, a, a'⟩, ⟨nbrT m x h, b, b'⟩]
  | .pin x a a' => [⟨x, a, a'⟩]

open Classical in
/-- Periodic integral without pins on the torus of side `m` in all three directions at field `b`: sum over the initial
word on the sites, histories that return to it. MODEL: the total potential on the torus is an argument `Ψ` (the prefix
`Φ^{[J(d)]}` on a torus is built in Part C); displacements are those of the oriented bonds, also across the seam. -/
def Zper (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) : ℝ≥0∞ :=
  let Q := cubeBox (m / b₀)
  ∑ w : {x // x ∈ Q.sites} → Letter, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n,
    let w₀ : Word := fun x => if h : x ∈ Q.sites then w ⟨x, h⟩ else .e
    let l := chron (List.ofFn fun i => ⟨ts i, unitsT m (ev i), false⟩)
    if (∀ i, ∃ x h a b' a' b'', ev i = .move x h a b' a' b'' ∧ x ∈ Q.sites ∧ ordMove a b' a' b'' = true) ∧
        run l w₀ = some w₀ then
      ENNReal.ofReal ((P.τ / 2) ^ n * Real.exp (P.τ * P.μ * occupation Q w₀ l +
        ∑ i, b i * current P Q ev (occupation Q w₀ l) i + Ψ m ⟨w₀, l⟩))
    else 0

/-- **(GP)**, line 3083: lower half of (G28). `c_per` is fixed before everything; `a₀ > 0` and `z` fixed; the sides
are multiples of `b₀`. "Under the hypotheses of Theorem G.14 at d" is the ARGUMENT `G14 S d`; the text of D.14, D.17,
D.19, D.20 does not list them. -/
def GP (Ψ : State → ℕ → History → ℝ) (G14 : State → ℕ → Prop) (cper : ℝ) : Prop :=
  0 < cper ∧ ∀ (S : ℕ → State) (m : ℕ → ℕ), (∀ n, StateOk P₀ c (S n) ∧ b₀ ∣ m n ∧ G14 (S n) (m n)) →
    Tendsto m atTop atTop → ∀ ex : ℝ, (ex = P₀.γ ∨ ex = (1 - 20 * P₀.σ) / 2) → ∀ a₀ > 0, ∀ z : V3_D, ∀ ε > 0,
    ∀ᶠ n in atTop, let a := a₀ * (m n : ℝ) ^ (-ex)
      lower ((S n).P.p * (m n : ℝ) ^ 3 + (cper * V3_D.sq z - ε) * a ^ 2 * (m n : ℝ) ^ 3)
        (Zper (S n).P (Ψ (S n)) (m n) (a • z))

/-- **(D2)** the periodic upper, line 3089, at sides `d` whose cubes of half side are prior sides of `D`. -/
def D2per (Ψ : State → ℕ → History → ℝ) (bmax : ℝ) : Prop := ∃ C₃ C : ℝ, ∀ (S : State) (D : ℝ), StateOk P₀ c S →
  SPrior_D A c S D → ∀ m : ℕ, b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ bmax →
    upper (Zper S.P (Ψ S) m w)
      (S.P.p * (m : ℝ) ^ 3 + C₃ * V3_D.sq w * (m : ℝ) ^ 3 + C * (m : ℝ) ^ (2 + S.P.σ))

#print axioms D_8'
end FH
