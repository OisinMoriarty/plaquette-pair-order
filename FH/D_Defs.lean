/-
FH.D_Defs: definitions used by the statements of Part D of the working text.md (lines 3048-3530).
No axioms, no `sorry`. Deviations are marked MODEL.
-/
import FH.Potential
import FH.B_Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Order.LiminfLimsup

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

/-! ## Constants, states, S-prior, sequences -/

/-- Constants of D.0 that are fixed before any sequence. `Cgen` is the generic constant `C` in
`C B^{-2} ≤ h₀/4` of (D1), taken `≥ 3` as line 3246 asks. `Csep` is the exponent of the separations
`D^{-C}`; `str` the fixed width of the outer strip of an unrestricted wall; `cμ` the constant of
`|μ| ≤ C ε₀`, `|ν-1|² ≤ C ε₀`; `Mp` a bound for the pressure ("p ≤ C", line 3356). -/
structure DConst where
  hstar : ℝ
  Cra : ℝ
  Cgen : ℝ
  cP : ℝ
  k₀ : ℝ
  cgap : ℝ
  cμ : ℝ
  Mp : ℝ
  Csep : ℝ
  str : ℝ

/-- (D1), line 3074, with the positivity that the text takes for granted, and the choice of `k₀`
(line 3067) and `c_P` (a multiple of `b₀`). -/
structure D1 (P : Params) (c : DConst) : Prop where
  h0pos : 0 < P.h₀
  C0pos : 0 < P.C₀
  hspos : 0 < c.hstar
  Cra1 : 1 ≤ c.Cra
  /-- R7: (D1) has `C = 6` (); was 3 -/
  Cgen6 : 6 ≤ c.Cgen
  h0le : P.h₀ ≤ 1 / 400
  nu : |P.ν - 1| ≤ 1 / 400
  hh : 16 * c.Cra * P.h₀ ≤ c.hstar
  hB : 8 * c.Cra * ((P.B : ℝ) ^ 2)⁻¹ ≤ c.hstar
  cB : c.Cgen * ((P.B : ℝ) ^ 2)⁻¹ ≤ P.h₀ / 4
  BcP : 32 * c.cP ≤ P.B
  cPb : (b₀ : ℝ) ≤ c.cP
  Bdy : ∃ i, P.B = b₀ * 2 ^ i
  k0 : 4 * (P.B : ℝ) + 4 * c.cP ≤ c.k₀
  gap : 0 < c.cgap ∧ c.cgap ≤ 1 / 4
  sep : 10 ≤ c.Csep

/-- the count of a standard elementary tile beyond its anchor (at most `4 + 2` actions) is below `h₀/4` per unit area -/
theorem D1.six {P : Params} {c : DConst} (h : D1 P c) : 6 * ((P.B : ℝ) ^ 2)⁻¹ ≤ P.h₀ / 4 :=
  (mul_le_mul_of_nonneg_right h.Cgen6 (by positivity)).trans h.cB

/-- The inequalities between exponents of Lemma 0.2 / (F2) / (D17) that Part D uses. -/
structure ExpOk (P : Params) : Prop where
  σpos : 0 < P.σ
  θpos : 0 < P.θ₁
  θγ : P.θ₁ < P.γ
  γhalf : P.γ < 1 / 2
  p1pos : 0 < P.p₁
  p1lt : P.p₁ < 1
  ζlt : P.ζ < 1
  s1 : 50 * P.σ < 1 - 2 * P.γ
  s2 : 50 * P.σ < 1 - P.ζ
  s3 : 50 * P.σ < 3 * P.ζ - 2
  s4 : 50 * P.σ < P.θ₁
  s5 : 50 * P.σ < P.ξ₁
  pγ : P.γ < P.p₁ * (1 - P.γ)
  d17a : P.ξ₁ + 3 * P.σ + 2 * P.θ₁ < 1
  d17b : 7 * P.σ + 2 * P.θ₁ < 1

/-- same microscopic unit, exponents, tolerances, grain; `μ, ν, p, ε₀` may differ. -/
structure SameFixed (P₀ P : Params) : Prop where
  τ : P.τ = P₀.τ
  γ : P.γ = P₀.γ
  σ : P.σ = P₀.σ
  ζ : P.ζ = P₀.ζ
  θ₁ : P.θ₁ = P₀.θ₁
  p₁ : P.p₁ = P₀.p₁
  h₀ : P.h₀ = P₀.h₀
  C₀ : P.C₀ = P₀.C₀
  B : P.B = P₀.B
  K : P.K = P₀.K

/-- One member of a sequence: parameters, reference potential, `D_f, Λ, r₀`. -/
structure State where
  P : Params
  Φ : Potential
  Df : ℝ
  Lam : ℝ
  r₀ : ℝ

/-- the clauses of B.D5 ("`X` is a finite connected set of unit cells and contains everything `Φ_X` reads") that `FH.PotOk` omits: no term of empty support, connected supports. Same as `FH.QG.Supp` -/
def Supp (Φ : Potential) : Prop := (∀ h, Φ ∅ h = 0) ∧ ∀ X, ¬ FH.B.Conn X → ∀ h, Φ X h = 0
theorem supp_zero {Φ : Potential} (h : Φ = fun _ _ => 0) : Supp Φ := by subst h; exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The varying data obey the standing conventions of D.0 (line 3077): slope window, density window,
bounded pressure, admissible potential. -/
structure StateOk (P₀ : Params) (c : DConst) (S : State) : Prop where
  same : SameFixed P₀ S.P
  exp : ExpOk S.P
  d1 : D1 S.P c
  pot : PotOk S.P S.Φ
  /-- R7: B.D5 (l. 559), needed for B.7(1); without it D.7(2) is false (`FH.QE.not_D7c`) -/
  supp : Supp S.Φ
  mu : |S.P.μ| ≤ c.cμ * S.P.ε₀
  nu : |S.P.ν - 1| ^ 2 ≤ c.cμ * S.P.ε₀
  pr : |S.P.p| ≤ c.Mp
  eps : 0 ≤ S.P.ε₀

/-- The four assertions of S-prior on one side. They are ARGUMENTS of every statement that mentions
S-prior: F, P, Lemma F.1 and Theorem C.11 are encoded in another file. -/
structure PriorPreds where
  F : State → ℝ → Prop
  P : State → ℝ → Prop
  F1 : State → ℝ → Prop
  C11 : State → ℝ → Prop

/-- `S-prior(D)`, line 3564. Theorem D.4 is listed there too; it is a theorem without hypotheses on
sides, so it is not repeated (a weaker hypothesis here). -/
structure SPrior_D (A : PriorPreds) (c : DConst) (S : State) (D : ℝ) : Prop where
  sides : ∀ s, 3 / 2 * S.Df ≤ s → s ≤ (1 - c.cgap) * D → A.F S s ∧ A.P S s ∧ A.F1 S s ∧ A.C11 S s
  df : 1 ≤ S.Df
  lam : S.Df ^ 4 ≤ S.Lam
  r0 : Real.exp (2 * S.Lam ^ 2) ≤ S.r₀
  e0 : S.P.ε₀ ≤ Real.exp (-4 * S.Lam ^ 2)
  e1 : S.P.ε₀ * S.Df ≤ 1

/-- A sequence `D → ∞` with S-prior(D), along which `Λ, r₀, ε₀, μ, ν, p, Φ` may vary. A subsequence is
again such a sequence, so "pass to a subsequence" is a choice of `Run`. -/
structure Run (A : PriorPreds) (P₀ : Params) (c : DConst) where
  S : ℕ → State
  D : ℕ → ℝ
  ok : ∀ n, StateOk P₀ c (S n)
  prior : ∀ n, SPrior_D A c (S n) (D n)
  one : ∀ n, 1 ≤ D n
  top : Tendsto D atTop atTop

/-! ## Boxes: near-cubes, sub-boxes -/

/-- `K(s) = min{k₀, s/16 + 2c_P}`, line 3066. -/
def Kn (c : DConst) (s : ℝ) : ℝ := min c.k₀ (s / 16 + 2 * c.cP)
/-- near-cube of nominal side `Q.s` (D.0) -/
def Near (c : DConst) (Q : Box) : Prop := Q.IsNearCube (Kn c Q.s)

/-- dyadic sub-box with index `(k1,k2,k3)` at level `j`; nominal side `s/2^j`. Its dyadic planes are
those of `Q` (B.D1: the grid of a dyadic sub-box is the restriction of the grid of the box). -/
def subBox (Q : Box) (j k1 k2 k3 : ℕ) : Box where
  x1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k1
  x2 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k2
  L1 := (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j (k1 + 1) -
    xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k1).toNat
  L2 := (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j (k2 + 1) -
    xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k2).toNat
  t0 := tplane Q j k3
  len := Q.len / 2 ^ j
  s := Q.s / 2 ^ j
  ph := Q.ph
  hlen := div_pos Q.hlen (by positivity)

/-- unpinned kernel at field `b` with exterior convention `ext`. -/
def Zfree (S : State) (b : Fin 3 → ℝ) (ext : Ext) (Q : Box) (lam : Record) : ℝ≥0∞ :=
  Zcirc S.P 0 b (PhiOn S.Φ Q ext) Q lam

/-! ## Standard ports and regular data (Definition D.5) -/

/-- The palette. Slot `k` of an elementary time interval starting at `T₀` is
`[T₀ + lo k, T₀ + lo k + len]`. `tw R N π` is the fixed mobile word on an elementary temporal tile. -/
structure Palette where
  N : ℕ
  lo : ℕ → ℝ
  len : ℝ
  gap : ℝ
  hlen : 0 < len
  hgap : 0 < gap
  first : gap ≤ lo 0
  step : ∀ k, lo k + len + gap ≤ lo (k + 1)
  tw : Finset Site → ℤ → ZMod 2 → Word
  tw_ok : ∀ (z : Site) (L1 L2 : ℕ) (N : ℤ) (π : ZMod 2), 16 ≤ L1 → 16 ≤ L2 →
    let R := Finset.Ico z.1 (z.1 + L1) ×ˢ Finset.Ico z.2 (z.2 + L2)
    |(N : ℝ) - R.card| ≤ R.card / 2 →
      count R (tw R N π) = N ∧ parity R (tw R N π) = π ∧ Mobile R (tw R N π)

/-- the palette fits in every elementary time interval (length at least `𝖡/2`). -/
def Palette.Fits (Pal : Palette) (B : ℕ) : Prop := Pal.lo Pal.N ≤ (B : ℝ) / 2

/-- letters of the inner half-actions of a standard spatial port with outward flux `F`, parity `π`:
`|F|` exchanges of `c` with `e`, plus one `s`–`e` and one `c`–`e` exchange in opposite directions. -/
def portLetters (F : ℤ) (π sOut : Bool) : List (Letter × Letter) :=
  List.replicate F.natAbs (if 0 ≤ F then (.c, .e) else (.e, .c)) ++
    if π then (if sOut then [(.s, .e), (.e, .c)] else [(.e, .s), (.c, .e)]) else []

def StdLateral (Pal : Palette) (Q : Box) (lam : Record) (T : Tile) : Prop :=
  (∃ F : ℤ, ∃ π sOut : Bool,
    List.Perm ((onTile Q lam T).map fun a => (a.u.a, a.u.a')) (portLetters F π sOut)) ∧
  ∀ a ∈ onTile Q lam T, ∃ k < Pal.N, tplane Q T.j T.k2 + Pal.lo k ≤ a.t ∧
    a.t ≤ tplane Q T.j T.k2 + Pal.lo k + Pal.len

def StdTemporal (Pal : Palette) (Q : Box) (w : Word) (T : Tile) : Prop :=
  ∃ π, ∀ x ∈ T.sites Q, w x = Pal.tw (T.sites Q) (NP Q w T) π x

/-- standard ports and (R1) on one face, anchor `v` -/
structure RegFace (Pal : Palette) (P : Params) (Q : Box) (lam : Record) (f : Face) (v : ℝ) : Prop where
  lat : f.temporal = false → ∀ T ∈ tilesAt (lastLevel P.B Q.s), T.f = f → StdLateral Pal Q lam T
  tem : f.temporal = true → ∀ T ∈ tilesAt (lastLevel P.B Q.s), T.f = f →
    StdTemporal Pal Q (if f = .tlo then lam.wlo else lam.whi) T
  r1 : ∀ T ∈ allTiles P.B Q, T.f = f → |flux P Q lam T - v * T.width Q ^ 2| ≤ 4

/-- **Definition D.5**: regular data with anchors `v`. The crossing times range over the slots because
the record is arbitrary. `site`: crossings of one palette index in one cell act on disjoint sites. -/
structure Regular (Pal : Palette) (P : Params) (Q : Box) (lam : Record) (v : Face → ℝ) : Prop where
  wf : WellFormed Q lam
  half : ∀ a ∈ lam.acts, a.kind = .half
  face : ∀ f, RegFace Pal P Q lam f (v f)
  site : lam.acts.Pairwise fun a b => a.u.x = b.u.x → Pal.gap ≤ |a.t - b.t|
  net : netCount Q lam = 0
  par : netParity Q lam = 0

/-- outward component of a vector (coordinates `x₁, x₂, t`) on a face: `v · ν_f` -/
def Face.dot (f : Face) (v : Fin 3 → ℝ) : ℝ := match f with
  | .x1lo => -v 0 | .x1hi => v 0 | .x2lo => -v 1 | .x2hi => v 1 | .tlo => -v 2 | .thi => v 2

/-! ## The unit cube: weak normals, conjugate, costs (Part E objects) -/

abbrev V3_D := Fin 3 → ℝ
def V3_D.sq (v : V3_D) : ℝ := ∑ i, v i ^ 2
def dot3_D (v w : V3_D) : ℝ := ∑ i, v i * w i
def cube : Set V3_D := Set.univ.pi fun _ => Set.Ioo 0 1

/-- point of the boundary of the unit cube, same coordinates as `Tile.region` -/
def faceEmb (f : Face) (p : ℝ × ℝ) : V3_D := match f with
  | .x1lo => ![0, p.1, p.2] | .x1hi => ![1, p.1, p.2]
  | .x2lo => ![p.1, 0, p.2] | .x2hi => ![p.1, 1, p.2]
  | .tlo => ![p.1, p.2, 0] | .thi => ![p.1, p.2, 1]
def bdry : Set V3_D := {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = 0 ∨ x i = 1}

def unitSq (T : Tile) : Set (ℝ × ℝ) :=
  Set.Ico ((T.k1 : ℝ) / 2 ^ T.j) ((T.k1 + 1) / 2 ^ T.j) ×ˢ
    Set.Ico ((T.k2 : ℝ) / 2 ^ T.j) ((T.k2 + 1) / 2 ^ T.j)
/-- mean of `f` over a dyadic tile of the unit cube -/
def tmean_D (f : V3_D → ℝ) (T : Tile) : ℝ := 4 ^ T.j * ∫ p in unitSq T, f (faceEmb T.f p)

/-- a family of numbers on dyadic tiles (a flux system once additive) -/
abbrev FluxSys_D := Tile → ℝ
def TileIdx (T : Tile) : Prop := T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j
def Additive (l : FluxSys_D) : Prop := ∀ T, TileIdx T →
  l T = ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, l ⟨T.f, T.j + 1, 2 * T.k1 + a, 2 * T.k2 + b⟩
/-- `ℓ(1)` -/
def tot (l : FluxSys_D) : ℝ := ∑ T ∈ tilesAt 0, l T
/-- `∫_{∂Q} g_j f` with `g_j = ℓ(P)/|P|` -/
def pairJ (l : FluxSys_D) (f : V3_D → ℝ) (j : ℕ) : ℝ := ∑ T ∈ tilesAt j, l T * tmean_D f T

def L2 (J : V3_D → V3_D) : Prop := Measurable J ∧ ∫⁻ x in cube, ENNReal.ofReal (V3_D.sq (J x)) < ⊤
def workOf (J : V3_D → V3_D) (f : V3_D → ℝ) : ℝ :=
  ∫ x in cube, ∑ i, J x i * fderiv ℝ f x (Pi.single i 1)

/-- `div J = 0`, `J·n = ℓ` in the weak sense of E.15(5), with `ℓ(f) = lim_j ∫ g_j f` (E.13). -/
def IsNormal (J : V3_D → V3_D) (l : FluxSys_D) : Prop :=
  ∀ f : V3_D → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → Tendsto (pairJ l f) atTop (𝓝 (workOf J f))

/-- convex conjugate -/
def qstar (q : V3_D → ℝ) (v : V3_D) : ℝ := ⨆ z : V3_D, (dot3_D z v - q z)
def costI (q : V3_D → ℝ) (J : V3_D → V3_D) : ℝ≥0∞ := ∫⁻ x in cube, ENNReal.ofReal (qstar q (J x))

/-- the minimum in (D14); `⊤` if the class is empty. -/
def Cmin (q : V3_D → ℝ) (l : FluxSys_D) : ℝ≥0∞ :=
  ⨅ (J : V3_D → V3_D) (_ : L2 J ∧ IsNormal J l), costI q J

/-- feasible pair (E17), the reaction split as `ν = νp - νm` -/
def Feasible_D (J : V3_D → V3_D) (νp νm : Measure V3_D) (l : FluxSys_D) : Prop :=
  L2 J ∧ IsFiniteMeasure νp ∧ IsFiniteMeasure νm ∧ νp bdryᶜ = 0 ∧ νm bdryᶜ = 0 ∧
  ∀ f : V3_D → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
    Tendsto (pairJ l f) atTop (𝓝 (workOf J f + ∫ x, f x ∂νp - ∫ x, f x ∂νm))

open Classical in
/-- `𝒞_λ(ℓ)`, (E18), `0 ≤ λ ≤ ∞`. MODEL: `‖ν‖_TV` is replaced by `νp(1) + νm(1)`; the infimum over all
decompositions gives the same number. At `λ = ∞` the sign constraint is `σ₀ν ≥ 0`. -/
def Clam (q : V3_D → ℝ) (l : FluxSys_D) (lm : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (J : V3_D → V3_D) (νp : Measure V3_D) (νm : Measure V3_D) (_ : Feasible_D J νp νm l ∧
      (lm = ⊤ → (0 < tot l → νm = 0) ∧ (tot l < 0 → νp = 0) ∧ (tot l = 0 → νp = 0 ∨ νm = 0))),
    costI q J + if lm = ⊤ then 0 else
      lm * ENNReal.ofReal ((νp Set.univ).toReal + (νm Set.univ).toReal - |tot l|)

/-! ## The density `q` (Definition before D.16) -/

/-- unrestricted wall: any words, any finite list of one-site units in the outer strip -/
def Unrestricted (str : ℝ) (Q : Box) (lam : Record) : Prop :=
  ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∃ f, faceDepth Q f a.u.x a.t ≤ str

/-- box of side `b₀·max(m,1)` at the origin -/
def cubeBox (m : ℕ) : Box where
  x1 := 0
  x2 := 0
  L1 := b₀ * max m 1
  L2 := b₀ * max m 1
  t0 := 0
  len := (b₀ : ℝ) * max m 1
  s := (b₀ : ℝ) * max m 1
  ph := ⟨(0, 0), false, false, false⟩
  hlen := by
    have : (0 : ℝ) < b₀ := by norm_num [b₀]
    have h : (1 : ℝ) ≤ max (m : ℝ) 1 := le_max_right _ _
    positivity

/-- `d_j = 2^{-j}R` rounded down to a multiple of `b₀`. MODEL: the period-compatible length is taken to
be a multiple of `b₀ = 256`, which is a common multiple of the periods 2, 2, 1 of `Φ`. -/
def dIdx (R : ℝ) (j : ℕ) : ℕ := ⌊R / 2 ^ j / b₀⌋₊
def Qj (R : ℝ) (j : ℕ) : Box := cubeBox (dIdx R j)
def dj (R : ℝ) (j : ℕ) : ℝ := (Qj R j).s

def openSup (S : State) (str : ℝ) (Q : Box) (b : V3_D) : EReal :=
  ⨆ (lam : Record) (_ : Unrestricted str Q lam), logZ (Zfree S b .open_ Q lam)

/-- `a = R^{-γ}` -/
def aR (P : Params) (R : ℝ) : ℝ := R ^ (-P.γ)

variable {A : PriorPreds} {P₀ : Params} {c : DConst}

/-- the normalised open suprema of the definition converge to `qv` at `(j,z)` along the run. -/
def QjLim (R : Run A P₀ c) (j : ℕ) (z : V3_D) (qv : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop,
    let P := (R.S n).P; let Q := Qj (R.D n) j; let a := aR P (R.D n)
    ((P.p * Q.vol + a ^ 2 * Q.vol * (qv - ε) : ℝ) : EReal) ≤ openSup (R.S n) c.str Q (a • z) ∧
      openSup (R.S n) c.str Q (a • z) ≤ ((P.p * Q.vol + a ^ 2 * Q.vol * (qv + ε) : ℝ) : EReal)

/-- `q` is the density of the Definition before D.16 along the run (already a subsequence on which the
limits exist). MODEL: limits are required at all real `z`; for convex functions this is equivalent to
all rational `z`. -/
def Density (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ) : Prop :=
  (∃ j₀, ∀ j ≥ j₀, ∀ z, QjLim R j z (qj j z)) ∧ ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (q z))

/-- `q` is differentiable at `z` with gradient `v` -/
def HasGrad (q : V3_D → ℝ) (z v : V3_D) : Prop :=
  DifferentiableAt ℝ q z ∧ ∀ i, fderiv ℝ q z (Pi.single i 1) = v i

/-- normalised fluxes of the walls converge to `ℓ` on every dyadic tile (E.13). -/
def FluxConv (R : Run A P₀ c) (a : ℕ → ℝ) (Q : ℕ → Box) (lam : ℕ → Record) (l : FluxSys_D) : Prop :=
  ∀ T, TileIdx T → Tendsto (fun n => flux (R.S n).P (Q n) (lam n) T / (a n * R.D n ^ 2)) atTop (𝓝 (l T))

/-! ## Joining words by ordinary moves -/

/-- `w` is joined to `w'` on `R` by at most `N` ordinary moves inside `R` -/
def Joined (R : Finset Site) (N : ℝ) (w w' : Word) : Prop :=
  ∃ l : List FreeEvent, (l.length : ℝ) ≤ N ∧ (∀ e ∈ l, e.ok R ∧ e.isPin = false) ∧
    ∃ v, run (l.map fun e => ⟨0, e.units, false⟩) w = some v ∧ ∀ x ∈ R, v x = w' x

#print axioms Density
end FH
