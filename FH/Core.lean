/-
FH.Core: definitions for the objects of Parts B, D and F of the working text.md.
Sites, letters, histories, boxes, dyadic tiles, wall records, prescribed actions, tests, kernels.
Lean 4.24, local Mathlib. No axioms, no `sorry`. Each definition names the place it encodes;
every deliberate modelling choice is marked MODEL and listed in docs/MODEL.md.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace FH

/-! ## Letters and moves (B.D2) -/

inductive Letter | e | d | c | s
  deriving DecidableEq, Repr

namespace Letter
/-- bit count `n` -/
def n : Letter → ℤ | e => 0 | d => 2 | c => 1 | s => 1
/-- swap parity -/
def par : Letter → ZMod 2 | e => 0 | d => 0 | c => 0 | s => 1
def single : Letter → Bool | c => true | s => true | _ => false
def blank : Letter → Bool | e => true | d => true | _ => false
end Letter

open Letter

/-- The ordinary moves on a bond: `ea↔ae`, `da↔ad`, `ed↔aa`, `de↔aa`, `a ∈ {c,s}`. -/
def ordMove (a b a' b' : Letter) : Bool :=
  (a.blank && b.single && a' == b && b' == a) || (a.single && b.blank && a' == b && b' == a) ||
  (a.blank && b.blank && a != b && a'.single && a' == b') ||
  (a.single && a == b && a'.blank && b'.blank && a' != b')

/-- The free pins `e↔c`, `c↔d`. -/
def pinMove (a a' : Letter) : Bool :=
  (a == e && a' == c) || (a == c && a' == e) || (a == c && a' == d) || (a == d && a' == c)

abbrev Site := ℤ × ℤ
abbrev Cell := Site × ℤ
/-- MODEL: words are total functions; only the letters on the region matter. -/
abbrev Word := Site → Letter

/-- One-site matrix unit `a → a'` at a site. -/
structure Unit1 where
  x : Site
  a : Letter
  a' : Letter
  deriving DecidableEq

def Unit1.dn (u : Unit1) : ℤ := u.a'.n - u.a.n
def Unit1.dpar (u : Unit1) : ZMod 2 := u.a'.par - u.a.par

/-- Apply a unit; `none` (zero matrix element) if the letter is wrong. -/
def Unit1.app (u : Unit1) (w : Word) : Option Word :=
  if w u.x = u.a then some (Function.update w u.x u.a') else none

/-- Actions of the free expansion. Bonds are oriented canonically, so each bond occurs once. -/
inductive FreeEvent
  | move (x : Site) (horizontal : Bool) (a b a' b' : Letter)
  | pin (x : Site) (a a' : Letter)
  deriving DecidableEq

def nbr (x : Site) (hor : Bool) : Site := if hor then (x.1 + 1, x.2) else (x.1, x.2 + 1)

def FreeEvent.units : FreeEvent → List Unit1
  | move x h a b a' b' => [⟨x, a, a'⟩, ⟨nbr x h, b, b'⟩]
  | pin x a a' => [⟨x, a, a'⟩]

/-- allowed inside the region `R` -/
def FreeEvent.ok (R : Finset Site) : FreeEvent → Prop
  | move x h a b a' b' => x ∈ R ∧ nbr x h ∈ R ∧ ordMove a b a' b' = true
  | pin x a a' => x ∈ R ∧ pinMove a a' = true

def FreeEvent.isPin : FreeEvent → Bool | pin .. => true | _ => false

/-- timed list of units acting at one time -/
structure Timed where
  t : ℝ
  us : List Unit1
  /-- a free pin (terms of the potential that read one are omitted, B.D5) -/
  pin : Bool := false

def runUnits : List Unit1 → Word → Option Word
  | [], w => some w
  | u :: us, w => (u.app w).bind (runUnits us)

def run : List Timed → Word → Option Word
  | [], w => some w
  | a :: l, w => (runUnits a.us w).bind (run l)

/-- chronological order -/
def chron (l : List Timed) : List Timed := l.mergeSort (fun a b => decide (a.t ≤ b.t))

/-- The word at time `t` (after all actions at times `≤ t`). -/
def wordAt (w : Word) (l : List Timed) (t : ℝ) : Word :=
  (run (chron (l.filter (fun a => decide (a.t ≤ t)))) w).getD w

def count (R : Finset Site) (w : Word) : ℤ := ∑ x ∈ R, (w x).n
def parity (R : Finset Site) (w : Word) : ZMod 2 := ∑ x ∈ R, (w x).par

def adjacent (x y : Site) : Prop := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1

/-- mobile word (end of B.D2) -/
def Mobile (R : Finset Site) (w : Word) : Prop :=
  (∃ x ∈ R, (w x).blank = true) ∨
  ∃ x ∈ R, ∃ y ∈ R, adjacent x y ∧ (w x).single = true ∧ w x = w y

/-! ## Parameters -/

structure Params where
  τ : ℝ
  /-- slope of the case -/
  μ : ℝ
  /-- density centre `ν` -/
  ν : ℝ
  /-- pressure `p(μ)` per unit space-time volume, same weight as the kernels. MODEL: a datum. -/
  p : ℝ
  γ : ℝ
  σ : ℝ
  ζ : ℝ
  θ₁ : ℝ
  p₁ : ℝ
  ε₀ : ℝ
  h₀ : ℝ
  C₀ : ℝ
  /-- elementary grain `𝖡` -/
  B : ℕ
  K : ℕ
  hτ : 0 < τ

namespace Params
variable (P : Params)
def δ : ℝ := P.σ / 8
def ξ₁ : ℝ := P.θ₁ / P.p₁
end Params

/-- lattice grain `b₀` -/
def b₀ : ℕ := 256
def η : ℝ := 1 / 200

/-- `h(u) = min(u², |u|)` -/
def hfun (u : ℝ) : ℝ := min (u ^ 2) |u|

/-- `g = e^{-H}`, zero at infinite price -/
def gOf (H : ℝ≥0∞) : ℝ := if H = ⊤ then 0 else Real.exp (-H.toReal)

/-- (B6) -/
def amp (P : Params) (H : ℝ≥0∞) (s : ℝ) : ℝ :=
  max (s ^ (-P.γ)) (min (s ^ (-P.θ₁)) (H ^ (-P.p₁)).toReal)
def TT (P : Params) (H : ℝ≥0∞) (s : ℝ) : ℝ := amp P H s ^ 2 * s ^ 3
/-- screened side -/
def Screened (P : Params) (H : ℝ≥0∞) (s : ℝ) : Prop := H ≤ ENNReal.ofReal (s ^ P.ξ₁)
/-- (B5) -/
def qAp (P : Params) (s : ℝ) : ℝ := Real.exp (-(s ^ (4 * P.σ)))

/-! ## Boxes, conventions, dyadic tiles (B.D1, D.0) -/

/-- Offset and convention: per axis the rounding direction (`true` = up), and time reversal. -/
structure Phase where
  o : ℤ × ℤ
  up1 : Bool
  up2 : Bool
  rev : Bool

/-- A box: spatial rectangle times a time interval, with a nominal side `s`. A cube of B.D1 and a
near-cube of D.0 are boxes with extra conditions. -/
structure Box where
  x1 : ℤ
  x2 : ℤ
  L1 : ℕ
  L2 : ℕ
  t0 : ℝ
  len : ℝ
  /-- nominal side -/
  s : ℝ
  ph : Phase
  hlen : 0 < len

namespace Box
variable (Q : Box)
def t1 : ℝ := Q.t0 + Q.len
def sites : Finset Site := Finset.Ico Q.x1 (Q.x1 + Q.L1) ×ˢ Finset.Ico Q.x2 (Q.x2 + Q.L2)
def vol : ℝ := (Q.L1 : ℝ) * Q.L2 * Q.len
/-- spatial faces on the rounding lattice of the phase, sides multiples of `b₀` -/
def OnLattice : Prop :=
  (b₀ : ℤ) ∣ Q.x1 - Q.ph.o.1 ∧ (b₀ : ℤ) ∣ Q.x2 - Q.ph.o.2 ∧ b₀ ∣ Q.L1 ∧ b₀ ∣ Q.L2
def IsCube : Prop := Q.OnLattice ∧ Q.L1 = Q.L2 ∧ |(Q.L1 : ℝ) - Q.s| ≤ b₀ / 2 ∧ Q.len = Q.s
/-- near-cube with perturbation at most `k` -/
def IsNearCube (k : ℝ) : Prop :=
  Q.OnLattice ∧ |(Q.L1 : ℝ) - Q.s| ≤ k ∧ |(Q.L2 : ℝ) - Q.s| ≤ k ∧ |Q.len - Q.s| ≤ k
end Box

inductive Face | x1lo | x1hi | x2lo | x2hi | tlo | thi
  deriving DecidableEq, Fintype

def Face.temporal : Face → Bool | .tlo => true | .thi => true | _ => false

/-- round an integer midpoint to `o + b₀ℤ`, down or up -/
def roundTo (o : ℤ) (up : Bool) (m : ℚ) : ℤ :=
  if up then o + b₀ * ⌈(m - o) / b₀⌉ else o + b₀ * ⌊(m - o) / b₀⌋

/-- plane `k` of level `j` in a spatial direction, by repeated halving with rounding -/
def xplane (o : ℤ) (up : Bool) (lo hi : ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then lo else hi
  | j + 1, k =>
    if k % 2 = 0 then xplane o up lo hi j (k / 2)
    else roundTo o up ((xplane o up lo hi j (k / 2) + xplane o up lo hi j (k / 2 + 1) : ℤ) / 2)

/-- time planes: exact halving -/
def tplane (Q : Box) (j k : ℕ) : ℝ := Q.t0 + Q.len * k / 2 ^ j

/-- last level: `𝖡 ≤ 2^{-J} s < 2𝖡` -/
def lastLevel (B : ℕ) (s : ℝ) : ℕ := Nat.log 2 ⌊s / B⌋₊

/-- A dyadic tile of a face: level and two indices `< 2^j`. -/
structure Tile where
  f : Face
  j : ℕ
  k1 : ℕ
  k2 : ℕ
  deriving DecidableEq

namespace Tile
def width (Q : Box) (P : Tile) : ℝ := Q.s / 2 ^ P.j
def Ok (B : ℕ) (Q : Box) (P : Tile) : Prop :=
  P.j ≤ lastLevel B Q.s ∧ P.k1 < 2 ^ P.j ∧ P.k2 < 2 ^ P.j
end Tile

def tilesAt (j : ℕ) : Finset Tile :=
  (Finset.univ ×ˢ (Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j))).image
    fun q => ⟨q.1, j, q.2.1, q.2.2⟩
def allTiles (B : ℕ) (Q : Box) : Finset Tile := (Finset.range (lastLevel B Q.s + 1)).biUnion tilesAt

/-- half-open interval `k` of level `j` along axis 1, axis 2 or time, as a set of reals -/
def ivl1 (Q : Box) (j k : ℕ) : Set ℝ :=
  Set.Ico (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ)
    (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j (k + 1))
def ivl2 (Q : Box) (j k : ℕ) : Set ℝ :=
  Set.Ico (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ)
    (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j (k + 1))
def ivlt (Q : Box) (j k : ℕ) : Set ℝ := Set.Ico (tplane Q j k) (tplane Q j (k + 1))

/-- the tile as a set of points `(u,v)` of the face; coordinates: `(x₂,t)`, `(x₁,t)`, `(x₁,x₂)` -/
def Tile.region (Q : Box) (P : Tile) : Set (ℝ × ℝ) :=
  match P.f with
  | .x1lo | .x1hi => ivl2 Q P.j P.k1 ×ˢ ivlt Q P.j P.k2
  | .x2lo | .x2hi => ivl1 Q P.j P.k1 ×ˢ ivlt Q P.j P.k2
  | .tlo | .thi => ivl1 Q P.j P.k1 ×ˢ ivl2 Q P.j P.k2

open Classical in
/-- sites of a temporal tile -/
def Tile.sites (Q : Box) (P : Tile) : Finset Site :=
  Q.sites.filter fun x => ((x.1 : ℝ), (x.2 : ℝ)) ∈ P.region Q

/-! ## Wall records, prescribed actions (B.D3, B.D4, D.17) -/

inductive Kind | half | cap | added
  deriving DecidableEq

/-- An action read by the unmarked kernel: inner half-action of a crossing move, proposed cap, or
added action (D.17). `foot` is the point of the face that decides the tile it is assigned to. -/
structure Action where
  t : ℝ
  u : Unit1
  f : Face
  foot : ℝ × ℝ
  kind : Kind

/-- Wall record of a box. Loose edges enter through `caps` (their number is that of the caps). -/
structure Record where
  wlo : Word
  whi : Word
  acts : List Action

namespace Record
variable (lam : Record)
def timed : List Timed := lam.acts.map fun a => ⟨a.t, [a.u], false⟩
/-- clock list (B.D6): half-actions and caps, not added actions or pins -/
def clock : List ℝ := (lam.acts.filter (fun a => a.kind ≠ .added)).map (·.t)
def caps : List Action := lam.acts.filter (fun a => a.kind = .cap)
def added : List Action := lam.acts.filter (fun a => a.kind = .added)
end Record

open Classical in
/-- actions assigned to a tile -/
def onTile (Q : Box) (lam : Record) (P : Tile) : List Action :=
  lam.acts.filter fun a => a.f = P.f ∧ a.foot ∈ P.region Q

def sumDn (l : List Action) : ℤ := (l.map fun a => a.u.dn).sum

/-- number of sites of a tile minus nothing: `N_P` -/
def NP (Q : Box) (w : Word) (P : Tile) : ℤ := count (P.sites Q) w

/-- `F_P`, centred outward flux, caps and added actions included (B.D7). -/
def flux (P : Params) (Q : Box) (lam : Record) (T : Tile) : ℝ :=
  match T.f with
  | .thi => (NP Q lam.whi T - P.ν * (T.sites Q).card) - sumDn (onTile Q lam T)
  | .tlo => -(NP Q lam.wlo T - P.ν * (T.sites Q).card) - sumDn (onTile Q lam T)
  | _ => -(sumDn (onTile Q lam T) : ℝ)

/-- `K_P`, unsigned number of incidences -/
def KP (Q : Box) (lam : Record) (T : Tile) : ℕ := (onTile Q lam T).length

/-- net count (B11), read inclusively with added actions () -/
def netCount (Q : Box) (lam : Record) : ℤ :=
  count Q.sites lam.whi - count Q.sites lam.wlo - sumDn lam.acts

def netParity (Q : Box) (lam : Record) : ZMod 2 :=
  parity Q.sites lam.whi - parity Q.sites lam.wlo - (lam.acts.map fun a => a.u.dpar).sum

/-! ## Tests and admission (B.D7) -/

/-- caps assigned to a tile -/
def capsOn (Q : Box) (lam : Record) (T : Tile) : List Action := (onTile Q lam T).filter fun a => decide (a.kind = .cap)

/-- R7: **the order of the caps** of a time face. B.D3 places them by the recursive rank rule, B.D4 puts these caps into the record, and Lemma B.4 (l. 693) is what
Theorem D.4 (l. 3148) and Lemma D.8' (l. 3252) use: on every dyadic tile `P` of a time face every initial and every final chronological sum of the count increments of
the caps is at most `|net_P| + 1`. Initial segments are `{t < θ}`, final segments `{θ ≤ t}`. Without it Theorem D.4 is false (`FH.S6.not_d4`). -/
def CapOrd (B : ℕ) (Q : Box) (lam : Record) : Prop := ∀ T ∈ allTiles B Q, T.f.temporal = true → ∀ θ : ℝ,
  |sumDn ((capsOn Q lam T).filter fun a => decide (a.t < θ))| ≤ |sumDn (capsOn Q lam T)| + 1 ∧
  |sumDn ((capsOn Q lam T).filter fun a => decide (θ ≤ a.t))| ≤ |sumDn (capsOn Q lam T)| + 1

/-- `M_s`: least power of two `≥ s³` -/
def Ms (s : ℝ) : ℕ := 2 ^ Nat.clog 2 ⌈s ^ 3⌉₊

/-- a record without caps -/
theorem capOrd_of_nocap {B : ℕ} {Q : Box} {lam : Record} (h : ∀ a ∈ lam.acts, a.kind ≠ .cap) : CapOrd B Q lam := by
  intro T _ _ θ
  have : capsOn Q lam T = [] := List.filter_eq_nil_iff.2 fun a ha => by
    unfold onTile at ha; simpa using h a (List.mem_filter.1 ha).1
  rw [this]; simp [sumDn]

/-- the order of the caps depends on the caps on the tiles only -/
theorem capOrd_congr {B : ℕ} {Q Q' : Box} {lam lam' : Record} (hT : allTiles B Q' = allTiles B Q) (h : ∀ T, capsOn Q' lam' T = capsOn Q lam T)
    (o : CapOrd B Q lam) : CapOrd B Q' lam' := by
  intro T a b θ; rw [h T]; exact o T (hT ▸ a) b θ

open Classical in
theorem capsOn_eq (Q : Box) (lam : Record) (T : Tile) : capsOn Q lam T = lam.caps.filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q := by
  unfold capsOn onTile Record.caps; rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun a _ => by rw [Bool.and_comm]
/-- it reads the caps only: ordinary half-actions and added actions do not matter -/
theorem capOrd_caps {B : ℕ} {Q : Box} {lam lam' : Record} (h : lam'.caps = lam.caps) (o : CapOrd B Q lam) : CapOrd B Q lam' :=
  capOrd_congr rfl (fun T => by rw [capsOn_eq, capsOn_eq, h]) o

/-- exclusion rule of B.D1 -/
def NotExcluded (Q : Box) (lam : Record) : Prop :=
  (∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) ∧ ∀ a ∈ lam.acts, a.t ≠ Q.t0 ∧ a.t ≠ Q.t1

/-- successive gaps of a list of times -/
def gaps (l : List ℝ) : List ℝ :=
  let m := l.mergeSort (fun a b => decide (a ≤ b))
  (m.zip m.tail).map fun q => q.2 - q.1

def logp (x : ℝ) : ℝ := max 0 (Real.log x)

/-- A tile is bad (test 6). Initial segments are `{t < θ}`, final segments `{θ ≤ t}`. -/
def Bad (P : Params) (h : ℝ) (Q : Box) (lam : Record) (T : Tile) : Prop :=
  if T.f.temporal then
    let w := if T.f = .tlo then lam.wlo else lam.whi
    |(NP Q w T : ℝ) - P.ν * (T.sites Q).card| > h * T.width Q ^ 2 ∨
      |flux P Q lam T| > h * T.width Q ^ 2 ∨ ¬ Mobile (T.sites Q) w
  else ∃ θ : ℝ,
    |(sumDn ((onTile Q lam T).filter fun a => decide (a.t < θ)) : ℝ)| > h * T.width Q ^ 2 ∨
    |(sumDn ((onTile Q lam T).filter fun a => decide (θ ≤ a.t)) : ℝ)| > h * T.width Q ^ 2

/-- Constants of the tests: `mult` multiplies the allowances, `h` and `C` replace `h₀`, `C₀`, `A5`
the right side of test 5. Admission is `⟨1, h₀, C₀, 1⟩`; the class `𝒜(A₅)` of D.17 is `⟨2, 2h₀, 2C₀, A₅⟩`. -/
structure Tol where
  mult : ℝ
  h : ℝ
  C : ℝ
  A5 : ℝ

def tol₀ (P : Params) : Tol := ⟨1, P.h₀, P.C₀, 1⟩
def tolD17 (P : Params) (A₅ : ℝ) : Tol := ⟨2, 2 * P.h₀, 2 * P.C₀, A₅⟩

section Tests
variable (P : Params) (c : Tol) (H : ℝ≥0∞) (Q : Box) (lam : Record)

def test1 : Prop := NotExcluded Q lam ∧ lam.caps.length ≤ Ms Q.s ∧ netParity Q lam = 0 ∧
  (H = ⊤ → netCount Q lam = 0)
def test2 : Prop :=
  ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T : ℕ) : ℝ) ≤ c.mult * Q.s ^ (2 + 3 * P.σ)
/-- R7: with the order of the caps (`CapOrd`), which the text has by construction of the record -/
def test3 : Prop := (lam.clock.Nodup ∧ CapOrd P.B Q lam) ∧
  ∀ t ∈ lam.clock, ∀ k ≤ 2 ^ lastLevel P.B Q.s, qAp P Q.s ≤ |t - tplane Q (lastLevel P.B Q.s) k|
open Classical in
def test4 : Prop := ((gaps lam.clock).map fun g => logp (qAp P Q.s / g)).sum ≤
  c.mult * if Screened P H Q.s then Q.s ^ (2 + P.σ) else Q.s ^ P.σ * TT P H Q.s / Q.s
def test5 : Prop :=
  (∑ T ∈ allTiles P.B Q, (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
    hfun (flux P Q lam T / T.width Q ^ 2)) / TT P H Q.s ≤ c.A5
open Classical in
def test6 : Prop :=
  (∀ T ∈ allTiles P.B Q, Bad P c.h Q lam T → T.width Q < Q.s ^ P.ζ) ∧
  ∑ T ∈ (allTiles P.B Q).filter (Bad P c.h Q lam), T.width Q ^ 3 ≤
    c.mult * Q.s ^ (-10 * P.σ) * TT P H Q.s
open Classical in
def test7 : Prop :=
  ∑ T ∈ (allTiles P.B Q).filter (fun T => T.width Q ≤ 3 * Q.s ^ P.ζ),
    T.width Q * max 0 (KP Q lam T - c.C * Q.s ^ (2 * P.σ) * T.width Q ^ 2) ≤
    c.mult * Q.s ^ (-10 * P.σ) * TT P H Q.s

/-- tests 1–4, and 5–7 on regular sides -/
def Passes : Prop := test1 H Q lam ∧ test2 P c Q lam ∧ test3 P Q lam ∧ test4 P c H Q lam ∧
  (¬ Screened P H Q.s → test5 P c H Q lam ∧ test6 P c H Q lam ∧ test7 P c H Q lam)
end Tests

/-- the record is geometrically consistent with the box: sites inside, times inside, feet right. -/
def WellFormed (Q : Box) (lam : Record) : Prop :=
  ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧
    (a.kind = .half → a.f.temporal = false ∧ |a.u.dn| = 1) ∧
    (a.kind ≠ .added → match a.f with
      | .x1lo => a.foot = ((a.u.x.2 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.1 = Q.x1)
      | .x1hi => a.foot = ((a.u.x.2 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.1 = Q.x1 + Q.L1 - 1)
      | .x2lo => a.foot = ((a.u.x.1 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.2 = Q.x2)
      | .x2hi => a.foot = ((a.u.x.1 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.2 = Q.x2 + Q.L2 - 1)
      | .tlo | .thi => a.foot = ((a.u.x.1 : ℝ), (a.u.x.2 : ℝ)))

/-- `λ` admitted at `(s,H)` (B.D7): no added actions. -/
def Admitted (P : Params) (H : ℝ≥0∞) (Q : Box) (lam : Record) : Prop :=
  WellFormed Q lam ∧ lam.added = [] ∧ Passes P (tol₀ P) H Q lam

/-! ## The weight of a history, with the slope factor, and the kernels (B.D2, B.D4) -/

/-- What a potential may read: a word outside and inside, and all actions with their times. -/
structure History where
  w : Word
  acts : List Timed

/-- (B.D5) `Φ = (Φ_X)`. -/
abbrev Potential := Finset Cell → History → ℝ

/-- Integrated current `X` of a history without edges: displacement of the moves in the first two
components, centred occupation in the third. Full edges are added in `FH.Marked`. -/
def current (P : Params) (Q : Box) {n : ℕ} (ev : Fin n → FreeEvent) (occ : ℝ) : Fin 3 → ℝ :=
  let disp (hor : Bool) : ℝ := ∑ i, match ev i with
    | .move _ h a _ a' _ => if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
    | .pin .. => 0
  ![disp true, disp false, occ - P.ν * Q.vol]

def amplitude (P : Params) (g : ℝ) : FreeEvent → ℝ
  | .move .. => P.τ / 2
  | .pin .. => Real.sqrt 2 * g * P.τ

/-- all actions of a history in chronological order -/
def allActs (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Timed :=
  chron (pres ++ List.ofFn fun i => ⟨ts i, (ev i).units, (ev i).isPin⟩)

/-- `∑_x ∫ n_x dt` over the box, read along the actual path -/
def occupation (Q : Box) (w : Word) (l : List Timed) : ℝ :=
  ∫ t in Q.t0..Q.t1, (count Q.sites (wordAt w l t) : ℝ)

open Classical in
/-- Weight density of one history with free events `ev` at times `ts`: amplitudes (times `τ`), the
slope factor `exp(τ μ ∑∫n)`, the field `e^{b·X}`, the potential; zero if a letter does not match. -/
def weight (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word)
    (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : ℝ≥0∞ :=
  let l := allActs pres ts ev
  let occ := occupation Q w l
  if (∀ i, (ev i).ok Q.sites) ∧ ∃ v, run l w = some v ∧ ∀ x ∈ Q.sites, v x = w' x then
    ENNReal.ofReal ((∏ i, amplitude P g (ev i)) *
      Real.exp (P.τ * P.μ * occ + ∑ i, b i * current P Q ev occ i + Φ ⟨w, l⟩))
  else 0

/-- ordered times inside the box -/
def simplex (Q : Box) (n : ℕ) : Set (Fin n → ℝ) :=
  {ts | StrictMono ts ∧ ∀ i, Q.t0 < ts i ∧ ts i < Q.t1}

/-- The kernel of `Q` with prescribed one-site actions: sum over all histories, Lebesgue measure on
ordered times. Valued in `[0,∞]`, so no convergence is presupposed. -/
def kernel (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word)
    (pres : List Timed) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev

/-- `Z_∘(λ;b)`: unmarked cap filling, with the half-actions, caps and added actions of `λ`. -/
def Zcirc (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (lam : Record) : ℝ≥0∞ :=
  kernel P g b Φ Q lam.wlo lam.whi lam.timed

/-- logarithm of a kernel, `-∞` for a zero kernel -/
def logZ (z : ℝ≥0∞) : EReal := if z = 0 then ⊥ else if z = ⊤ then ⊤ else (Real.log z.toReal : ℝ)

end FH
