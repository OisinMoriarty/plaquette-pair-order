/-
FH.Potential: admissible scalar potentials (B.D5), exteriors, regular data, added actions and condition (Q),
the class 𝒜(A₅) of Theorem D.17. No axioms, no `sorry`.
-/
import FH.Core
open scoped ENNReal
noncomputable section
namespace FH

def cellTime (j : ℤ) : Set ℝ := Set.Ico (j : ℝ) (j + 1)

open Classical in
/-- `h` and `h'` look the same inside the finite set of unit cells `X`. -/
def AgreeOn (X : Finset Cell) (h h' : History) : Prop :=
  ∀ z ∈ X, (∀ t ∈ cellTime z.2, wordAt h.w h.acts t z.1 = wordAt h'.w h'.acts t z.1) ∧
    (h.acts.filter fun a => a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1).map
        (fun a => (a.t, a.us.filter (fun u => u.x = z.1), a.pin)) =
      (h'.acts.filter fun a => a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1).map
        (fun a => (a.t, a.us.filter (fun u => u.x = z.1), a.pin))

def cdist (z z' : Cell) : ℕ :=
  max (max (z.1.1 - z'.1.1).natAbs (z.1.2 - z'.1.2).natAbs) (z.2 - z'.2).natAbs
def cdiam (X : Finset Cell) : ℕ := X.sup fun z => X.sup fun z' => cdist z z'

def Unit1.shift (a : Site) (u : Unit1) : Unit1 := ⟨(u.x.1 + a.1, u.x.2 + a.2), u.a, u.a'⟩
def History.shift (a : Site) (j : ℤ) (h : History) : History :=
  ⟨fun x => h.w (x.1 - a.1, x.2 - a.2), h.acts.map fun b => ⟨b.t + j, b.us.map (Unit1.shift a), b.pin⟩⟩
def shiftCells (a : Site) (j : ℤ) (X : Finset Cell) : Finset Cell :=
  X.image fun z => ((z.1.1 + a.1, z.1.2 + a.2), z.2 + j)

/-- the reversed one-site matrix unit -/
def Unit1.flip (u : Unit1) : Unit1 := ⟨u.x, u.a', u.a⟩
/-- time reversal `t ↦ -t`: the initial word is the old final word (`FH.History.rev`, `FH.History.grev`, `FH.B.History.rev` are the same function) -/
def History.trev (h : History) : History :=
  ⟨(run (chron h.acts) h.w).getD h.w, h.acts.map fun a => ⟨-a.t, (a.us.map Unit1.flip).reverse, a.pin⟩⟩
/-- R3: the histories for which reversal is asked: no zero matrix element, all actions at different times, none at an integer time. The other histories have measure zero or
weight zero, and there the half-open cells `[j, j+1)` and the order of `chron` are not symmetric (FH.RG_Rev, FH.RG_Zero: without these conditions only zero potentials are left) -/
structure RevSafe (h : History) : Prop where
  run : (run (chron h.acts) h.w).isSome = true
  ne : h.acts.Pairwise fun a b => a.t ≠ b.t
  int : ∀ a ∈ h.acts, ∀ j : ℤ, a.t ≠ j

/-- Admissible potential: reads only its support, norm (A1), periods, time reversal (D.0, l. 3074; R3), omission of terms reading a pin.
MODEL: axis reflections are in `PotOkM`, where they are used. -/
structure PotOk (P : Params) (Φ : Potential) : Prop where
  reads : ∀ X h h', AgreeOn X h h' → Φ X h = Φ X h'
  norm : ∃ β : Finset Cell → ℝ, (∀ X h, |Φ X h| ≤ β X) ∧
    ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ P.ε₀
  small : P.ε₀ ≤ 1
  periods : ∀ (a : Site) (j : ℤ) X h, Even a.1 → Even a.2 → Φ (shiftCells a j X) (h.shift a j) = Φ X h
  rev : ∀ X h, RevSafe h → Φ (X.image fun z => (z.1, -z.2 - 1)) h.trev = Φ X h
  nopin : ∀ X h, (∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, ∃ z ∈ X, z.1 = u.x ∧ a.t ∈ cellTime z.2) → Φ X h = 0

/-- outside history, inner actions inserted. The outside history also fixes the letters on the
sites of `Q` before `t₀`. -/
def merge (ext h : History) : History := ⟨ext.w, chron (ext.acts ++ h.acts)⟩

def Box.meets (Q : Box) (X : Finset Cell) : Prop :=
  ∃ z ∈ X, z.1 ∈ Q.sites ∧ (cellTime z.2 ∩ Set.Ioo Q.t0 Q.t1).Nonempty
def Box.inside (Q : Box) (X : Finset Cell) : Prop :=
  ∀ z ∈ X, z.1 ∈ Q.sites ∧ cellTime z.2 ⊆ Set.Icc Q.t0 Q.t1

open Classical in
/-- conditional convention (B.D4): every term whose support meets `Q`, outside history `ext` fixed -/
def PhiCond (Φ : Potential) (Q : Box) (ext : History) (h : History) : ℝ :=
  ∑' X, if Q.meets X then Φ X (merge ext h) else 0
open Classical in
/-- open convention: only terms with support inside `Q` -/
def PhiOpen (Φ : Potential) (Q : Box) (h : History) : ℝ := ∑' X, if Q.inside X then Φ X h else 0

/-- The exterior fits the box and the record: nothing of it acts inside `Q`, and it shows the two
end words at the faces. -/
structure ExtFits (Q : Box) (lam : Record) (ext : History) : Prop where
  out : ∀ a ∈ ext.acts, ∀ u ∈ a.us, ¬ (u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1)
  lo : ∀ x ∈ Q.sites, wordAt ext.w ext.acts Q.t0 x = lam.wlo x

/-- An exterior convention: conditional on `ext`, or open. -/
inductive Ext | open_ | cond (h : History)
def Ext.fits (Q : Box) (lam : Record) : Ext → Prop | .open_ => True | .cond h => ExtFits Q lam h
def PhiOn (Φ : Potential) (Q : Box) : Ext → History → ℝ
  | .open_ => PhiOpen Φ Q
  | .cond h => PhiCond Φ Q h

/-! ## Added actions of Theorem D.17 -/

/-- `κ_ad = h₀/4` -/
def κad (P : Params) : ℝ := P.h₀ / 4

/-- number of added actions on a tile -/
def nAdded (Q : Box) (lam : Record) (T : Tile) : ℕ :=
  ((onTile Q lam T).filter fun a => a.kind = .added).length

/-- condition (Q) -/
def CondQ (P : Params) (Q : Box) (lam : Record) : Prop :=
  ∀ T ∈ allTiles P.B Q, (nAdded Q lam T : ℝ) ≤ κad P * T.width Q ^ 2 + 1

/-- distance of a site-time from a face, and tangential coordinates -/
def faceDepth (Q : Box) (f : Face) (x : Site) (t : ℝ) : ℝ := match f with
  | .x1lo => x.1 - Q.x1 | .x1hi => Q.x1 + Q.L1 - 1 - x.1
  | .x2lo => x.2 - Q.x2 | .x2hi => Q.x2 + Q.L2 - 1 - x.2
  | .tlo => t - Q.t0 | .thi => Q.t1 - t
def faceFoot (f : Face) (x : Site) (t : ℝ) : ℝ × ℝ := match f with
  | .x1lo | .x1hi => ((x.2 : ℝ), t) | .x2lo | .x2hi => ((x.1 : ℝ), t) | _ => ((x.1 : ℝ), (x.2 : ℝ))

/-- Added actions: pin letters, within distance 4 of their elementary tile and in the elementary cell
over it, times at distance `D^{-Csep}` from each other, the clock list and the elementary time planes.
MODEL: "in the elementary cell over the tile" is encoded as: the orthogonal foot lies in the same tile. -/
structure AddedOk (P : Params) (Csep : ℝ) (Q : Box) (lam : Record) : Prop where
  pin : ∀ a ∈ lam.added, pinMove a.u.a a.u.a' = true
  near : ∀ a ∈ lam.added, 0 ≤ faceDepth Q a.f a.u.x a.t ∧ faceDepth Q a.f a.u.x a.t ≤ 4
  foot : ∀ a ∈ lam.added, a.foot = faceFoot a.f a.u.x a.t
  sepSelf : lam.added.Pairwise fun a b => Q.s ^ (-Csep) ≤ |a.t - b.t|
  sepClock : ∀ a ∈ lam.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|
  sepPlane : ∀ a ∈ lam.added, ∀ k ≤ 2 ^ lastLevel P.B Q.s,
    Q.s ^ (-Csep) ≤ |a.t - tplane Q (lastLevel P.B Q.s) k|
  condQ : CondQ P Q lam

/-- the class `𝒜(A₅)` of Theorem D.17, at `H = ∞` -/
structure ClassA (P : Params) (A₅ Csep : ℝ) (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  tests : Passes P (tolD17 P A₅) ⊤ Q lam
  added : AddedOk P Csep Q lam

/-- `S`-type statement form: along any sequence of sides tending to infinity. -/
def upper (Z : ℝ≥0∞) (x : ℝ) : Prop := logZ Z ≤ (x : EReal)
def lower (x : ℝ) (Z : ℝ≥0∞) : Prop := (x : EReal) ≤ logZ Z

end FH
