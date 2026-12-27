/-
FH.F_Defs: definitions of Parts B and F that FH.Core and FH.Potential lack: prescribed graphs, the graph kernel, caps,
candidates and their law, flags, weighted kernels, rates, fields, assertions F and P, S-prior, witnesses,
currents, geometric flux, dyadic flux systems and the obstacle cost. No axioms, no `sorry`. MODEL marks a choice.
-/
import FH.Potential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

/-- Points of space-time: two spatial coordinates and time. -/
abbrev V3 := ℝ × ℝ × ℝ
/-- Euclidean norm of a field value or current. -/
def n3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)
/-- real number to `[0,∞]` -/
abbrev er (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x

/-! ## Prescribed graphs (B.D3) -/

/-- A station, or a physical node with matrix unit `a → a'`, source `src`. `base = some j` marks a
cap already based at `j`; original physical nodes have `none`. -/
inductive Node
  | station (x : Site) (j : ℤ)
  | phys (x : Site) (u : ℝ) (a a' : Letter) (src : ℤ) (base : Option ℤ)

namespace Node
def site : Node → Site | station x _ => x | phys x .. => x
def time : Node → ℝ | station _ j => j | phys _ u .. => u
def src : Node → ℤ | station .. => 0 | phys _ _ _ _ s _ => s
def dn : Node → ℤ | station .. => 0 | phys _ _ a a' _ _ => a'.n - a.n
def dpar : Node → ZMod 2 | station .. => 0 | phys _ _ a a' _ _ => a'.par - a.par
def isPhys : Node → Bool | station .. => false | phys .. => true
def base? : Node → Option ℤ | station _ j => some j | phys _ _ _ _ _ b => b
/-- the action of a physical node; a node with a source is a prescribed pin -/
def timed? : Node → Option Timed
  | station .. => none | phys x u a a' s _ => some ⟨u, [⟨x, a, a'⟩], s != 0⟩
/-- inside a box, sites and open time interval -/
def In (Q : Box) (v : Node) : Prop := v.site ∈ Q.sites ∧ Q.t0 < v.time ∧ v.time < Q.t1
end Node

/-- An oriented edge with its label, original ends (immutable), location and charge. The current ends
are nodes of the graph; after recuts they may differ from the original ends in time. -/
structure GEdge (N : ℕ) where
  tl : Fin N
  hd : Fin N
  ne : ℤ
  pe : ZMod 2
  tl₀ : Site × ℝ
  hd₀ : Site × ℝ
  /-- the location is the original head (`true`) or tail -/
  locHd : Bool
  charge : ℝ

def GEdge.loc {N} (e : GEdge N) : Site × ℝ := if e.locHd then e.hd₀ else e.tl₀

structure Graph where
  N : ℕ
  node : Fin N → Node
  E : ℕ
  edge : Fin E → GEdge N

def Graph.empty : Graph := ⟨0, Fin.elim0, 0, Fin.elim0⟩

/-- the three original kinds of edges, in either orientation -/
def EdgeKind (p q : Site × ℝ) : Prop :=
  (adjacent p.1 q.1 ∧ p.2 = q.2 ∧ ∃ j : ℤ, p.2 = j) ∨
  (p.1 = q.1 ∧ ∃ j : ℤ, (p.2 = j ∧ q.2 = j + 1) ∨ (q.2 = j ∧ p.2 = j + 1)) ∨
  (p.1 = q.1 ∧ ((p.2 = ⌊q.2⌋ ∨ p.2 = ⌈q.2⌉) ∨ (q.2 = ⌊p.2⌋ ∨ q.2 = ⌈p.2⌉)))

open Classical in
/-- the local rule (B2) at a node -/
def LocalRule (G : Graph) (v : Fin G.N) : Prop :=
  (∑ e, if (G.edge e).hd = v then (G.edge e).ne else 0) -
      (∑ e, if (G.edge e).tl = v then (G.edge e).ne else 0) = (G.node v).dn - (G.node v).src ∧
  (∑ e, ((if (G.edge e).hd = v then (G.edge e).pe else 0) +
      (if (G.edge e).tl = v then (G.edge e).pe else 0))) = (G.node v).dpar

/-- both ends inside -/
def Full (Q : Box) (G : Graph) (e : Fin G.E) : Prop :=
  (G.node (G.edge e).tl).In Q ∧ (G.node (G.edge e).hd).In Q
/-- exactly one end inside. In the kernel of `Q` such an edge is loose. -/
def Crossing (Q : Box) (G : Graph) (e : Fin G.E) : Prop :=
  ¬ ((G.node (G.edge e).tl).In Q ↔ (G.node (G.edge e).hd).In Q)

open Classical in
/-- number of full edges `k` -/
def nFull (Q : Box) (G : Graph) : ℕ := (Finset.univ.filter (Full Q G)).card

/-- A graph allowed in the kernel of `Q` (B.D3): labels, sources (a source has a pin letter and its
sign), kinds, sites kept, ends within time `1+η/2` of the original ones (Lemma B.3(1)), an edge at each physical node,
caps have one edge, distinct sites at equal times, and (B2). MODEL: (B2) is asked at the nodes inside `Q`; nodes outside do not enter the kernel. -/
structure GraphOk (Q : Box) (G : Graph) : Prop where
  lab : ∀ e, (G.edge e).ne = -1 ∨ (G.edge e).ne = 0 ∨ (G.edge e).ne = 1
  kind : ∀ e, EdgeKind (G.edge e).tl₀ (G.edge e).hd₀
  ends : ∀ e, (G.node (G.edge e).tl).site = (G.edge e).tl₀.1 ∧
    (G.node (G.edge e).hd).site = (G.edge e).hd₀.1 ∧
    |(G.node (G.edge e).tl).time - (G.edge e).tl₀.2| ≤ 1 + η / 2 ∧
    |(G.node (G.edge e).hd).time - (G.edge e).hd₀.2| ≤ 1 + η / 2
  src : ∀ v x u a a' s b, G.node v = .phys x u a a' s b →
    s = 0 ∨ s = 1 ∨ s = -1
  inc : ∀ v, (G.node v).isPhys = true → ∃ e, (G.edge e).tl = v ∨ (G.edge e).hd = v
  cap : ∀ v x u a a' s j, G.node v = .phys x u a a' s (some j) →
    s = 0 ∧ ∃! e, (G.edge e).tl = v ∨ (G.edge e).hd = v
  dist : ∀ v v', v ≠ v' → (G.node v).isPhys = true → (G.node v').isPhys = true →
    (G.node v).site = (G.node v').site → (G.node v).time ≠ (G.node v').time
  rule : ∀ v, (G.node v).In Q → LocalRule G v

/-! ## Caps of a cube (B.D3) -/

/-- Ranks of the crossing edges. MODEL: the recursive order of B.D3 is not encoded; every rule with the
property `RankOk` is allowed, one fixed rule for all kernels. Part F uses Lemma B.3(4) only. -/
abbrev RankRule := Box → (G : Graph) → Fin G.E → ℕ
open Classical in
def RankOk (rk : RankRule) : Prop := ∀ Q G, (Finset.univ.filter (Crossing Q G)).card ≤ Ms Q.s →
  (∀ e, Crossing Q G e → 1 ≤ rk Q G e ∧ rk Q G e ≤ Ms Q.s) ∧
  ∀ e e', Crossing Q G e → Crossing Q G e' → rk Q G e = rk Q G e' → e = e'

/-- base of the inner end -/
def baseOf (Q : Box) (v : Node) : ℤ := match v.base? with
  | some j => j
  | none => if Q.ph.rev then
      (if Q.t0 < (⌈v.time⌉ : ℝ) ∧ (⌈v.time⌉ : ℝ) < Q.t1 then ⌈v.time⌉ else ⌊v.time⌋)
    else (if Q.t0 < (⌊v.time⌋ : ℝ) ∧ (⌊v.time⌋ : ℝ) < Q.t1 then ⌊v.time⌋ else ⌈v.time⌉)

/-- slot (B3) -/
def capTime (Q : Box) (j : ℤ) (l : ℕ) : ℝ :=
  j + (if Q.ph.rev then -1 else 1) * (η * l / (2 * (Ms Q.s + 1)))

/-- cap letters for the increment `(n,π)` -/
def capLetters (rev : Bool) (n : ℤ) (π : ZMod 2) : Letter × Letter :=
  if n = 1 then (.e, if π = 0 then .c else .s) else if n = -1 then (if π = 0 then .c else .s, .e)
  else if π = 0 then (.e, .e) else if rev then (.s, .c) else (.c, .s)

/-- face crossed, read from the outer end; unique under the exclusion rule (Lemma B.3(3)) -/
def faceOut (Q : Box) (v : Node) : Face :=
  if v.site.1 < Q.x1 then .x1lo else if Q.x1 + Q.L1 ≤ v.site.1 then .x1hi
  else if v.site.2 < Q.x2 then .x2lo else if Q.x2 + Q.L2 ≤ v.site.2 then .x2hi
  else if v.time ≤ Q.t0 then .tlo else .thi

open Classical in
/-- the cap of a crossing edge -/
def capOf (rk : RankRule) (Q : Box) (G : Graph) (e : Fin G.E) : Action :=
  let E := G.edge e
  let hin : Prop := (G.node E.hd).In Q
  let vin := if hin then G.node E.hd else G.node E.tl
  let vout := if hin then G.node E.tl else G.node E.hd
  let n := if hin then E.ne else -E.ne
  let l := capLetters Q.ph.rev n E.pe
  let t := capTime Q (baseOf Q vin) (rk Q G e)
  let f := faceOut Q vout
  ⟨t, ⟨vin.site, l.1, l.2⟩, f, faceFoot f vin.site t, .cap⟩
open Classical in
def capsOf (rk : RankRule) (Q : Box) (G : Graph) : List Action :=
  ((List.finRange G.E).filter fun e => decide (Crossing Q G e)).map (capOf rk Q G)

/-! ## Potentials that read markers, exteriors (B.D4, B.D5) -/

/-- Positions of stations and of edge ends. MODEL: `FH.History` cannot show them, so potentials get
them as a second argument. The action of a physical node is in the history. -/
abbrev Marks := List (Site × ℝ)
abbrev MPot := Finset Cell → History → Marks → ℝ
def Graph.marks (G : Graph) : Marks :=
  ((List.finRange G.N).filter fun v => !(G.node v).isPhys).map
      (fun v => ((G.node v).site, (G.node v).time)) ++
    (List.finRange G.E).flatMap fun e =>
      [((G.node (G.edge e).tl).site, (G.node (G.edge e).tl).time),
       ((G.node (G.edge e).hd).site, (G.node (G.edge e).hd).time)]

/-- time reversal `t ↦ -t` and first-axis, second-axis reflection of histories, cells and markers -/
def Unit1.tr (u : Unit1) : Unit1 := ⟨u.x, u.a', u.a⟩
def History.rev (h : History) : History :=
  ⟨(run (chron h.acts) h.w).getD h.w, h.acts.map fun a => ⟨-a.t, (a.us.map Unit1.tr).reverse, a.pin⟩⟩
def reflSite (ax : Bool) (x : Site) : Site := if ax then (-x.1, x.2) else (x.1, -x.2)
def History.refl (ax : Bool) (h : History) : History :=
  ⟨fun x => h.w (reflSite ax x), h.acts.map fun a =>
    ⟨a.t, a.us.map fun u => ⟨reflSite ax u.x, u.a, u.a'⟩, a.pin⟩⟩

open Classical in
/-- Admissible potential, B.D5: reads only `X`, norm (A1), periods, reversal, reflections, no term reads a pin. -/
structure PotOkM (ε₀ : ℝ) (Φ : MPot) : Prop where
  reads : ∀ X h h' m m', AgreeOn X h h' →
    m.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = m'.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) →
    Φ X h m = Φ X h' m'
  norm : ∃ β : Finset Cell → ℝ, (∀ X h m, |Φ X h m| ≤ β X) ∧
    ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε₀
  small : ε₀ ≤ 1
  periods : ∀ (a : Site) (j : ℤ) X h m, Even a.1 → Even a.2 →
    Φ (shiftCells a j X) (h.shift a j) (m.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + j)) = Φ X h m
  /-- C.11(c), F.0 (l. 3555), G.10 step 1. R3: only for `RevSafe` histories; all markers, also at integer times (stations). A term that reads a station at time `j` must therefore have both
  cells `[j-1,j)`, `[j,j+1)` in its support -/
  rev : ∀ X h m, RevSafe h → Φ (X.image fun z => (z.1, -z.2 - 1)) h.rev (m.map fun p => (p.1, -p.2)) = Φ X h m
  refl : ∀ ax X h m, Φ (X.image fun z => (reflSite ax z.1, z.2)) (h.refl ax)
    (m.map fun p => (reflSite ax p.1, p.2)) = Φ X h m
  nopin : ∀ X h m, (∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, ∃ z ∈ X, z.1 = u.x ∧ a.t ∈ cellTime z.2) →
    Φ X h m = 0
  /-- C.0 (l. 1238): measurable, here in the times of the actions -/
  meas : ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool),
    Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m

/-- exterior: open, or a fixed outside history with its markers -/
inductive ExtM | open_ | cond (h : History) (m : Marks)
def ExtM.fits (Q : Box) (lam : Record) : ExtM → Prop
  | .open_ => True | .cond h _ => ExtFits Q lam h
open Classical in
def PhiOnM (Φ : MPot) (Q : Box) : ExtM → Marks → History → ℝ
  | .open_, m => fun h => ∑' X, if Q.inside X then Φ X h m else 0
  | .cond h₀ m₀, m => fun h => ∑' X, if Q.meets X then Φ X (merge h₀ h) (m₀ ++ m) else 0

/-! ## Kernels with a functional; graph kernel; unmarked filling -/

/-- the list of free events of a history: number, times, labels -/
abbrev FreeList := Σ n : ℕ, (Fin n → ℝ) × (Fin n → FreeEvent)

/-- the kernel of `FH.Core` with a functional `f ≥ 0` of the free events inserted -/
def kernelF (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word)
    (pres : List Timed) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
    ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev * f ⟨n, ts, ev⟩

open Classical in
/-- actions read by the graph kernel: half-actions of the wall (no caps) and the nodes of `G` in `Q` -/
def presG (Q : Box) (lam : Record) (G : Graph) : List Timed :=
  (lam.acts.filter fun a => a.kind ≠ .cap).map (fun a => ⟨a.t, [a.u], false⟩) ++
    ((List.finRange G.N).filter fun v => decide ((G.node v).In Q)).filterMap fun v => (G.node v).timed?

open Classical in
/-- number of prescribed pins in `Q`, and the sum of their signs -/
def nSrc (Q : Box) (G : Graph) : ℕ :=
  (Finset.univ.filter fun v => (G.node v).In Q ∧ (G.node v).src ≠ 0).card
open Classical in
def sSrc (Q : Box) (G : Graph) : ℤ := ∑ v, if (G.node v).In Q then (G.node v).src else 0

/-- coordinates of a site-time relative to the corner of `Q`, in units of `D` -/
def rel (Q : Box) (D : ℝ) (x : Site) (t : ℝ) : V3 :=
  (((x.1 : ℝ) - Q.x1) / D, ((x.2 : ℝ) - Q.x2) / D, (t - Q.t0) / D)

open Classical in
/-- Displacement of the full edges against a field, evaluated at the location of the edge. -/
def edgeX (Q : Box) (D : ℝ) (G : Graph) (f : V3 → Fin 3 → ℝ) : ℝ :=
  ∑ e, if Full Q G e then
    let E := G.edge e
    let a := G.node E.tl
    let c := G.node E.hd
    let v := f (rel Q D E.loc.1 E.loc.2)
    (E.ne : ℝ) * (((c.site.1 - a.site.1 : ℤ) : ℝ) * v 0 + ((c.site.2 - a.site.2 : ℤ) : ℝ) * v 1 +
      (c.time - a.time) * v 2) else 0

/-- `Z_G(λ;b;f)` (B.D4) with pin activity `g`, flags not included. -/
def ZG (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM) (Q : Box) (lam : Record)
    (G : Graph) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  er (g ^ nSrc Q G * Real.exp (edgeX Q 1 G fun _ => b)) *
    kernelF P g b (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) f

/-- `Z_∘(λ;b;f)`: exactly the caps (and added actions) act. MODEL: no markers; a cap is visible to `Φ` through its action. -/
def ZoF (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM) (Q : Box) (lam : Record)
    (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  kernelF P g b (PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed f
abbrev Zo (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM) (Q : Box) (lam : Record) :=
  ZoF P g b Φ ext Q lam fun _ => 1

/-! ## Counts and currents of a history -/

/-- A marked history in `Q`: wall, graph, free events. `caps = true` for a history of `Z_∘`. -/
structure MHist where
  Q : Box
  lam : Record
  G : Graph
  fl : FreeList
  caps : Bool := false

namespace MHist
variable (h : MHist)
def pres : List Timed := if h.caps then h.lam.timed else presG h.Q h.lam h.G
def word (t : ℝ) : Word := wordAt h.lam.wlo (allActs h.pres h.fl.2.1 h.fl.2.2) t
end MHist

def nMoves (fl : FreeList) : ℕ := (Finset.univ.filter fun i => (fl.2.2 i).isPin = false).card
def nPins (fl : FreeList) : ℕ := (Finset.univ.filter fun i => (fl.2.2 i).isPin = true).card
/-- `M`: pins inside, free and prescribed -/
def MHist.M (h : MHist) : ℕ := nPins h.fl + nSrc h.Q h.G

/-- origin of a move: the site that loses the unit of count; the other end; and the site data -/
def moveOrigin : FreeEvent → Option (Site × Site)
  | .move x h a _ a' _ => if a'.n < a.n then some (x, nbr x h) else some (nbr x h, x)
  | .pin .. => none

/-- Integrated current against a field `f` of scaled coordinates, `X_D(f)`; conventions of F.5: a move
at its origin, an edge at its location, occupation exactly. -/
def Xf (P : Params) (D : ℝ) (h : MHist) (f : V3 → Fin 3 → ℝ) : ℝ :=
  (∑ i, match moveOrigin (h.fl.2.2 i) with
    | some (x, y) => ((y.1 - x.1 : ℤ) : ℝ) * f (rel h.Q D x (h.fl.2.1 i)) 0 +
        ((y.2 - x.2 : ℤ) : ℝ) * f (rel h.Q D x (h.fl.2.1 i)) 1
    | none => 0) +
  (∑ x ∈ h.Q.sites, ∫ t in h.Q.t0..h.Q.t1, (((h.word t x).n : ℝ) - P.ν) * f (rel h.Q D x t) 2) +
  if h.caps then 0 else edgeX h.Q D h.G f

open Classical in
/-- `J(S)`, `S` in coordinates relative to the corner of `Q` -/
def Jof (P : Params) (h : MHist) (S : Set V3) : Fin 3 → ℝ :=
  fun i => Xf P 1 h fun z k => if k = i ∧ z ∈ S then 1 else 0

open Classical in
/-- moves whose origin is in the unit cell `z` -/
def nCell (fl : FreeList) (z : Cell) : ℕ :=
  (Finset.univ.filter fun i => ∃ y, moveOrigin (fl.2.2 i) = some (z.1, y) ∧ ⌊fl.2.1 i⌋ = z.2).card

/-! ## Candidates, placements, exclusion, geometric flux (B.D1, B.D8, F.11′) -/

def rndR (o : ℤ) (up : Bool) (y : ℝ) : ℤ :=
  if up then o + b₀ * ⌈(y - o) / b₀⌉ else o + b₀ * ⌊(y - o) / b₀⌋
/-- `L_u`: nearest multiple of `b₀` -/
def Lof (u : ℝ) : ℕ := b₀ * ⌊u / b₀ + 1 / 2⌋₊

/-- the candidate of side `u` centred at `x` plus the shift `v`, spatial corner rounded -/
def cand (ph : Phase) (x : V3) (u : ℝ) (v : V3) : Box where
  x1 := rndR ph.o.1 ph.up1 (x.1 + 1 / 2 + v.1 - Lof u / 2)
  x2 := rndR ph.o.2 ph.up2 (x.2.1 + 1 / 2 + v.2.1 - Lof u / 2)
  L1 := Lof u
  L2 := Lof u
  t0 := x.2.2 + v.2.2 - u / 2
  len := if 0 < u then u else 1
  s := u
  ph := ph
  hlen := by split <;> [assumption; exact one_pos]

def cubeS (κ u : ℝ) : Set V3 := Set.Icc (-(κ * u)) (κ * u) ×ˢ (Set.Icc (-(κ * u)) (κ * u) ×ˢ Set.Icc (-(κ * u)) (κ * u))
/-- mean over the three independent uniform shifts in `[-κu, κu]`; `κ = 1/8` in B.D1 -/
def placeE (κ u : ℝ) (f : V3 → ℝ≥0∞) : ℝ≥0∞ := (volume (cubeS κ u))⁻¹ * ∫⁻ v in cubeS κ u, f v

open Classical in
/-- half-actions of the free moves of a history that cross a spatial face of `Q'` -/
def halves (Q' : Box) (fl : FreeList) : List Action :=
  (List.finRange fl.1).flatMap fun i =>
    let t := fl.2.1 i
    match fl.2.2 i with
    | .move x h a b a' b' =>
      if Q'.t0 < t ∧ t < Q'.t1 then
        if x ∈ Q'.sites ∧ nbr x h ∉ Q'.sites then
          let f := if h then Face.x1hi else Face.x2hi
          [⟨t, ⟨x, a, a'⟩, f, faceFoot f x t, .half⟩]
        else if x ∉ Q'.sites ∧ nbr x h ∈ Q'.sites then
          let f := if h then Face.x1lo else Face.x2lo
          [⟨t, ⟨nbr x h, b, b'⟩, f, faceFoot f (nbr x h) t, .half⟩]
        else []
      else []
    | .pin .. => []

/-- wall record that a history induces on an inner cube -/
def candRec (rk : RankRule) (h : MHist) (Q' : Box) : Record :=
  ⟨h.word Q'.t0, h.word Q'.t1, halves Q' h.fl ++ capsOf rk Q' h.G⟩

def pt (v : Node) : V3 := (v.site.1, v.site.2, v.time)
/-- position of the plane of a face (between sites) and the coordinate normal to it; sign of the inside -/
def facePlane (Q : Box) : Face → ℝ
  | .x1lo => Q.x1 - 1 / 2 | .x1hi => Q.x1 + Q.L1 - 1 / 2 | .x2lo => Q.x2 - 1 / 2
  | .x2hi => Q.x2 + Q.L2 - 1 / 2 | .tlo => Q.t0 | .thi => Q.t1
def nrm (f : Face) (z : V3) : ℝ := match f with
  | .x1lo | .x1hi => z.1 | .x2lo | .x2hi => z.2.1 | .tlo | .thi => z.2.2
def inw : Face → ℝ | .x1lo => 1 | .x2lo => 1 | .tlo => 1 | _ => -1
/-- tangential coordinates; spatial ones moved by `1/2`, so that they compare with integer planes -/
def tang (f : Face) (z : V3) : ℝ × ℝ := match f with
  | .x1lo | .x1hi => (z.2.1 + 1 / 2, z.2.2) | .x2lo | .x2hi => (z.1 + 1 / 2, z.2.2)
  | .tlo | .thi => (z.1 + 1 / 2, z.2.1 + 1 / 2)

open Classical in
/-- signed crossing of a tile by the straight segment `A → B`: `+1` leaving, `-1` entering, else `0` -/
def segCross (Q : Box) (T : Tile) (A B : V3) : ℤ :=
  let sA := inw T.f * (nrm T.f A - facePlane Q T.f)
  let sB := inw T.f * (nrm T.f B - facePlane Q T.f)
  let θ := sA / (sA - sB)
  let z : V3 := (A.1 + θ * (B.1 - A.1), A.2.1 + θ * (B.2.1 - A.2.1), A.2.2 + θ * (B.2.2 - A.2.2))
  if tang T.f z ∈ T.region Q then (if 0 < sA ∧ sB ≤ 0 then 1 else if sA ≤ 0 ∧ 0 < sB then -1 else 0) else 0

/-- `F_P^geo` of Lemma F.11′ -/
def geoFlux (P : Params) (h : MHist) (Q' : Box) (T : Tile) : ℝ :=
  (match T.f with
    | .thi => (NP Q' (h.word Q'.t1) T : ℝ) - P.ν * (T.sites Q').card
    | .tlo => -((NP Q' (h.word Q'.t0) T : ℝ) - P.ν * (T.sites Q').card)
    | _ => 0) +
  (∑ e, (h.G.edge e).ne * segCross Q' T (pt (h.G.node (h.G.edge e).tl)) (pt (h.G.node (h.G.edge e).hd)) : ℤ) +
  (∑ i, match moveOrigin (h.fl.2.2 i) with
    | some (x, y) => segCross Q' T (x.1, x.2, h.fl.2.1 i) (y.1, y.2, h.fl.2.1 i)
    | none => 0 : ℤ)

open Classical in
/-- `F_P` of a candidate with the Convention of F.11′: B.D7 if not excluded, geometric if excluded -/
def Fc (rk : RankRule) (P : Params) (h : MHist) (Q' : Box) (T : Tile) : ℝ :=
  if NotExcluded Q' (candRec rk h Q') then flux P Q' (candRec rk h Q') T else geoFlux P h Q' T

/-! ## Flags (B.D8) and weighted kernels (B.D9) -/

inductive FlagMode | half | trials | both
/-- A flag or extra test: centre, scale, reward coefficient, definition used, fixed or random side,
law of its phase. -/
structure Flag where
  x : V3
  r : ℝ
  rho : ℝ
  mode : FlagMode
  rnd : Bool
  law : Phase → ℝ≥0∞

/-- mean over one trial placement -/
def Flag.avg (F : Flag) (f : Box → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ph, F.law ph * if F.rnd then (er F.r)⁻¹ * ∫⁻ u in Set.Icc F.r (2 * F.r),
      placeE (1 / 8) u fun v => f (cand ph F.x u v)
    else placeE (1 / 8) F.r fun v => f (cand ph F.x F.r v)

open Classical in
/-- fraction of admitted placements in a history, tests with parameter `H` -/
def Flag.padm (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag) (h : MHist) : ℝ≥0∞ :=
  F.avg fun Q' => if Admitted P H Q' (candRec rk h Q') then 1 else 0

open Classical in
/-- Conditional probability of the flag given the history. MODEL: the trial lists are independent of
each other and of the history, so they are integrated out: no admitted trial among
`m_r = ⌈T_r²⌉` has probability `(1-p)^{m_r}`. -/
def Flag.prob (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag) (h : MHist) : ℝ≥0∞ :=
  let p := F.padm rk P H h
  let m := ⌈TT P H F.r ^ 2⌉₊
  match F.mode with
  | .half => if p < 1 / 2 then 1 else 0
  | .trials => (1 - p) ^ m
  | .both => if p < 1 / 2 then 1 else (1 - p) ^ m

def Q3 (z : V3) (a : ℝ) : Set V3 := {y | |y.1 - z.1| ≤ a ∧ |y.2.1 - z.2.1| ≤ a ∧ |y.2.2 - z.2.2| ≤ a}
/-- the box as a subset of space-time, faces between sites -/
def Box.set (Q : Box) : Set V3 := {y | (Q.x1 : ℝ) - 1 / 2 ≤ y.1 ∧ y.1 ≤ Q.x1 + Q.L1 - 1 / 2 ∧
  (Q.x2 : ℝ) - 1 / 2 ≤ y.2.1 ∧ y.2.1 ≤ Q.x2 + Q.L2 - 1 / 2 ∧ Q.t0 ≤ y.2.2 ∧ y.2.2 ≤ Q.t1}
/-- `x` has depth at least `a` in `Q` -/
def Box.deep (Q : Box) (x : V3) (a : ℝ) : Prop := Q3 x a ⊆ Q.set

/-- a family of flags allowed at side `s`: scales, disjoint reserved balls in `Q`, coefficients, laws -/
structure FlagsOk (P : Params) (r₀ s : ℝ) (Q : Box) (Fl : List Flag) : Prop where
  scale : ∀ F ∈ Fl, r₀ ≤ F.r ∧ F.r ≤ s / P.K
  inside : ∀ F ∈ Fl, Q3 F.x (16 * F.r) ⊆ Q.set
  disj : Fl.Pairwise fun F F' => Disjoint (Q3 F.x (16 * F.r)) (Q3 F'.x (16 * F'.r))
  coef : ∀ F ∈ Fl, 0 ≤ F.rho ∧ F.rho ≤ 1 + s ^ (-P.δ)
  law : ∀ F ∈ Fl, ∑' ph, F.law ph = 1

open Classical in
/-- `𝒵_{G,ℱ}(λ;b;f)` (B8) -/
def Zw (rk : RankRule) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM) (Q : Box) (lam : Record)
    (G : Graph) (H : ℝ≥0∞) (Fl : List Flag) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  er (Real.exp (-(∑ e, if Full Q G e then (G.edge e).charge else 0) +
    (Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum)) *
  ZG P g b Φ ext Q lam G fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod * f fl

/-- (B9), both-infinite case included -/
def B9 (P : Params) (s : ℝ) (H Hact : ℝ≥0∞) : Prop := er (1 - s ^ (-P.δ)) * H ≤ Hact ∧ Hact ≤ H
/-- (B10) -/
def B10 (P : Params) (s : ℝ) (H : ℝ≥0∞) (b : Fin 3 → ℝ) : Prop :=
  n3 b ≤ min (s ^ (-P.γ)) (s ^ (-P.δ) * amp P H s)

/-- "unrestricted wall" and "record without proposed caps": any words, any finite list of matrix units in
an outer strip of width 16, no caps, no added actions -/
def Unrestr (Q : Box) (lam : Record) : Prop := ∀ a ∈ lam.acts, a.kind = .half ∧ a.u.x ∈ Q.sites ∧
  Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∃ f, faceDepth Q f a.u.x a.t ≤ 16

/-- Caps lie near their face. `FH.Core.WellFormed` does not say so; for caps of a graph it follows from Lemma B.3
(an end is within 4 of the location of its edge). It is added wherever a wall is given without its graph. -/
def CapsNear (Q : Box) (lam : Record) : Prop := ∀ a ∈ lam.acts, a.kind = .cap → faceDepth Q a.f a.u.x a.t ≤ 8
/-- admitted wall record given without a graph -/
def Adm (P : Params) (H : ℝ≥0∞) (Q : Box) (lam : Record) : Prop := Admitted P H Q lam ∧ CapsNear Q lam

/-! ## Constants fixed before the side, standing hypotheses, assertions F and P, S-prior (F.0) -/

/-- Constants of items 1–3 of 0.8 used in Part F. `P₀` carries `τ γ σ ζ θ₁ p₁ h₀ C₀ 𝖡 K`; its other
fields are not used. -/
structure Fixd where
  P₀ : Params
  η₀ : ℝ
  κ₁ : ℝ
  κd : ℝ
  /-- `c₁^*` of (F2) -/
  c₁ : ℝ
  d : ℝ
  cgap : ℝ
  C₁ : ℝ
  C₂ : ℝ
  Cadm : ℝ
  /-- constant and threshold of Theorem D.4 -/
  C4 : ℝ
  /-- constant in `|μ|, |ν-1|², |p-p_*| ≤ C ε₀`, and the unperturbed pressure `p_*` -/
  Cst : ℝ
  pst : ℝ

/-- `c_* = (4K²+8)^{-ξ₁}` -/
def cstar (P : Params) : ℝ := (4 * (P.K : ℝ) ^ 2 + 8) ^ (-P.ξ₁)

/-- (F2), with the consequences of Lemma 0.2 that Part F quotes; `K` a power of two, `K ≥ 256`, `K ≥ 8/d`. -/
structure FixOk (X : Fixd) : Prop where
  g1 : (1 - X.η₀) / 2 < X.P₀.γ
  g2 : X.P₀.γ < 1 / 2
  g3 : X.P₀.γ < X.P₀.p₁ * (1 - X.P₀.γ)
  g4 : 3 * X.P₀.θ₁ + X.P₀.ξ₁ < 1
  g5 : X.P₀.ξ₁ < X.κ₁ ∧ 4 * X.P₀.γ ^ 2 / (3 * X.P₀.p₁) < X.κ₁ ∧ X.κ₁ < X.P₀.γ / X.P₀.p₁
  g6 : X.κ₁ * X.P₀.p₁ + X.P₀.δ < X.P₀.γ
  g7 : 0 < X.c₁ ∧ X.c₁ < 1 - 2 * X.P₀.γ ∧ X.c₁ < (1 - X.P₀.p₁) * X.P₀.ξ₁
  g8 : 0 < X.κd ∧ X.κd < X.c₁ / 20
  g9 : 2 * (X.P₀.γ + X.P₀.δ) < 1 - X.P₀.σ
  g10 : X.P₀.ζ = 1 - X.P₀.θ₁ / 2
  g11 : 0 < X.P₀.σ ∧ 50 * X.P₀.σ < 1 - 2 * X.P₀.γ ∧ 50 * X.P₀.σ < 1 - X.P₀.ζ ∧
    50 * X.P₀.σ < 3 * X.P₀.ζ - 2 ∧ 50 * X.P₀.σ < X.P₀.θ₁ ∧ 50 * X.P₀.σ < X.P₀.ξ₁ ∧ 50 * X.P₀.σ < X.κd
  g12 : 0 < X.P₀.p₁ ∧ X.P₀.p₁ < 1 ∧ X.P₀.θ₁ < X.P₀.γ
  pos : 0 < X.P₀.h₀ ∧ 0 < X.P₀.C₀ ∧ 0 < X.η₀ ∧ 0 < X.C₁ ∧ 1 ≤ X.C₂ ∧ 0 < X.Cadm ∧ 0 < X.C4 ∧ 0 < X.Cst ∧ 0 < X.pst
  dd : 0 < X.d ∧ X.d ≤ 1 / 20
  gap : 0 < X.cgap ∧ X.cgap ≤ min (8 * X.d) (1 / 4)
  kk : (∃ n, X.P₀.K = 2 ^ n) ∧ 256 ≤ X.P₀.K ∧ 8 / X.d ≤ X.P₀.K
  bb : (b₀ ∣ X.P₀.B) ∧ (∃ n, X.P₀.B = 2 ^ n)

/-- `P` has the fixed constants of `P₀`; `μ, ν, p, ε₀` are free -/
def SameP (P₀ P : Params) : Prop := P.τ = P₀.τ ∧ P.γ = P₀.γ ∧ P.σ = P₀.σ ∧ P.ζ = P₀.ζ ∧ P.θ₁ = P₀.θ₁ ∧
  P.p₁ = P₀.p₁ ∧ P.h₀ = P₀.h₀ ∧ P.C₀ = P₀.C₀ ∧ P.B = P₀.B ∧ P.K = P₀.K

/-- assertion F at side `s` (F3) = (B17). The record is admitted and its caps are those of the loose
edges of `G`. Tests of old flags and of the extra test use `H`; pins use `H_act`. -/
def AssertF (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ext.fits Q lam → GraphOk Q G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (X.d * s) → r₀ ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s))) * Zo P (gOf Hact) b Φ ext Q lam

/-- assertion P at side `s` (F4). Unrestricted wall without caps, or conditional exterior; `Q` may
start at any time. -/
def AssertP (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag),
    Q.IsCube → Q.s = s → er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → B10 P s H b → Unrestr Q lam →
    ext.fits Q lam → GraphOk Q G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P r₀ s Q Fl →
    upper (Zw rk P (gOf Hact) b Φ ext Q lam G H Fl fun _ => 1)
      (P.p * Q.vol + X.C₁ * n3 b ^ 2 * Q.vol + X.C₂ * s ^ (2 + P.σ))

/-- `H_act |m|`, zero for `m = 0` also at `H_act = ∞` () -/
def Hm (Hact : ℝ≥0∞) (m : ℤ) : ℝ≥0∞ := Hact * (m.natAbs : ℝ≥0∞)

/-- (F5) at side `s` with constant `C` (a prior-side form of Lemma F.1) -/
def LowerAt (P : Params) (Φ : MPot) (C s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = s →
    er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → Adm P H Q lam → ext.fits Q lam →
    ((P.p * Q.vol - C * TT P H s : ℝ) : EReal) ≤
      logZ (Zo P (gOf Hact) 0 Φ ext Q lam) + (Hm Hact (netCount Q lam) : EReal)

/-- (D6), Theorem D.4 at side `s` -/
def TermAt (P : Params) (Φ : MPot) (C s : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = s → H ≠ 0 →
    B9 P s H Hact → B10 P s H b → Adm P H Q lam → ext.fits Q lam →
    ((-(C * s ^ (3 + 7 * P.σ)) : ℝ) : EReal) ≤
      logZ (Zo P (gOf Hact) b Φ ext Q lam) + (Hm Hact (netCount Q lam) : EReal)

/-- One member of a sequence: a side and everything that may vary with it. -/
structure Case where
  P : Params
  Df : ℝ
  Λ : ℝ
  r₀ : ℝ
  H : ℝ≥0∞
  Hact : ℝ≥0∞
  Φ : MPot
  D : ℝ

namespace Case
variable (c : Case)
def a : ℝ := amp c.P c.H c.D
def T : ℝ := TT c.P c.H c.D
/-- `H_* = min(H, aD)` -/
def Hs : ℝ := (min c.H (er (c.a * c.D))).toReal
/-- `λ_D = H_act/(aD)` (F1) -/
def lam : ℝ≥0∞ := c.Hact / er (c.a * c.D)
def g : ℝ := gOf c.Hact
end Case

/-- S-prior(D). MODEL: the reference potential is one `Φ` at all sides (B.D5 absorbs the tail between
prefixes). Theorem C.11 enters as `PotOkM`; the construction of the prefix is not encoded.
`std` are the standing bounds (J1) and those quoted in the proof of F.4. -/
structure SPrior (rk : RankRule) (X : Fixd) (c : Case) : Prop where
  same : SameP X.P₀ c.P
  std : |c.P.μ| ≤ X.Cst * c.P.ε₀ ∧ |c.P.ν - 1| ^ 2 ≤ X.Cst * c.P.ε₀ ∧ |c.P.p - X.pst| ≤ X.Cst * c.P.ε₀
  par : 1 ≤ c.Df ∧ c.Df ^ 4 ≤ c.Λ ∧ Real.exp (2 * c.Λ ^ 2) ≤ c.r₀ ∧ 0 ≤ c.P.ε₀ ∧
    c.P.ε₀ ≤ Real.exp (-(4 * c.Λ ^ 2)) ∧ c.P.ε₀ * c.Df ≤ 1
  c11 : PotOkM c.P.ε₀ c.Φ
  F : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertF rk X c.P c.Λ c.r₀ c.Φ s
  P : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertP rk X c.P c.Λ c.r₀ c.Φ s
  L : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → LowerAt c.P c.Φ X.Cadm s
  d4 : ∀ s, 3 / 2 * c.Df / c.P.K ≤ s → s ≤ (1 - X.cgap) * c.D → TermAt c.P c.Φ X.C4 s

/-- A sequence `D → ∞` with S-prior, rates (B9), `H ≠ 0`. "For large D" and `o(·)` mean along such a sequence. -/
structure Sq (rk : RankRule) (X : Fixd) (c : ℕ → Case) : Prop where
  top : Tendsto (fun n => (c n).D) atTop atTop
  pri : ∀ n, SPrior rk X (c n)
  rate : ∀ n, B9 (c n).P (c n).D (c n).H (c n).Hact
  pos : ∀ n, (c n).H ≠ 0
/-- the range `H ≥ c_* D^{ξ₁}` -/
def Range (c : Case) : Prop := er (cstar c.P * c.D ^ c.P.ξ₁) ≤ c.H
def LargeH (c : ℕ → Case) : Prop := ∀ n, Range (c n)

/-! ## Witnesses (F.3) -/

/-- Data of a restricted kernel at `D`. `ev ∈ [0,1]` is the restriction: an event on histories, or on
trial lists, the lists integrated out. -/
structure Wit where
  Q : Box
  wall : Record
  ext : ExtM
  G : Graph
  Fl : List Flag
  b : Fin 3 → ℝ
  ev : FreeList → ℝ≥0∞
  B : ℝ
  /-- `false`: free witness; `true`: admitted witness -/
  adm : Bool

namespace Wit
variable (rk : RankRule) (c : Case) (w : Wit)
def h (fl : FreeList) : MHist := ⟨w.Q, w.wall, w.G, fl, false⟩
/-- mass with a functional inserted -/
def mass (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  Zw rk c.P c.g w.b c.Φ w.ext w.Q w.wall w.G c.H w.Fl fun fl => w.ev fl * f fl
/-- `E_ν f` for `f ≥ 0` -/
def E (f : FreeList → ℝ≥0∞) : ℝ≥0∞ := w.mass rk c f / w.mass rk c fun _ => 1
def m : ℤ := netCount w.Q w.wall

/-- What makes `w` a witness at `D`, apart from the size of the mass. `|b| ≤ C_b a`. For an admitted
witness the caps of the record are those of the loose edges. -/
structure Ok (Cb : ℝ) : Prop where
  cube : w.Q.IsCube ∧ w.Q.s = c.D
  fld : n3 w.b ≤ Cb * c.a
  graph : GraphOk w.Q w.G
  ch : ∀ i, c.Λ - c.D ^ (-c.P.δ) ≤ (w.G.edge i).charge
  flags : FlagsOk c.P c.r₀ c.D w.Q w.Fl
  ext : w.ext.fits w.Q w.wall
  ev1 : ∀ fl, w.ev fl ≤ 1
  wall : if w.adm then Admitted c.P c.H w.Q w.wall ∧ w.wall.caps.Perm (capsOf rk w.Q w.G)
    else Unrestr w.Q w.wall
  big : ((c.P.p * w.Q.vol - w.B : ℝ) : EReal) ≤ logZ (w.mass rk c fun _ => 1) +
    (if w.adm then (Hm c.Hact w.m : EReal) else 0)

/-- `A` of (F9), with the gauge cost as an argument -/
def A (gauge : ℝ) : ℝ := max w.B 0 + n3 w.b ^ 2 * c.D ^ 3 + c.D ^ (2 + c.P.σ) + gauge
end Wit

/-- A sequence of witnesses in the range `H ≥ c_* D^{ξ₁}`, with `A ≤ C_A T` and the gauge of F.5:
none in case (i) (free, or `λ_D → 0`) and (iii) (`H = ∞`); `2ρ|m|`, `ρ = c_ρ aD`, `4ρ ≤ H_act`, in case (ii).
`ℓ` is the limit of `λ_D`. -/
structure WSq (rk : RankRule) (X : Fixd) (Cb CA cρ : ℝ) (ℓ : ℝ≥0∞) (c : ℕ → Case) (w : ℕ → Wit)
    (gg : ℕ → ℝ) : Prop where
  sq : Sq rk X c
  rng : LargeH c
  ok : ∀ n, (w n).Ok rk (c n) Cb
  lim : Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ)
  gauge : (∀ n, gg n = 0 ∧ ((w n).adm = false ∨ (c n).H = ⊤)) ∨ ((∀ n, gg n = 0 ∧ (w n).adm = true) ∧ ℓ = 0) ∨
    (∀ n, (w n).adm = true ∧ (c n).H ≠ ⊤ ∧ er (4 * cρ * (c n).a * (c n).D) ≤ (c n).Hact ∧
      gg n = 2 * cρ * (c n).a * (c n).D * |((w n).m : ℝ)|) ∧ ℓ ≠ 0
  small : ∀ n, (w n).A (c n) (gg n) ≤ CA * (c n).T

/-! ## Random candidates (F.5–F.8) -/

/-- Random candidate: centre, side, law of the phase, shift range `κ`. `κ = 1/8` in B.D1; Theorem F.20 uses shifts of size `dD`. -/
structure RCand where
  x : V3
  u : ℝ
  law : Phase → ℝ≥0∞
  κ : ℝ
/-- side in `[D/(2K²), D]`, a law, all placements at distance at least `c₀D` from the wall -/
def RCand.Ok (P : Params) (D c₀ κ₀ : ℝ) (Q : Box) (r : RCand) : Prop :=
  D / (2 * P.K ^ 2) ≤ r.u ∧ r.u ≤ D ∧ ∑' ph, r.law ph = 1 ∧ κ₀ ≤ r.κ ∧ r.κ ≤ 1 / 8 ∧
  ∀ ph v, r.law ph ≠ 0 → v ∈ cubeS r.κ r.u → ∀ y ∈ (cand ph r.x r.u v).set, Q3 y (c₀ * D) ⊆ Q.set
/-- mean over phase and shifts -/
def RCand.avg (r : RCand) (f : Box → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ph, r.law ph * placeE r.κ r.u fun v => f (cand ph r.x r.u v)
/-- joint mean over history and placement; they are independent -/
def Wit.EE (rk : RankRule) (c : Case) (w : Wit) (r : RCand) (f : MHist → Box → ℝ≥0∞) : ℝ≥0∞ :=
  w.E rk c fun fl => r.avg fun Q' => f (w.h fl) Q'

/-! ## Limit objects: flux systems and the obstacle cost (E.3, E.4), for F.1, F.21, F.22 -/

/-- numbers `ℓ(P)` on the dyadic squares of the faces of the unit cube: face, level, two indices -/
abbrev FluxSys := Tile → ℝ
/-- additive under subdivision -/
def FluxSys.Add (l : FluxSys) : Prop := ∀ f j k1 k2, k1 < 2 ^ j → k2 < 2 ^ j →
  l ⟨f, j, k1, k2⟩ = l ⟨f, j + 1, 2 * k1, 2 * k2⟩ + l ⟨f, j + 1, 2 * k1 + 1, 2 * k2⟩ +
    l ⟨f, j + 1, 2 * k1, 2 * k2 + 1⟩ + l ⟨f, j + 1, 2 * k1 + 1, 2 * k2 + 1⟩
def FluxSys.tot (l : FluxSys) : ℝ := ∑ T ∈ tilesAt 0, l T
/-- (E14) with constant `A` -/
def FluxSys.E14 (l : FluxSys) (α A : ℝ) : Prop :=
  ∀ J, ∑ j ∈ Finset.range J, (2 : ℝ) ^ (α * j) * ∑ T ∈ tilesAt j, 2 ^ j * l T ^ 2 ≤ A
/-- point of a face of the unit cube -/
def facePt : Face → ℝ → ℝ → V3
  | .x1lo, u, v => (0, u, v) | .x1hi, u, v => (1, u, v) | .x2lo, u, v => (u, 0, v)
  | .x2hi, u, v => (u, 1, v) | .tlo, u, v => (u, v, 0) | .thi, u, v => (u, v, 1)
/-- mean of `f` over a dyadic square -/
def tmean (f : V3 → ℝ) (T : Tile) : ℝ :=
  4 ^ T.j * ∫ u in (T.k1 / 2 ^ T.j : ℝ)..((T.k1 + 1) / 2 ^ T.j), ∫ v in (T.k2 / 2 ^ T.j : ℝ)..((T.k2 + 1) / 2 ^ T.j), f (facePt T.f u v)
/-- `ℓ(f) = lim_j ∫ g_j f` -/
def FluxSys.pair (l : FluxSys) (f : V3 → ℝ) (y : ℝ) : Prop :=
  Tendsto (fun j => ∑ T ∈ tilesAt j, l T * tmean f T) atTop (𝓝 y)
def cube01 : Set V3 := Set.Ioo 0 1 ×ˢ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
def bdry01 : Set V3 := (Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) \ cube01
def grad3 (f : V3 → ℝ) (z : V3) : Fin 3 → ℝ :=
  ![fderiv ℝ f z (1, 0, 0), fderiv ℝ f z (0, 1, 0), fderiv ℝ f z (0, 0, 1)]
def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i
/-- (E17). MODEL: the signed measure is a difference of two finite measures on the boundary. -/
def Feasible (l : FluxSys) (J : V3 → Fin 3 → ℝ) (np nm : Measure V3) : Prop :=
  Measurable J ∧ ∫⁻ z in cube01, er (n3 (J z) ^ 2) ≠ ⊤ ∧ np Set.univ ≠ ⊤ ∧ nm Set.univ ≠ ⊤ ∧
  np bdry01ᶜ = 0 ∧ nm bdry01ᶜ = 0 ∧ ∀ f : V3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
    l.pair f ((∫ z in cube01, dot3 (J z) (grad3 f z)) + (∫ z, f z ∂np) - ∫ z, f z ∂nm)
/-- convex conjugate -/
def conj3 (q : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ := sSup (Set.range fun z => dot3 z y - q z)
/-- `𝒞_λ(ℓ)` (E18). The variation is the least total mass of a representation; at `λ = ∞` the term is `0`
if it equals `|m|`, which says that `ν` has one sign, and `∞` otherwise. -/
def Cost (q : (Fin 3 → ℝ) → ℝ) (lam : ℝ≥0∞) (l : FluxSys) : ℝ≥0∞ :=
  ⨅ (J : V3 → Fin 3 → ℝ) (np : Measure V3) (nm : Measure V3) (_ : Feasible l J np nm),
    (∫⁻ z in cube01, er (conj3 q (J z))) + lam * (np Set.univ + nm Set.univ - er |l.tot|)

/-- convex with quadratic bounds (E1) -/
def QOk (q : (Fin 3 → ℝ) → ℝ) (cq Cq : ℝ) : Prop := 0 < cq ∧
  (∀ x y : Fin 3 → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → q (fun i => t * x i + (1 - t) * y i) ≤ t * q x + (1 - t) * q y) ∧
  ∀ z, cq * n3 z ^ 2 ≤ q z ∧ q z ≤ Cq * n3 z ^ 2

/-- normalised fluxes of walls converge to `ℓ` on every dyadic tile (as in Lemma E.13) -/
def FluxLim (c : ℕ → Case) (Q : ℕ → Box) (w : ℕ → Record) (l : FluxSys) : Prop :=
  ∀ f j k1 k2, k1 < 2 ^ j → k2 < 2 ^ j → Tendsto (fun n => flux (c n).P (Q n) (w n) ⟨f, j, k1, k2⟩ /
    ((c n).a * (c n).D ^ 2)) atTop (𝓝 (l ⟨f, j, k1, k2⟩))

/-! ## The density `q` (G36) -/

/-- `sup` over unrestricted walls of the open unmarked unpinned log kernel of a cube of side `s` at field `b` -/
def supLog (P : Params) (Φ : MPot) (s : ℝ) (b : Fin 3 → ℝ) : EReal :=
  ⨆ (Q : Box) (lam : Record) (_ : Q.IsCube ∧ Q.s = s ∧ Unrestr Q lam), logZ (Zo P 0 b Φ .open_ Q lam) - (P.p * Q.vol : ℝ)
/-- (G36) along a sequence on which the limits exist: `q_j(z)` limits at sides `2^{-j}R`, amplitude `R^{-γ}`, `q = lim q_j`.
MODEL: nominal sides, not rounded; existence of the limits for all `z` is part of the hypothesis. -/
def IsDensity (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∃ qj : ℕ → (Fin 3 → ℝ) → ℝ,
  (∀ j ≥ 1, ∀ z, Tendsto (fun n => supLog (c n).P (c n).Φ ((c n).D / 2 ^ j) (fun i => (c n).D ^ (-(c n).P.γ) * z i) /
    (((c n).D ^ (-(c n).P.γ)) ^ 2 * ((c n).D / 2 ^ j) ^ 3 : ℝ)) atTop (𝓝 ((qj j z : ℝ) : EReal))) ∧
  ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (q z))

end FH
