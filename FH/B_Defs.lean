/-
FH.B_Defs: definitions of Part B of the working text.md that FH.Core and FH.Potential lack: prescribed graphs with stations,
edges, labels, (B2), bases, slots (B3), the rank rule, recutting, potentials that see markers, the graph kernel, flags,
weighted kernels, ranges. No axioms, no `sorry`. MODEL marks a choice. Several definitions are adapted from
FH/F_Defs.lean (same names in namespace `FH`); differences are listed in the docstrings, for later comparison.
-/
import FH.Fin_Tiles
import FH.Fin_Count
import Mathlib.Order.Filter.AtTopBot.Basic
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.B
open FH FH.Fin

abbrev er (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x
abbrev V3 := ℝ × ℝ × ℝ
def n3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-! ## Prescribed graphs (B.D3, l. 512–550) -/

/-- A station `(x,j)`, or a physical node `(x,u)` with matrix unit `a → a'` and source `src`.
`base = some j`: the node is a cap of an earlier or present cut, based at `j`. -/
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
def timed? : Node → Option Timed
  | station .. => none | phys x u a a' s _ => some ⟨u, [⟨x, a, a'⟩], s != 0⟩
/-- inside a box: site in the base, time in the open interval -/
def In (Q : Box) (v : Node) : Prop := v.site ∈ Q.sites ∧ Q.t0 < v.time ∧ v.time < Q.t1
end Node

/-- Names of nodes. The cap that replaces an end of edge `e` is named by the edge and the end (`true` = head), so
repeated cuts of the same end reuse the name. -/
inductive NodeId | orig (i : ℕ) | cap (e : ℕ) (hd : Bool)
  deriving DecidableEq

/-- An original end: site, time, and whether it is a station. Immutable. -/
structure End where
  x : Site
  t : ℝ
  stat : Bool

/-- A prescribed graph. Edges are named by identifiers. `tl, hd` are the present ends, `tl₀, hd₀` the original ones.
The nodes include the outer ends of crossing (loose) edges; what a kernel reads is decided by `In Q`. -/
structure Graph where
  V : Finset NodeId
  node : NodeId → Node
  E : Finset ℕ
  tl : ℕ → NodeId
  hd : ℕ → NodeId
  ne : ℕ → ℤ
  pe : ℕ → ZMod 2
  tl₀ : ℕ → End
  hd₀ : ℕ → End
  /-- the location is the original head (`true`) or tail -/
  locHd : ℕ → Bool
  charge : ℕ → ℝ

namespace Graph
def empty : Graph := ⟨∅, fun _ => .station (0, 0) 0, ∅, fun _ => .orig 0, fun _ => .orig 0, fun _ => 0, fun _ => 0,
  fun _ => ⟨(0, 0), 0, true⟩, fun _ => ⟨(0, 0), 0, true⟩, fun _ => true, fun _ => 0⟩
variable (G : Graph)
/-- present end `b` of edge `e` -/
def end_ (e : ℕ) (b : Bool) : NodeId := if b then G.hd e else G.tl e
def end₀ (e : ℕ) (b : Bool) : End := if b then G.hd₀ e else G.tl₀ e
def loc (e : ℕ) : End := G.end₀ e (G.locHd e)
def Full (Q : Box) (e : ℕ) : Prop := (G.node (G.tl e)).In Q ∧ (G.node (G.hd e)).In Q
/-- end `b` is inside and the other end is outside -/
def Inner (Q : Box) (e : ℕ) (b : Bool) : Prop := (G.node (G.end_ e b)).In Q ∧ ¬ (G.node (G.end_ e (!b))).In Q
def Crossing (Q : Box) (e : ℕ) : Prop := G.Inner Q e true ∨ G.Inner Q e false
open Classical in
def crossing (Q : Box) : Finset ℕ := G.E.filter (G.Crossing Q)
open Classical in
def full (Q : Box) : Finset ℕ := G.E.filter (G.Full Q)

/-- net inflow of count at a node: in minus out -/
def inflow (v : NodeId) : ℤ := ∑ e ∈ G.E, ((if G.hd e = v then G.ne e else 0) - if G.tl e = v then G.ne e else 0)
def parAt (v : NodeId) : ZMod 2 := ∑ e ∈ G.E, ((if G.hd e = v then G.pe e else 0) + if G.tl e = v then G.pe e else 0)
/-- (B2) at a node -/
def Local (v : NodeId) : Prop := G.inflow v = (G.node v).dn - (G.node v).src ∧ G.parAt v = (G.node v).dpar
end Graph

/-- the three original kinds: horizontal, vertical, spoke, in either orientation -/
def EdgeKind (p q : End) : Prop :=
  (∃ j : ℤ, p.stat = true ∧ q.stat = true ∧ adjacent p.x q.x ∧ p.t = j ∧ q.t = j) ∨
  (p.x = q.x ∧ ∃ j : ℤ, p.stat = true ∧ q.stat = true ∧ ((p.t = j ∧ q.t = j + 1) ∨ (q.t = j ∧ p.t = j + 1))) ∨
  (p.x = q.x ∧ ((p.stat = true ∧ q.stat = false ∧ (p.t = ⌊q.t⌋ ∨ p.t = ⌈q.t⌉)) ∨
    (q.stat = true ∧ p.stat = false ∧ (q.t = ⌊p.t⌋ ∨ q.t = ⌈p.t⌉))))

/-- Relation of a present end to the original one: the site is kept; an uncut end is the original point; a cap is based at
the original integer, or at the floor or ceiling of an original physical time, within `η/2` of its base (B.3(1)). -/
def EndOk (v : Node) (o : End) : Prop := v.site = o.x ∧ match v with
  | .station _ j => o.stat = true ∧ o.t = j
  | .phys _ u _ _ _ none => o.stat = false ∧ o.t = u
  | .phys _ u _ _ _ (some j) => |u - j| ≤ η / 2 ∧ (if o.stat then o.t = j else j = ⌊o.t⌋ ∨ j = ⌈o.t⌉)

/-- A graph of B.D3, possibly after cuts. (B2) is asked at every node of `V` that satisfies `R` ("inside the domain"); the
outer end of a loose edge need not satisfy it. A source `ς ∈ {0, ±1}` may sit at any matrix unit (B.D3, l. 511). -/
structure GraphOk (R : Node → Prop) (G : Graph) : Prop where
  ends : ∀ e ∈ G.E, G.tl e ∈ G.V ∧ G.hd e ∈ G.V
  lab : ∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1
  kind : ∀ e ∈ G.E, EdgeKind (G.tl₀ e) (G.hd₀ e)
  hist : ∀ e ∈ G.E, ∀ b, EndOk (G.node (G.end_ e b)) (G.end₀ e b)
  names : ∀ e ∈ G.E, ∀ b e' b', G.end_ e b = .cap e' b' → e' = e ∧ b' = b
  capn : ∀ v ∈ G.V, ∀ e b, v = .cap e b → (G.node v).isPhys = true
  src : ∀ v ∈ G.V, ∀ x u a a' s c, G.node v = .phys x u a a' s c →
    s = 0 ∨ s = 1 ∨ s = -1
  inc : ∀ v ∈ G.V, (G.node v).isPhys = true → ∃ e ∈ G.E, G.tl e = v ∨ G.hd e = v
  cap : ∀ v ∈ G.V, ∀ x u a a' s j, G.node v = .phys x u a a' s (some j) →
    s = 0 ∧ ∃! e, e ∈ G.E ∧ (G.tl e = v ∨ G.hd e = v)
  dist : ∀ v ∈ G.V, ∀ v' ∈ G.V, v ≠ v' → (G.node v).isPhys = true → (G.node v').isPhys = true →
    (G.node v).site = (G.node v').site → (G.node v).time ≠ (G.node v').time
  rule : ∀ v ∈ G.V, R (G.node v) → G.Local v

/-! ## Caps of a cube (B.D3, l. 527–547) -/

/-- the exclusion rule of B.D1 for the planes of `Q` -/
def Excl (Q : Box) : Prop := ∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|
def inT (Q : Box) (t : ℝ) : Prop := Q.t0 < t ∧ t < Q.t1
open Classical in
/-- base of an inner end -/
def baseOf (Q : Box) : Node → ℤ
  | .station _ j => j
  | .phys _ _ _ _ _ (some j) => j
  | .phys _ u _ _ _ none =>
    if Q.ph.rev then (if inT Q ⌈u⌉ then ⌈u⌉ else ⌊u⌋) else (if inT Q ⌊u⌋ then ⌊u⌋ else ⌈u⌉)

/-- slot (B3) -/
def capTime (Q : Box) (j : ℤ) (l : ℕ) : ℝ := j + (if Q.ph.rev then -1 else 1) * (η * l / (2 * (Ms Q.s + 1)))

/-- cap letters for the increment `(n,π)`; transposed for pure parity under time reversal -/
def capLetters (rev : Bool) (n : ℤ) (π : ZMod 2) : Letter × Letter :=
  if n = 1 then (.e, if π = 0 then .c else .s) else if n = -1 then (if π = 0 then .c else .s, .e)
  else if π = 0 then (.e, .e) else if rev then (.s, .c) else (.c, .s)

/-- the outer end `v` lies beyond the face `f` -/
def Beyond (Q : Box) (v : Node) : Face → Prop
  | .x1lo => v.site.1 < Q.x1 | .x1hi => Q.x1 + Q.L1 ≤ v.site.1
  | .x2lo => v.site.2 < Q.x2 | .x2hi => Q.x2 + Q.L2 ≤ v.site.2
  | .tlo => v.time ≤ Q.t0 | .thi => Q.t1 ≤ v.time
open Classical in
/-- face crossed, read from the outer end; unique by Lemma B.3(3) -/
def faceOut (Q : Box) (v : Node) : Face :=
  if Beyond Q v .x1lo then .x1lo else if Beyond Q v .x1hi then .x1hi else if Beyond Q v .x2lo then .x2lo
  else if Beyond Q v .x2hi then .x2hi else if Beyond Q v .tlo then .tlo else .thi

open Classical in
/-- which end of a crossing edge is inside -/
def Graph.innerB (G : Graph) (Q : Box) (e : ℕ) : Bool := if G.Inner Q e true then true else false
def Graph.inner (G : Graph) (Q : Box) (e : ℕ) : Node := G.node (G.end_ e (G.innerB Q e))
def Graph.outer (G : Graph) (Q : Box) (e : ℕ) : Node := G.node (G.end_ e (!G.innerB Q e))
/-- count increment `±n_e` of the cap -/
def Graph.sne (G : Graph) (Q : Box) (e : ℕ) : ℤ := if G.innerB Q e then G.ne e else -G.ne e
def Graph.face (G : Graph) (Q : Box) (e : ℕ) : Face := faceOut Q (G.outer Q e)

/-- the proposed cap of edge `e` at rank `l`, as a node -/
def Graph.capNode (G : Graph) (Q : Box) (e l : ℕ) : Node :=
  let j := baseOf Q (G.inner Q e)
  let c := capLetters Q.ph.rev (G.sne Q e) (G.pe e)
  .phys (G.inner Q e).site (capTime Q j l) c.1 c.2 0 (some j)
/-- the same cap, as an action of the wall record -/
def Graph.capAct (G : Graph) (Q : Box) (e l : ℕ) : Action :=
  let c := capLetters Q.ph.rev (G.sne Q e) (G.pe e)
  let t := capTime Q (baseOf Q (G.inner Q e)) l
  ⟨t, ⟨(G.inner Q e).site, c.1, c.2⟩, G.face Q e, faceFoot (G.face Q e) (G.inner Q e).site t, .cap⟩

/-! ### The rank rule (l. 541–543) -/

/-- foot of an edge on a time face: its site -/
def Graph.site2 (G : Graph) (Q : Box) (e : ℕ) : ℝ × ℝ :=
  (((G.inner Q e).site.1 : ℝ), ((G.inner Q e).site.2 : ℝ))
open Classical in
/-- the dyadic tree of a time face above tile `(j,k)`, `m` more levels; leaves carry the crossing edges in the order of
their identifiers -/
def capTree (G : Graph) (Q : Box) (f : Face) : ℕ → ℕ → ℕ × ℕ → CapTree ℕ
  | 0, j, k => .leaf (((G.crossing Q).filter fun e => G.face Q e = f ∧ G.site2 Q e ∈ (⟨f, j, k.1, k.2⟩ : Tile).region Q).sort (· ≤ ·))
  | m + 1, j, k => .node fun i => capTree G Q f m (j + 1) (kid k i)

/-- A rank rule: a rank for every crossing edge of every cube. -/
abbrev RankRule := Box → Graph → ℕ → ℕ
def faceIdx : Face → ℕ | .x1lo => 0 | .x1hi => 1 | .x2lo => 2 | .x2hi => 3 | .tlo => 4 | .thi => 5
/-- The rank rule of B.D3. Ranks number the crossing edges `1,…,n`; the faces are concatenated; on a time face the order is
a ranked order (`Ranked`, Fin_Tiles: paired parts of the children, new pairs from the fronts of the residues, rest).
MODEL: the text gives no order on a SPATIAL face; here identifiers. An order by the tile below the cap would be circular
there, since the tile depends on the cap time, hence on the rank. The order of faces and children is fixed, not transported. -/
structure RankOk (B : ℕ) (rk : RankRule) : Prop where
  bij : ∀ Q G, Set.BijOn (rk Q G) (G.crossing Q) (Set.Icc 1 (G.crossing Q).card)
  faces : ∀ Q G, ∀ e ∈ G.crossing Q, ∀ e' ∈ G.crossing Q, faceIdx (G.face Q e) < faceIdx (G.face Q e') → rk Q G e < rk Q G e'
  spat : ∀ Q G, ∀ e ∈ G.crossing Q, ∀ e' ∈ G.crossing Q, G.face Q e = G.face Q e' → (G.face Q e).temporal = false →
    e < e' → rk Q G e < rk Q G e'
  temp : ∀ Q G f, Q.OnLattice → (∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1) → f.temporal = true → ∃ p r, Ranked (G.sne Q) (capTree G Q f (lastLevel B Q.s) 0 (0, 0)) p r ∧
    (p ++ r).Pairwise fun e e' => rk Q G e < rk Q G e'

/-- list of proposed caps -/
def capsOf (rk : RankRule) (Q : Box) (G : Graph) : List Action :=
  ((G.crossing Q).sort (· ≤ ·)).map fun e => G.capAct Q e (rk Q G e)

open Classical in
/-- **Recutting** `G_Q` (l. 545): delete the nodes in `Q` and the full edges, give each crossing edge its cap. -/
def recut (rk : RankRule) (Q : Box) (G : Graph) : Graph where
  V := (G.V.filter fun v => ¬ (G.node v).In Q) ∪ (G.crossing Q).image fun e => .cap e (G.innerB Q e)
  node := fun v => match v with
    | .cap e b => if e ∈ G.crossing Q ∧ b = G.innerB Q e then G.capNode Q e (rk Q G e) else G.node v
    | .orig _ => G.node v
  E := G.E.filter fun e => ¬ G.Full Q e
  tl := fun e => if e ∈ G.crossing Q ∧ G.innerB Q e = false then .cap e false else G.tl e
  hd := fun e => if e ∈ G.crossing Q ∧ G.innerB Q e = true then .cap e true else G.hd e
  ne := G.ne
  pe := G.pe
  tl₀ := G.tl₀
  hd₀ := G.hd₀
  locHd := G.locHd
  charge := G.charge

/-! ## Potentials that see markers (B.D5) -/

/-- positions of stations, nodes and edge ends (with multiplicity) -/
abbrev Marks := Multiset (Site × ℝ)
abbrev MPot := Finset Cell → History → Marks → ℝ
def Node.pos (v : Node) : Site × ℝ := (v.site, v.time)
open Classical in
/-- Markers of `G` at the points satisfying `I`: the nodes, and each edge end once more. -/
def Graph.marks (G : Graph) (I : Node → Prop) : Marks :=
  (G.V.val.filter fun v => I (G.node v)).map (fun v => (G.node v).pos) +
  (G.E.val.filter fun e => I (G.node (G.tl e))).map (fun e => (G.node (G.tl e)).pos) +
  (G.E.val.filter fun e => I (G.node (G.hd e))).map (fun e => (G.node (G.hd e)).pos)

def Unit1.tr (u : Unit1) : Unit1 := ⟨u.x, u.a', u.a⟩
/-- time reversal `t ↦ -t`: the initial word is the old final word -/
def History.rev (h : History) : History :=
  ⟨(run (chron h.acts) h.w).getD h.w, h.acts.map fun a => ⟨-a.t, (a.us.map Unit1.tr).reverse, a.pin⟩⟩
def reflSite (ax : Bool) (x : Site) : Site := if ax then (-x.1, x.2) else (x.1, -x.2)
def History.refl (ax : Bool) (h : History) : History :=
  ⟨fun x => h.w (reflSite ax x), h.acts.map fun a =>
    ⟨a.t, a.us.map fun u => ⟨reflSite ax u.x, u.a, u.a'⟩, a.pin⟩⟩
/-- connected set of unit cells -/
def Conn (X : Finset Cell) : Prop := ∀ z ∈ X, ∀ z' ∈ X, Relation.ReflTransGen (fun a b => b ∈ X ∧ cdist a b ≤ 1) z z'

open Classical in
/-- Admissible potential (B.D5): reads only `X`; (A1), summed as a finite sup; connected supports; periods; no term reads a
pin; measurable in the times. Differences from `FH.PotOk`: markers, measurability, connectedness. -/
structure PotOkB (ε₀ : ℝ) (Φ : MPot) : Prop where
  reads : ∀ X h h' m m', AgreeOn X h h' →
    m.filter (fun p => (p.1, ⌊p.2⌋) ∈ X) = m'.filter (fun p => (p.1, ⌊p.2⌋) ∈ X) → Φ X h m = Φ X h' m'
  conn : ∀ X, ¬ Conn X → ∀ h m, Φ X h m = 0
  norm : ∃ β : Finset Cell → ℝ, (∀ X h m, |Φ X h m| ≤ β X) ∧
    ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε₀
  small : ε₀ ≤ 1
  periods : ∀ (a : Site) (j : ℤ) X h m, Even a.1 → Even a.2 →
    Φ (shiftCells a j X) (h.shift a j) (m.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + j)) = Φ X h m
  nopin : ∀ X h m, (∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, ∃ z ∈ X, z.1 = u.x ∧ a.t ∈ cellTime z.2) → Φ X h m = 0
  meas : ∀ X w m (pres : List Timed) (n : ℕ) (ev : Fin n → FreeEvent),
    Measurable fun ts : Fin n → ℝ => Φ X ⟨w, allActs pres ts ev⟩ m

/-- Reversal and reflections of the zero-field reference (l. 562). R3: reversal for `RevSafe` histories, as in `FH.PotOkM`, `FHG.PotOkM`. -/
structure PotSym (Φ : MPot) : Prop where
  rev : ∀ X (h : History) (m : Marks), RevSafe h →
    Φ (X.image fun z => (z.1, -z.2 - 1)) (History.rev h) (m.map fun p => (p.1, -p.2)) = Φ X h m
  refl : ∀ ax X h m, Φ (X.image fun z => (reflSite ax z.1, z.2)) (History.refl ax h)
    (m.map fun p => (reflSite ax p.1, p.2)) = Φ X h m

/-- exterior: open, or a fixed outside history with its markers -/
inductive ExtB | open_ | cond (h : History) (m : Marks)
def ExtB.fits (Q : Box) (lam : Record) : ExtB → Prop
  | .open_ => True | .cond h _ => ExtFits Q lam h
open Classical in
/-- B.D4: conditional convention, every term that meets `Q`, outside data fixed; open convention, terms inside `Q` -/
def PhiOn (Φ : MPot) (Q : Box) : ExtB → Marks → History → ℝ
  | .open_, m => fun h => ∑' X, if Q.inside X then Φ X h m else 0
  | .cond h₀ m₀, m => fun h => ∑' X, if Q.meets X then Φ X (merge h₀ h) (m₀ + m) else 0

/-! ## Kernels (B.D4) -/

/-- free events of a history: number, times, labels -/
abbrev FreeList := Σ n : ℕ, (Fin n → ℝ) × (Fin n → FreeEvent)
/-- the kernel of Core with a functional `f ≥ 0` of the free events -/
def kernelF (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word)
    (pres : List Timed) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
    ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev * f ⟨n, ts, ev⟩

open Classical in
/-- nodes of `G` inside `Q` -/
def Graph.nodesIn (G : Graph) (Q : Box) : Finset NodeId := G.V.filter fun v => (G.node v).In Q
/-- half-actions of the wall and the nodes of `G` in `Q`; no proposed cap -/
def presG (Q : Box) (lam : Record) (G : Graph) : List Timed :=
  (lam.acts.filter fun a => a.kind = .half).map (fun a => ⟨a.t, [a.u], false⟩) ++
    (G.nodesIn Q).toList.filterMap fun v => (G.node v).timed?
open Classical in
/-- number of prescribed pins in `Q`, and the sum of their signs -/
def Graph.nSrc (G : Graph) (Q : Box) : ℕ := ((G.nodesIn Q).filter fun v => (G.node v).src ≠ 0).card
def Graph.sSrc (G : Graph) (Q : Box) : ℤ := ∑ v ∈ G.nodesIn Q, (G.node v).src
/-- displacement of the full edges against a constant field (B.D2, last lines); omitted in `FH.current` -/
def Graph.edgeX (G : Graph) (Q : Box) (b : Fin 3 → ℝ) : ℝ :=
  ∑ e ∈ G.full Q, (G.ne e : ℝ) *
    ((((G.node (G.hd e)).site.1 - (G.node (G.tl e)).site.1 : ℤ) : ℝ) * b 0 +
     (((G.node (G.hd e)).site.2 - (G.node (G.tl e)).site.2 : ℤ) : ℝ) * b 1 +
      ((G.node (G.hd e)).time - (G.node (G.tl e)).time) * b 2)

/-- `Z_G(λ;b;f)`. A source has weight `g`; its action is a matrix unit. -/
def ZG (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtB) (Q : Box) (lam : Record)
    (G : Graph) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  er (g ^ G.nSrc Q * Real.exp (G.edgeX Q b)) *
    kernelF P g b (PhiOn Φ Q ext (G.marks fun v => v.In Q)) Q lam.wlo lam.whi (presG Q lam G) f
/-- `Z_∘(λ;b;f)`: half-actions and exactly the caps of `λ`. The caps are nodes, so `Φ` sees their positions (with one edge
end each) as markers. -/
def Zo (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtB) (Q : Box) (lam : Record)
    (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  let m : Marks := (lam.caps.map fun a => (a.u.x, a.t) : List (Site × ℝ))
  kernelF P g b (PhiOn Φ Q ext (m + m)) Q lam.wlo lam.whi lam.timed f

/-- The wall record given without added actions agrees with the graph: its caps are the proposed caps of the crossing edges. -/
def CapsMatch (rk : RankRule) (Q : Box) (G : Graph) (lam : Record) : Prop :=
  lam.added = [] ∧ lam.caps.Perm (capsOf rk Q G)

/-! ## Histories, candidates and flags (B.D1, B.D8) -/

/-- a marked history in `Q`: `caps = true` for a history of `Z_∘` -/
structure MHist where
  Q : Box
  lam : Record
  G : Graph
  fl : FreeList
  caps : Bool := false
def MHist.pres (h : MHist) : List Timed := if h.caps then h.lam.timed else presG h.Q h.lam h.G
def MHist.word (h : MHist) (t : ℝ) : Word := wordAt h.lam.wlo (allActs h.pres h.fl.2.1 h.fl.2.2) t

def rndR (o : ℤ) (up : Bool) (y : ℝ) : ℤ :=
  if up then o + b₀ * ⌈(y - o) / b₀⌉ else o + b₀ * ⌊(y - o) / b₀⌋
/-- `L_u`: nearest multiple of `b₀` (one fixed choice) -/
def Lof (u : ℝ) : ℕ := b₀ * ⌊u / b₀ + 1 / 2⌋₊
/-- trial cube of side `u` about `x` with shift `v`. MODEL: the cube before rounding has spatial side `L_u`. -/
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
def shifts (u : ℝ) : Set V3 := Set.Icc (-(u / 8)) (u / 8) ×ˢ (Set.Icc (-(u / 8)) (u / 8) ×ˢ Set.Icc (-(u / 8)) (u / 8))
/-- mean over the three independent uniform shifts in `[-u/8, u/8]` -/
def placeE (u : ℝ) (f : V3 → ℝ≥0∞) : ℝ≥0∞ := (volume (shifts u))⁻¹ * ∫⁻ v in shifts u, f v

open Classical in
/-- half-actions of the free moves that cross a spatial face of `Q'` -/
def halves (Q' : Box) (fl : FreeList) : List Action :=
  (List.finRange fl.1).flatMap fun i =>
    let t := fl.2.1 i
    match fl.2.2 i with
    | .move x h a b a' b' =>
      if inT Q' t then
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
/-- exclusion also at the times of prescribed actions (B.D1), then the tests; with more than `M_s` crossing edges the trial fails -/
def TrialOk (rk : RankRule) (P : Params) (H : ℝ≥0∞) (h : MHist) (Q' : Box) : Prop :=
  Admitted P H Q' (candRec rk h Q') ∧ ∀ v ∈ h.G.V, (h.G.node v).isPhys = true →
    (h.G.node v).time ≠ Q'.t0 ∧ (h.G.node v).time ≠ Q'.t1

/-- either half of the definition may be used alone (l. 616) -/
inductive FlagMode | half | trials | both
structure Flag where
  x : V3
  r : ℝ
  rho : ℝ
  mode : FlagMode
  /-- side uniform in `[r,2r]`, or `u = r` -/
  rnd : Bool
  /-- its own law of phases -/
  law : Phase → ℝ≥0∞
def Flag.avg (F : Flag) (f : Box → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ph, F.law ph * if F.rnd then (er F.r)⁻¹ * ∫⁻ u in Set.Icc F.r (2 * F.r), placeE u fun v => f (cand ph F.x u v)
    else placeE F.r fun v => f (cand ph F.x F.r v)
open Classical in
def Flag.padm (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag) (h : MHist) : ℝ≥0∞ :=
  F.avg fun Q' => if TrialOk rk P H h Q' then 1 else 0
/-- `m_r = ⌈T_r(H)²⌉` -/
def mTr (P : Params) (H : ℝ≥0∞) (r : ℝ) : ℕ := ⌈TT P H r ^ 2⌉₊
open Classical in
/-- Conditional probability of the flag given the history. MODEL: trial lists are independent of each other and of the
history, so they are integrated out: no admitted trial among `m_r` has probability `(1-p)^{m_r}`. -/
def Flag.prob (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag) (h : MHist) : ℝ≥0∞ :=
  let p := F.padm rk P H h
  match F.mode with
  | .half => if p < 1 / 2 then 1 else 0
  | .trials => (1 - p) ^ mTr P H F.r
  | .both => if p < 1 / 2 then 1 else (1 - p) ^ mTr P H F.r

def ball (z : V3) (a : ℝ) : Set V3 := {y | |y.1 - z.1| ≤ a ∧ |y.2.1 - z.2.1| ≤ a ∧ |y.2.2 - z.2.2| ≤ a}
/-- the box as a set, faces between sites -/
def boxSet (Q : Box) : Set V3 := {y | (Q.x1 : ℝ) - 1 / 2 ≤ y.1 ∧ y.1 ≤ Q.x1 + Q.L1 - 1 / 2 ∧
  (Q.x2 : ℝ) - 1 / 2 ≤ y.2.1 ∧ y.2.1 ≤ Q.x2 + Q.L2 - 1 / 2 ∧ Q.t0 ≤ y.2.2 ∧ y.2.2 ≤ Q.t1}
/-- `x` has depth at least `a` in `Q` -/
def Deep (Q : Box) (x : V3) (a : ℝ) : Prop := ball x a ⊆ boxSet Q
def End.pt (o : End) : V3 := (o.x.1, o.x.2, o.t)

/-- a family of flags at side `s` (B.D8, B.D9) -/
structure FlagsOk (P : Params) (r₀ s : ℝ) (Q : Box) (Fl : List Flag) : Prop where
  scale : ∀ F ∈ Fl, r₀ ≤ F.r ∧ F.r ≤ s / P.K
  inside : ∀ F ∈ Fl, ball F.x (16 * F.r) ⊆ boxSet Q
  disj : Fl.Pairwise fun F F' => Disjoint (ball F.x (16 * F.r)) (ball F'.x (16 * F'.r))
  coef : ∀ F ∈ Fl, 0 ≤ F.rho ∧ F.rho ≤ 1 + s ^ (-P.δ)
  law : ∀ F ∈ Fl, ∑' ph, F.law ph = 1

/-- `𝒵_{G,ℱ}(λ;b;f)` (B8). `f` may contain the probability of an extra test. -/
def Zw (rk : RankRule) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtB) (Q : Box) (lam : Record)
    (G : Graph) (H : ℝ≥0∞) (Fl : List Flag) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  er (Real.exp (-(∑ e ∈ G.full Q, G.charge e) + (Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum)) *
  ZG P g b Φ ext Q lam G fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod * f fl

/-- (B9) -/
def B9 (P : Params) (s : ℝ) (H Hact : ℝ≥0∞) : Prop := er (1 - s ^ (-P.δ)) * H ≤ Hact ∧ Hact ≤ H
/-- (B10) -/
def B10 (P : Params) (s : ℝ) (H : ℝ≥0∞) (b : Fin 3 → ℝ) : Prop := n3 b ≤ min (s ^ (-P.γ)) (s ^ (-P.δ) * amp P H s)
/-- `e^{H_act|m|}` with the convention of B.D10: `1` for `m = 0`, also at `g = 0` -/
def gPow (g : ℝ) (m : ℤ) : ℝ≥0∞ := if m = 0 then 1 else (er g)⁻¹ ^ m.natAbs
/-- unrestricted wall (l. 556): any words, any one-site matrix units in an outer strip of width `w`, no caps -/
def Unrestr (w : ℝ) (Q : Box) (lam : Record) : Prop := ∀ a ∈ lam.acts, a.kind = .half ∧ a.u.x ∈ Q.sites ∧
  inT Q a.t ∧ ∃ f, 0 ≤ faceDepth Q f a.u.x a.t ∧ faceDepth Q f a.u.x a.t ≤ w

/-- (B1), and the signs that go without saying (`σ > 0`, `γ > 0`, `0 < p₁`). -/
structure ExpOk (P : Params) : Prop where
  s0 : 0 < P.σ
  g0 : 0 < P.γ
  p0 : 0 < P.p₁
  be : 2 + 50 * P.σ < 3 - 2 * P.γ
  ze : 50 * P.σ < 1 - P.ζ
  th : 0 < P.θ₁ ∧ P.θ₁ < P.γ
  xi : P.ξ₁ + 3 * P.σ < 1
  s7 : 7 * P.σ < 1
/-- fields of `Params` on which constants may depend agree; `μ, ν, p, ε₀` are free -/
def SameFix (P₀ P : Params) : Prop := P.τ = P₀.τ ∧ P.γ = P₀.γ ∧ P.σ = P₀.σ ∧ P.ζ = P₀.ζ ∧ P.θ₁ = P₀.θ₁ ∧
  P.p₁ = P₀.p₁ ∧ P.h₀ = P₀.h₀ ∧ P.C₀ = P₀.C₀ ∧ P.B = P₀.B ∧ P.K = P₀.K
/-- standing bounds on the free fields: (J1) for the slope, `0 ≤ ν ≤ 2`, `ε₀ ≤ 1` -/
def Stand (Cμ : ℝ) (P : Params) : Prop := 0 ≤ P.ε₀ ∧ P.ε₀ ≤ 1 ∧ |P.μ| ≤ Cμ * P.ε₀ ∧ 0 ≤ P.ν ∧ P.ν ≤ 2

end FH.B
