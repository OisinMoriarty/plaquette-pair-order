/-
FH.G_Torus: periodic kernels of Part G (torus of even side `d`, rescaled period `J`), with prescribed graph, flags,
real field `y = (b,v,s)` and a potential on the cover ℤ³. No axioms, no `sorry`. MODEL marks a choice.
-/
import FH.G_Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FHG
open FH

instance : Fintype Letter := ⟨{.e, .d, .c, .s}, fun x => by cases x <;> decide⟩

/-- real field of G.0: horizontal tilt, vertical tilt, skew field `s` on one axis. MODEL: A.4 allows a number `c_e` on each
edge; Part G only uses one axis at a time. -/
structure Fld where
  b1 : ℝ := 0
  b2 : ℝ := 0
  v : ℝ := 0
  s : ℝ := 0
  hor : Bool := true

namespace Fld
def vec (y : Fld) : Fin 3 → ℝ := ![y.b1, y.b2, y.v]
def zero : Fld := {}
/-- `|y|` -/
def nm (y : Fld) : ℝ := Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2)
/-- field `(b,v)` with `s = 0` -/
def of (z : Fin 3 → ℝ) : Fld := ⟨z 0, z 1, z 2, 0, true⟩
end Fld

/-- the real number `w`, `|w| ≤ 2`, of a move (Lemma A.5(2), (A18)): `2 ×` (decrease of the count at the first site, i.e. displacement along `+e_j`, as in `FH.disp`) `×` (sign of the
channel `c`, `s`), zero off the axis -/
def skw (hor : Bool) : FreeEvent → ℝ
  | .move _ h a b a' b' => if h = hor then
      2 * ((a.n - a'.n : ℤ) : ℝ) * (if a = .s ∨ b = .s ∨ a' = .s ∨ b' = .s then -1 else 1) else 0
  | .pin .. => 0

theorem skw_le (hor : Bool) (x h a b a' b') (hm : ordMove a b a' b' = true) :
    |skw hor (.move x h a b a' b')| ≤ 2 := by
  simp only [skw]
  by_cases hh : h = hor
  · rw [if_pos hh]
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      first
      | (exfalso; revert hm; decide)
      | (simp [Letter.n])
  · rw [if_neg hh]; norm_num

/-- `∏ (1 + s w_i)` as a functional of the free events (nonnegative for `|s| ≤ 1/2`) -/
def skewF (y : Fld) (fl : FreeList) : ℝ≥0∞ := ∏ i, er (1 + y.s * skw y.hor (fl.2.2 i))

/-! ## The torus `d × d × J` -/

def tbox (d J : ℕ) : Box := ⟨0, 0, d, d, 0, if 0 < J then J else 1, d, ⟨(0, 0), true, true, false⟩, by
  split_ifs with h <;> simp [h]⟩

/-- periodic word -/
def perW {d : ℕ} (w : Fin d × Fin d → Letter) : Word := fun x =>
  if h : 0 < d then w (⟨(x.1 % d).toNat, by have := Int.emod_nonneg x.1 (b := d) (by omega); have := Int.emod_lt_of_pos x.1 (b := d) (by omega); omega⟩,
    ⟨(x.2 % d).toNat, by have := Int.emod_nonneg x.2 (b := d) (by omega); have := Int.emod_lt_of_pos x.2 (b := d) (by omega); omega⟩) else .e

def redT (d : ℕ) (x : Site) : Site := (x.1 % d, x.2 % d)
/-- units of an event with sites reduced mod `d` -/
def tunits (d : ℕ) (ev : FreeEvent) : List Unit1 := ev.units.map fun u => ⟨redT d u.x, u.a, u.a'⟩
/-- all moves of the torus, those across the seam included -/
def okT (d : ℕ) : FreeEvent → Prop
  | .move x _ a b a' b' => x ∈ (tbox d 1).sites ∧ ordMove a b a' b' = true
  | .pin x a a' => x ∈ (tbox d 1).sites ∧ pinMove a a' = true

/-- translations of the cover used for reading: `-2..2`, and `-3..3` in space for the moves -/
def cps (m : ℤ) : List (ℤ × ℤ × ℤ) :=
  let r := (List.range (2 * m.toNat + 1)).map fun i => (i : ℤ) - m
  r.flatMap fun a => r.flatMap fun b => r.map fun c => (a, b, c)
def shU (d : ℕ) (c : ℤ × ℤ × ℤ) (u : Unit1) : Unit1 := ⟨(u.x.1 + c.1 * d, u.x.2 + c.2.1 * d), u.a, u.a'⟩
def winS (d : ℕ) (x : Site) : Prop := -2 * d ≤ x.1 ∧ x.1 < 3 * d ∧ -2 * d ≤ x.2 ∧ x.2 < 3 * d
open Classical in
/-- Lift of a torus history to the cover, on the window of five periods in each direction. MODEL: finitely many copies; every
function that is read has diameter below a quarter of a period, and every test lies within two periods. -/
def liftH (d J : ℕ) (w : Word) (base : List Timed) : History :=
  ⟨w, chron ((cps 3).flatMap fun c => if c.2.2 < -2 ∨ 2 < c.2.2 then [] else
    base.map fun a => ⟨a.t + c.2.2 * J, (a.us.map (shU d c)).filter (fun u => decide (winS d u.x)), a.pin⟩)⟩
def liftM (d J : ℕ) (m : Marks) : Marks :=
  (cps 2).flatMap fun c => m.map fun p => ((p.1.1 + c.1 * d, p.1.2 + c.2.1 * d), p.2 + c.2.2 * J)

/-- cells of the fundamental domain -/
def tcells (d J : ℕ) : Finset Cell := (tbox d 1).sites ×ˢ Finset.Ico (0 : ℤ) J
open Classical in
/-- The potential of the torus. The terms are the functions of the cover, one for each translation class: the weight
`|X ∩ F|/|X|` sums to one over a class. Only supports that embed are kept (Theorem C.11(d): the prefix has no other). -/
def PhiT (Φ : MPot) (d J : ℕ) (w : Word) (base : List Timed) (m : Marks) : ℝ :=
  ∑' X : Finset Cell, if X.Nonempty ∧ 4 * cdiam X < min d J then
    ((X ∩ tcells d J).card : ℝ) / X.card * Φ X (liftH d J w base) (liftM d J m) else 0

/-! ## Graphs on the torus -/

/-- A prescribed graph on the torus. The nodes lie in the fundamental domain. The original ends `tl₀, hd₀` of an edge are
points of the cover that differ from the nodes by periods, so winding edges are included. No cap, no loose edge. -/
structure GraphOkT (d J : ℕ) (G : Graph) : Prop where
  dom : ∀ v, (G.node v).site ∈ (tbox d 1).sites ∧ 0 ≤ (G.node v).time ∧ (G.node v).time < J
  lab : ∀ e, (G.edge e).ne = -1 ∨ (G.edge e).ne = 0 ∨ (G.edge e).ne = 1
  kind : ∀ e, EdgeKind (G.edge e).tl₀ (G.edge e).hd₀
  ends : ∀ e, redT d (G.edge e).tl₀.1 = (G.node (G.edge e).tl).site ∧ redT d (G.edge e).hd₀.1 = (G.node (G.edge e).hd).site ∧
    (∃ k : ℤ, (G.edge e).tl₀.2 = (G.node (G.edge e).tl).time + k * J) ∧
    ∃ k : ℤ, (G.edge e).hd₀.2 = (G.node (G.edge e).hd).time + k * J
  src : ∀ v x u a a' s b, G.node v = .phys x u a a' s b → b = none ∧ (s = 0 ∨ s = 1 ∨ s = -1)
  inc : ∀ v, (G.node v).isPhys = true → ∃ e, (G.edge e).tl = v ∨ (G.edge e).hd = v
  dist : ∀ v v', v ≠ v' → (G.node v).isPhys = true → (G.node v').isPhys = true →
    (G.node v).site = (G.node v').site → (G.node v).time ≠ (G.node v').time
  rule : ∀ v, LocalRule G v

/-- `X` of the edges: `n_e (z_head - z_tail)` in the cover -/
def edgeXT (G : Graph) (b : Fin 3 → ℝ) : ℝ := ∑ e, let E := G.edge e
  (E.ne : ℝ) * (((E.hd₀.1.1 - E.tl₀.1.1 : ℤ) : ℝ) * b 0 + ((E.hd₀.1.2 - E.tl₀.1.2 : ℤ) : ℝ) * b 1 + (E.hd₀.2 - E.tl₀.2) * b 2)

def shNode (d J : ℕ) (c : ℤ × ℤ × ℤ) : Node → Node
  | .station x j => .station (x.1 + c.1 * d, x.2 + c.2.1 * d) (j + c.2.2 * J)
  | .phys x u a a' s b => .phys (x.1 + c.1 * d, x.2 + c.2.1 * d) (u + c.2.2 * J) a a' s b

open Classical in
/-- Lift of the graph to the window: node `(copy, v)`, and one dummy station far away for ends outside the window. -/
def liftWindow (d J : ℕ) (G : Graph) : Graph :=
  let C := cps 2
  let N' := C.length * G.N + 1
  let nd (c : ℤ × ℤ × ℤ) (v : Fin G.N) : Fin N' :=
    if h : ∃ i : Fin C.length, C.get i = c then (finProdFinEquiv (h.choose, v)).castSucc else Fin.last _
  let off (p : Site × ℝ) : ℤ × ℤ × ℤ :=
    (p.1.1 / d, p.1.2 / d, ⌊p.2 / J⌋)
  ⟨N', fun i => if h : i.1 < C.length * G.N then
      let q := finProdFinEquiv.symm (⟨i.1, h⟩ : Fin (C.length * G.N)); shNode d J (C.get q.1) (G.node q.2)
    else .station (100 * d, 100 * d) (100 * J),
   C.length * G.E, fun i =>
      let q := finProdFinEquiv.symm i
      let E := G.edge q.2
      let c := C.get q.1
      let sh (p : Site × ℝ) : Site × ℝ := ((p.1.1 + c.1 * d, p.1.2 + c.2.1 * d), p.2 + c.2.2 * J)
      ⟨nd (c + off E.tl₀) E.tl, nd (c + off E.hd₀) E.hd, E.ne, E.pe, sh E.tl₀, sh E.hd₀, E.locHd, E.charge⟩⟩

/-- Place the original tail at its torus node and move the head by the same
period vector. The displacement in the cover, including its winding, is retained. -/
def anchorEdge {N : ℕ} (node : Fin N → Node) (e : GEdge N) : GEdge N :=
  let p : Site × ℝ := ((node e.tl).site,(node e.tl).time)
  { e with tl₀ := p, hd₀ := (p.1 + (e.hd₀.1 - e.tl₀.1), p.2 + (e.hd₀.2 - e.tl₀.2)) }

/-- Choose a representative separately for each edge. No torus node is moved. -/
def anchorG (G : Graph) : Graph :=
  { G with edge := fun i => anchorEdge G.node (G.edge i) }

/-- The five copies on the cover are taken about the edge's actual tail.
This choice removes dependence on the representative used to record a torus edge. -/
def liftG (d J : ℕ) (G : Graph) : Graph := liftWindow d J (anchorG G)

/-! ## Kernel -/

/-- history on the torus: periodic word at time zero, graph, free events -/
structure THist where
  d : ℕ
  J : ℕ
  w : Word
  G : Graph
  fl : FreeList

namespace THist
variable (h : THist)
def nodes : List Timed := (List.finRange h.G.N).filterMap fun v => (h.G.node v).timed?
/-- the acting list, sites mod `d` -/
def acts : List Timed :=
  chron (h.nodes ++ List.ofFn fun i => ⟨h.fl.2.1 i, tunits h.d (h.fl.2.2 i), (h.fl.2.2 i).isPin⟩)
/-- the same with the sites of the cover, for lifting -/
def base : List Timed := h.nodes ++ List.ofFn fun i => ⟨h.fl.2.1 i, (h.fl.2.2 i).units, (h.fl.2.2 i).isPin⟩
def lift : History := liftH h.d h.J h.w h.base
def liftFl : FreeList :=
  let l := (cps 2).flatMap fun c => (List.finRange h.fl.1).map fun i => (h.fl.2.1 i + c.2.2 * h.J,
    match h.fl.2.2 i with
    | .move x hr a b a' b' => FreeEvent.move (x.1 + c.1 * h.d, x.2 + c.2.1 * h.d) hr a b a' b'
    | .pin x a a' => FreeEvent.pin (x.1 + c.1 * h.d, x.2 + c.2.1 * h.d) a a')
  ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2⟩
/-- wall record induced on a cube of the cover -/
def rec' (rk : RankRule) (Q' : Box) : Record :=
  ⟨wordAt h.lift.w h.lift.acts Q'.t0, wordAt h.lift.w h.lift.acts Q'.t1, halves Q' h.liftFl ++ capsOf rk Q' (liftG h.d h.J h.G)⟩
def occ : ℝ := ∫ t in (0 : ℝ)..h.J, (count (tbox h.d 1).sites (wordAt h.w h.acts t) : ℝ)
end THist

open Classical in
/-- weight density of a torus history: amplitudes, slope factor, field `(b,v)` with the centring `e^{-vνV}`, skew factors, potential;
the final word equals the initial one -/
def weightT (P : Params) (g : ℝ) (y : Fld) (Φ : MPot) (h : THist) : ℝ≥0∞ :=
  if (∀ i, okT h.d (h.fl.2.2 i)) ∧ ∃ v, run h.acts h.w = some v ∧ ∀ x ∈ (tbox h.d 1).sites, v x = h.w x then
    er ((∏ i, amplitude P g (h.fl.2.2 i)) * Real.exp (P.τ * P.μ * h.occ +
      ∑ i, y.vec i * current P (tbox h.d h.J) h.fl.2.2 h.occ i + PhiT Φ h.d h.J h.w h.base h.G.marks)) * skewF y h.fl
  else 0

/-- `∫ dμ_{G,y} e^Φ f` on the torus `d × d × J` -/
def ZT (P : Params) (g : ℝ) (y : Fld) (Φ : MPot) (d J : ℕ) (G : Graph) (f : THist → ℝ≥0∞) : ℝ≥0∞ :=
  er (g ^ (Finset.univ.filter fun v => (G.node v).src ≠ 0).card * Real.exp (edgeXT G y.vec)) *
    ∑ w : Fin d × Fin d → Letter, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ ts in simplex (tbox d J) n, weightT P g y Φ ⟨d, J, perW w, G, ⟨n, ts, ev⟩⟩ * f ⟨d, J, perW w, G, ⟨n, ts, ev⟩⟩

/-- `Z^Φ_per(y)` at pin rate `g` -/
def Zper (P : Params) (g : ℝ) (y : Fld) (Φ : MPot) (d J : ℕ) : ℝ≥0∞ := ZT P g y Φ d J .empty fun _ => 1

/-- volume `V` -/
def tvol (d J : ℕ) : ℝ := (d : ℝ) ^ 2 * J

def shV (d J : ℕ) (c : ℤ × ℤ × ℤ) (S : Set V3) : Set V3 := {y | (y.1 - c.1 * d, y.2.1 - c.2.1 * d, y.2.2 - c.2.2 * J) ∈ S}
/-- flags on the torus: scales in `[r₀, rm]`, reserved balls embedded and pairwise disjoint mod periods -/
structure FlagsOkT (r₀ rm : ℝ) (d J : ℕ) (Fl : List Flag) : Prop where
  scale : ∀ F ∈ Fl, r₀ ≤ F.r ∧ F.r ≤ rm
  dom : ∀ F ∈ Fl, 0 ≤ F.x.1 ∧ F.x.1 < d ∧ 0 ≤ F.x.2.1 ∧ F.x.2.1 < d ∧ 0 ≤ F.x.2.2 ∧ F.x.2.2 < J
  emb : ∀ F ∈ Fl, ∀ c : ℤ × ℤ × ℤ, c ≠ 0 → Disjoint (Q3 F.x (16 * F.r)) (shV d J c (Q3 F.x (16 * F.r)))
  disj : Fl.Pairwise fun F F' => ∀ c, Disjoint (Q3 F.x (16 * F.r)) (shV d J c (Q3 F'.x (16 * F'.r)))
  law : ∀ F ∈ Fl, ∑' ph, F.law ph = 1

/-- (C25) on the torus `d × d × J` with constants `Ct, ct`: all graphs, winding edges included, all flags with scales in
`[r₀, rm]`. Tests at `H`. -/
def C25 (rk : RankRule) (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : Fld) (Φ : MPot) (r₀ rm Ct ct : ℝ) (d J : ℕ) : Prop :=
  ∀ (G : Graph) (Fl : List Flag), GraphOkT d J G → FlagsOkT r₀ rm d J Fl →
    ZT P g y Φ d J G (fun h => (Fl.map fun F => F.probR P H (h.rec' rk)).prod) ≤
      er (Real.exp (Ct * G.E - ct * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum)) * Zper P g y Φ d J

/-- sanity: the empty graph and no flag give equality in (C25), so the statement is not refutable at the trivial list -/
theorem C25_triv (P : Params) (g : ℝ) (y : Fld) (Φ : MPot) (Ct ct : ℝ) (d J : ℕ) :
    ZT P g y Φ d J .empty (fun _ => 1) ≤ er (Real.exp (Ct * (Graph.empty.E : ℝ) - ct * 0)) * Zper P g y Φ d J := by
  simp [Zper, Graph.empty]

end FHG
#print axioms FHG.C25_triv
#print axioms FHG.skw_le
