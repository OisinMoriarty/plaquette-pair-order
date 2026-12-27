/-
FH.PA_PM: **the path model of Parts A, B, C on the torus `d × d × J` as a definite object** `pm`: refined cells (C.1), ordinary histories (B.D2), the measure `μ_{G}` with the units of the marks inserted, the density in the
complex fields, trial cubes with their law (B.D1, C.3), exterior records, the interior kernels of Lemma C.1, admission (B.D7, `FH.Admitted` at `H = log(1/g)`). DEFINITIONS; nothing is assumed about them. No axioms, no `sorry`.
Conventions fixed here because the text leaves them open (none changes a proof): (1) a midpoint cell is a closed unit cube about the midpoint; (2) a wall with a crossing edge is not admitted: C.11(c), "no trial or flag wall in
(C5)–(C9) has one", so the cap rules never enter; (3) all edges are kept as marks with both ends, the spatial flow of Lemma B.2 enters through its number only.
-/
import FH.PA_Let
open MeasureTheory FH.C
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.PA
open FHG (okT er)

/-! ## the torus -/
section torus
variable (d J : ℕ) [NeZero d] [NeZero J]
/-- sites -/
abbrev Pl := Fin d × Fin d
def tp (x : Site) : Pl d := (⟨(x.1 % d).toNat, by have := Int.emod_nonneg x.1 (b := d) (by have := NeZero.pos d; omega); have := Int.emod_lt_of_pos x.1 (b := d) (by have := NeZero.pos d; omega); omega⟩,
  ⟨(x.2 % d).toNat, by have := Int.emod_nonneg x.2 (b := d) (by have := NeZero.pos d; omega); have := Int.emod_lt_of_pos x.2 (b := d) (by have := NeZero.pos d; omega); omega⟩)
def tj (j : ℤ) : Fin J := ⟨(j % J).toNat, by have := Int.emod_nonneg j (b := J) (by have := NeZero.pos J; omega); have := Int.emod_lt_of_pos j (b := J) (by have := NeZero.pos J; omega); omega⟩
/-- refined cells: `none` = the cell `(x,j)`, `some k` = the midpoint towards `+e_k`, `k = 0, 1` space, `2` time -/
abbrev RC := (Pl d × Fin J) × Option (Fin 3)
variable {d J}
def pos (c : RC d J) : ℝ × ℝ × ℝ := ((c.1.1.1 : ℕ) + (if c.2 = some 0 then 1/2 else 0), (c.1.1.2 : ℕ) + (if c.2 = some 1 then 1/2 else 0), (c.1.2 : ℕ) + 1/2 + (if c.2 = some 2 then 1/2 else 0))
/-- next cell in direction `k` -/
def nxt (z : Pl d × Fin J) (k : Fin 3) : Pl d × Fin J :=
  if k = 0 then (tp d ((z.1.1 : ℕ) + 1, (z.1.2 : ℕ)), z.2) else if k = 1 then (tp d ((z.1.1 : ℕ), (z.1.2 : ℕ) + 1), z.2) else (z.1, tj J ((z.2 : ℕ) + 1))
/-- representative of a difference in the period centred at 0 -/
def cdf (p x : ℝ) : ℝ := x - p * round (x / p)
def dP (d J : ℕ) (p q : ℝ × ℝ × ℝ) : ℝ := max |cdf d (p.1 - q.1)| (max |cdf d (p.2.1 - q.2.1)| |cdf J (p.2.2 - q.2.2)|)
/-- `B(a,ρ)`: refined cells (closed unit cubes) that meet the closed ball -/
def Bl (a : ℝ × ℝ × ℝ) (ρ : ℝ) : Finset (RC d J) := Finset.univ.filter fun c => dP d J (pos c) a ≤ ρ + 1 / 2
open Classical in
/-- barycentre of the cell centres in the lift that is centred at one of them -/
def baryC (X : Finset (RC d J)) : ℝ × ℝ × ℝ := if h : X.Nonempty then
  let p := pos h.choose
  (p.1 + (∑ c ∈ X, cdf d ((pos c).1 - p.1)) / X.card, p.2.1 + (∑ c ∈ X, cdf d ((pos c).2.1 - p.2.1)) / X.card, p.2.2 + (∑ c ∈ X, cdf J ((pos c).2.2 - p.2.2)) / X.card) else 0
/-- refined cell of a point: a station (integer time `j`) lies in the midpoint cell between `(x,j-1)` and `(x,j)` -/
def cellR (p : Pl d × ℝ) : RC d J := if Int.fract p.2 = 0 then ((p.1, tj J (⌊p.2⌋ - 1)), some 2) else ((p.1, tj J ⌊p.2⌋), none)

/-! ## histories -/
variable (d) in
/-- an action: a free event of the torus, or any list of one-site matrix units at one time, with `some ς` if it is a mark (source `ς`) and the pin flag -/
abbrev Ac := EvT d ⊕ (List (Pl d × Letter × Letter) × Option ℤ × Bool)
def uo : Ac d → List (Pl d × Letter × Letter) | .inl e => e.1.units.map fun u => (tp d u.x, u.a, u.a') | .inr p => p.1
def isMk : Ac d → Bool | .inl _ => false | .inr p => p.2.1.isSome
def isMv : Ac d → Bool | .inl e => !e.1.isPin | .inr p => !p.2.1.isSome && !p.2.2
def isPn : Ac d → Bool | .inl e => e.1.isPin | .inr p => !p.2.1.isSome && p.2.2
instance : Countable (EvT d) := Finite.to_countable
instance : Countable (Ac d) := inferInstance
variable (d) in
/-- histories: the word at time 0 and the list of actions in the order of their times -/
abbrev Hs := Σ c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d)), (Fin c.1 → ℝ)
def tu (a : Ac d) (x : Pl d) : Option (Letter × Letter) := ((uo a).find? fun u => decide (u.1 = x)).map (·.2)
/-- letter at `x` after the actions at times `≤ t` -/
def vl (ω : Hs d) (x : Pl d) (t : ℝ) : Letter :=
  let S := Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true
  if h : S.Nonempty then ((tu (ω.1.2.2 (S.max' h)) x).getD (.e, .e)).2 else ω.1.2.1 x
/-- letter just before `t` -/
def vm (ω : Hs d) (x : Pl d) (t : ℝ) : Letter :=
  let S := Finset.univ.filter fun i => ω.2 i < t ∧ (tu (ω.1.2.2 i) x).isSome = true
  if h : S.Nonempty then ((tu (ω.1.2.2 (S.max' h)) x).getD (.e, .e)).2 else ω.1.2.1 x
/-- every unit in the region finds its input letter -/
def Cons (ω : Hs d) (S : Pl d → ℝ → Prop) : Prop := ∀ i x p, tu (ω.1.2.2 i) x = some p → S x (ω.2 i) → vm ω x (ω.2 i) = p.1
/-- sort by time -/
def srt (α : Pl d → Letter) (l : List (ℝ × Ac d)) : Hs d :=
  let m := l.mergeSort fun a b => decide (a.1 ≤ b.1)
  ⟨⟨m.length, α, fun i => (m.get i).2⟩, fun i => (m.get i).1⟩
def acs (ω : Hs d) : List (ℝ × Ac d) := List.ofFn fun i => (ω.2 i, ω.1.2.2 i)

/-! ## marks -/
variable (d) in
/-- markers: a matrix unit with its source; a station; an edge with its two ends and a name -/
inductive Mrk
  | un (x : Pl d) (u : ℝ) (a a' : Letter) (s : ℤ)
  | ps (p : Pl d × ℝ)
  | ed (p q : Pl d × ℝ) (nm : ℕ × Pl d × ℕ)
def Mrk.pt : Mrk d → Pl d × ℝ | .un x u .. => (x, u) | .ps p => p | .ed p .. => p
def Mrk.isEd : Mrk d → Bool | .ed .. => true | _ => false
def Mrk.isUn : Mrk d → Bool | .un .. => true | _ => false
def Mrk.src : Mrk d → ℤ | .un _ _ _ _ s => s | _ => 0
def Mrk.act : Mrk d → Option (ℝ × Ac d) | .un x u a a' s => some (u, .inr ([(x, a, a')], some s, decide (s ≠ 0))) | _ => none
def unl (G : Finset (Mrk d)) : List (ℝ × Ac d) := G.toList.filterMap Mrk.act

/-! ## weights -/
section wt
variable (P : Params) (hor : Bool) (g : ℝ)
/-- zero-field weight; the factor `g` of a prescribed source is here ("its explicit factor g is kept in the measure") -/
def am (g : ℝ) : Ac d → ℝ | .inl e => amplitude P g e.1 | .inr p => if (p.2.1.getD 0) ≠ 0 then g else 1
/-- displacement of a free move along `h` -/
def dpl (h : Bool) : FreeEvent → ℝ | .move _ h' a _ a' _ => if h = h' then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0
/-- "`e^{b·d}(1+sv)`" -/
def ta (y : C.Fld) : Ac d → ℂ
  | .inl e => Complex.exp (y 0 * dpl true e.1 + y 1 * dpl false e.1) * (1 + y 3 * FHG.skw hor e.1) | .inr _ => 1
open Classical in
/-- `∑_x ∫ n_x dt` over a region -/
def ocR (J : ℕ) (ω : Hs d) (S : Pl d → ℝ → Prop) : ℝ := ∑ x, ∫ t in (0:ℝ)..J, if S x t then ((vl ω x t).n : ℝ) else 0
/-- the whole torus -/
def cls (J : ℕ) (ω : Hs d) : Prop := Cons ω (fun _ _ => True) ∧ ∀ x, vl ω x J = ω.1.2.1 x
open Classical in
/-- **`μ_G`** at `y = 0`: word, free events (counting measure in labels, Lebesgue measure on ordered times), units of `G` inserted, consistent, closed in time -/
def muT (J : ℕ) (g : ℝ) (G : Finset (Mrk d)) : Measure (Hs d) :=
  ((Measure.sum fun c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) => ((volume : Measure (Fin c.1 → ℝ)).restrict (AR.Simp c.1 J)).map fun t =>
      srt c.2.1 ((List.ofFn fun i => (t i, Sum.inl (c.2.2 i))) ++ unl G)).restrict {ω | cls J ω}).withDensity
    fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))
/-- density of `μ_{G,y}`, with the centring -/
def wT (J : ℕ) (y : C.Fld) (ω : Hs d) : ℂ := (∏ i, ta hor y (ω.1.2.2 i)) * Complex.exp (y 2 * (ocR J ω (fun _ _ => True) - P.ν * (d ^ 2 * J) : ℝ))
end wt

/-! ## cubes -/
instance : MeasurableSpace Box := MeasurableSpace.comap (fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.t0, Q.len, Q.s), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev))) inferInstance
variable (Q : Box)
/-- coordinates relative to the centre of the cube, in the centred period -/
def rlc (d J : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (cdf d (p.1 - (Q.x1 + ((Q.L1 : ℝ) - 1) / 2)), cdf d (p.2.1 - (Q.x2 + ((Q.L2 : ℝ) - 1) / 2)), cdf J (p.2.2 - (Q.t0 + Q.len / 2)))
def inS (x : Pl d) : Prop := |cdf d ((x.1 : ℕ) - (Q.x1 + ((Q.L1 : ℝ) - 1) / 2))| < Q.L1 / 2 ∧ |cdf d ((x.2 : ℕ) - (Q.x2 + ((Q.L2 : ℝ) - 1) / 2))| < Q.L2 / 2
def inT (J : ℕ) (t : ℝ) : Prop := |cdf J (t - (Q.t0 + Q.len / 2))| < Q.len / 2
/-- refined cells that meet the cube -/
def cls' : Finset (RC d J) := Finset.univ.filter fun c => let r := rlc Q d J (pos c); |r.1| < Q.L1 / 2 + 1 / 2 ∧ |r.2.1| < Q.L2 / 2 + 1 / 2 ∧ |r.2.2| < Q.len / 2 + 1 / 2
/-- distance of a cell to the faces, negative if it is not inside -/
def dep (c : RC d J) : ℝ := let r := rlc Q d J (pos c); min (Q.L1 / 2 - |r.1|) (min (Q.L2 / 2 - |r.2.1|) (Q.len / 2 - |r.2.2|)) - 1 / 2
/-- interior action: "all its sites lie in B_Q and its time lies in the interval" -/
def inA (J : ℕ) (a : ℝ × Ac d) : Prop := inT Q J a.1 ∧ ∀ u ∈ uo a.2, inS Q u.1
/-- the seam `t = 0` of the time circle lies inside -/
def seam (J : ℕ) (x : Pl d) : Prop := inS Q x ∧ inT Q J 0
def md (J : ℕ) (t : ℝ) : ℝ := J * Int.fract (t / J)

/-- exterior record: words on the base at `t_-`, `t_+`; the word at time 0 and the actions outside; the markers outside and the crossing edges -/
abbrev Exr (d : ℕ) [NeZero d] := (Pl d → Letter) × (Pl d → Letter) × Hs d × Finset (Mrk d)
instance : MeasurableSpace (Finset (Mrk d)) := ⊤
instance : MeasurableSpace Letter := ⊤
def ptIn (J : ℕ) (p : Pl d × ℝ) : Prop := inS Q p.1 ∧ inT Q J p.2
open Classical in
def extT (J : ℕ) (ω : Hs d) (G : Finset (Mrk d)) : Exr d :=
  (fun x => if inS Q x then vl ω x (md J Q.t0) else .e, fun x => if inS Q x then vm ω x (md J Q.t1) else .e,
   srt (fun x => if seam Q J x then .e else ω.1.2.1 x) ((acs ω).filter fun a => ¬ inA Q J a),
   G.filter fun z => match z with | .ed p q _ => ¬ (ptIn Q J p ∧ ptIn Q J q) | z => ¬ ptIn Q J z.pt)
/-- no crossing edge -/
def plnT (J : ℕ) (e : Exr d) : Prop := ∀ z ∈ e.2.2.2, match z with | .ed p q _ => (ptIn Q J p ↔ ptIn Q J q) | _ => True
section ker
variable (P : Params) (hor : Bool)
open Classical in
/-- **`μ^Q_{G}(· | e)`** at `y = 0`, on glued histories -/
def kerT (J : ℕ) (g : ℝ) (G : Finset (Mrk d)) (e : Exr d) : Measure (Hs d) :=
  ((Measure.sum fun c : {c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) // (∀ x, ¬ seam Q J x → c.2.1 x = .e) ∧ ∀ i, ∀ u ∈ uo (Sum.inl (c.2.2 i) : Ac d), inS Q u.1} =>
      ((volume : Measure (Fin c.1.1 → ℝ)).restrict {t | t ∈ AR.Simp c.1.1 J ∧ ∀ i, inT Q J (t i)}).map fun t =>
        srt (fun x => if seam Q J x then c.1.2.1 x else e.2.2.1.1.2.1 x) (acs e.2.2.1 ++ (List.ofFn fun i => (t i, Sum.inl (c.1.2.2 i))) ++ unl G)).restrict
    {ω | Cons ω (fun x t => inS Q x ∧ inT Q J t) ∧ (∀ x, inS Q x → vl ω x (md J Q.t0) = e.1 x ∧ vm ω x (md J Q.t1) = e.2.1 x) ∧ ∀ x, seam Q J x → vl ω x J = ω.1.2.1 x}).withDensity
    fun ω => er ((∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * Real.exp (P.τ * P.μ * ocR J ω fun x t => inS Q x ∧ inT Q J t))
open Classical in
def wiT (J : ℕ) (y : C.Fld) (ω : Hs d) : ℂ := (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then ta hor y (ω.1.2.2 i) else 1) *
  Complex.exp (y 2 * (ocR J ω (fun x t => inS Q x ∧ inT Q J t) - P.ν * Q.vol : ℝ))
open Classical in
def woT (J : ℕ) (y : C.Fld) (ω : Hs d) : ℂ := (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then 1 else ta hor y (ω.1.2.2 i)) *
  Complex.exp (y 2 * (ocR J ω (fun x t => ¬ (inS Q x ∧ inT Q J t)) - P.ν * (d ^ 2 * J - Q.vol) : ℝ))
open Classical in
/-- **the wall record** (B.D4) of a record without crossing edges, in the lift of the cube -/
def recT (J : ℕ) (e : Exr d) : Record where
  wlo := fun z => if z ∈ Q.sites then e.1 (tp d z) else .e
  whi := fun z => if z ∈ Q.sites then e.2.1 (tp d z) else .e
  acts := (acs e.2.2.1).flatMap fun a => if inT Q J a.1 ∧ isMk a.2 = false then
      let t := Q.t0 + Q.len / 2 + cdf J (a.1 - (Q.t0 + Q.len / 2))
      (uo a.2).flatMap fun u => (Q.sites.toList.filter fun z => decide (tp d z = u.1)).flatMap fun z =>
        let ot (z' : Site) : Prop := z' ∉ Q.sites ∧ ∃ v ∈ uo a.2, v.1 = tp d z' ∧ ¬ inS Q v.1
        let mk (f : Face) : List Action := [⟨t, ⟨z, u.2.1, u.2.2⟩, f, faceFoot f z t, .half⟩]
        if ot (z.1 - 1, z.2) then mk .x1lo else if ot (z.1 + 1, z.2) then mk .x1hi else if ot (z.1, z.2 - 1) then mk .x2lo else if ot (z.1, z.2 + 1) then mk .x2hi else []
    else []
/-- **admission** (B.D7) at rate `g`: `H = log(1/g)` (C.13, Step 2) -/
def admT (J : ℕ) (g : ℝ) (e : Exr d) : Prop := plnT Q J e ∧ Admitted P (FHG.Hof g) Q (recT Q J e)
end ker

/-! ## trials -/
/-- conventions: "the grid phase, uniform over all offsets", and the group of eight -/
abbrev Cv8 := (Fin b₀ × Fin b₀) × Bool × Bool × Bool
instance : Nonempty Cv8 := ⟨((⟨0, by decide⟩, ⟨0, by decide⟩), true, true, true)⟩
def phs (c : Cv8) : Phase := ⟨((c.1.1 : ℕ), (c.1.2 : ℕ)), c.2.1, c.2.2.1, c.2.2.2⟩
/-- law of one trial cube (B.D1): side `u` uniform in `[R,2R]`, three shifts uniform in `[-u/8,u/8]`, corner rounded -/
def lawT (c : Cv8) (a : ℝ × ℝ × ℝ) (R : ℝ) : Measure Box :=
  (((volume : Measure (ℝ × FHG.V3)).restrict {p | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1}).withDensity fun p => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3)).map fun p => FHG.cand (phs c) a p.1 p.2

/-! ## the path model -/
open Classical in
/-- **The path model of Part C on the torus `d × d × J`** for the parameters `P` (`τ`, slope `μ`, centre `ν`, constants of the tests), skew field on the axis `hor` -/
def pm (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] : PM where
  Cell := RC d J
  dist c c' := dP d J (pos c) (pos c')
  touch c c' := dP d J (pos c) (pos c') ≤ 1 / 2
  Pt := ℝ × ℝ × ℝ
  B := Bl
  bary := baryC
  per := min d J
  Hist := Hs d
  Mk := Mrk d
  mcell z := cellR z.pt
  isSrc z := z.src ≠ 0
  kE G := (G.filter fun z => z.isEd = true).card
  mu := muT P J
  w := wT P hor J
  Ko X ω := (Finset.univ.filter fun i => isMv (ω.1.2.2 i) = true ∧ ∃ u ∈ uo (ω.1.2.2 i), cellR (u.1, ω.2 i) ∈ X).card
  pins X ω := (Finset.univ.filter fun i => isPn (ω.1.2.2 i) = true ∧ ∃ u ∈ uo (ω.1.2.2 i), cellR (u.1, ω.2 i) ∈ X).card
  Cb := Box
  cells := cls'
  side Q := Q.s
  depth := dep
  Ext := Exr d
  ext Q := extT Q J
  ker g Q := kerT Q P J g
  wi Q := wiT Q P hor J
  wo Q := woT Q P hor J
  net Q e := netCount Q (recT Q J e)
  plain Q := plnT Q J
  adm g Q := admT Q P J g
  Conv := Cv8
  law := lawT
  nT g R := ⌈TT P (FHG.Hof g) R ^ 2⌉₊
/-- two histories look the same in a set of cells: letters, and actions with their units there -/
def agT (d J : ℕ) [NeZero d] [NeZero J] (X : Finset (RC d J)) (ω ω' : Hs d) : Prop := ∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x, t) ∈ X →
  vl ω x t = vl ω' x t ∧ ∀ p k q, (∃ i, ω.2 i = t ∧ tu (ω.1.2.2 i) x = some p ∧ isMk (ω.1.2.2 i) = k ∧ isPn (ω.1.2.2 i) = q) ↔
    ∃ i, ω'.2 i = t ∧ tu (ω'.1.2.2 i) x = some p ∧ isMk (ω'.1.2.2 i) = k ∧ isPn (ω'.1.2.2 i) = q
end torus
end FH.PA
#print axioms FH.PA.pm
