/-
FH.C_Defs: objects of Part C (the working text.md, l. 951–1387): path model, labels (C3),(C4), representation (C5), trials and ratios (C8),(C9),
the five kinds of new labels, the stages. 
The path space is ABSTRACT: `PM` lists the data that Part C uses; what the text proves or takes about them is in named `Prop`s
(`Cut` = (C1), `Crude` = (C2), `Geo`, `Reads`), never in the data. No instance of `PM` for the actual torus is constructed.
Fields `y = (b₁,b₂,b₃,s) ∈ ℂ⁴`, sup norm. Complex measures are written `density • positive measure at y = 0`.
-/
import FH.C_Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.C
open FH FH.B Classical

abbrev Fld := Fin 4 → ℂ

/-- Path model in a finite volume, for all pin rates `g` at once. -/
structure PM where
  Cell : Type
  [cF : Fintype Cell]
  /-- sup distance of cells; `touch` for connectedness -/
  dist : Cell → Cell → ℝ
  touch : Cell → Cell → Prop
  /-- anchors and closed balls `B(a,ρ)` -/
  Pt : Type
  B : Pt → ℝ → Finset Cell
  /-- barycentre of the (lifted) footprint -/
  bary : Finset Cell → Pt
  /-- smallest period -/
  per : ℝ
  Hist : Type
  [hM : MeasurableSpace Hist]
  /-- markers: units, sources, caps, edge ends, null tethers -/
  Mk : Type
  mcell : Mk → Cell
  isSrc : Mk → Prop
  /-- number of full edges of a mark list -/
  kE : Finset Mk → ℕ
  /-- `μ_{G}` at `y = 0`, rate `g` -/
  mu : ℝ → Finset Mk → Measure Hist
  /-- density of `μ_{G,y}` against `μ_G` -/
  w : Fld → Hist → ℂ
  /-- number of ordinary moves, and of free pins, with the cells they touch -/
  Ko : Finset Cell → Hist → ℕ
  pins : Finset Cell → Hist → ℕ
  /-- cubes, their closed cells, sides, distance of a cell to the faces -/
  Cb : Type
  [bM : MeasurableSpace Cb]
  cells : Cb → Finset Cell
  side : Cb → ℝ
  depth : Cb → Cell → ℝ
  /-- exterior records -/
  Ext : Type
  [eM : MeasurableSpace Ext]
  ext : Cb → Hist → Finset Mk → Ext
  /-- `μ^Q_{G}(·|e)` at `y = 0`, as a measure on glued histories `e ∘ ω_in` -/
  ker : ℝ → Cb → Finset Mk → Ext → Measure Hist
  /-- interior part of the density -/
  wi : Cb → Fld → Hist → ℂ
  wo : Cb → Fld → Hist → ℂ
  /-- net pin count of the wall; wall without crossing edges and caps; admission at rate `g` -/
  net : Cb → Ext → ℤ
  plain : Cb → Ext → Prop
  adm : ℝ → Cb → Ext → Prop
  /-- convention labels: grid phase and element of the group of eight -/
  Conv : Type
  [vF : Fintype Conv]
  [vN : Nonempty Conv]
  [vM : MeasurableSpace Conv]
  /-- law of one trial cube at centre `a`, radius `R` -/
  law : Conv → Pt → ℝ → Measure Cb
  /-- `⌈T_R(H)²⌉` -/
  nT : ℝ → ℝ → ℕ
attribute [instance] PM.cF PM.hM PM.bM PM.eM PM.vF PM.vN PM.vM

variable (M : PM)
abbrev ML := Finset M.Mk
/-- some marker of `G` lies in `X` -/
def PM.has (X : Finset M.Cell) (G : ML M) : Prop := ∃ z ∈ G, M.mcell z ∈ X
def PM.diam (X : Finset M.Cell) : ℝ := sSup {a | a = 0 ∨ ∃ x ∈ X, ∃ y ∈ X, a = M.dist x y}
def PM.conn (X : Finset M.Cell) : Prop := X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun u v => v ∈ X ∧ M.touch u v) x y

/-- one trial list: convention and `n` cubes -/
abbrev Tr (n : ℕ) := M.Conv × (Fin n → M.Cb)
/-- uniform convention, then independent cubes with the SAME convention -/
def PM.trLaw (a : M.Pt) (R : ℝ) (n : ℕ) : Measure (Tr M n) :=
  (Fintype.card M.Conv : ℝ≥0∞)⁻¹ • ∑ c : M.Conv, (Measure.pi fun _ : Fin n => M.law c a R).map fun Q => (c, Q)
/-- `I_Q` read on `(ω,G)` -/
def PM.I (g : ℝ) (Q : M.Cb) (ω : M.Hist) (G : ML M) : ℝ := if M.adm g Q (M.ext Q ω G) then 1 else 0
/-- failure of the whole list -/
def PM.fail (g : ℝ) {n : ℕ} (q : Tr M n) (ω : M.Hist) (G : ML M) : ℝ := if ∀ i, ¬ M.adm g (q.2 i) (M.ext (q.2 i) ω G) then 1 else 0

/-- **Label** (Definition C.3), at rate `g` (the number of trials of a flag depends on `g`). `Θ₀` = all auxiliary variables except the
trial lists of the active flags; those are independent of `θ₀` and of each other. `f` sees all markers of the history. -/
structure Label (g : ℝ) where
  S : Finset M.Cell
  m : ℕ
  Θ₀ : Type
  [tM : MeasurableSpace Θ₀]
  π₀ : Measure Θ₀
  marks : Θ₀ → ML M
  /-- index of the active flags, centres, radii -/
  nF : Type
  [fF : Fintype nF]
  x : nF → M.Pt
  r : nF → ℝ
  f : M.Hist → ML M → Θ₀ → (∀ i, Tr M (M.nT g (r i))) → Fld → ℂ
  A : ℝ
attribute [instance] Label.tM Label.fF
variable {M} {g : ℝ}
abbrev Label.Smp (L : Label M g) := ∀ i, Tr M (M.nT g (L.r i))
abbrev Label.Θ (L : Label M g) := L.Θ₀ × L.Smp
def Label.π (L : Label M g) : Measure L.Θ := L.π₀.prod (Measure.pi fun i => M.trLaw (L.x i) (L.r i) _)
def Label.anchor (L : Label M g) : M.Pt := M.bary L.S
def Label.fsum (L : Label M g) : ℝ := ∑ i, L.r i ^ (3 / 2 : ℝ)
/-- (C4) -/
def Label.book (c₀ : ℝ) (L : Label M g) : ℝ := L.A * Real.exp (-(c₀ * L.fsum))
def Label.ind (L : Label M g) (ω : M.Hist) (G : ML M) (s : L.Smp) : ℝ := ∏ i, M.fail g (s i) ω G
/-- histories and markers agree on `X` -/
def Same (M : PM) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (X : Finset M.Cell) (p q : M.Hist × ML M) : Prop :=
  agree X p.1 q.1 ∧ (p.2.filter fun z => M.mcell z ∈ X) = q.2.filter fun z => M.mcell z ∈ X

/-- the requirements of Definition C.3; (C3) as a supremum over `|y| ≤ δ` -/
structure Label.Ok (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (κ δ : ℝ) (L : Label M g) : Prop where
  conn : M.conn L.S
  m1 : 1 ≤ L.m
  prob : IsProbabilityMeasure L.π₀
  inside : ∀ θ, ∀ z ∈ L.marks θ, M.mcell z ∈ L.S
  res : ∀ i, M.B (L.x i) (16 * L.r i) ⊆ L.S
  dis : ∀ i j, i ≠ j → Disjoint (M.B (L.x i) (16 * L.r i)) (M.B (L.x j) (16 * L.r j))
  reads : ∀ p q θ s y, Same M agree L.S p q → L.f p.1 p.2 θ s y = L.f q.1 q.2 θ s y
  A0 : 0 ≤ L.A
  C3 : ∀ ω G θ s y, ‖y‖ ≤ δ → ‖L.f ω G θ s y‖ ≤ L.A * Real.exp (-(κ * M.kE (L.marks θ))) * L.ind ω G s
  meas : ∀ G y, Measurable fun p : M.Hist × L.Θ => L.f p.1 G p.2.1 p.2.2 y
  anal : ∀ ω G θ s, DifferentiableOn ℂ (L.f ω G θ s) (Metric.ball 0 δ)
  real_ : ∀ ω G θ s (y : Fin 4 → ℝ), (L.f ω G θ s fun i => (y i : ℂ)).im = 0

/-- countable family of labels -/
structure Fam (M : PM) (g : ℝ) where
  ι : Type
  [ct : Countable ι]
  lab : ι → Label M g
attribute [instance] Fam.ct
/-- potential: countably many functions with declared supports; `gen` = stage at which a function was made -/
structure Pot (M : PM) where
  ι : Type
  [ct : Countable ι]
  sup : ι → Finset M.Cell
  val : ι → M.Hist → ML M → Fld → ℂ
  gen : ι → ℕ
attribute [instance] Pot.ct
def Pot.zero (M : PM) : Pot M := ⟨Empty, fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
def Pot.add (U V : Pot M) : Pot M := ⟨U.ι ⊕ V.ι, Sum.elim U.sup V.sup, Sum.elim U.val V.val, Sum.elim U.gen V.gen⟩
def Pot.tot (U : Pot M) (y : Fld) (ω : M.Hist) (G : ML M) : ℂ := ∑' i, U.val i ω G y
/-- `U[Q]`: functions whose support meets `X` -/
def Pot.on (U : Pot M) (X : Finset M.Cell) (y : Fld) (ω : M.Hist) (G : ML M) : ℂ :=
  ∑' i, if Disjoint (U.sup i) X then 0 else U.val i ω G y
/-- sup over histories, markers and the disc, in `[0,∞]` -/
def supN (δ : ℝ) (f : M.Hist → ML M → Fld → ℂ) : ℝ≥0∞ := ⨆ (ω) (G) (y : {y : Fld // ‖y‖ ≤ δ}), er ‖f ω G y‖

/-- **(C5)** -/
def Zrep (U : Pot M) (F : Fam M g) (y : Fld) : ℂ :=
  ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' A : Fin n → F.ι,
    if Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S then
      ∫ θ, ∫ ω, let G := Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1
        M.w y ω * Complex.exp (U.tot y ω G) * ∏ i, (F.lab (A i)).f ω G (θ i).1 (θ i).2 y
        ∂M.mu g (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) ∂Measure.pi fun i => (F.lab (A i)).π
    else 0

/-! ## (C8), (C9) -/
section ratio
variable (U : Pot M) (L : Label M g) (R : ℝ) (y : Fld)
def Dint (Q : M.Cb) (e : M.Ext) : ℂ := ∫ ω, M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅) ∂M.ker g Q ∅ e
/-- the factors `1 - I_l`, `l < i`, stay inside, read on the history with the markers of `A` -/
def Nint {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) : ℂ :=
  ∫ θ, ∫ ω, M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1)) * L.f ω (L.marks θ.1) θ.1 θ.2 y *
    ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ) ∂M.ker g (q.2 i) (L.marks θ.1) e ∂L.π
/-- `G_{A,i}`; no quotient where `I_i = 0` -/
def GAi {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ℂ :=
  let e := M.ext (q.2 i) ω G
  if M.adm g (q.2 i) e then Nint U L y q i e / Dint (g := g) U y (q.2 i) e else 0
/-- exclusion rule -/
def excl (ω : M.Hist) (G : ML M) (z : ℂ) : ℂ := if M.has (M.B L.anchor (4 * R)) G then 0 else z
def GA (ω : M.Hist) (G : ML M) : ℂ :=
  excl L R ω G (∫ q, ∑ i, GAi U L y q i ω G ∂M.trLaw L.anchor R (M.nT g R))
end ratio

/-- `m < 2W` -/
def Elig (W : ℕ) (L : Label M g) : Prop := L.m < 2 * W
/-- `V = ∑ G_A` over eligible labels -/
def Vpot (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) : Pot M where
  ι := {a : F.ι // Elig W (F.lab a)}
  sup a := M.B (F.lab a.1).anchor (4 * R)
  val a := fun ω G y => GA U (F.lab a.1) R y ω G
  gen _ := j
/-- enlarged footprint -/
def tS (R : ℝ) (W : ℕ) (L : Label M g) : Finset M.Cell := if Elig W L then M.B L.anchor (32 * R) else L.S

/-- particles: true labels, or dummies of eligible labels -/
def Particle (F : Fam M g) (W : ℕ) := F.ι ⊕ {a : F.ι // Elig W (F.lab a)}
instance (F : Fam M g) (W : ℕ) : Countable (Particle F W) := inferInstanceAs (Countable (_ ⊕ _))
section new
variable (U : Pot M) (F : Fam M g) (R : ℝ) (W : ℕ)
def Particle.lab {F : Fam M g} {W : ℕ} : Particle F W → Label M g | .inl a => F.lab a | .inr a => F.lab a.1
def Particle.tru {F : Fam M g} {W : ℕ} : Particle F W → Bool | .inl _ => true | .inr _ => false
/-- book-keeping allowance of a dummy: `d_A = 6R⁶ b_A` -/
def dA (c₀ : ℝ) (L : Label M g) : ℝ := 6 * R ^ 6 * L.book c₀

/-- A particle as a label: the dummy has no marks, no flags, coefficient `-G_A`. -/
def Particle.asLabel (c₀ : ℝ) (p : Particle F W) : Label M g :=
  match p with
  | .inl a => F.lab a
  | .inr a => { S := M.B (F.lab a.1).anchor (32 * R), m := (F.lab a.1).m, Θ₀ := Unit, π₀ := Measure.dirac (), marks := fun _ => ∅
                nF := Empty, x := Empty.elim, r := Empty.elim, f := fun ω G _ _ y => -GA U (F.lab a.1) R y ω G, A := dA R c₀ (F.lab a.1) }

/-- index of clusters: ordered lists of `n ≥ 2`, connected by enlarged footprints, true members with disjoint old footprints -/
def CIx := {c : Σ n : ℕ, Fin n → Particle F W // 2 ≤ c.1 ∧
  (∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (tS R W (c.2 a).lab) (tS R W (c.2 b).lab)) i j) ∧
  ∀ i j, i ≠ j → (c.2 i).tru = true → (c.2 j).tru = true → Disjoint (c.2 i).lab.S (c.2 j).lab.S}
instance : Countable (CIx F R W) := by unfold CIx; infer_instance

/-- **Kind 1.** The weight `1/n!` is put into the coefficient. -/
def cluster (c₀ : ℝ) (c : CIx F R W) : Label M g :=
  let n := c.1.1
  let P : Fin n → Label M g := fun i => (c.1.2 i).asLabel U F R W c₀
  { S := Finset.univ.biUnion fun i => tS R W (c.1.2 i).lab
    m := ∑ i, (P i).m
    Θ₀ := ∀ i, (P i).Θ₀
    π₀ := Measure.pi fun i => (P i).π₀
    marks := fun θ => Finset.univ.biUnion fun i => (P i).marks (θ i)
    nF := Σ i, (P i).nF
    x := fun a => (P a.1).x a.2
    r := fun a => (P a.1).r a.2
    f := fun ω G θ s y => ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y
    A := ((n.factorial : ℝ)⁻¹) * ∏ i, (P i).A }

/-- `1 - e^{-V_{Q}}` -/
def resF (j : ℕ) (Q : M.Cb) (y : Fld) (ω : M.Hist) (G : ML M) : ℂ := 1 - Complex.exp (-(Vpot U F R W j).on (M.cells Q) y ω G)
/-- **Kind 3**: the old trial lists become ordinary auxiliary variables; one new active flag -/
def failed (L : Label M g) : Label M g where
  S := M.B L.anchor (32 * R)
  m := L.m + W
  Θ₀ := L.Θ
  π₀ := L.π
  marks θ := L.marks θ.1
  nF := Unit
  x _ := L.anchor
  r _ := R
  f ω G θ s y := L.f ω G θ.1 θ.2 y * (M.fail g (s ()) ω G : ℂ)
  A := L.A
/-- **Kind 4**; `ε'` is the allowance (C18) -/
def trueRes (j : ℕ) (ε' : ℝ) (L : Label M g) : Label M g where
  S := M.B L.anchor (32 * R)
  m := L.m + W
  Θ₀ := L.Θ₀ × Tr M (M.nT g R)
  π₀ := L.π₀.prod (M.trLaw L.anchor R _)
  marks θ := L.marks θ.1
  nF := L.nF
  x := L.x
  r := L.r
  f ω G θ s y := L.f ω G θ.1 s y * ∑ i, (M.I g (θ.2.2 i) ω G : ℂ) *
    (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (θ.2.2 l) ω G : ℝ) : ℂ)) * resF U F R W j (θ.2.2 i) y ω G
  A := L.A * ε'
/-- **Kind 5** -/
def dumRes (j : ℕ) (c₀ ε' : ℝ) (L : Label M g) : Label M g where
  S := M.B L.anchor (32 * R)
  m := L.m + W
  Θ₀ := Tr M (M.nT g R)
  π₀ := M.trLaw L.anchor R _
  marks _ := ∅
  nF := Empty
  x := Empty.elim
  r := Empty.elim
  f ω G q _ y := excl L R ω G (-∑ i, GAi U L y q i ω G * resF U F R W j (q.2 i) y ω G)
  A := dA R c₀ L * ε'

/-- the new family -/
def newFam (j : ℕ) (c₀ ε' : ℝ) : Fam M g where
  ι := CIx F R W ⊕ {a : F.ι // ¬ Elig W (F.lab a)} ⊕ (Fin 3 × {a : F.ι // Elig W (F.lab a)})
  lab
    | .inl c => cluster U F R W c₀ c
    | .inr (.inl a) => F.lab a.1
    | .inr (.inr (k, a)) => if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1)
        else dumRes U F R W j c₀ ε' (F.lab a.1)
end new

/-! ## Constants and stages (C.4) -/

/-- constants fixed before `R₀`. `C4` = absolute constant of (C18). -/
structure Cst where
  (κ c₀ ϱ ν Mt CP Cv K Cn Clow Ccl ccl cs ys C4 r₀ ε₀ : ℝ)
/-- choices of C.4. `C_top, c_top` enter `κ, c₀` in the same way; here `Ccl, ccl` are max and min of the two pairs. -/
structure Cst.Ok (c : Cst) : Prop where
  c0 : 0 < c.c₀ ∧ c.c₀ ≤ c.ccl / 2
  k : max c.Ccl 0 + 1 ≤ c.κ
  v : 1 ≤ c.Cv
  K1 : 1 ≤ c.K
  r : 134 * 200 ≤ c.ϱ ∧ c.K ≤ c.ϱ ∧ 4 ≤ c.ϱ ∧ 2 * (2 * c.Cv * 33 ^ 3) ≤ c.ϱ ^ 3
  n : 0 < c.ν ∧ c.ϱ ^ c.ν < Real.sqrt 2 ∧ 4 < c.Mt * c.ν
  P : 200 ≤ c.CP
  s : 0 < c.cs ∧ c.cs ≤ c.ys ∧ c.ys ≤ 1 / 8
  pos : 0 ≤ c.Cn ∧ 0 ≤ c.Clow ∧ 1 ≤ c.r₀ ∧ 0 < c.ε₀ ∧ 1 ≤ c.C4
variable (c : Cst) (R₀ : ℝ)
def Cst.Rj (j : ℕ) : ℝ := R₀ * c.ϱ ^ j
def Cst.lam (j : ℕ) : ℝ := 1 + R₀ ^ c.ν + ∑' k : ℕ, c.CP * Real.log (2 * c.Rj R₀ (j + k)) / 2 ^ (j + k)
/-- radius of the disc of the labels at the START of stage `j`: `δ_{j-1}` -/
def Cst.del : ℕ → ℝ | 0 => c.ys | j + 1 => c.cs / c.Rj R₀ j ^ 10
/-- allowance (C18) -/
def Cst.eps (j : ℕ) : ℝ := c.C4 * c.Rj R₀ j ^ 12 * Real.exp (-(c.lam R₀ j * 2 ^ j))
/-- `J(D) = min{j : R_j > (log(2+D))^M}` -/
def Cst.J (D : ℝ) : ℕ := sInf {j | (Real.log (2 + D)) ^ c.Mt < c.Rj R₀ j}
/-- the stages: potential `Φ^{[j]}` and labels at the start of stage `j` -/
def stage (F₀ : Fam M g) : ℕ → Pot M × Fam M g
  | 0 => (Pot.zero M, F₀)
  | j + 1 => let s := stage F₀ j
    (s.1.add (Vpot s.1 s.2 (c.Rj R₀ j) (2 ^ j) j), newFam s.1 s.2 (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j))
/-- `B_j ≤ b`, written with partial sums so that divergence is not hidden -/
def BLe (F : Fam M g) (lamb b : ℝ) : Prop := ∀ z, ∀ T : Finset F.ι, (∀ a ∈ T, z ∈ (F.lab a).S) →
  ∑ a ∈ T, (F.lab a).book c.c₀ * Real.exp (lamb * (F.lab a).m) ≤ b

/-! ## Named properties of the path model -/

/-- **(C1)** in the form used: same exterior measure for all inner lists; also the splitting of the density. -/
structure Cut (M : PM) (g : ℝ) : Prop where
  split : ∀ Q y ω, M.w y ω = M.wi Q y ω * M.wo Q y ω
  /-- glued histories have the exterior record they were glued to; `Gi` well inside does not change it -/
  glue : ∀ Q Gi Go e, (∀ z ∈ Gi, 0 < M.depth Q (M.mcell z)) → ∀ᵐ ω ∂M.ker g Q Gi e, ∀ ω', M.ext Q ω' Go = e → M.ext Q ω (Gi ∪ Go) = e
  C1 : ∀ (Q : M.Cb) (Go : ML M), (∀ z ∈ Go, M.mcell z ∉ M.cells Q) → ∃ ρ : Measure M.Ext, SFinite ρ ∧
    (∀ᵐ e ∂ρ, ∃ ω, M.ext Q ω Go = e) ∧ ∀ Gi : ML M, (∀ z ∈ Gi, 0 < M.depth Q (M.mcell z)) →
      ∀ F : M.Hist → ℂ, Integrable F (M.mu g (Gi ∪ Go)) →
        Integrable (fun e => ∫ ω, F ω ∂M.ker g Q Gi e) ρ ∧ ∫ ω, F ω ∂M.mu g (Gi ∪ Go) = ∫ e, ∫ ω, F ω ∂M.ker g Q Gi e ∂ρ
/-- **(C2)** with `a = 1`, constant `Cn`, on cubes and on the whole volume -/
structure Crude (M : PM) (g Cn ys : ℝ) : Prop where
  cube : ∀ Q e G y, ‖y‖ ≤ ys → 1 ≤ M.side Q → (g = 0 → M.net Q e = 0) →
    gPow g (M.net Q e) * ∫⁻ ω, er (‖M.wi Q y ω‖ * Real.exp (M.Ko (M.cells Q) ω)) ∂M.ker g Q G e ≤ er (Real.exp (Cn * M.side Q ^ 3))
  tot : ∀ G y, ‖y‖ ≤ ys → ∫⁻ ω, er (‖M.w y ω‖ * Real.exp (M.Ko Finset.univ ω)) ∂M.mu g G ≤ er (Real.exp (Cn * Fintype.card M.Cell))
/-- geometry of cells and trial cubes (C.1, C.3, B.D1) at radii `≥ R₁` with periods `≥ 200R` -/
structure Geo (M : PM) (Cv R₁ : ℝ) : Prop where
  ball_card : ∀ a ρ, 1 ≤ ρ → ((M.B a ρ).card : ℝ) ≤ Cv * ρ ^ 3
  /-- lifted footprint within `R/20` of its barycentre -/
  bary : ∀ S R, M.conn S → R₁ ≤ R → 200 * R ≤ M.per → M.diam S ≤ R / 50 → S ⊆ M.B (M.bary S) (R / 20)
  prob : ∀ c a R, R₁ ≤ R → 200 * R ≤ M.per → IsProbabilityMeasure (M.law c a R)
  trial : ∀ c a R, R₁ ≤ R → 200 * R ≤ M.per → ∀ᵐ Q ∂M.law c a R, R ≤ M.side Q ∧ M.side Q ≤ 2 * R ∧ M.cells Q ⊆ M.B a (2 * R) ∧
    ∀ z ∈ M.B a (R / 20), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z
  nT : ∀ g R, R₁ ≤ R → (M.nT g R : ℝ) ≤ 2 * R ^ 6
/-- **(LC_j)**, (C12) and (C13), at `y = 0`, potential `U`. The samples of the flags are integrated. -/
structure LC (M : PM) (g R : ℝ) (U : Pot M) (r₀ K Ccl ccl Clow : ℝ) : Prop where
  C12 : ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ),
    (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → (∀ i, r₀ ≤ r i ∧ r i ≤ M.side Q / K) →
    (∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) →
    ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.ker g Q G e ≤
      (∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e) * er (Real.exp (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ)))
  C13 : ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → (g = 0 → M.net Q e = 0) ∧
    er (Real.exp (-(Clow * M.side Q ^ 3))) ≤ gPow g (M.net Q e) * ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e

/-- elementary facts on cells, markers, densities and records used without comment in Part C. `C₅` = constant of the change of weight in C.8. -/
structure Base (M : PM) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (Cv C₅ : ℝ) : Prop where
  dist0 : ∀ x, M.dist x x = 0
  symm : ∀ x y, M.dist x y = M.dist y x
  tri : ∀ x y z, M.dist x z ≤ M.dist x y + M.dist y z
  /-- cells are closed and unit, so touching or equal cells are at distance `0`..`1` of each other -/
  near : ∀ x y, M.touch x y → M.dist x y ≤ 1
  ball : ∀ a ρ, 0 ≤ ρ → M.diam (M.B a ρ) ≤ 2 * ρ + 1
  mono : ∀ a ρ ρ', ρ ≤ ρ' → M.B a ρ ⊆ M.B a ρ'
  bconn : ∀ a ρ, 1 ≤ ρ → M.conn (M.B a ρ)
  k0 : M.kE ∅ = 0
  kadd : ∀ G G', Disjoint G G' → M.kE (G ∪ G') = M.kE G + M.kE G'
  w0 : ∀ ω, M.w 0 ω = 1
  wi0 : ∀ Q ω, M.wi Q 0 ω = 1
  wmeas : ∀ y, Measurable (M.w y) ∧ ∀ Q, Measurable (M.wi Q y) ∧ Measurable (M.wo Q y)
  winz : ∀ Q ω, DifferentiableOn ℂ (fun y => M.wi Q y ω) (Metric.ball 0 (1 / 8))
  /-- `w^{in}_y = e^ζ`, `|ζ| ≤ C₅|y|(K_o + s³)` -/
  wchg : ∀ Q ω (y : Fld), ‖y‖ ≤ 1 / 8 → 1 ≤ M.side Q → ∃ ζ : ℂ, M.wi Q y ω = Complex.exp ζ ∧
    ‖ζ‖ ≤ C₅ * ‖y‖ * (M.Ko (M.cells Q) ω + M.side Q ^ 3)
  Kmeas : ∀ X, Measurable (M.Ko X)
  wreal : ∀ Q ω (y : Fin 4 → ℝ), (M.wi Q (fun i => (y i : ℂ)) ω).im = 0
  /-- joint measurability in the cube, which the text never mentions -/
  mI : ∀ G, MeasurableSet {p : M.Cb × M.Hist | M.adm g p.1 (M.ext p.1 p.2 G)}
  mext : ∀ G, Measurable fun p : M.Cb × M.Hist => M.ext p.1 p.2 G
  mker : ∀ G, Measurable fun p : M.Cb × M.Ext => M.ker g p.1 G p.2
  mwi : ∀ y, Measurable fun p : M.Cb × M.Hist => M.wi p.1 y p.2
  mcells : ∀ z, MeasurableSet {Q | z ∈ M.cells Q}
  fin : ∀ G, IsFiniteMeasure (M.mu g G)
  /-- equal exterior records: same path and markers off `Q` -/
  off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')
  /-- the record of `Q` is read in any set that contains `Q`; no marker near the faces: plain wall -/
  local_ : ∀ Q X p q, M.cells Q ⊆ X → Same M agree X p q → M.adm g Q (M.ext Q p.1 p.2) = M.adm g Q (M.ext Q q.1 q.2)
  plain : ∀ Q ω G, (∀ z ∈ G, 4 < M.depth Q (M.mcell z) ∨ M.mcell z ∉ M.cells Q) → M.plain Q (M.ext Q ω G)

end FH.C
