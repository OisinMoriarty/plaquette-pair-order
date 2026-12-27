/-
FH.C_Stmt: the statements of Part C (the working text.md, l. 951–1387) as `Prop`s on the abstract path model of C_Defs. 
A model in class: `Mod M g agree c C₅` (cutting, crude bound, geometry, elementary facts). Constants are quantified BEFORE the
model, hence do not depend on the volume. Order (l. 1129 and C.4): `ϱ, ν, M, C_P, κ, c₀, r₀, ε₀, c_*`, then `R₀`.
NOT ENCODED: (d) of C.11 (needs embeddings of balls between tori); the last clauses of C.12(c) and "size of the remainder" as
statements about lattices (their arithmetic: `tail_exp`, `log_small`); the marker geometry of primitives (Input C.0, last items).
Proved elsewhere: C.4 (C_Fin), C.7, C.12(b), one raw singleton of C.5, the integers of C.6 (C_Cite).
-/
import FH.C_Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.C
open FH FH.B Classical

structure Mod (M : PM) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (C₅ R₁ : ℝ) : Prop where
  rate : 0 ≤ g ∧ g ≤ 1
  cut : Cut M g
  crude : Crude M g c.Cn c.ys
  geo : Geo M c.Cv R₁
  base : Base M g agree c.Cv C₅

/-- **Lemma C.2 (l. 984)** on the actual box kernel of Part B: `|1+sv| ≤ 5/4` for `|s| ≤ 1/8`, `|v| ≤ 2`, and `|e^{b·d}| = e^{Re b·d}`, so the
total variation at complex `y` is at most the kernel with field `Re b`, tilt `e^a·5/4` per move. No potential. -/
def C_2 : Prop := ∀ (P₀ : Params) (Cμ a : ℝ), 0 < a → ∃ Cn : ℝ, ∀ P, SameFix P₀ P → Stand Cμ P →
  ∀ (g : ℝ) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph), 0 ≤ g → g ≤ 1 → n3 b ≤ 1 / 8 → 1 ≤ Q.s → Q.IsCube →
    GraphOk (fun v => v.In Q) G → WellFormed Q lam → (g = 0 → netCount Q lam = 0) →
    gPow g (netCount Q lam) * ZG P g (fun i => if i = 2 then 0 else b i) (fun _ _ _ => 0) .open_ Q lam G (fun fl =>
      er ((Real.exp a * (5 / 4)) ^ (Finset.univ.filter fun i => ¬ (fl.2.2 i).isPin).card)) ≤ er (Real.exp (Cn * Q.s ^ 3))

variable {M : PM} {g : ℝ}

/-- **Input C.0 (l. 1019)**, the parts used: all labels satisfy C.3 on `|y| ≤ y_*`, no flags, `|S|+diam S ≤ C_r m`, and `B ≤ 1` at
`λ₀`. `Winding` primitives: `per/3 ≤ diam`. The representation at `U = 0` is the exact trace `Zex`. -/
structure Input0 (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (lam₀ Cr : ℝ) (winds : Label M g → Prop)
    (Zex : Fld → ℂ) (F₀ : Fam M g) : Prop where
  ok : ∀ a, (F₀.lab a).Ok agree c.κ c.ys
  flag : ∀ a, IsEmpty (F₀.lab a).nF
  size : ∀ a, ((F₀.lab a).S.card : ℝ) + M.diam (F₀.lab a).S ≤ Cr * (F₀.lab a).m
  B : BLe c F₀ lam₀ 1
  wind : ∀ a, winds (F₀.lab a) → M.per / 3 ≤ M.diam (F₀.lab a).S
  rep : ∀ y, ‖y‖ ≤ c.ys → Zex y = Zrep (Pot.zero M) F₀ y
  src : ∀ a θ, g = 0 → ∀ z ∈ (F₀.lab a).marks θ, M.isSrc z → M.mu 0 ((F₀.lab a).marks θ) = 0

/-- (C10) at stage `j` with the radii `r₀ ≤ r ≤ R_{j-1}` -/
def C10 (c : Cst) (R₀ : ℝ) (j : ℕ) (L : Label M g) : Prop :=
  let R := c.Rj R₀ j
  2 ^ j ≤ L.m ∧ M.diam L.S ≤ 1 / 200 * R * (L.m / 2 ^ j) ∧ (L.S.card : ℝ) ≤ R ^ 3 * (L.m / 2 ^ j) ∧
    L.fsum ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * (L.m / 2 ^ j) ∧ ∀ i, c.r₀ ≤ L.r i ∧ L.r i ≤ R / c.ϱ
/-- **Lemma C.6 (l. 1095)**, one step on the actual new family. `R₁ ≤ R₀`, periods `≥ 200R_j`. -/
def C_6 : Prop := ∀ c : Cst, c.Ok → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (M : PM) (g : ℝ) agree C₅, Mod M g agree c C₅ R₀ →
  ∀ (j : ℕ) (U : Pot M) (F : Fam M g) (ε' : ℝ), 200 * c.Rj R₀ j ≤ M.per → (∀ a, (F.lab a).Ok agree c.κ (c.del R₀ j)) →
    (∀ a, C10 c R₀ j (F.lab a)) →
    (∀ a, C10 c R₀ (j + 1) ((newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ ε').lab a)) ∧
    ∀ a, Elig (2 ^ j) (F.lab a) → M.diam (F.lab a).S ≤ c.Rj R₀ j / 50 ∧ ∀ i, (F.lab a).r i ≤ c.Rj R₀ j / c.K

/-- (C17) for the stages `i < j` -/
def C17 (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) : Prop := ∀ i < j, ∀ z, ∀ T : Finset U.ι, (∀ a ∈ T, U.gen a = i ∧ z ∈ U.sup a) →
  ∑ a ∈ T, supN (c.del R₀ (i + 1)) (U.val a) ≤ er (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i)))
/-- potentials of earlier stages: supports of diameter `≤ 9R_i`, reads, analytic, real, zero with a marker in the support -/
def PotOkC (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) : Prop := ∀ a, U.gen a < j ∧
  M.diam (U.sup a) ≤ 9 * c.Rj R₀ (U.gen a) ∧ (∀ p q y, Same M agree (U.sup a) p q → U.val a p.1 p.2 y = U.val a q.1 q.2 y) ∧
  (∀ ω G, DifferentiableOn ℂ (U.val a ω G) (Metric.ball 0 (c.del R₀ (U.gen a + 1)))) ∧
  (∀ ω G (y : Fin 4 → ℝ), (U.val a ω G fun i => (y i : ℂ)).im = 0) ∧ (∀ ω G y, M.has (U.sup a) G → U.val a ω G y = 0) ∧
  ∀ G y, Measurable fun ω => U.val a ω G y
/-- everything known at the start of stage `j` -/
structure Start (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  per : 200 * c.Rj R₀ j ≤ M.per
  lc : LC M g (c.Rj R₀ j) U c.r₀ c.K c.Ccl c.ccl c.Clow
  lab : ∀ a, (F.lab a).Ok agree c.κ (c.del R₀ j) ∧ C10 c R₀ j (F.lab a)
  pot : PotOkC agree c R₀ j U
  c17 : C17 c R₀ j U
  B : BLe c F (c.lam R₀ j) 1

/-- **Theorem C.5 (l. 1068).** "All sums converge absolutely" is replaced by the hypotheses from which C.9 proves it (`Start`, finite volume). -/
def C_5 : Prop := ∀ (c : Cst) (C₅ : ℝ), c.Ok → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (M : PM) (g : ℝ) agree, Mod M g agree c C₅ R₀ →
  ∀ (j : ℕ) (U : Pot M) (F : Fam M g), Start agree c R₀ j U F → ∀ y : Fld, ‖y‖ ≤ c.del R₀ (j + 1) →
    (∀ Q e, c.Rj R₀ j ≤ M.side Q → M.side Q ≤ 2 * c.Rj R₀ j → M.adm g Q e → M.plain Q e → Dint (g := g) U y Q e ≠ 0) →
    let s := (U.add (Vpot U F (c.Rj R₀ j) (2 ^ j) j), newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j))
    Zrep U F y = Zrep s.1 s.2 y

/-- **Lemma C.7 (l. 1165)**, (C14) and (C15). `a = 1`. Incidence of `U` at most one per cell is used only as `|U[Q]| ≤ C s³`. -/
def C_7_stmt : Prop := ∀ Cn Clow CU C' : ℝ, 0 ≤ Cn → 0 ≤ Clow → 0 ≤ CU → 0 ≤ C' → ∃ C₀ : ℝ,
  ∀ (M : PM) (g R ys r₀ K Ccl ccl : ℝ) (U : Pot M), 1 ≤ R → 0 ≤ ys → 0 ≤ g → Crude M g Cn ys → LC M g R U r₀ K Ccl ccl Clow →
  (∀ Q ω, M.wi Q 0 ω = 1) → (∀ X, Measurable (M.Ko X)) → (∀ X G, Measurable fun ω => U.on X 0 ω G) →
  (∀ n (a : M.Pt) r G, Measurable fun ω => ∫⁻ s, er (M.fail g (n := n) s ω G) ∂M.trLaw a r n) →
  (∀ a r n, M.trLaw a r n Set.univ ≤ 1) →
  (∀ Q G ω, |(U.on (M.cells Q) 0 ω G).re| ≤ CU * M.side Q ^ 3) →
  ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ),
    (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → (∀ i, r₀ ≤ r i ∧ r i ≤ M.side Q / K) →
    (∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) →
    let D := ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e
    let K₀ := fun ω => (M.Ko (M.cells Q) ω : ℝ)
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * (∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))) *
          er (Real.exp (t * K₀ ω)) ∂M.ker g Q G e ≤
        D * er (Real.exp ((1 - t) * (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ)) + t * ((Cn + Clow + CU) * M.side Q ^ 3)))) ∧
    ∫⁻ ω in {ω | C₀ * (M.side Q ^ 3 + M.kE G) < K₀ ω}, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * er (Real.exp (K₀ ω / 2)) ∂M.ker g Q G e ≤
      D * er (Real.exp (-(C' * (M.side Q ^ 3 + M.kE G))))

/-- **Lemma C.8 (l. 1181)**, (C16). `c_*` is part of `c`; `R₀` after it. -/
def C_8 : Prop := ∀ (c : Cst) (C₅ : ℝ), c.Ok → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (M : PM) (g : ℝ) agree, Mod M g agree c C₅ R₀ →
  ∀ (j : ℕ) (U : Pot M) (F : Fam M g), Start agree c R₀ j U F →
    (∀ Q e, c.Rj R₀ j ≤ M.side Q → M.side Q ≤ 2 * c.Rj R₀ j → M.adm g Q e → M.plain Q e → ∀ y : Fld, ‖y‖ ≤ c.del R₀ (j + 1) →
      ‖Dint (g := g) U y Q e / Dint (g := g) U 0 Q e - 1‖ ≤ 1 / 2) ∧
    ∀ a, Elig (2 ^ j) (F.lab a) → let L := F.lab a; let R := c.Rj R₀ j
      (∀ᵐ q ∂M.trLaw L.anchor R (M.nT g R), ∀ i ω G (y : Fld), ‖y‖ ≤ c.del R₀ (j + 1) → ¬ M.has (M.B L.anchor (4 * R)) G →
        ‖GAi U L y q i ω G‖ ≤ 3 * L.book c.c₀) ∧
      supN (c.del R₀ (j + 1)) (fun ω G y => GA U L R y ω G) ≤ er (dA R c.c₀ L) ∧
      ∀ ω G, DifferentiableOn ℂ (fun y => GA U L R y ω G) (Metric.ball 0 (c.del R₀ (j + 1))) ∧
        ∀ y : Fin 4 → ℝ, (GA U L R (fun i => (y i : ℂ)) ω G).im = 0

/-- **Lemma C.9 (l. 1205)**: absolute convergence of (C5), with total mass of the lists; `‖·‖` inside. -/
def C_9 : Prop := ∀ (M : PM) (g : ℝ) (c : Cst) (U : Pot M) (F : Fam M g) (lam₀ v δ : ℝ), 0 ≤ lam₀ → 0 < c.c₀ → 0 ≤ c.κ →
  (∀ G, IsFiniteMeasure (M.mu g G)) → Crude M g c.Cn c.ys → δ ≤ c.ys →
  (∀ y ω G, ‖y‖ ≤ δ → (U.tot y ω G).re ≤ v) → (∀ a, (F.lab a).S.Nonempty ∧ 0 ≤ (F.lab a).A ∧ IsProbabilityMeasure (F.lab a).π) →
  (∀ a ω G θ s y, ‖y‖ ≤ δ → ‖(F.lab a).f ω G θ s y‖ ≤ (F.lab a).A) → (∀ a, (F.lab a).fsum ≤ v * (F.lab a).S.card) →
  BLe c F lam₀ 1 → ∀ y : Fld, ‖y‖ ≤ δ →
    ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∑' A : Fin n → F.ι, (if Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S then
      ∫⁻ θ, ∫⁻ ω, er (‖M.w y ω‖ * Real.exp (U.tot y ω (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1)).re *
        ∏ i, ‖(F.lab (A i)).f ω (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) (θ i).1 (θ i).2 y‖)
        ∂M.mu g (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) ∂Measure.pi fun i => (F.lab (A i)).π else 0) < ⊤

/-- **Proposition C.10 (l. 1213).** The constant of (C17), (C18) depends on the packing constant `C_v` only. -/
def C_10 : Prop := ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ →
  ∀ (M : PM) (g : ℝ) agree, Mod M g agree c C₅ R₀ → ∀ (j : ℕ) (U : Pot M) (F : Fam M g), Start agree c R₀ j U F →
    let V := Vpot U F (c.Rj R₀ j) (2 ^ j) j
    let F' := newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j)
    C17 c R₀ (j + 1) (U.add V) ∧ PotOkC agree c R₀ (j + 1) (U.add V) ∧ (∀ a, (F'.lab a).Ok agree c.κ (c.del R₀ (j + 1))) ∧
      BLe c F' (c.lam R₀ (j + 1)) (5 / c.Rj R₀ j ^ 50) ∧ 5 / c.Rj R₀ j ^ 50 ≤ 1

/-- (C21), the sum from stage `j` on; finite sums -/
def C21 (c : Cst) (R₀ : ℝ) (δ : ℝ) (U : Pot M) (j : ℕ) (b : ℝ) : Prop := ∀ z, ∀ T : Finset U.ι, (∀ a ∈ T, j ≤ U.gen a ∧ z ∈ U.sup a) →
  ∑ a ∈ T, er ((1 + M.diam (U.sup a)) ^ 6) * supN δ (U.val a) ≤ er b
/-- **(C25)**, the top comparison, at the real field `y` -/
def TopC (M : PM) (g : ℝ) (Φ : Pot M) (y : Fin 4 → ℝ) (r₀ r₁ Ct ct : ℝ) : Prop :=
  ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ), (∀ i, r₀ ≤ r i ∧ r i ≤ r₁) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) → let yc : Fld := fun i => (y i : ℂ)
    ∫⁻ ω, er (‖M.w yc ω‖ * Real.exp (Φ.tot yc ω G).re) * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.mu g G ≤
      (∫⁻ ω, er (‖M.w yc ω‖ * Real.exp (Φ.tot yc ω ∅).re) ∂M.mu g ∅) * er (Real.exp (Ct * M.kE G - ct * ∑ i, r i ^ (3 / 2 : ℝ)))
/-- `Z^Φ_per(y)` -/
def Zper (M : PM) (g : ℝ) (Φ : Pot M) (y : Fld) : ℂ := ∫ ω, M.w y ω * Complex.exp (Φ.tot y ω ∅) ∂M.mu g ∅

/-- **Theorem C.11(a), (b), (e) (l. 1250).** The smallness of `ε` enters as `Input0` at `λ₀ = λ_0(R₀)`, so `ε` comes after `R₀, κ`.
The bound `j < J(D)` is used through "periods `≥ c_per D`". `R₀` depends on `c_per` too: this is not in the list of C.4. -/
def C_11_abe : Prop := ∀ (c : Cst) (C₅ Cr cper : ℝ), c.Ok → 0 < cper → ∃ R₁ C : ℝ, ∀ R₀, R₁ ≤ R₀ →
  ∀ (M : PM) (g : ℝ) agree winds Zex (F₀ : Fam M g) (D : ℝ), 1 ≤ D → cper * D ≤ M.per → Mod M g agree c C₅ R₀ →
    Input0 agree c (c.lam R₀ 0) Cr winds Zex F₀ → let J := c.J R₀ D
    (∀ j < J, LC M g (c.Rj R₀ j) (stage c R₀ F₀ j).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
    let Φ := (stage c R₀ F₀ J).1
    (∀ j ≤ J, BLe c (stage c R₀ F₀ j).2 (c.lam R₀ j) 1 ∧ ∀ a, C10 c R₀ j ((stage c R₀ F₀ j).2.lab a)) ∧
    (∀ y : Fld, ‖y‖ ≤ c.del R₀ J → Zex y = Zrep Φ (stage c R₀ F₀ J).2 y) ∧ PotOkC agree c R₀ J Φ ∧
    (∀ j, C21 c R₀ (c.del R₀ J) Φ j (Real.exp (-(c.Rj R₀ j ^ c.ν / 2)))) ∧ C21 c R₀ (c.del R₀ J) Φ 0 c.ε₀ ∧
    ∀ y : Fin 4 → ℝ, let yc : Fld := fun i => (y i : ℂ)
      ‖yc‖ ≤ c.del R₀ J / 2 → TopC M g Φ y c.r₀ (c.Rj R₀ (J - 1)) c.Ccl c.ccl →
      ∃ r : ℂ, Zex yc = Zper M g Φ yc * (1 + r) ∧ ‖r‖ ≤ Real.exp (C * Fintype.card M.Cell * Real.exp (-(c.Rj R₀ J ^ c.ν))) - 1

/-- a symmetry of the path model at `y = 0` (translation, axis reflection, time reversal) -/
structure Sym (M : PM) (g : ℝ) where
  cell : M.Cell ≃ M.Cell
  pt : M.Pt ≃ M.Pt
  hist : M.Hist ≃ᵐ M.Hist
  mk_ : M.Mk ≃ M.Mk
  cb : M.Cb ≃ᵐ M.Cb
  conv : M.Conv ≃ᵐ M.Conv
  ball : ∀ a ρ, M.B (pt a) ρ = (M.B a ρ).map cell.toEmbedding
  bary : ∀ S, M.bary (S.map cell.toEmbedding) = pt (M.bary S)
  mcell : ∀ z, M.mcell (mk_ z) = cell (M.mcell z)
  mu : ∀ G, M.mu g (G.map mk_.toEmbedding) = (M.mu g G).map hist
  cells : ∀ Q, M.cells (cb Q) = (M.cells Q).map cell.toEmbedding
  law : ∀ c a R, M.law (conv c) (pt a) R = (M.law c a R).map cb
  /-- admission is covariant when the conventions are transported with the test -/
  adm : ∀ Q ω G, M.adm g (cb Q) (M.ext (cb Q) (hist ω) (G.map mk_.toEmbedding)) ↔ M.adm g Q (M.ext Q ω G)
  ker : ∀ Q G ω G', M.ker g (cb Q) (G.map mk_.toEmbedding) (M.ext (cb Q) (hist ω) (G'.map mk_.toEmbedding)) =
    (M.ker g Q G (M.ext Q ω G')).map hist
/-- a family is covariant: labels are permuted, the auxiliary spaces are carried with their measures (time reversal flips the
fair bit inside `Θ₀`), coefficients at `y = 0` agree; trial lists are carried by `conv, cb`. -/
def Covar (γ : Sym M g) (F : Fam M g) : Prop := ∃ p : F.ι ≃ F.ι, ∀ a, let L := F.lab a; let L' := F.lab (p a)
  L'.S = L.S.map γ.cell.toEmbedding ∧ L'.m = L.m ∧ L'.A = L.A ∧ ∃ (t : L.Θ₀ ≃ᵐ L'.Θ₀) (n : L.nF ≃ L'.nF) (hr : ∀ i, L'.r (n i) = L.r i),
    L'.π₀ = L.π₀.map t ∧ (∀ i, L'.x (n i) = γ.pt (L.x i)) ∧ (∀ θ, L'.marks (t θ) = (L.marks θ).map γ.mk_.toEmbedding) ∧
    ∀ ω G θ (s : L.Smp) (s' : L'.Smp), (∀ i, s' (n i) = ⟨γ.conv (s i).1, fun k => γ.cb ((s i).2 (Fin.cast (by rw [hr i]) k))⟩) →
      L'.f (γ.hist ω) (G.map γ.mk_.toEmbedding) (t θ) s' 0 = L.f ω G θ s 0
/-- **Theorem C.11(c)**: invariance of the whole potential at every stage, at `y = 0` -/
def C_11_c : Prop := ∀ (c : Cst) (R₀ : ℝ) (M : PM) (g : ℝ) agree C₅, Mod M g agree c C₅ R₀ → ∀ (γ : Sym M g) (F₀ : Fam M g), Covar γ F₀ →
  ∀ j, 200 * c.Rj R₀ j ≤ M.per → Covar γ (stage c R₀ F₀ j).2 ∧ ∃ p : (stage c R₀ F₀ j).1.ι ≃ (stage c R₀ F₀ j).1.ι,
    ∀ a, (stage c R₀ F₀ j).1.sup (p a) = ((stage c R₀ F₀ j).1.sup a).map γ.cell.toEmbedding ∧
      ∀ ω G, (stage c R₀ F₀ j).1.val (p a) (γ.hist ω) (G.map γ.mk_.toEmbedding) 0 = (stage c R₀ F₀ j).1.val a ω G 0

/-- constant of (S1): `C_♯^top` = crude constant `Cn` minus static lower bound `-Cst`, plus incidence -/
def Csharp (c : Cst) (Cstat CU : ℝ) : ℝ := c.Cn + Cstat + CU
/-- `ε_n(R₀)` of (C23); `C` absolute up to `C^n` -/
def epsn (c : Cst) (R₀ C : ℝ) (n J : ℕ) : ℝ := (n.factorial : ℝ) * ∑ j ∈ Finset.range J, C * (2 / c.del R₀ (j + 1)) ^ n * c.Rj R₀ j ^ 9 * Real.exp (-(c.Rj R₀ j ^ c.ν))
/-- **Theorem C.12(a) (l. 1290)**, directional derivatives along `e` with `‖e‖ ≤ 1`; and `ε_n → 0`, uniformly in `J`. -/
def C_12_a : Prop := ∀ (c : Cst), c.Ok → ∀ n : ℕ, ∃ C : ℝ, (∀ η > 0, ∃ R₂ : ℝ, ∀ R₀, R₂ ≤ R₀ → ∀ J, epsn c R₀ C n J ≤ η) ∧
  ∀ R₀, 1 ≤ R₀ → ∀ (M : PM) agree (J : ℕ) (Φ : Pot M), PotOkC agree c R₀ J Φ → C17 c R₀ J Φ → ∀ z, ∀ T : Finset Φ.ι, (∀ a ∈ T, z ∈ Φ.sup a) →
    ∀ e : Fld, ‖e‖ ≤ 1 → ∑ a ∈ T, supN (c.del R₀ J / 2) (fun ω G y => (deriv^[n] (fun t : ℂ => Φ.val a ω G (y + t • e))) 0) ≤ er (epsn c R₀ C n J)
/-- **Theorem C.12(c)**, (S1), at `g = 0`; `i h` in the last coordinate -/
def C_12_c : Prop := ∀ (c : Cst) (C₅ Cr cper Cstat : ℝ), c.Ok → 0 < cper → ∃ R₁ C : ℝ, ∀ R₀, R₁ ≤ R₀ →
  ∀ (M : PM) agree winds Zex (F₀ : Fam M 0) (D : ℝ), 1 ≤ D → cper * D ≤ M.per → Mod M 0 agree c C₅ R₀ →
    Input0 agree c (c.lam R₀ 0) Cr winds Zex F₀ → let J := c.J R₀ D; let Φ := (stage c R₀ F₀ J).1; let V : ℝ := Fintype.card M.Cell
    (∀ j < J, LC M 0 (c.Rj R₀ j) (stage c R₀ F₀ j).1 c.r₀ c.K c.Ccl c.ccl c.Clow) → TopC M 0 Φ 0 c.r₀ (c.Rj R₀ (J - 1)) c.Ccl c.ccl →
    er (Real.exp (-(Cstat * V))) ≤ M.mu 0 ∅ Set.univ →
    (∀ ω (h : ℝ), |h| ≤ 1 / 2 → ‖M.w ![0, 0, 0, Complex.I * h] ω‖ ≤ Real.exp (2 * h ^ 2 * M.Ko Finset.univ ω)) →
    ∀ h : ℝ, |h| ≤ c.del R₀ J / 2 → let η := C * V * Real.exp (-(c.Rj R₀ J ^ c.ν))
      η ≤ 1 / 4 → 0 < (Zex 0).re ∧
        ‖Zex ![0, 0, 0, Complex.I * h]‖ ≤ (Zex 0).re * Real.exp ((2 * Csharp c Cstat 1 + C * epsn c R₀ C 2 J) * h ^ 2 * V + 3 * η)
/-- **Theorem C.12(d)**, for the relative remainder, directional derivatives -/
def C_12_d : Prop := ∀ (c : Cst) (C₅ Cr cper : ℝ), c.Ok → 0 < cper → ∃ R₁ C : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ n : ℕ, ∃ Cd : ℝ,
  ∀ (M : PM) (g : ℝ) agree winds Zex (F₀ : Fam M g) (D : ℝ), 1 ≤ D → cper * D ≤ M.per → Mod M g agree c C₅ R₀ →
    Input0 agree c (c.lam R₀ 0) Cr winds Zex F₀ → let J := c.J R₀ D; let Φ := (stage c R₀ F₀ J).1; let V : ℝ := Fintype.card M.Cell
    (∀ j < J, LC M g (c.Rj R₀ j) (stage c R₀ F₀ j).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
    ∀ y : Fin 4 → ℝ, let yc : Fld := fun i => (y i : ℂ)
      ‖yc‖ ≤ c.del R₀ J / 4 → c.del R₀ J * V ^ 2 ≥ 1 → TopC M g Φ y c.r₀ (c.Rj R₀ (J - 1)) c.Ccl c.ccl →
      ∀ e : Fld, ‖e‖ ≤ 1 → ‖(deriv^[n] (fun t : ℂ => Zex (yc + t • e) / Zper M g Φ (yc + t • e) - 1)) 0‖ ≤
        Cd * V ^ (2 * n) * (Real.exp (C * V * Real.exp (-(c.Rj R₀ J ^ c.ν))) - 1)

/-- **Theorem C.13 (l. 1322).** Two rates on ONE path model. `D_m` is chosen after `m, χ` and `c`, but it must work for all values
of the constants that the text excludes: `c` and `c'` agree in `ϱ, ν, C_n, C_low, c₀, C_v, C_P, C₄` only, and `R₀, κ, r₀, ε₀` are free
(subject to `c'.Ok` and the threshold of `R₀`). `C_v, C_P, C₄` are used in the proof and are not in the list of the text; they are
absolute. `J₁, J₂` = lengths of the two prefixes; both contain the common stages. `X` = region; its boundary = cells touching the outside. -/
def C_13 : Prop := ∃ C : ℝ, ∀ (c : Cst) (C₅ χ M₀ : ℝ) (m : ℕ), c.Ok → 0 < χ → 1 < M₀ * c.ν → M₀ ≤ c.Mt → ∃ Dm : ℝ,
  ∀ c' : Cst, c'.Ok → c'.ϱ = c.ϱ → c'.ν = c.ν → c'.Cn = c.Cn → c'.Clow = c.Clow → c'.c₀ = c.c₀ → c'.Cv = c.Cv → c'.CP = c.CP → c'.C4 = c.C4 →
  ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ D, Dm ≤ D → ∀ g₁ g₂ : ℝ, 0 ≤ g₁ → 0 ≤ g₂ → g₁ ≤ Real.exp (-(D ^ χ)) → g₂ ≤ Real.exp (-(D ^ χ)) →
  ∀ (M : PM) agree (F₁ : Fam M g₁) (F₂ : Fam M g₂) (J₁ J₂ : ℕ) (y : Fin 4 → ℝ), Mod M g₁ agree c' C₅ R₀ → Mod M g₂ agree c' C₅ R₀ →
    /- the tests agree at pinless histories, and so do the numbers of trials (Step 2: `C_13_step2`) -/
    (∀ R, 1 ≤ R → R ≤ (Real.log (2 + D)) ^ M₀ → M.nT g₁ R = M.nT g₂ R ∧ ∀ Q ω G, M.side Q ≤ 2 * R → M.pins (M.cells Q) ω = 0 →
      ¬ M.has (M.cells Q) (G.filter M.isSrc) → (M.adm g₁ Q (M.ext Q ω G) ↔ M.adm g₂ Q (M.ext Q ω G))) →
    /- one label family without flags; coefficients do not depend on the rate -/
    (∃ p : F₁.ι ≃ F₂.ι, ∀ a, ∃ t : (F₁.lab a).Θ₀ ≃ᵐ (F₂.lab (p a)).Θ₀, (F₂.lab (p a)).S = (F₁.lab a).S ∧ (F₂.lab (p a)).m = (F₁.lab a).m ∧
      (F₂.lab (p a)).A = (F₁.lab a).A ∧ IsEmpty (F₁.lab a).nF ∧ IsEmpty (F₂.lab (p a)).nF ∧ (F₂.lab (p a)).π₀ = (F₁.lab a).π₀.map t ∧
      ∀ θ, (F₂.lab (p a)).marks (t θ) = (F₁.lab a).marks θ ∧ ∀ ω G s s' y, (F₂.lab (p a)).f ω G (t θ) s' y = (F₁.lab a).f ω G θ s y) →
    (∀ j, c'.Rj R₀ j ≤ (Real.log (2 + D)) ^ M₀ → j < J₁ ∧ j < J₂ ∧ ‖(fun i => (y i : ℂ) : Fld)‖ ≤ c'.del R₀ (j + 1) / 2 ∧
      Start agree c' R₀ j (stage c' R₀ F₁ j).1 (stage c' R₀ F₁ j).2 ∧ Start agree c' R₀ j (stage c' R₀ F₂ j).1 (stage c' R₀ F₂ j).2) →
    /- the clean parts of the two measures are the same -/
    (∀ Q G e, M.net Q e = 0 → (∀ z ∈ G, ¬ M.isSrc z) →
      (M.ker g₁ Q G e).restrict {ω | M.pins (M.cells Q) ω = 0} = (M.ker g₂ Q G e).restrict {ω | M.pins (M.cells Q) ω = 0}) →
    /- the pinned part of the measure is small: explicit factor `g` per source and rate `√2gτ` per free pin -/
    (∀ g ∈ ({g₁, g₂} : Set ℝ), ∀ Q G e, 1 ≤ M.side Q → M.net Q e = 0 →
      ∫⁻ ω in {ω | 0 < M.pins (M.cells Q) ω ∨ ∃ z ∈ G, M.isSrc z}, er (Real.exp (M.Ko (M.cells Q) ω)) ∂M.ker g Q G e ≤
        er (g * Real.exp (c.Cn * M.side Q ^ 3))) →
    let Φ₁ := (stage c' R₀ F₁ J₁).1; let Φ₂ := (stage c' R₀ F₂ J₂).1; let yc : Fld := fun i => (y i : ℂ)
    C17 c' R₀ J₁ Φ₁ → C17 c' R₀ J₂ Φ₂ → C21 c' R₀ (c'.del R₀ J₁) Φ₁ 0 c'.ε₀ → C21 c' R₀ (c'.del R₀ J₂) Φ₂ 0 c'.ε₀ →
    ‖yc‖ ≤ c'.del R₀ J₁ → ‖yc‖ ≤ c'.del R₀ J₂ →
    ∀ (X : Finset M.Cell) (ω : M.Hist) (G : ML M),
      ‖Φ₁.on X yc ω G - Φ₂.on X yc ω G‖ ≤ C * c'.ε₀ * ((X.filter fun z => ∃ z' ∉ X, M.touch z z').card + M.pins X ω +
        (G.filter fun z => M.isSrc z ∧ M.mcell z ∈ X).card) + D ^ (-(m : ℝ)) * X.card

end FH.C
