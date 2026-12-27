/-
FH.E_Defs: objects of Part E of `../the working text.md` (lines 1388-1807), with concrete definitions through test functions.
Independent of FH.Core. Namespace `FHE`, so that it can be imported together with D_* and F_* (which define the same words).

MODEL choices.
* `V = Fin 3 → ℝ`. Its Lean norm is the maximum norm; the Euclidean norm is `nE`. Smoothness and derivatives do not see the difference.
* An `L²` class is given by a Borel representative. `u ∈ W^{1,2}(U)` is the pair `(u,p)`, `p` the weak gradient.
* "smooth on `Q̄`" = restriction of a `C^∞` function on `ℝ³` (the same class, by Whitney/Seeley extension).
* `ℓ ∈ H^{-1/2}(∂Q)` with `‖ℓ‖ ≤ N` is a linear functional on `H¹(Q)` with `|ℓ(u)| ≤ N‖u‖_{H¹}` that vanishes on `C_c^∞(Q)`.
  The dual of a quotient is the annihilator, so this is exactly the dual of the trace space with the quotient norm of E.0.
* `∂Q` for dyadic data is the disjoint union of six squares (see the note at `Face`).
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Fin.Tuple.Basic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Vectors and cubes -/
abbrev V := Fin 3 → ℝ
def dot (v w : V) : ℝ := ∑ i, v i * w i
/-- `|v|²` -/
def sq (v : V) : ℝ := ∑ i, v i ^ 2
/-- Euclidean norm -/
def nE (v : V) : ℝ := Real.sqrt (sq v)
/-- `Q_s(x)`, side `2s` -/
def Qs (s : ℝ) (x : V) : Set V := {y | ∀ i, |y i - x i| < s}
/-- `Q = (0,1)³` -/
def Q : Set V := {y | ∀ i, 0 < y i ∧ y i < 1}
def bdry : Set V := {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∃ i, y i = 0 ∨ y i = 1}
def er (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x

/-! ## Convex integrands (E1) -/
/-- (E1) with its constants, convexity included -/
structure E1 (q : V → ℝ) (cq Cq : ℝ) : Prop where
  pos : 0 < cq
  conv : ConvexOn ℝ Set.univ q
  lo : ∀ z, cq * sq z ≤ q z
  hi : ∀ z, q z ≤ Cq * sq z
/-- `ξ ∈ ∂q(p)` -/
def Sub (q : V → ℝ) (p ξ : V) : Prop := ∀ z, q p + dot ξ (z - p) ≤ q z
/-- `q*` (a real supremum; finite under (E1), see `conj_bdd`) -/
def conj (q : V → ℝ) (v : V) : ℝ := ⨆ z, (dot v z - q z)
/-- `q` is differentiable at `b` with gradient `v` -/
def GradAt (q : V → ℝ) (b v : V) : Prop := DifferentiableAt ℝ q b ∧ ∀ i, fderiv ℝ q b (Pi.single i 1) = v i

/-! ## Test functions, weak gradients, weak divergence -/
def Smooth (f : V → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f
/-- `f ∈ C_c^∞(U)` -/
def Test (U : Set V) (f : V → ℝ) : Prop := Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ U
def grad (f : V → ℝ) (x : V) : V := fun i => fderiv ℝ f x (Pi.single i 1)
def L2v (U : Set V) (J : V → V) : Prop := Measurable J ∧ ∫⁻ x in U, er (sq (J x)) < ⊤
def L2s (U : Set V) (u : V → ℝ) : Prop := Measurable u ∧ ∫⁻ x in U, er (u x ^ 2) < ⊤
/-- `∫_U |J|²` as a real number; used only together with `L2v` -/
def en (U : Set V) (J : V → V) : ℝ := ∫ x in U, sq (J x)
/-- `∫_U J·p` -/
def ip (U : Set V) (J p : V → V) : ℝ := ∫ x in U, dot (J x) (p x)
/-- `u ∈ W^{1,2}(U)` with weak gradient `p` -/
structure W12 (U : Set V) (u : V → ℝ) (p : V → V) : Prop where
  fn : L2s U u
  gr : L2v U p
  weak : ∀ η, Test U η → ∀ i, ∫ x in U, u x * grad η x i = - ∫ x in U, p x i * η x
/-- `div J = 0` in the open set `U` (E.0) -/
def DivFree (U : Set V) (J : V → V) : Prop := ∀ η, Test U η → ip U J (grad η) = 0
/-- `‖u‖_{H¹(Q)}` -/
def h1 (u : V → ℝ) (p : V → V) : ℝ := Real.sqrt ((∫ x in Q, u x ^ 2) + en Q p)
/-- `C_P = (1+π^{-2})^{1/2}` -/
def CP : ℝ := Real.sqrt (1 + (Real.pi ^ 2)⁻¹)

/-! ## The dual trace space -/
/-- `ℓ ∈ H^{-1/2}(∂Q)`, `‖ℓ‖_{-1/2} ≤ N` -/
structure Hm (ℓ : (V → ℝ) → ℝ) (N : ℝ) : Prop where
  nn : 0 ≤ N
  add : ∀ u p v r, W12 Q u p → W12 Q v r → ℓ (fun x => u x + v x) = ℓ u + ℓ v
  smul : ∀ (c : ℝ) u p, W12 Q u p → ℓ (fun x => c * u x) = c * ℓ u
  bd : ∀ u p, W12 Q u p → |ℓ u| ≤ N * h1 u p
  tr : ∀ η, Test Q η → ℓ η = 0
def one : V → ℝ := fun _ => 1

/-! ## Dyadic data on the faces -/
/-- face `(i,b)`: `{x_i = 0}` for `b = false`, `{x_i = 1}` for `b = true`. NOTE (text, line 1587): six half-open squares neither
cover `∂Q` nor are they disjoint (the edge `x_0 = x_1 = 0` lies in two of them, `x_0 = x_1 = 1` in none). Measures with atoms on edges
must therefore live on the disjoint union of the six squares; this is how `FaceMeas` reads `ω_D`. -/
abbrev Face := Fin 3 × Bool
abbrev P2 := Fin 2 → ℝ
def lev (b : Bool) : ℝ := if b then 1 else 0
/-- outward normal sign -/
def sg (b : Bool) : ℝ := if b then 1 else -1
/-- point of a face; the two tangential coordinates are the other two axes in increasing order -/
def fpt (a : Face) (p : P2) : V := Fin.insertNth (α := fun _ => ℝ) a.1 (lev a.2) p
/-- `𝒟_j`: face and two indices -/
abbrev Dy (j : ℕ) := Face × (Fin 2 → Fin (2 ^ j))
def tile {j : ℕ} (P : Dy j) : Set P2 := {p | ∀ i, ((P.2 i : ℕ) : ℝ) / 2 ^ j ≤ p i ∧ p i < (((P.2 i : ℕ) : ℝ) + 1) / 2 ^ j}
def par {j : ℕ} (P : Dy (j + 1)) : Dy j := (P.1, fun i => ⟨(P.2 i : ℕ) / 2, by
  have h : (P.2 i : ℕ) < 2 ^ j * 2 := lt_of_lt_of_eq (P.2 i).2 (pow_succ 2 j)
  omega⟩)
/-- numbers on all dyadic squares -/
abbrev Flux := ∀ j, Dy j → ℝ
/-- additive under subdivision -/
def Additive (l : Flux) : Prop := ∀ j (P : Dy j), l j P = ∑ P' : Dy (j + 1), if par P' = P then l (j + 1) P' else 0
/-- the total `m` -/
def tot (l : Flux) : ℝ := ∑ P : Dy 0, l 0 P
/-- (E14) -/
def E14 (α A : ℝ) (l : Flux) : Prop := ∀ J, ∑ j ∈ Finset.range J, (2 : ℝ) ^ (α * j) * ∑ P : Dy j, 2 ^ j * l j P ^ 2 ≤ A
/-- `∫_P f(face point) dA` -/
def tint (f : V → ℝ) {j : ℕ} (P : Dy j) : ℝ := ∫ p in tile P, f (fpt P.1 p)
/-- `∫_{∂Q} g_j f`, `g_j = ℓ(P)/|P|`, `|P| = 4^{-j}` -/
def pairJ (l : Flux) (j : ℕ) (f : V → ℝ) : ℝ := ∑ P : Dy j, l j P * 4 ^ j * tint f P
/-- `ℓ(f) = lim_j ∫ g_j f` for smooth `f`: the functional `ℓ` belongs to the flux system `l` -/
def Rep (l : Flux) (ℓ : (V → ℝ) → ℝ) : Prop := ∀ f, Smooth f → Tendsto (fun j => pairJ l j f) atTop (𝓝 (ℓ f))
/-- a density on `∂Q` constant on the tiles of `𝒟_j` (values `r`), integrated against `f` -/
def tcInt {j : ℕ} (r : Dy j → ℝ) (f : V → ℝ) : ℝ := ∑ P : Dy j, r P * tint f P
/-- its `L¹` norm -/
def tcL1 {j : ℕ} (r : Dy j → ℝ) : ℝ := ∑ P : Dy j, |r P| / 4 ^ j

/-! ## The obstacle problem (E17), (E18) -/
/-- finite signed measure on `∂Q` by its Jordan decomposition; `‖ν‖_TV = p(1)+n(1)` exactly -/
structure SM where
  p : Measure V
  n : Measure V
  fp : IsFiniteMeasure p
  fn : IsFiniteMeasure n
  sp : p bdryᶜ = 0
  sn : n bdryᶜ = 0
  sing : p ⟂ₘ n
def SM.tv (ν : SM) : ℝ := (ν.p Set.univ).toReal + (ν.n Set.univ).toReal
def SM.int (ν : SM) (f : V → ℝ) : ℝ := (∫ x, f x ∂ν.p) - ∫ x, f x ∂ν.n
/-- (E17) -/
def Feas (ℓ : (V → ℝ) → ℝ) (J : V → V) (ν : SM) : Prop :=
  L2v Q J ∧ ∀ f, Smooth f → ip Q J (grad f) + ν.int f = ℓ f
/-- `∫_Q q*(J)`; `q* ≥ 0` under (E1) -/
def cost (q : V → ℝ) (J : V → V) : ℝ≥0∞ := ∫⁻ x in Q, er (conj q (J x))
/-- `σ₀ ∈ {1,-1}`, `σ₀ m = |m|` -/
def SgnOk (σ m : ℝ) : Prop := (σ = 1 ∨ σ = -1) ∧ σ * m = |m|
/-- `σ₀ν ≥ 0` -/
def SM.sgn (ν : SM) (σ : ℝ) : Prop := (σ = 1 → ν.n = 0) ∧ (σ = -1 → ν.p = 0)
open Classical in
/-- `𝒞_λ(ℓ)`, (E18), `0 ≤ λ ≤ ∞`; `σ` is the sign of E.4 -/
def Cl (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  if lam = ⊤ then ⨅ (J : V → V) (ν : SM) (_ : Feas ℓ J ν ∧ ν.sgn σ), cost q J
  else ⨅ (J : V → V) (ν : SM) (_ : Feas ℓ J ν), cost q J + lam * er (ν.tv - |ℓ one|)
/-- the cost of one pair (penalty absent at `λ = ∞`) -/
def pc (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (lam : ℝ≥0∞) (J : V → V) (tv : ℝ) : ℝ≥0∞ :=
  cost q J + if lam = ⊤ then 0 else lam * er (tv - |ℓ one|)
/-- `K_λ` -/
def Kl (σ : ℝ) (lam : ℝ≥0∞) (ψ : V → ℝ) (p : V → V) : Prop :=
  W12 Q ψ p ∧ ∀ᵐ x ∂volume.restrict Q, σ * ψ x ≤ 0 ∧ (lam ≠ ⊤ → -2 * lam.toReal ≤ σ * ψ x)
/-- objective `𝒥` -/
def Jo (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (ψ : V → ℝ) (p : V → V) : ℝ := ℓ ψ - ∫ x in Q, q (p x)
/-- smooth strict functions; "on `Q̄`" is explicit -/
def Strict (σ : ℝ) (lam : ℝ≥0∞) (ψ : V → ℝ) : Prop := Smooth ψ ∧ ∃ ε > 0, ∀ x ∈ closure Q,
  σ * ψ x ≤ -ε ∧ (lam ≠ ⊤ → -2 * lam.toReal + ε ≤ σ * ψ x)
/-- `div U = 0`, `U·n = ℓ` (E.15(5)) -/
def Normal (U : V → V) (ℓ : (V → ℝ) → ℝ) : Prop := L2v Q U ∧ ∀ f, Smooth f → ip Q U (grad f) = ℓ f

/-! ## Step fields (E.5) -/
def box (a b : V) : Set V := {x | ∀ i, a i < x i ∧ x i < b i}
/-- `𝓑`: rational values on finitely many boxes with rational vertices in `Q` -/
def Bs : Set (V → V) := {f | ∃ (n : ℕ) (a b v : Fin n → Fin 3 → ℚ), (∀ k i, 0 ≤ a k i ∧ b k i ≤ 1) ∧
  f = fun x i => ∑ k, (box (fun i => a k i) (fun i => b k i)).indicator (fun _ => (v k i : ℝ)) x}
/-- `Ψ_λ`: countable, smooth, strict, dense in `K_λ`; `{0}` at `λ = 0` -/
def PsiOk (σ : ℝ) (lam : ℝ≥0∞) (Ψ : Set (V → ℝ)) : Prop := Ψ.Countable ∧ (lam = 0 → Ψ = {fun _ => 0}) ∧
  (lam ≠ 0 → (∀ ψ ∈ Ψ, Strict σ lam ψ) ∧ ∀ ψ p, Kl σ lam ψ p → ∀ ε > 0, ∃ φ ∈ Ψ, h1 (fun x => φ x - ψ x) (fun x => grad φ x - p x) < ε)
/-- linear over the rationals on `𝓑` -/
def QLin (L : (V → V) → ℝ) : Prop := ∀ f ∈ Bs, ∀ g ∈ Bs, ∀ r : ℚ, L (fun x => (r : ℝ) • f x + g x) = r * L f + L g
/-- (E20) -/
def E20 (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (Ψ : Set (V → ℝ)) (L : (V → V) → ℝ) : Prop :=
  ∀ b ∈ Bs, ∀ ψ ∈ Ψ, L b ≤ (Cl q ℓ σ lam).toReal - ℓ ψ + ∫ x in Q, q (b x + grad ψ x)

/-! ## The gain -/
/-- `η₀(ω) = 3·10^{-16} ω^{-9/2}` -/
def eta0 (ω : ℝ) : ℝ := 3e-16 * ω ^ (-(9 / 2 : ℝ))
def betaG (ω : ℝ) : ℝ := 7e-16 * ω ^ (-(9 / 2 : ℝ))
def qint (ω : ℝ) : ℝ := 4 + 2 * betaG ω
def C4 (ω : ℝ) : ℝ := 5.4e6 * ω ^ (9 / 2 : ℝ)
/-- the conclusion (E12) of Theorem E.9 -/
def Gain (C e ω : ℝ) : Prop := ∀ q cq Cq, E1 q cq Cq → Cq / cq = ω → ∀ (x₀ : V) (ρ : ℝ), 0 < ρ → ∀ u p J,
  W12 (Qs ρ x₀) u p → L2v (Qs ρ x₀) J → DivFree (Qs ρ x₀) J → (∀ᵐ x ∂volume.restrict (Qs ρ x₀), Sub q (p x) (J x)) →
  ∀ s, 0 < s → s ≤ ρ → en (Qs s x₀) J ≤ C * (s / ρ) ^ (2 + e) * en (Qs ρ x₀) J
end FHE
