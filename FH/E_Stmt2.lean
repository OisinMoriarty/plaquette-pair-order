/-
FH.E_Stmt2: Lemmas E.13, E.14, Theorems E.15, E.16, Lemmas E.17, E.18, E.20, E.21 (lines 1608-1807 of `../the working text.md`). E.19 is in `E_Stmt3`.
-/
import FH.E_Stmt1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## E.13 -/
/-- a finite signed measure on the disjoint union of the six half-open faces, by its Jordan decomposition.
DEVIATION: the text says "on `∂Q`"; then `ω(∂Q) = Σ_{𝒟₀} ω(P)`, which E.13 uses, fails for atoms on edges. -/
structure FaceMeas where
  p : Face → Measure P2
  n : Face → Measure P2
  fp : ∀ a, IsFiniteMeasure (p a)
  fn : ∀ a, IsFiniteMeasure (n a)
  sp : ∀ a, p a {y | ∀ i, 0 ≤ y i ∧ y i < 1}ᶜ = 0
  sn : ∀ a, n a {y | ∀ i, 0 ≤ y i ∧ y i < 1}ᶜ = 0
  sing : ∀ a, p a ⟂ₘ n a
def FaceMeas.fl (w : FaceMeas) : Flux := fun _ P => (w.p P.1 (tile P)).toReal - (w.n P.1 (tile P)).toReal
def FaceMeas.int (w : FaceMeas) (f : V → ℝ) : ℝ := ∑ a, ((∫ y, f (fpt a y) ∂w.p a) - ∫ y, f (fpt a y) ∂w.n a)
def FaceMeas.tv (w : FaceMeas) : ℝ := ∑ a, ((w.p a Set.univ).toReal + (w.n a Set.univ).toReal)
/-- first half of (E15) -/
def E15a (α a A : ℝ) (jD : ℕ) (l : Flux) : Prop :=
  ∑ j ∈ Finset.range (jD + 1), (2 : ℝ) ^ (α * j) * ∑ P : Dy j, min (2 ^ j * l j P ^ 2) (((2 : ℝ) ^ j)⁻¹ * |l j P| / a) ≤ A
/-- Lipschitz with constant `Λ` for the Euclidean norm -/
def Lip (φ : V → ℝ) (L : ℝ) : Prop := ∀ x y, |φ x - φ y| ≤ L * nE (x - y)
/-- **Lemma E.13** (1608). `C_α` depends on `α`, `C` is absolute. `ℓ` is given on `H¹(Q)` (`Hm`) and on Lipschitz functions; the text
writes one letter for both. Conclusions hold along the subsequence (the text says so for the first only). -/
def E_13 : Prop := ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ Cα > 0, ∀ (A : ℝ) (a : ℕ → ℝ) (jD : ℕ → ℕ) (w : ℕ → FaceMeas),
  (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto jD atTop atTop → (∀ n, E15a α (a n) A (jD n) (w n).fl) →
  Tendsto (fun n => ((2 : ℝ) ^ jD n)⁻¹ * (w n).tv) atTop (𝓝 0) →
  (∀ n φ L, Lip φ L → ∀ J₀ ≤ jD n, |(w n).int φ - pairJ (w n).fl J₀ φ| ≤
    Cα * L * (Real.sqrt A * 2 ^ (-((1 + α) * J₀ / 2)) + A * a n * 2 ^ (-(α * J₀))) + C * L * (((2 : ℝ) ^ jD n)⁻¹ * (w n).tv)) ∧
  ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (l : Flux) (ℓ : (V → ℝ) → ℝ), (∀ j P, Tendsto (fun n => (w (s n)).fl j P) atTop (𝓝 (l j P))) ∧
    Additive l ∧ E14 α A l ∧ (∀ φ L, Lip φ L → Tendsto (fun j => pairJ l j φ) atTop (𝓝 (ℓ φ)) ∧ Tendsto (fun n => (w (s n)).int φ) atTop (𝓝 (ℓ φ))) ∧
    Rep l ℓ ∧ Hm ℓ (Cα * Real.sqrt A) ∧ Tendsto (fun n => tot (w (s n)).fl) atTop (𝓝 (ℓ one)) ∧ ℓ one = tot l ∧ |ℓ one| ≤ Real.sqrt (6 * A)

/-! ## E.14 -/
/-- `ζ_k` as a functional: `ζ - ζ_k` has norm at most `e` -/
def DClose (ζ : (V → ℝ) → ℝ) {j : ℕ} (r : Dy j → ℝ) (e : ℝ) : Prop :=
  ∀ f, Smooth f → |ζ f - tcInt r f| ≤ e * h1 f (grad f)
/-- **Lemma E.14** (1623). `ζ_k → ζ` is tested on smooth functions, which are dense in `H¹(Q)`. -/
def E_14 : Prop := ∀ (ζ : (V → ℝ) → ℝ) (N : ℝ), Hm ζ N → ∀ e > 0, ∃ (j : ℕ) (r : Dy j → ℝ), DClose ζ r e ∧ tcInt r one = ζ one ∧
  ∀ ν : SM, (∀ f, Smooth f → ζ f = ν.int f) → tcL1 r ≤ ν.tv ∧ (ν.n = 0 → ∀ P, 0 ≤ r P) ∧ (ν.p = 0 → ∀ P, r P ≤ 0)

/-! ## E.15 -/
/-- data of E.4, with `C` the bound `‖ℓ‖ ≤ N` -/
def Dat (q : V → ℝ) (cq Cq : ℝ) (ℓ : (V → ℝ) → ℝ) (N σ : ℝ) : Prop := E1 q cq Cq ∧ Hm ℓ N ∧ SgnOk σ (ℓ one)
/-- E.15(1) (1644) -/
def E_15_1 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → (∀ lam, Cl q ℓ σ lam ≤ er (CP ^ 2 * N ^ 2 / (4 * cq))) ∧
  ∀ lam lam', lam ≤ lam' → Cl q ℓ σ lam ≤ Cl q ℓ σ lam'
/-- E.15(2) -/
def E_15_2 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → ∀ lam, lam ≠ 0 → ∃ J ν, Feas ℓ J ν ∧ (lam = ⊤ → ν.sgn σ) ∧ pc q ℓ lam J ν.tv = Cl q ℓ σ lam
/-- E.15(3) -/
def E_15_3 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → ∀ lam, lam ≠ 0 →
  IsLUB {y | ∃ ψ p, Kl σ lam ψ p ∧ y = Jo q ℓ ψ p} (Cl q ℓ σ lam).toReal ∧
  IsLUB {y | ∃ ψ, Strict σ lam ψ ∧ y = Jo q ℓ ψ (grad ψ)} (Cl q ℓ σ lam).toReal ∧
  ∀ ψ p, Kl σ lam ψ p → ∀ ε > 0, ∃ φ, Strict σ lam φ ∧ h1 (fun x => φ x - ψ x) (fun x => grad φ x - p x) < ε
/-- `ψ_*` is a dual maximiser in the sense of E.15(4) -/
def DualMax (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (ψ : V → ℝ) (p : V → V) : Prop :=
  W12 Q ψ p ∧ ¬(lam = ⊤ ∧ ℓ one = 0) ∧ Kl σ lam ψ p ∧ (∀ φ r, Kl σ lam φ r → Jo q ℓ φ r ≤ Jo q ℓ ψ p) ∨
  W12 Q ψ p ∧ (lam = ⊤ ∧ ℓ one = 0) ∧ ∀ φ r, W12 Q φ r → Jo q ℓ φ r ≤ Jo q ℓ ψ p
/-- E.15(4). The last clause is stated for every maximiser ("in all cases"). -/
def E_15_4 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → ∀ lam, lam ≠ 0 → (∃ ψ p, DualMax q ℓ σ lam ψ p) ∧
  (∀ ψ p, DualMax q ℓ σ lam ψ p → Jo q ℓ ψ p = (Cl q ℓ σ lam).toReal ∧ Real.sqrt (en Q p) ≤ CP * N / cq) ∧
  (lam = ⊤ → ℓ one = 0 → ∀ y, (∀ ψ p, Kl σ lam ψ p → Jo q ℓ ψ p ≤ y) → ∀ ψ p, W12 Q ψ p → Jo q ℓ ψ p ≤ y)
/-- E.15(5) (1648): the minimum exists and equals `𝒞_∞(ℓ)`. Reduced to E.15(2) in `E_Use`. -/
def E_15_5 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → ℓ one = 0 →
  ∃ U, Normal U ℓ ∧ cost q U = Cl q ℓ σ ⊤ ∧ ∀ U', Normal U' ℓ → cost q U ≤ cost q U'
/-- E.15(6) -/
def E_15_6 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → Cl q ℓ σ 0 = 0 ∧ Tendsto (Cl q ℓ σ) (𝓝[>] 0) (𝓝 0)
/-- `(J, ρ dA)` is feasible, `ρ` constant on tiles -/
def FeasT (ℓ : (V → ℝ) → ℝ) (J : V → V) {j : ℕ} (r : Dy j → ℝ) : Prop := L2v Q J ∧ ∀ f, Smooth f → ip Q J (grad f) + tcInt r f = ℓ f
/-- E.15(7) (1650) -/
def E_15_7 : Prop := ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → ∀ ε > 0,
  (∀ lam, lam ≠ 0 → ∃ (J : V → V) (j : ℕ) (r : Dy j → ℝ), FeasT ℓ J r ∧ tcInt r one = ℓ one ∧ (lam = ⊤ → ∀ P, 0 ≤ σ * r P) ∧
    pc q ℓ lam J (tcL1 r) ≤ Cl q ℓ σ lam + er ε) ∧
  ∃ (J : V → V) (j : ℕ) (r : Dy j → ℝ), FeasT ℓ J r ∧ tcInt r one = ℓ one ∧ cost q J ≤ er ε
/-- **Theorem E.15** (1642) -/
def E_15 : Prop := E_15_1 ∧ E_15_2 ∧ E_15_3 ∧ E_15_4 ∧ E_15_5 ∧ E_15_6 ∧ E_15_7

/-! ## E.16 -/
/-- items 1-6 of Theorem E.16 for one field; `Cg, e` from E.9 -/
def Concl16 (q : V → ℝ) (cq Cq : ℝ) (ℓ : (V → ℝ) → ℝ) (N σ Cg e : ℝ) (lam : ℝ≥0∞) (J : V → V) : Prop :=
  (cost q J ≤ Cl q ℓ σ lam ∧ en Q J ≤ Cq / cq * CP ^ 2 * N ^ 2) ∧
  (lam ≠ 0 → ∀ ψ p, DualMax q ℓ σ lam ψ p → ∀ᵐ x ∂volume.restrict Q, Sub q (p x) (J x)) ∧
  DivFree Q J ∧
  (∀ x₀ ρ s, Qs ρ x₀ ⊆ Q → 0 < s → s ≤ ρ → en (Qs s x₀) J ≤ Cg * (s / ρ) ^ (2 + e) * (Cq / cq) * CP ^ 2 * N ^ 2) ∧
  (lam = ⊤ → ℓ one = 0 → Normal J ℓ ∧ cost q J = Cl q ℓ σ ⊤) ∧
  (lam = 0 → ∀ᵐ x ∂volume.restrict Q, J x = 0)
/-- **Theorem E.16** (1681) -/
def E_16 : Prop := ∀ ω Cg e : ℝ, 1 ≤ ω → 0 < Cg → 0 < e → Gain Cg e ω → ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → Cq / cq = ω →
  ∀ lam Ψ L, PsiOk σ lam Ψ → QLin L → E20 q ℓ σ lam Ψ L →
  ∃ J, L2v Q J ∧ (∀ b ∈ Bs, L b = ip Q b J) ∧ (∀ J', L2v Q J' → (∀ b ∈ Bs, L b = ip Q b J') → ∀ᵐ x ∂volume.restrict Q, J' x = J x) ∧
    Concl16 q cq Cq ℓ N σ Cg e lam J

/-! ## E.17 -/
/-- a probability space, packed -/
structure PS where
  Ω : Type
  ms : MeasurableSpace Ω
  P : Measure Ω
  pr : IsProbabilityMeasure P
attribute [instance] PS.ms PS.pr
/-- The laws of `((X_n(b))_b, Y_n)` converge to that of `((X(b))_b, Y)`: convergence of `E g(X(b₁),…,X(b_k),Y)` for bounded continuous `g`.
For a countable family this is weak convergence in the product topology. -/
def ConvLaw {ι Y : Type} [TopologicalSpace Y] (S : ℕ → PS) (X : ∀ n, ι → (S n).Ω → ℝ) (Yn : ∀ n, (S n).Ω → Y)
    (S' : PS) (X' : ι → S'.Ω → ℝ) (Y' : S'.Ω → Y) : Prop :=
  ∀ (k : ℕ) (b : Fin k → ι) (g : (Fin k → ℝ) × Y → ℝ), Continuous g → (∃ M, ∀ z, |g z| ≤ M) →
    Tendsto (fun n => ∫ w, g (fun i => X n (b i) w, Yn n w) ∂(S n).P) atTop (𝓝 (∫ w, g (fun i => X' (b i) w, Y' w) ∂S'.P))
/-- the family `X` is independent of `Y` -/
def Indep {ι Y : Type} [MeasurableSpace Y] (S : PS) (X : ι → S.Ω → ℝ) (Yv : S.Ω → Y) : Prop :=
  ∀ (k : ℕ) (b : Fin k → ι) (A : Set (Fin k → ℝ)) (B : Set Y), MeasurableSet A → MeasurableSet B →
    S.P {w | (fun i => X (b i) w) ∈ A ∧ Yv w ∈ B} = S.P {w | (fun i => X (b i) w) ∈ A} * S.P {w | Yv w ∈ B}
/-- (E23) along a sequence `T_n → ∞` -/
def E23 (q : V → ℝ) (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (Ψ : Set (V → ℝ)) (T : ℕ → ℝ) (S : ℕ → PS) (X : ∀ n, (V → V) → (S n).Ω → ℝ) : Prop :=
  ∀ b ∈ Bs, ∀ ψ ∈ Ψ, ∀ δ > 0, ∀ᶠ n in atTop, ∫⁻ w, er (Real.exp (T n * X n b w)) ∂(S n).P ≤
    er (Real.exp (T n * ((Cl q ℓ σ lam).toReal - ℓ ψ + (∫ x in Q, q (b x + grad ψ x)) + δ)))
/-- **Lemma E.17** (1726). "The joint laws are tight" is stated through its use: every subsequence has a further subsequence with a limit.
The limit statement is for every realisation of every subsequential limit. Rational linearity is assumed for every outcome. -/
def E_17 : Prop := ∀ ω Cg e : ℝ, 1 ≤ ω → 0 < Cg → 0 < e → Gain Cg e ω → ∀ q cq Cq ℓ N σ, Dat q cq Cq ℓ N σ → Cq / cq = ω →
  ∀ lam Ψ, PsiOk σ lam Ψ → ∀ (T : ℕ → ℝ) (S : ℕ → PS) (X : ∀ n, (V → V) → (S n).Ω → ℝ), Tendsto T atTop atTop →
  (∀ n b, Measurable (X n b)) → (∀ n w, QLin fun b => X n b w) → E23 q ℓ σ lam Ψ T S X →
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (Yn : ∀ n, (S n).Ω → Y), (∀ n, Measurable (Yn n)) →
  (∀ s : ℕ → ℕ, StrictMono s → ∃ s' : ℕ → ℕ, StrictMono s' ∧ ∃ (S' : PS) (X' : Bs → S'.Ω → ℝ) (Y' : S'.Ω → Y), (∀ b, Measurable (X' b)) ∧ Measurable Y' ∧
    ConvLaw (ι := Bs) (fun n => S (s (s' n))) (fun n b => X (s (s' n)) b) (fun n => Yn (s (s' n))) S' X' Y') ∧
  ∀ s : ℕ → ℕ, StrictMono s → ∀ (S' : PS) (X' : Bs → S'.Ω → ℝ) (Y' : S'.Ω → Y), (∀ b, Measurable (X' b)) → Measurable Y' →
    ConvLaw (ι := Bs) (fun n => S (s n)) (fun n b => X (s n) b) (fun n => Yn (s n)) S' X' Y' →
    (∃ J : S'.Ω → V → V, Measurable (fun z : S'.Ω × V => J z.1 z.2) ∧ ∀ᵐ w ∂S'.P, L2v Q (J w) ∧ (∀ b : Bs, X' b w = ip Q b (J w)) ∧
      Concl16 q cq Cq ℓ N σ Cg e lam (J w)) ∧
    ((∀ n, Indep (ι := Bs) (S n) (fun b => X n b) (Yn n)) → Indep S' X' Y')

/-! ## E.18 -/
/-- `ϑ(x) = min{(x-1)_+, 1}` -/
def vth (x : ℝ) : ℝ := min (max (x - 1) 0) 1
/-- maximum-norm distance of `y` to the complement of the axis-parallel rectangle `(a,b)`; `0` outside -/
def dRc (a b : P2) (y : P2) : ℝ := max 0 (min (min (y 0 - a 0) (b 0 - y 0)) (min (y 1 - a 1) (b 1 - y 1)))
def mt (a b : P2) (t : ℝ) (y : P2) : ℝ := vth (dRc a b y / t)
/-- tangential coordinates for axis `i` -/
def tan2 (i : Fin 3) (x : V) : P2 := fun k => x (i.succAbove k)
/-- `φ_t`; normal axis `i`, `d = 1` for the prism above `z₀`, `d = -1` for the reflected one -/
def phit (i : Fin 3) (d : ℝ) (a b : P2) (z₀ t : ℝ) (x : V) : ℝ := min (mt a b t (tan2 i x)) (max (1 - d * (x i - z₀) / t) 0)
def prism (i : Fin 3) (d : ℝ) (a b : P2) (z₀ t : ℝ) : Set V := {x | (∀ k, a k < tan2 i x k ∧ tan2 i x k < b k) ∧ 0 < d * (x i - z₀) ∧ d * (x i - z₀) < t}
def rect (a b : P2) : Set P2 := {y | ∀ k, a k < y k ∧ y k < b k}
def ins2 (i : Fin 3) (z : ℝ) (y : P2) : V := Fin.insertNth (α := fun _ => ℝ) i z y
/-- **Lemma E.18** (1737). The rectangle is axis-parallel, as in all uses; the text says only "a rectangle in the plane" (the area
bound `8t` also holds for rotated rectangles inside the unit square, so this is a restriction of the encoding, not a defect).
The gradient of the Lipschitz function `φ_t` is `fderiv`, defined almost everywhere. In (E25) the law of `(z₀,a,b)` is arbitrary with the
marginal bound for `z₀`; `R` and `z₀` need not be independent of each other. -/
def E_18 : Prop := ∀ U, L2v Q U → DivFree Q U → ∀ (i : Fin 3) (d : ℝ), d = 1 ∨ d = -1 →
  (∃ Z : Set ℝ, volume Z = 0 ∧ ∀ z₀ ∉ Z, ∀ (a b : P2) (t : ℝ), 0 < t → (∀ k, a k < b k) → closure (prism i d a b z₀ t) ⊆ Q →
    -(∫ x in prism i d a b z₀ t, dot (U x) (grad (phit i d a b z₀ t) x)) = ∫ y in rect a b, d * U (ins2 i z₀ y) i * mt a b t y) ∧
  ∀ (c₂ t : ℝ), 0 < c₂ → 0 < t → ∀ μ : Measure (ℝ × P2 × P2), IsProbabilityMeasure μ →
    (∀ A, MeasurableSet A → μ {z | z.1 ∈ A} ≤ er c₂ * volume A) →
    (∀ᵐ z ∂μ, 0 < z.1 ∧ z.1 < 1 ∧ ∀ k, 0 ≤ z.2.1 k ∧ z.2.1 k < z.2.2 k ∧ z.2.2 k ≤ 1) →
    ∫⁻ z, er |∫ y in rect z.2.1 z.2.2, U (ins2 i z.1 y) i * (1 - mt z.2.1 z.2.2 t y)| ∂μ ≤ er (Real.sqrt (8 * c₂ * t) * Real.sqrt (en Q U))

/-! ## E.20, E.21 -/
/-- **Lemma E.20** (1783), for the same maps `U₀, W_i` as in E.12. `C` depends on `c_q` only (then not on `C_q`). -/
def E20For (U₀ : Flux → V → V) (W : ℕ → Flux → V → V) : Prop := ∀ cq : ℝ, 0 < cq → ∃ C > 0, ∀ (q : V → ℝ) (Cq : ℝ), E1 q cq Cq →
  ∀ (α A : ℝ) (l : Flux) ℓ, 0 < α → α < 1 → Additive l → E14 α A l → tot l = 0 → Rep l ℓ → ∀ U, Normal U ℓ →
  (∀ ε > 0, ∃ v : V → V, (∀ i, Test Q fun x => v x i) ∧ DivFree Set.univ v ∧ ∃ j₁, ∀ j ≥ j₁,
    let F := fun x => Uj U₀ W l j x + v x
    Bdd F ∧ (∀ f, Smooth f → ip Q F (grad f) = pairJ l j f) ∧ Real.sqrt (en Q fun x => U x - F x) ≤ ε ∧
    cost q F ≤ cost q U + er (C * ε * (Real.sqrt (en Q U) + ε))) ∧
  ∀ ε > 0, ∃ j₂ : ℕ, ∀ j ≥ j₂, ∀ j' ≥ j, en (strip (2 ^ (-(j : ℝ)))) (Uj U₀ W l j') ≤ ε
/-- Lemmas E.12 and E.20 together (they share the fields) -/
def E_12_20 : Prop := ∃ U₀ W Ul, E12For U₀ W Ul ∧ E20For U₀ W

/-- open bounded polyhedron: a bounded finite intersection of open half-spaces -/
def Poly (S : Set V) : Prop := ∃ (k : ℕ) (n : Fin k → V) (c : Fin k → ℝ), S = {x | ∀ i, dot (n i) x < c i} ∧ ∃ R, S ⊆ Qs R 0
/-- `F` agrees on `S` with a function that is smooth on `S` and uniformly continuous there -/
def SmU (F : V → V) (S : Set V) : Prop := (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F x i) S) ∧ UniformContinuousOn F S
/-- curl by `fderiv` (Lipschitz fields: almost everywhere) -/
def curl (B : V → V) (x : V) : V := fun i => grad (fun y => B y (i + 2)) x (i + 1) - grad (fun y => B y (i + 1)) x (i + 2)
/-- Statement of **Lemma E.21** (1790) on an open cube `Q'`. The text states it for `Q' = Q`; Theorem D.17 (3446) uses it on
`Q_in = Q` without a strip, see `E_Use`. `bnd` is the extra conclusion `|v_k| ≤ 4ωM+1` that D.17 uses and the statement does not contain. -/
def E21On (Q' : Set V) (bnd : Prop → Prop) : Prop := ∀ ω : ℝ, 1 ≤ ω → ∃ Cω > 0, ∀ q cq Cq, E1 q cq Cq → Cq / cq = ω →
  ∀ (M : ℝ) (U₀ : V → V), 0 ≤ M → Measurable U₀ → (∀ x, nE (U₀ x) ≤ M) → DivFree Q' U₀ →
  ∀ (m : ℕ) (S : Fin m → Set V), (∀ i, Poly (S i) ∧ S i ⊆ Q' ∧ SmU U₀ (S i)) → (∀ i i', i ≠ i' → Disjoint (S i) (S i')) → volume (Q' \ ⋃ i, S i) = 0 →
  ∀ ε ϱ : ℝ, 0 < ε → 0 < ϱ → ∃ (K : ℕ) (b v : Fin K → V) (G : Fin K → Set V) (U₁ : V → V),
    (∀ k, GradAt q (b k) (v k)) ∧ Measurable U₁ ∧
    (∃ (m' : ℕ) (S' : Fin m' → Set V), (∀ i, Poly (S' i) ∧ ∀ i', ContDiffOn ℝ (⊤ : ℕ∞) (fun x => U₁ x i') (S' i)) ∧ volume (Q' \ ⋃ i, S' i) = 0) ∧
    DivFree Q' U₁ ∧
    (∃ (r : ℕ) (B : Fin r → V → V), (∀ i, (∃ L : NNReal, LipschitzWith L (B i)) ∧ HasCompactSupport (B i) ∧ ∃ i', tsupport (B i) ⊆ S i') ∧
      ∀ᵐ x ∂volume.restrict Q', U₁ x = U₀ x + ∑ i, curl (B i) x) ∧
    (∀ x, nE (U₁ x) ≤ Cω * (M + 1)) ∧
    (∀ k, IsOpen (G k) ∧ G k ⊆ Q' ∧ ∃ (m' : ℕ) (S' : Fin m' → Set V), (∀ i, Poly (S' i)) ∧ G k = ⋃ i, S' i) ∧ (∀ k k', k ≠ k' → Disjoint (G k) (G k')) ∧
    volume (Q' \ ⋃ k, G k) ≤ er ε ∧ (∀ k, ∀ x ∈ G k, nE (U₁ x - v k) ≤ ϱ) ∧
    ∑ k, volume (G k) * er (conj q (v k)) ≤ (∫⁻ x in Q', er (conj q (U₀ x))) + er ε ∧ bnd (∀ k, nE (v k) ≤ 4 * ω * M + 1)
/-- **Lemma E.21** as written -/
def E_21 : Prop := E21On Q fun _ => True
end FHE
