/-
FH.E_Stmt1: Lemmas E.1-E.12 (lines 1414-1606 of `../the working text.md`) as Props. Constants fixed earlier are quantified outside.
-/
import FH.E_Defs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## E.1 -/
/-- **Lemma E.1** (1414). `0 < c` is not written in the text ("quadratic bounds"); it is needed for `F* < ∞`. Proved in `E_Conv`. -/
def E_1 : Prop := ∀ (F : V → ℝ) (c C : ℝ), E1 F c C →
  (∀ J, sq J / (4 * C) ≤ conj F J ∧ conj F J ≤ sq J / (4 * c)) ∧
  (∀ p ξ, Sub F p ξ → (F p ≤ dot ξ p ∧ c * sq p ≤ F p) ∧ dot ξ p - F p = conj F ξ ∧ sq ξ / (4 * C) ≤ conj F ξ ∧
    c * nE p ≤ nE ξ ∧ nE ξ ≤ 4 * C * nE p) ∧
  (∀ ξ, Sub F 0 ξ ↔ ξ = 0) ∧
  (∀ p p', |F p - F p'| ≤ 4 * C * max (nE p) (nE p') * nE (p - p')) ∧
  (∀ J p, 0 ≤ conj F J + F p - dot J p ∧ sq J ≤ 8 * C * (conj F J + F p - dot J p) + 16 * C ^ 2 * sq p) ∧
  E1 (conj F) (1 / (4 * C)) (1 / (4 * c))

/-- `|q_n - q| → 0` uniformly on balls -/
def LocU (qn : ℕ → V → ℝ) (q : V → ℝ) : Prop := ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ b, nE b ≤ R → |qn n b - q b| ≤ ε
/-- convex, with the two bounds of E.2 up to `ε_n(R) → 0` -/
def AppE1 (qn : ℕ → V → ℝ) (cq Cq : ℝ) : Prop := (∀ n, ConvexOn ℝ Set.univ (qn n)) ∧ ∀ R : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
  ∀ n b, nE b ≤ R → cq * sq b - ε n ≤ qn n b ∧ qn n b ≤ Cq * sq b + ε n
/-- **Lemma E.2** (1427). In the second part the errors may depend on `j` (the text does not say; its proof allows it). -/
def E_2 : Prop := ∀ cq Cq : ℝ, 0 < cq →
  (∀ qn, AppE1 qn cq Cq → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, E1 q cq Cq ∧ LocU (fun n => qn (s n)) q ∧
    LocU (fun n => conj (qn (s n))) (conj q)) ∧
  (∀ qn : ℕ → ℕ → V → ℝ, (∀ j, AppE1 (fun n => qn n j) cq Cq) → (∀ n j b, qn n j b ≤ qn n (j + 1) b) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (qj : ℕ → V → ℝ) (q : V → ℝ), (∀ j, E1 (qj j) cq Cq ∧ LocU (fun n => qn (s n) j) (qj j) ∧
      LocU (fun n => conj (qn (s n) j)) (conj (qj j))) ∧ (∀ j b, qj j b ≤ qj (j + 1) b) ∧ (∀ b, IsLUB (Set.range fun j => qj j b) (q b)) ∧
      LocU qj q ∧ E1 q cq Cq)

/-- `S(b)`: limits of gradients at nearby points of differentiability -/
def Slim (q : V → ℝ) (b : V) : Set V := {v | ∃ bn vn : ℕ → V, (∀ n, GradAt q (bn n) (vn n)) ∧ Tendsto bn atTop (𝓝 b) ∧ Tendsto vn atTop (𝓝 v)}
/-- **Lemma E.3** (1436). At most four points = four points with weights `≥ 0`. -/
def E_3 : Prop := ∀ (q : V → ℝ) (cq Cq : ℝ), E1 q cq Cq →
  (∀ b, {v | Sub q b v} = convexHull ℝ (Slim q b) ∧ ∀ v, Sub q b v → conj q v = dot b v - q b) ∧
  ∀ M ε : ℝ, 0 < ε → ∀ v, nE v ≤ M → ∃ (b w : Fin 4 → V) (l : Fin 4 → ℝ), (∀ i, GradAt q (b i) (w i)) ∧ (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    nE ((∑ i, l i • w i) - v) ≤ ε ∧ |∑ i, l i * conj q (w i) - conj q v| ≤ ε ∧ ∀ i, nE (w i) ≤ 4 * (Cq / cq) * M + 1

/-- `r(s)` of E.4 -/
def rem (q : V → ℝ) (b v : V) (s : ℝ) : ℝ := ⨆ h : {h : V // nE h ≤ s}, (q (b + h) - q b - dot v h)
/-- **Lemma E.4** (1444). `limsup T_n^{-1} log E e^{..} ≤ x` is written `∀ δ > 0`, eventually `E e^{..} ≤ e^{T_n(x+δ)}`.
`h₀ > 0` and `ε ≥ 0` (which follows from `h = 0`) are not written in the text. The convexity and (E1) of `q` are not used in the
estimate; `q` finite and convex makes `rem` finite. Proved in `E_Conv`. -/
def E_4 : Prop := ∀ (q : V → ℝ) (cq Cq : ℝ), E1 q cq Cq → ∀ (b v : V), GradAt q b v → ∀ (h₀ ε : ℝ), 0 < h₀ →
  ∀ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n)), (∀ n, IsProbabilityMeasure (P n)) →
  ∀ (Vn : ∀ n, Ω n → V) (T : ℕ → ℝ), (∀ n, Measurable (Vn n)) → Tendsto T atTop atTop →
  (∀ h, nE h ≤ h₀ → ∀ δ > 0, ∀ᶠ n in atTop, ∫⁻ x, er (Real.exp (T n * dot h (Vn n x))) ∂P n ≤ er (Real.exp (T n * (ε + q (b + h) - q b + δ)))) →
  ∀ s, 0 < s → s ≤ h₀ → ∀ δ > 0, ∀ᶠ n in atTop, ∫⁻ x, er (nE (Vn n x - v)) ∂P n ≤ er (3 * ((ε + rem q b v s) / s) + δ)

/-! ## E.2, smooth integrands -/
/-- hypotheses on `F` before Lemma E.5 (1459). `ν` and the Lipschitz constant occur only here, existentially: no constant may depend on them. -/
structure SmF (F : V → ℝ) (ω : ℝ) : Prop where
  e1 : E1 F 1 ω
  c1 : ContDiff ℝ 1 F
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) F {0}ᶜ
  lip : ∃ L : ℝ, ∀ p p', nE (grad F p - grad F p') ≤ L * nE (p - p')
  mono : ∃ ν > 0, ∀ p p', ν * sq (p - p') ≤ dot (grad F p - grad F p') (p - p')
/-- `u ∈ W^{1,2}(Q_R)` solves `div DF(∇u) = 0` -/
def Sol (F : V → ℝ) (R : ℝ) (u : V → ℝ) (p : V → V) : Prop := W12 (Qs R 0) u p ∧ DivFree (Qs R 0) fun x => grad F (p x)
/-- mean over a cube -/
def mean (s : ℝ) (x : V) (f : V → ℝ) : ℝ := (∫ y in Qs s x, f y) / (2 * s) ^ 3
/-- "Qualitative regularity" (1463): `p ∈ L⁶_loc` and `u` has a continuous representative. (`u ∈ W^{2,2}_loc` is used only inside E.6.) -/
def E_reg : Prop := ∀ (F : V → ℝ) (ω R : ℝ) u p, SmF F ω → 0 < R → Sol F R u p →
  (∀ s < R, ∫⁻ x in Qs s 0, er (sq (p x) ^ 3) < ⊤) ∧ ∃ u' : V → ℝ, ContinuousOn u' (Qs R 0) ∧ ∀ᵐ x ∂volume.restrict (Qs R 0), u x = u' x
/-- **Lemma E.5** (1466). `Y = p·DF(p)`. Integrals of nonnegative functions are Lebesgue integrals in `[0,∞]`; `sup` is the essential supremum. -/
def E_5 : Prop := ∀ (F : V → ℝ) (ω R : ℝ) u p, SmF F ω → 0 < R → Sol F R u p →
  (∀ (b k : ℝ) (η : V → ℝ), 1 ≤ k → (∃ L : NNReal, LipschitzWith L η) → HasCompactSupport η → tsupport η ⊆ Qs R 0 →
    ∫⁻ x in Qs R 0, er (η x ^ 2 * |u x - b| ^ (2 * k - 2) * dot (p x) (grad F (p x))) ≤
      er (16 * ω / (2 * k - 1) ^ 2) * ∫⁻ x in Qs R 0, er (sq (grad η x) * |u x - b| ^ (2 * k))) ∧
  ∀ s, 0 < s → closure (Qs (4 * s) 0) ⊆ Qs R 0 →
    ∀ᵐ x ∂volume.restrict (Qs (2 * s) 0), |u x - mean (4 * s) 0 u| ^ 2 ≤ 345 * ω ^ (3 / 2 : ℝ) * (en (Qs (4 * s) 0) p / s)
/-- **Lemma E.6** (1482), (E5) -/
def E_6 : Prop := ∀ (F : V → ℝ) (ω R : ℝ) u p, SmF F ω → 0 < R → Sol F R u p → ∀ s x, 0 < s → Qs (4 * s) x ⊆ Qs R 0 →
  ∫⁻ y in Qs s x, er (sq (p y) ^ 2) ≤ er (C4 ω * (s ^ 3)⁻¹ * en (Qs (4 * s) x) p ^ 2)
/-- **Lemma E.7** (1511). `⨍_{Q_{R/8}} |p|^q ≤ (C (⨍|p|²)^{1/2})^q`. -/
def E_7 : Prop := ∀ (F : V → ℝ) (ω R : ℝ) u p, SmF F ω → 0 < R → Sol F R u p →
  ∫⁻ y in Qs (R / 8) 0, er (nE (p y) ^ qint ω) ≤
    er ((R / 4) ^ 3 * ((5.3e5 * C4 ω) ^ (1 / 4 : ℝ) * Real.sqrt (mean R 0 fun y => sq (p y))) ^ qint ω)
/-- **Lemma E.8** (1528), (E10) -/
def E_8 : Prop := ∀ ω : ℝ, 1 ≤ ω → ∃ C₀ > 0, ∀ (F : V → ℝ) (R : ℝ) u p, SmF F ω → 0 < R → Sol F R u p → ∀ r, 0 < r → r ≤ R →
  en (Qs r 0) p ≤ C₀ * (r / R) ^ (3 - 4 / qint ω) * en (Qs R 0) p
/-- **Theorem E.9** (1546), with "any smaller positive `η₀`, same constant" (proved from the first part in `E_Conv`) -/
def E_9 : Prop := ∀ ω : ℝ, 1 ≤ ω → ∃ C > 0, ∀ e, 0 < e → e ≤ eta0 ω → Gain C e ω

/-! ## E.10 -/
/-- cube of side `θ` with lower corner `y`; the point of its face `a` with relative tangential coordinates `p ∈ [0,1)²` -/
def cpt (y : V) (θ : ℝ) (a : Face) (p : P2) : V := fun i => y i + θ * fpt a p i
/-- `∫_P U·n` over the dyadic square `P` of side `2^{-j}θ` of the cube `(y,θ)` -/
def cflux (U : V → V) (y : V) (θ : ℝ) {j : ℕ} (P : Dy j) : ℝ := θ ^ 2 * ∫ p in tile P, sg P.1.2 * U (cpt y θ P.1 p) P.1.1
/-- law of a random cube: probability on the lower corner, faces in `Q_{c₁θ}(x₀)`, normal coordinates with density at most `c₂/θ` -/
structure RCube (μ : Measure V) (x₀ : V) (θ c₁ c₂ : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  ins : ∀ᵐ y ∂μ, ∀ a p, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → cpt y θ a p ∈ Qs (c₁ * θ) x₀
  dens : ∀ i (b : Bool) (A : Set ℝ), MeasurableSet A → μ {y | y i + θ * lev b ∈ A} ≤ er (c₂ / θ) * volume A
/-- left side of (E13) -/
def lhsE13 (α γ : ℝ) (U : V → V) (θ : ℝ) (J₀ : ℕ) (y : V) : ℝ :=
  ∑ j ∈ Finset.range (J₀ + 1), (2 : ℝ) ^ (α * j) * ∑ P : Dy j, 1 / θ ^ (3 - 2 * γ) * (cflux U y θ P ^ 2 / (2 ^ (-(j : ℝ)) * θ))
/-- right side of (E13) -/
def rhsE13 (Cg α γ e c₁ c₂ ρ₀ E₀ θ : ℝ) : ℝ :=
  6 * c₂ * c₁ ^ (2 + e) * Cg * E₀ / ((1 - 2 ^ (α - 1)) * ρ₀ ^ (2 + e)) * θ ^ (2 * γ - 1 + e)
/-- **Lemma E.10** (1571), (E13), for every admissible pair (`Cg`, `e`) of E.9. `U` is deterministic: for a random `U` independent of the cube it is
the statement for almost every value of `U`. `Q_{ρ₀}(x₀) ⊂ Q` is in the text. The last sentences (choice of `K`) are proved in `E_Use`. -/
def E_10 : Prop := ∀ (ω Cg e : ℝ), 1 ≤ ω → 0 < Cg → 0 < e → Gain Cg e ω → ∀ (α γ : ℝ), 0 < α → α < 1 → 0 < γ → γ < 1 / 2 →
  ∀ q cq Cq, E1 q cq Cq → Cq / cq = ω → ∀ (x₀ : V) (ρ₀ : ℝ), 0 < ρ₀ → Qs ρ₀ x₀ ⊆ Q → ∀ u p U,
  W12 (Qs ρ₀ x₀) u p → L2v (Qs ρ₀ x₀) U → DivFree (Qs ρ₀ x₀) U → (∀ᵐ x ∂volume.restrict (Qs ρ₀ x₀), Sub q (p x) (U x)) →
  ∀ (θ c₁ c₂ : ℝ), 0 < θ → 0 < c₁ → 0 < c₂ → c₁ * θ ≤ ρ₀ → ∀ μ, RCube μ x₀ θ c₁ c₂ → ∀ J₀,
  ∫⁻ y, er (lhsE13 α γ U θ J₀ y) ∂μ ≤ er (rhsE13 Cg α γ e c₁ c₂ ρ₀ (en (Qs ρ₀ x₀) U) θ)

/-! ## E.3 -/
/-- **Lemma E.11** (1582). Linearity of `ℓ₀ ↦ ∇w` is the uniqueness clause (sums and multiples of solutions are solutions). -/
def E_11 : Prop := ∀ (ℓ₀ : (V → ℝ) → ℝ) (N : ℝ), Hm ℓ₀ N → ℓ₀ one = 0 → ∃ w p, W12 Q w p ∧ (∀ f g, W12 Q f g → ip Q p g = ℓ₀ f) ∧
  Real.sqrt (en Q p) ≤ CP * N ∧ ∀ w' p', W12 Q w' p' → (∀ f g, W12 Q f g → ip Q p' g = ℓ₀ f) → ∀ᵐ x ∂volume.restrict Q, p' x = p x

def dA : (V → ℝ) → ℝ := fun f => ∑ P : Dy 0, tint f P
/-- a field that is bounded -/
def Bdd (U : V → V) : Prop := Measurable U ∧ ∃ M : ℝ, ∀ x, nE (U x) ≤ M
/-- cell `c` with index `k` of the grid of side `2^{-n}` -/
def cell (n : ℕ) (k : Fin 3 → Fin (2 ^ n)) : Set V := {x | ∀ i, ((k i : ℕ) : ℝ) / 2 ^ n < x i ∧ x i < (((k i : ℕ) : ℝ) + 1) / 2 ^ n}
/-- item 4 of E.12 for one field: on each cell the `i`-th component is `A + B·x_i`; matching normal components across common faces;
the bound for unions of cells (values at the two faces are the means there) -/
def Item4 (U : V → V) (n : ℕ) : Prop := ∃ A B : (Fin 3 → Fin (2 ^ n)) → Fin 3 → ℝ,
  (∀ k i, ∀ x ∈ cell n k, U x i = A k i + B k i * x i) ∧
  (∀ k k' i, (∀ i', i' ≠ i → k i' = k' i') → (k' i : ℕ) = k i + 1 →
    A k i + B k i * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n) = A k' i + B k' i * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n)) ∧
  ∀ (G : Finset (Fin 3 → Fin (2 ^ n))) i, ∑ k ∈ G, ((2 : ℝ) ^ n)⁻¹ ^ 3 *
    max |A k i + B k i * (((k i : ℕ) : ℝ) / 2 ^ n)| |A k i + B k i * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n)| ^ 2 ≤
    4 * ∑ k ∈ G, ∫ x in cell n k, U x i ^ 2
/-- distance to `∂Q` less than `r`, inside `Q` -/
def strip (r : ℝ) : Set V := {x ∈ Q | ∃ i, x i < r ∨ 1 - r < x i}
/-- the partial sums `U^{(j)}` -/
def Uj (U₀ : Flux → V → V) (W : ℕ → Flux → V → V) (l : Flux) (j : ℕ) : V → V := fun x => U₀ l x + ∑ i ∈ Finset.range j, W i l x
/-- Statement of **Lemma E.12** (1590) for given linear maps `U₀, W_i` (they do not depend on `α, A`) and limit map `Ul`.
`C_α` depends on `α` only. -/
def E12For (U₀ : Flux → V → V) (W : ℕ → Flux → V → V) (Ul : Flux → V → V) : Prop :=
  (∀ l l' (c : ℝ) x, U₀ (fun j P => c * l j P + l' j P) x = c • U₀ l x + U₀ l' x) ∧
  (∀ i l l' (c : ℝ) x, W i (fun j P => c * l j P + l' j P) x = c • W i l x + W i l' x) ∧
  ∀ α : ℝ, 0 < α → α < 1 → ∃ Cα > 0, ∀ (A : ℝ) (l : Flux), Additive l → E14 α A l → tot l = 0 →
    (Bdd (U₀ l) ∧ ∀ i, Bdd (W i l)) ∧
    (∀ j, DivFree Q (Uj U₀ W l j) ∧ ∀ f, Smooth f → ip Q (Uj U₀ W l j) (grad f) = pairJ l j f) ∧
    (∀ i : ℕ, ∀ x ∈ Q, x ∉ strip (2 ^ (-(i : ℝ))) → W i l x = 0) ∧
    en Q (U₀ l) ≤ A ∧ (∀ i : ℕ, Real.sqrt (en Q (W i l)) ≤ 4 * Real.sqrt A * 2 ^ (-(α * i / 2))) ∧
    L2v Q (Ul l) ∧ (∀ j : ℕ, Real.sqrt (en Q fun x => Ul l x - Uj U₀ W l j x) ≤ Cα * Real.sqrt A * 2 ^ (-(α * j / 2))) ∧
    Real.sqrt (en Q (Ul l)) ≤ Cα * Real.sqrt A ∧ ∀ j n, j ≤ n → Item4 (Uj U₀ W l j) n
/-- **Lemma E.12** (1590). NOTE: `x ∉ strip 1` is empty for `i = 0`, so the support claim is trivial there, as in the text. -/
def E_12 : Prop := ∃ U₀ W Ul, E12For U₀ W Ul
end FHE
