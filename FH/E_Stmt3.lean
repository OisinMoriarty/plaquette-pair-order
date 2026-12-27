/-
FH.E_Stmt3: Lemma E.19 (lines 1752-1777 of `../the working text.md`), parts (a) and (b), with all hypotheses explicit.
-/
import FH.E_Stmt2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-- finitely many rectangular patches: axis and inward direction fixed for each index, position a continuous function of the placement -/
structure Patches (Y : Type) [TopologicalSpace Y] (κ : Type) where
  ax : κ → Fin 3
  d : κ → ℝ
  hd : ∀ k, d k = 1 ∨ d k = -1
  z : κ → Y → ℝ
  a : κ → Y → P2
  b : κ → Y → P2
  cz : ∀ k, Continuous (z k)
  ca : ∀ k, Continuous (a k)
  cb : ∀ k, Continuous (b k)
  lt : ∀ k y i, a k y i < b k y i
/-- `∇φ_{t,P(y)}` as a field on `Q`, zero outside the prism -/
def Patches.dphi {Y κ : Type} [TopologicalSpace Y] (P : Patches Y κ) (t : ℝ) (k : κ) (y : Y) : V → V :=
  (prism (P.ax k) (P.d k) (P.a k y) (P.b k y) (P.z k y) t).indicator (grad (phit (P.ax k) (P.d k) (P.a k y) (P.b k y) (P.z k y) t))
/-- outward flux `∫_{P(y)} J·n`; the prism is inward, so `n = -d e_i` -/
def Patches.flux {Y κ : Type} [TopologicalSpace Y] (P : Patches Y κ) (J : V → V) (k : κ) (y : Y) : ℝ :=
  -(P.d k * ∫ p in rect (P.a k y) (P.b k y), J (ins2 (P.ax k) (P.z k y) p) (P.ax k))

/-- fields that are constant on the pieces cut by `N` planes with normals in `𝒩`, `|e| ≤ M`, zero outside `Q` -/
def PC (𝒩 : Set V) (N : ℕ) (M : ℝ) (e : V → V) : Prop := Measurable e ∧ (∀ x, nE (e x) ≤ M) ∧ (∀ x ∉ Q, e x = 0) ∧
  ∃ (n : Fin N → V) (c : Fin N → ℝ), (∀ i, n i ∈ 𝒩) ∧ ∀ x ∈ Q, ∀ y ∈ Q, (∀ i, 0 < (dot (n i) x - c i) * (dot (n i) y - c i)) → e x = e y

/-- Setting common to (a) and (b): history space `S_n`, `X̄_n(e)`, placement `Y_n` independent of the history, `Y_n ⇒ Y'`, patches in a
compact part of `Q`, densities. `X̄` is assumed linear on all fields of `PC` type for every outcome. -/
structure Set19 (q : V → ℝ) (cq Cq : ℝ) (ℓ : (V → ℝ) → ℝ) (N σ : ℝ) (lam : ℝ≥0∞) (Ψ : Set (V → ℝ)) (T : ℕ → ℝ) (S : ℕ → PS)
    (X : ∀ n, (V → V) → (S n).Ω → ℝ) (Y : Type) [MetricSpace Y] [MeasurableSpace Y] (Yn : ∀ n, (S n).Ω → Y) (κ : Type) (P : Patches Y κ)
    (𝒩 : Set V) (t₀ c₂ : ℝ) : Prop where
  dat : Dat q cq Cq ℓ N σ
  psi : PsiOk σ lam Ψ
  T_top : Tendsto T atTop atTop
  mX : ∀ n b, Measurable (X n b)
  mY : ∀ n, Measurable (Yn n)
  lin : ∀ n w k M e k' M' e' (r : ℝ), PC 𝒩 k M e → PC 𝒩 k' M' e' → X n (fun x => r • e x + e' x) w = r * X n e w + X n e' w
  ae0 : ∀ n w e e', (∀ᵐ x ∂volume.restrict Q, e x = e' x) → X n e w = X n e' w
  e23 : E23 q ℓ σ lam Ψ T S X
  indep : ∀ n, Indep (S n) (X n) (Yn n)
  fin𝒩 : 𝒩.Finite
  t0 : 0 < t₀
  cpt : ∃ K : Set V, IsCompact K ∧ K ⊆ Q ∧ ∀ k y, prism (P.ax k) (P.d k) (P.a k y) (P.b k y) (P.z k y) t₀ ⊆ K
  /-- the pieces of linearity of the tapers are cut by planes with normals in `𝒩` -/
  tap : ∃ k₀ : ℕ, ∀ t, 0 < t → t ≤ t₀ → ∃ M, ∀ k y, ∃ e, PC 𝒩 k₀ M e ∧ ∀ᵐ x, P.dphi t k y x = e x
  /-- the coordinate planes are allowed, so that `𝓑` is contained in the class -/
  bs : ∀ i, Pi.single i 1 ∈ 𝒩
/-- "Under `Y` each normal coordinate has density at most `c₂`" for a limit placement -/
def DensY {Y κ : Type} [TopologicalSpace Y] (P : Patches Y κ) (S' : PS) (Y' : S'.Ω → Y) (c₂ : ℝ) : Prop :=
  ∀ k A, MeasurableSet A → S'.P {w | P.z k (Y' w) ∈ A} ≤ er c₂ * volume A

/-- (I1): uniform over the class, for each `N, M`; `e` may depend on the placement. `C_*` does not depend on `N, M`. -/
def I1 {Y : Type} (S : ℕ → PS) (X : ∀ n, (V → V) → (S n).Ω → ℝ) (Yn : ∀ n, (S n).Ω → Y) (𝒩 : Set V) (Cs : ℝ) : Prop :=
  ∀ (N : ℕ) (M : ℝ), ∀ δ > 0, ∀ᶠ n in atTop, ∀ (e : Y → V → V) (s : ℝ), (∀ y, PC 𝒩 N M (e y) ∧ Real.sqrt (en Q (e y)) ≤ s) →
    ∫⁻ w, er |X n (e (Yn n w)) w| ∂(S n).P ≤ er (Cs * s + δ)
/-- (I2) -/
def I2 {Y κ : Type} [TopologicalSpace Y] (P : Patches Y κ) (S : ℕ → PS) (X : ∀ n, (V → V) → (S n).Ω → ℝ) (Yn : ∀ n, (S n).Ω → Y)
    (F : ∀ n, κ → (S n).Ω → ℝ) (t₀ : ℝ) (kap : ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ t₀ → ∀ k, ∀ δ > 0, ∀ᶠ n in atTop, ∫⁻ w, er |F n k w - X n (P.dphi t k (Yn n w)) w| ∂(S n).P ≤ er (kap t + δ)

/-- **Lemma E.19(a)** (1754). `Y_n ⇒ Y'` and the subsequence of E.17 are given together as the limit `(X',Y')`. The conclusion is joint
with `((X(b))_b, Y)`; the limit flux is computed with any jointly measurable version of `J`. `F_n(k)` is the outward flux. -/
def E_19a : Prop := ∀ (q : V → ℝ) (cq Cq : ℝ) (ℓ : (V → ℝ) → ℝ) (N σ : ℝ) (lam : ℝ≥0∞) (Ψ : Set (V → ℝ)) (T : ℕ → ℝ) (S : ℕ → PS)
  (X : ∀ n, (V → V) → (S n).Ω → ℝ) (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (Yn : ∀ n, (S n).Ω → Y)
  (κ : Type) [Fintype κ] (P : Patches Y κ) (𝒩 : Set V) (t₀ c₂ : ℝ), Set19 q cq Cq ℓ N σ lam Ψ T S X Y Yn κ P 𝒩 t₀ c₂ →
  ∀ (F : ∀ n, κ → (S n).Ω → ℝ), (∀ n k, Measurable (F n k)) → ∀ (Cs : ℝ) (kap : ℝ → ℝ), Tendsto kap (𝓝[>] 0) (𝓝 0) →
  I1 S X Yn 𝒩 Cs → I2 P S X Yn F t₀ kap →
  ∀ (s : ℕ → ℕ), StrictMono s → ∀ (S' : PS) (X' : Bs → S'.Ω → ℝ) (Y' : S'.Ω → Y), (∀ b, Measurable (X' b)) → Measurable Y' → DensY P S' Y' c₂ →
    ConvLaw (ι := Bs) (fun n => S (s n)) (fun n b => X (s n) b) (fun n => Yn (s n)) S' X' Y' →
    ∀ J : S'.Ω → V → V, Measurable (fun z : S'.Ω × V => J z.1 z.2) → (∀ᵐ w ∂S'.P, L2v Q (J w) ∧ DivFree Q (J w) ∧ ∀ b : Bs, X' b w = ip Q b (J w)) →
    Indep S' X' Y' ∧
    ConvLaw (ι := Bs ⊕ κ) (fun n => S (s n)) (fun n => Sum.elim (fun b => X (s n) b) (F (s n))) (fun n => Yn (s n)) S'
      (Sum.elim X' fun k w => P.flux (J w) k (Y' w)) Y'

/-- `h(x) = min(x²,|x|)` -/
def hh (x : ℝ) : ℝ := min (x ^ 2) |x|
/-- hypotheses (i)-(iv) of **E.19(b)** along `D_n → ∞` with `a = D^{-γ}`, `T = a²D³`. `CA` is `C_λ`.
Bands: for each `t`, patch `k` and `m ≥ 1`, dyadic width `s = 2^{-m} tD` (down to a fixed length), finitely many pieces with integrated
currents `JB` and slopes `gB`. Pins: number `M`, positions `x` in units of `D`. -/
structure Hyp19b {Y κ : Type} [MetricSpace Y] [MeasurableSpace Y] (P : Patches Y κ) (S : ℕ → PS) (X : ∀ n, (V → V) → (S n).Ω → ℝ)
    (Yn : ∀ n, (S n).Ω → Y) (F : ∀ n, κ → (S n).Ω → ℝ) (𝒩 : Set V) (t₀ γ σ δ C CA : ℝ) (D A : ℕ → ℝ) : Prop where
  D1 : ∀ n, 1 ≤ D n
  Dtop : Tendsto D atTop atTop
  hA : ∀ n, 0 ≤ A n ∧ A n ≤ CA * (D n ^ (-γ)) ^ 2 * D n ^ 3
  /-- (i): `log E e^{s a X_D(e)} ≤ C(A + s²a²‖e‖²D³) + o(T)`, `a X_D(e) = T·X̄(e)`; the `o(T)` is uniform over each class; conditional on `Y`
  because `e` is a fixed field -/
  i : ∀ (N : ℕ) (M s : ℝ), ∀ δ' > 0, ∀ᶠ n in atTop, ∀ e, PC 𝒩 N M e → let T := (D n ^ (-γ)) ^ 2 * D n ^ 3
    ∫⁻ w, er (Real.exp (s * T * X n e w)) ∂(S n).P ≤ er (Real.exp (C * (A n + s ^ 2 * en Q e * T) + δ' * T))
  /-- pieces, currents and slopes -/
  bands : ∃ (nB : ℕ → ℝ → κ → ℕ → ℕ) (JB gB : ∀ n, ℝ → κ → ℕ → ℕ → (S n).Ω → V) (M : ∀ n, (S n).Ω → ℕ) (x : ∀ n, (S n).Ω → ℕ → V) (Err : ∀ n, ℝ → κ → (S n).Ω → ℝ)
      (Ct : ℝ → ℝ) (L : ℕ → ℝ → ℕ),
    -- (ii)
    (∀ n t k, 0 < t → t ≤ t₀ → ∀ m, 1 ≤ m → m ≤ L n t → let s := 2 ^ (-(m : ℝ)) * (t * D n)
      1 ≤ s ∧ (nB n t k m : ℝ) ≤ C * D n / s ∧ (∀ B w, nE (gB n t k m B w) ≤ C / s) ∧
      ∫⁻ w, ∑ B ∈ Finset.range (nB n t k m), er (s ^ 3 * hh (nE (JB n t k m B w) / s ^ 3)) ∂(S n).P ≤
        er (C * (s ^ 2 / D n ^ 2) * (A n + D n ^ 3 * s ^ (-1 + σ)))) ∧
    -- (iii)
    (∀ n, Measurable (M n) ∧ (∀ j, Measurable fun w => x n w j) ∧ ∫⁻ w, (M n w : ℝ≥0∞) ∂(S n).P ≤ er (CA * D n ^ (-γ) * D n ^ 2) ∧
      ∀ (E : Set (ℕ × (ℕ → V))) (B : Set Y), MeasurableSet E → MeasurableSet B →
        (S n).P {w | (M n w, x n w) ∈ E ∧ Yn n w ∈ B} = (S n).P {w | (M n w, x n w) ∈ E} * (S n).P {w | Yn n w ∈ B}) ∧
    -- (iv)
    (∀ n t k, 0 < t → t ≤ t₀ → (∀ w, |(D n ^ (-γ) * D n ^ 2) * F n k w
        - (∑ m ∈ Finset.Icc 1 (L n t), ∑ B ∈ Finset.range (nB n t k m), dot (gB n t k m B w) (JB n t k m B w))
        - (D n ^ (-γ) * D n ^ 2) * X n (P.dphi t k (Yn n w)) w| ≤
        ((Finset.range (M n w)).filter fun j => |x n w j (P.ax k) - P.z k (Yn n w)| ≤ C * t).card + Err n t k w) ∧
      ∫⁻ w, er (Err n t k w) ∂(S n).P ≤ er (Ct t * (D n ^ δ * (D n ^ (-γ)) ^ 2 * D n ^ 3 / D n + D n)))
/-- **Lemma E.19(b)** (1761): (i)-(iv) give (I1), (I2) with `κ(t) = C_λ(t^{1/2}+t)`. The prelimit density of the normal coordinates ("at most
`c₂t + o(1)` uniformly in the interval") is a hypothesis here; in the text it follows from `Y_n ⇒ Y` and the density of `Y`. -/
def E_19b : Prop := ∀ (γ σ δ : ℝ), 0 < γ → 0 < σ → γ < (1 - σ) / 2 → 0 < δ → δ < γ → ∀ (C CA c₂ : ℝ), 0 < C → 0 < CA → 0 < c₂ → ∃ Cl' > 0, ∃ Cs > 0,
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (κ : Type) [Fintype κ] (P : Patches Y κ) (S : ℕ → PS)
    (X : ∀ n, (V → V) → (S n).Ω → ℝ) (Yn : ∀ n, (S n).Ω → Y) (F : ∀ n, κ → (S n).Ω → ℝ) (𝒩 : Set V) (t₀ : ℝ) (D A : ℕ → ℝ), 0 < t₀ → t₀ ≤ 1 →
    (∀ n b, Measurable (X n b)) → (∀ n, Measurable (Yn n)) → (∀ n, Indep (S n) (X n) (Yn n)) →
    (∀ t > 0, ∀ δ' > 0, ∀ᶠ n in atTop, ∀ k u, (S n).P {w | |P.z k (Yn n w) - u| ≤ t} ≤ er (2 * c₂ * t + δ')) →
    Hyp19b P S X Yn F 𝒩 t₀ γ σ δ C CA D A →
    I1 S X Yn 𝒩 Cs ∧ I2 P S X Yn F t₀ fun t => Cl' * (t ^ (1 / 2 : ℝ) + t)
def E_19 : Prop := E_19a ∧ E_19b
end FHE
