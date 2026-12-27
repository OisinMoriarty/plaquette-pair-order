/-
FH.G_Stmt1: Lemma G.1 to Lemma G.6 of the working text.md as propositions. Every `def G_n : Prop` is a statement, not a theorem.
Quantifier order: microscopic constants first (they may depend on `M` and the Part H constants `h` only), then items 2–3 (`F`),
then numbers such as `C_y`, then thresholds, then items 4–5 (`q`), `L₁`, the slope and the sides.
-/
import FH.G_Defs
open MeasureTheory Filter Topology Matrix
open scoped ENNReal Kronecker
noncomputable section
namespace FHG
open FH

/-! ## G.1 -/

/-- Lemma G.1 (l. 2661), (G3). Tori with even sides and open rectangles in one statement; `t = ε²`. -/
def G_1 (M : Model) : Prop := ∃ ε₁ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₁ →
  (∀ μ u g, |μ| ≤ 1 → 0 ≤ g → g ≤ 1 → |u| ≤ M.g0 / (64 * ε ^ 2) → ∀ s s' : Shape, s.Ok → s'.Ok →
    ∀ β β', 1 ≤ β → 1 ≤ β' →
      |(M.lay ε s).pr β μ u g - (M.lay ε s').pr β' μ u g| ≤ C * (s.inv + s'.inv + β⁻¹ + β'⁻¹)) ∧
  ∀ μ, |μ| ≤ 1 → ∀ L : ℕ, Even L → 4 ≤ L → ∀ β, 1 ≤ β →
    Tendsto (fun k : ℕ => (M.lay ε (tor (2 * k))).pr0 μ 0 0) atTop (𝓝 (pinf M ε μ)) ∧
    |(M.lay ε (tor L)).pr β μ 0 0 - pinf M ε μ| ≤ C * ((L : ℝ)⁻¹ + β⁻¹)

/-! ## G.2: pure model, two copies, crossed current -/

section Two
variable (s : Shape)
abbrev I2 := (s.V → Bool) × (s.V → Bool)
def up1 (X : Matrix (s.V → Bool) (s.V → Bool) ℝ) : Matrix (I2 s) (I2 s) ℂ := (X ⊗ₖ (1 : Matrix _ _ ℝ)).map Complex.ofReal
def up2 (X : Matrix (s.V → Bool) (s.V → Bool) ℝ) : Matrix (I2 s) (I2 s) ℂ := ((1 : Matrix _ _ ℝ) ⊗ₖ X).map Complex.ofReal
/-- `Y = K₁ + K₂`, `K = H^X - μ∑n_x` -/
def YX (μ : ℝ) : Matrix (I2 s) (I2 s) ℂ := up1 s ((pureL s).K μ 0 0) + up2 s ((pureL s).K μ 0 0)
/-- `J_{xy}` (A14) -/
def Jxy (x y : s.V) : Matrix (I2 s) (I2 s) ℂ :=
  let X := (up1 s (lowr s x))ᵀ * up2 s (lowr s y) + (up2 s (lowr s x))ᵀ * up1 s (lowr s y)
  Complex.I • (X - Xᵀ)
def Jj (hor : Bool) : Matrix (I2 s) (I2 s) ℂ := edgeSum s (Jxy s) hor
def trC (β : ℝ) (A : Matrix (I2 s) (I2 s) ℂ) : ℝ := (NormedSpace.exp ℂ ((-(β : ℂ)) • A)).trace.re
def gibC (β : ℝ) (A X : Matrix (I2 s) (I2 s) ℂ) : ℝ := (NormedSpace.exp ℂ ((-(β : ℂ)) • A) * X).trace.re / trC s β A
/-- `W_e = ∑_x f_{ex}(n_{1x}+n_{2x}) - d_e` -/
def We (f : s.V → ℝ) (d : ℝ) : Matrix (I2 s) (I2 s) ℂ :=
  (∑ x, (f x : ℂ) • (up1 s ((lowr s x)ᵀ * lowr s x) + up2 s ((lowr s x)ᵀ * lowr s x))) - (d : ℂ) • 1
/-- `½{W,J}` -/
def aC (W J : Matrix (I2 s) (I2 s) ℂ) : Matrix (I2 s) (I2 s) ℂ := (1 / 2 : ℂ) • (W * J + J * W)
/-- `F = ½∑_e {W_e, J_e}` over all oriented bonds, both directions -/
def FF (f : s.V → Bool → s.V → ℝ) (d : s.V → Bool → ℝ) : Matrix (I2 s) (I2 s) ℂ :=
  ∑ hor : Bool, ∑ x, match s.nb x hor with | some y => aC s (We s (f x hor) (d x hor)) (Jxy s x y) | none => 0
/-- `χ_F`: `β χ_F` is the second derivative at `0` of `h ↦ Tr e^{-β(Y-hF)}/Tr e^{-βY}` (proof of G.2(b)) -/
def chi (β : ℝ) (Y F : Matrix (I2 s) (I2 s) ℂ) : ℝ := deriv (deriv fun h : ℝ => trC s β (Y - (h : ℂ) • F) / trC s β Y) 0 / β
end Two

/-- Lemma G.2 (l. 2680). `|h| ≤ 1`, no lower bound on `β`. `C` in (a) is absolute, in (b) depends on `C_f`. -/
def G_2 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, Even L → 4 ≤ L → ∀ μ β h : ℝ, |μ| ≤ 1 → 0 < β → |h| ≤ 1 → ∀ hor,
    trC (tor L) β (YX (tor L) μ - (h : ℂ) • Jj (tor L) hor) ≤
      Real.exp (C * β * (L : ℝ) ^ 2 * h ^ 2) * trC (tor L) β (YX (tor L) μ)) ∧
  ∀ Cf : ℝ, 0 < Cf → ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, Even L → 4 ≤ L → ∀ μ β : ℝ, |μ| ≤ 1 → 0 < β → ∀ f d, (∀ x hor y, |f x hor y| ≤ Cf) →
    chi (tor L) β (YX (tor L) μ) (FF (tor L) f d) ≤
      C * ((L : ℝ) ^ 2 + ∑ hor : Bool, ∑ x, gibC (tor L) β (YX (tor L) μ) (We (tor L) (f x hor) (d x hor) ^ 2))

/-- centred momentum index -/
def cf (L : ℕ) (k : Fin L) : ℝ := if 2 * k.1 ≤ L then k.1 else (k.1 : ℝ) - L
/-- `⟨b_q†b_q⟩ + ⟨b_q b_q†⟩`, `q = 2πk/L`; the matrices are real, so only the cosine enters -/
def mode {L : ℕ} (l : Layer (tor L)) (β μ : ℝ) (k : Fin L × Fin L) : ℝ :=
  ((L : ℝ) ^ 4)⁻¹ * ∑ x : (tor L).V, ∑ y : (tor L).V,
    Real.cos (2 * Real.pi / L * (cf L k.1 * ((x.1.1 : ℝ) - y.1.1) + cf L k.2 * ((x.2.1 : ℝ) - y.2.1))) *
      gib β (l.K μ 0 0) ((l.b x)ᵀ * l.b y + l.b x * (l.b y)ᵀ)
/-- (H24): low order is rare, the order is at least `m`, and the small modes are small -/
def H24 {L : ℕ} (l : Layer (tor L)) (β μ mo C : ℝ) : Prop :=
  (∀ E, Proj l.P E (fun x => x ≤ mo / 4) → gib β (l.K μ 0 0) E ≤ ((L : ℝ) ^ 2) ^ (-4 : ℝ)) ∧
  mo ≤ gib β (l.K μ 0 0) l.P ∧
  ∀ u, 0 < u → u ≤ 1 / 2 → (∑ k : Fin L × Fin L, let r := 2 * Real.pi / L * max |cf L k.1| |cf L k.2|
    if 0 < r ∧ r ≤ u then mode l β μ k else 0) ≤ C * u ^ (1 / 2 : ℝ)

/-- Lemma G.3 (l. 2697). `m = 0.02` is `mo`. -/
def G_3 (mo : ℝ) : Prop := ∃ μ₁ > 0, ∃ LX : ℕ, ∃ C > 0, ∀ L : ℕ, Even L → LX ≤ L → ∀ β μ, (L : ℝ) ^ 2 ≤ β → β ≤ 2 * (L : ℝ) ^ 2 →
  |μ| ≤ μ₁ → let l := pureL (tor L)
    gib β (l.K μ 0 0) (l.Q * l.Q) - gib β (l.K μ 0 0) l.Q ^ 2 ≤ C ∧ H24 l β μ mo C ∧ H46 l μ β C mo false

/-- `Z_B = ∑(n_x - ½)` for one layer -/
def ZB (s : Shape) : Matrix (s.V → Bool) (s.V → Bool) ℝ :=
  let q : Matrix (s.V → Bool) (s.V → Bool) ℝ := (pureL s).Q; q - (s.N / 2) • 1
/-- aspect ratio at most 2 for open rectangles; even tori of any (equal) sides. MODEL: "every even torus" is read as square or
rectangular with sides at least 4 and the same bound on the ratio. -/
def Shape.B2 (s : Shape) : Prop := s.Ok ∧ s.a ≤ 2 * s.b ∧ s.b ≤ 2 * s.a
def Shape.lB (s : Shape) : ℝ := min s.a s.b
/-- two layers of the pure model, real form -/
def H2X (s : Shape) : Matrix (I2 s) (I2 s) ℝ :=
  let A : Matrix (s.V → Bool) (s.V → Bool) ℝ := (pureL s).H; A ⊗ₖ 1 + 1 ⊗ₖ A
def Q2X (s : Shape) : Matrix (I2 s) (I2 s) ℝ :=
  let A : Matrix (s.V → Bool) (s.V → Bool) ℝ := (pureL s).Q; A ⊗ₖ 1 + 1 ⊗ₖ A

/-- Theorem G.4 (l. 2704), (G5), the torus sharpening, two layers, and (G6). `D`: `C ℓ_B`, or `C` on a torus of side `≥ L_X`. -/
def G_4 : Prop := ∃ aX > 0, ∃ C > 0, ∃ LX : ℕ, ∀ s : Shape, s.B2 → ∀ D, (D = C * s.lB ∨ (s.per = true ∧ s.a = s.b ∧ LX ≤ s.a ∧ D = C)) →
  (∀ ψ : (s.V → Bool) → ℝ, ψ ⬝ᵥ ψ = 1 → minE (ι := s.V → Bool) (pureL s).H + aX / s.N * qf (ZB s * ZB s) ψ - D ≤ qf (ι := s.V → Bool) (pureL s).H ψ) ∧
  (∀ ψ : I2 s → ℝ, ψ ⬝ᵥ ψ = 1 → 2 * minE (ι := s.V → Bool) (pureL s).H + aX / 2 / s.N * qf ((Q2X s - s.N • 1) * (Q2X s - s.N • 1)) ψ - 2 * D ≤ qf (H2X s) ψ) ∧
  ∀ v ν ψ, ψ ⬝ᵥ ψ = 1 → v * (qf (Q2X s) ψ - ν * s.N) - qf (H2X s) ψ ≤
    -(2 * minE (ι := s.V → Bool) (pureL s).H) + v ^ 2 * s.N / (2 * aX) + |v| * |ν - 1| * s.N + 2 * D

/-! ## G.3 -/

/-- the hypotheses on `R` for a comparison side `d` in G.5, G.6, G.14: on small sides only the parity and the range of `R`
(the text uses `R` there only as a number); on large sides an allowed `β_R` and Part H at `R` for all slopes of `I_R`. -/
def AnchorHyp (M : Model) (F : Fix3) (q : Par) (h : HC) (L₁ : ℝ) (d R : ℕ) : Prop :=
  (Even R ∧ F.θ * d / 2 ≤ R ∧ (R : ℝ) ≤ F.θ * d) ∧ (Dst F q L₁ < d → ∃ β, Anchor M F d R β ∧ PartH M F q h R β)

/-- the range of vertical fields (in slope units): `|v| ≤ v₀` on small sides; `|v| ≤ C_y d^{-γ}`, `d ≥ d₀(C_y)` on large ones -/
def VOk (F : Fix3) (q : Par) (L₁ v0 Cy d0 : ℝ) (d : ℕ) (v : ℝ) : Prop :=
  if (d : ℝ) ≤ Dst F q L₁ then |v| ≤ v0 else |v| ≤ Cy * (d : ℝ) ^ (-F.γ) ∧ d0 ≤ d

/-- `𝔢 = 1/R + 1/ℓ + 1/T + [ε]` -/
def ee (F : Fix3) (q : Par) (L₁ : ℝ) (d R : ℕ) (ℓ : ℕ) (T : ℝ) : ℝ := (R : ℝ)⁻¹ + (ℓ : ℝ)⁻¹ + T⁻¹ + brk F q L₁ d

/-- Theorem G.5 (l. 2730), (G8), the up-count version, (G9). `c, C, v₀` microscopic, before `F` and `C_y`; `C_θ` depends on `θ`
besides; `d₀` on `F` and `C_y` only. In (G9) the slope shift is `v/τ`. -/
def G_5 (M : Model) : Prop := ∀ h : HC, ∃ c > 0, ∃ C > 0, ∃ v0 > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0,
  ∀ F : Fix3, F.Ok → F.θ = θ → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁, G7 F q L₁ →
  ∀ μ m (d J R : ℕ), 4 ≤ d → TorOk F d J → InI M F q d μ → Sub M q.ε μ m → AnchorHyp M F q h L₁ d R →
  (∀ v, VOk F q L₁ v0 Cy d0 d v → ∀ ℓ : ℕ, Even ℓ → 4 ≤ ℓ → ∀ T, 1 ≤ T →
    (let I := (M.lay q.ε (tor ℓ)).pr T (μ + v) 0 0 - (M.lay q.ε (tor ℓ)).pr T μ 0 0 - m * v;
      c * v ^ 2 - C * ee F q L₁ d R ℓ T ≤ I ∧ I ≤ C * v ^ 2 + C * ee F q L₁ d R ℓ T) ∧
    (let I := (M.lay q.ε (tor ℓ)).pr T (μ + v) (v / 2) 0 - (M.lay q.ε (tor ℓ)).pr T μ 0 0 - m * v;
      c * v ^ 2 - C * ee F q L₁ d R ℓ T ≤ I ∧ I ≤ C * v ^ 2 + C * ee F q L₁ d R ℓ T)) ∧
  ∀ v, VOk F q L₁ v0 Cy d0 d (v / M.τ) →
    c * v ^ 2 - Cθ / d - C * brk F q L₁ d ≤ Pd M q μ m d J { v := v } 0 - (prm M F q μ m).p ∧
    Pd M q μ m d J { v := v } 0 - (prm M F q μ m).p ≤ C * v ^ 2 + Cθ / d + C * brk F q L₁ d

/-- Lemma G.6 (l. 2751), (G10). -/
def G_6 (M : Model) : Prop := ∀ h : HC, ∃ c0 > 0, ∃ C > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0,
  ∀ F : Fix3, F.Ok → F.θ = θ → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ L₁, G7 F q L₁ →
  ∀ μ m (d J R : ℕ), 4 ≤ d → TorOk F d J → InI M F q d μ → Sub M q.ε μ m → AnchorHyp M F q h L₁ d R →
  ∀ g, 0 ≤ g → g ≤ 1 →
    (prm M F q μ m).p + c0 * g - Cθ / d - C * brk F q L₁ d ≤ Pd M q μ m d J Fld.zero g

end FHG
