/-
FH.H_Stmt: statements of Part H of the working text.md (lines 2140-2624) on the concrete torus matrices of FH.I_Model.
Constants are arguments: "microscopic" = chosen before `ε, L, β, μ`; the slope window `μs` is explicit ().
`L1` is the size threshold; it is an argument that does not see `ε`, as H.0 says.
NOT ENCODED: H.6, H.7, H.8, H.9, H.10, H.12 (they speak about the prefix potentials `Φ_X`, book values, the path law
and its kernel norms, which are objects of Part C), and the hypotheses "Theorem G.10 at L" and "prefix of C.11" of H.1.
-/
import FH.I_Model
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Matrix
open scoped ComplexConjugate Kronecker

noncomputable section
namespace FH.HI

/-! ## H.0: inverse times -/
/-- `β/τ` is allowed by Theorem G.10: a positive multiple of `2L` -/
def Allowed (τ : ℝ) (L : ℕ) (β : ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ β = τ * (2 * L * k)
def BLow (L : ℕ) (β : ℝ) : Prop := Nn L ≤ β ∧ β ≤ 2 * Nn L
def BHigh (c C : ℝ) (L : ℕ) (β : ℝ) : Prop := c * (Nn L)^3 ≤ β ∧ β ≤ C * (Nn L)^3

/-! ## H.1 -/
/-- (H1) at one `(ε, L, β, μ, j, h)` -/
def H1at (D : Local) (C ε μ β h : ℝ) (L : ℕ) [NeZero L] (j : Bool) : Prop :=
  β⁻¹ * Real.log (pf β (two (Hmu D L ε μ) - (h:ℂ) • Jj D.bF j) / (pf β (Hmu D L ε μ))^2) ≤ C * Nn L * (hN L)^2

/-- Theorem H.1 (line 2167).  Deviation: the hypotheses Theorem G.10 at `L` and the prefix of C.11 are not visible here;
use this Prop only where those are available, i.e. for slopes in (J1). -/
def H_1 (D : Local) (CT1 μs ε1 c Cβ : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) →
    ∀ μ, |μ| ≤ μs → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT1 ε μ β h L j

/-! ## H.2 -/
section Th
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- `d(U) = Tr ρ' U†U` -/
def dG (β : ℝ) (H U : Matrix n n ℂ) : ℝ := (gib β H (Uᴴ * U)).re
/-- `E(U) = Tr ρ' U†[H',U]` -/
def EG (β : ℝ) (H U : Matrix n n ℂ) : ℝ := (gib β H (Uᴴ * (H * U - U * H))).re
/-- `χ_F = ∫₀^β Tr ρ' e^{sH'} F e^{-sH'} F ds` -/
def chiF (β : ℝ) (H F : Matrix n n ℂ) : ℝ :=
  ∫ s in (0:ℝ)..β, (gib β H (gexp (-s) H * F * gexp s H * F)).re
/-- `𝓕(σ) = Tr σH' + β⁻¹ Tr σ log σ` -/
def freeE (β : ℝ) (H σ : Matrix n n ℂ) : ℝ :=
  (ex σ H).re + β⁻¹ * (fcal σ (fun x => ((x * Real.log x : ℝ) : ℂ))).trace.re
def brk (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A
end Th

/-- (H2) -/
def H_2_2 : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (H U : Matrix n n ℂ) (β : ℝ), Herm H → 0 < β →
  -(dG β H Uᴴ / (Real.exp 1 * β)) ≤ EG β H U ∧
  ((EG β H U + EG β H Uᴴ : ℝ) : ℂ) = gib β H (brk Uᴴ (brk H U))
/-- (H3) -/
def H_2_3 : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (H U F : Matrix n n ℂ) (β : ℝ), Herm H → Herm F → 0 < β →
  ‖gib β H (Uᴴ * F)‖^2 ≤ chiF β H F * (EG β H U + (dG β H U + dG β H Uᴴ) / β)
/-- product rule on two copies -/
def H_2_prod : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (H A A' : Matrix n n ℂ) (β : ℝ), Herm H → 0 < β →
  EG β (two H) (A ⊗ₖ A') = EG β H A * dG β H A' + dG β H A * EG β H A'
/-- (H4) -/
def H_2_4 : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (H G : Matrix n n ℂ) (β : ℝ), Herm H → 0 < β → G ≠ 0 →
  freeE β H (((dG β H G)⁻¹ : ℂ) • (G * ((pf β H : ℂ)⁻¹ • gexp β H) * Gᴴ)) - freeE β H ((pf β H : ℂ)⁻¹ • gexp β H)
    ≤ EG β H G / dG β H G + β⁻¹ * Real.log ((opN G)^2 / dG β H G)

/-! ## H.3 -/
/-- failure density `r` -/
def failD (D : Local) {L : ℕ} [NeZero L] (σ : FOp L) : ℝ := (Nn L)⁻¹ * ∑ x, (ex σ (D.qF x)).re
/-- energy excess `Δ` -/
def excess {n : Type*} [Fintype n] [DecidableEq n] (H σ : Matrix n n ℂ) : ℝ := (ex σ H).re - gs H

/-- Lemma H.3 (line 2226), with the standing `|μ| ≤ 1`. -/
def H_3 (D : Local) (C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 →
    (∀ σ : FOp L, IsState σ →
      failD D σ ≤ C * ε^2 * (ε + excess (Hmu D L ε μ) σ / Nn L) ∧
      (Nn L)⁻¹ * ((ex (fill D σ) (HX L)).re - EX L) ≤ C * (ε + |μ| + excess (Hmu D L ε μ) σ / Nn L) ∧
      ∀ x y, ex (fill D σ) ((bS L x)ᴴ * bS L y) = ex σ ((D.bF x)ᴴ * D.bF y)) ∧
    |gs (Hmu D L ε μ) - eX L μ| ≤ C * ε * Nn L ∧
    ∀ β, 0 < β → (gib β (Hmu D L ε μ) (Hmu D L ε μ)).re - gs (Hmu D L ε μ) ≤ C * Nn L / β

/-! ## The class `𝒩`, H.4, H.5 -/
/-- normalised sum with bound `C0` on the `m_x` -/
def NormSum (D : Local) {L : ℕ} [NeZero L] (C0 : ℝ) (U : FOp L) : Prop :=
  ∃ (c : Site L → ℂ) (m : Site L → FOp L), (∀ x, ‖c x‖ ≤ 1) ∧
    (∀ x, m x ∈ Algebra.adjoin ℂ ({D.bF x, (D.bF x)ᴴ, nF x, D.qF x} : Set (FOp L)) ∧
      m x * D.qF x = D.qF x * m x ∧ opN (m x) ≤ C0) ∧ U = ((Nn L)⁻¹ : ℂ) • ∑ x, c x • m x
/-- products of `k` factors, each a normalised sum or `g(P)` with `g ∈ 𝒢` -/
inductive InN (D : Local) {L : ℕ} [NeZero L] (C0 : ℝ) (𝒢 : Set (ℝ → ℝ)) : ℕ → FOp L → Prop
  | one : InN D C0 𝒢 0 1
  | sum {k U A} : InN D C0 𝒢 k U → NormSum D C0 A → InN D C0 𝒢 (k+1) (A * U)
  | fn {k U g} : InN D C0 𝒢 k U → g ∈ 𝒢 → InN D C0 𝒢 (k+1) (fcal (Pop D.bF) (fun t => (g t : ℂ)) * U)
/-- admissible function class -/
def SmoothCpt (g : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g
/-- iterated bracket `[U_1,[U_2,…[U_k,D]…]]` -/
def iter {n : Type*} [Fintype n] [DecidableEq n] (Us : List (Matrix n n ℂ)) (A : Matrix n n ℂ) : Matrix n n ℂ := Us.foldr brk A

/-- Lemma H.4 (line 2236).  READING: the constant depends on the number of factors, on the bound `C0` and on the finite
set of functions `g`; a constant that does not see them would force every such bracket to vanish, see `scaling` in FH/H_Chain.lean. -/
def H_4 (D : Local) : Prop :=
  ∀ (C0 : ℝ) (𝒢 : Set (ℝ → ℝ)) (m : ℕ), 𝒢.Finite → (∀ g ∈ 𝒢, SmoothCpt g) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (X : Finset (Site L)) (A : FOp L), EvenOn X A →
      ∀ Us : List (FOp L), Us.length = k → (∀ U ∈ Us, ∃ i ≤ m, InN D C0 𝒢 i U) →
        opN (iter Us A) ≤ C * (X.card:ℝ)^k * opN A * (Nn L)^(-(k:ℤ)) ∧
        (A = D.QX X * A * D.QX X → iter Us A = D.QX X * iter Us A * D.QX X)) ∧
    (∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ U U' : FOp L, (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') →
        opN (brk U U') ≤ C / Nn L) ∧
    (∀ (φ φ' : ℝ → ℝ) (c0 : ℝ), SmoothCpt φ → SmoothCpt φ' → 0 < c0 →
      (∀ s ∈ Function.support φ, ∀ t ∈ Function.support φ', c0 ≤ |s - t|) →
      ∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (X : Finset (Site L)) (A U U' : FOp L), EvenOn X A →
        (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') → X.Nonempty →
        opN (fcal (Pop D.bF) (fun t => (φ t:ℂ)) * (U * A * U') * fcal (Pop D.bF) (fun t => (φ' t:ℂ)))
          ≤ C * (X.card:ℝ)^K * opN A * (Nn L)^(-(K:ℤ)))

/-- Lemma H.5 (line 2246), same reading of the constant. -/
def H_5 (D : Local) (ε1 : ℝ) : Prop :=
  ∀ (C0 : ℝ) (𝒢 : Set (ℝ → ℝ)) (m : ℕ), 𝒢.Finite → (∀ g ∈ 𝒢, SmoothCpt g) → ∃ C : ℝ,
    ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ σ : FOp L, IsState σ →
      ∀ U U' : FOp L, (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') →
        ‖ex σ (brk U (brk (Hmu D L ε μ) U'))‖ ≤ C / Nn L * (1 + failD D σ / ε)

/-! ## Green kernels, H.11 -/
/-- `κ(q)² = ∑_j |1 - e^{iq_j}|²` -/
def kap2 {L : ℕ} (q : Site L) : ℝ := ∑ j : Bool, ‖1 - Complex.exp (Complex.I * (pj q j : ℂ))‖^2
/-- one fixed cutoff profile.  READING: "a smooth even cutoff on scale `a_u`" is `λ_q = ℓ(q/a_u)` with one profile. -/
structure Profile (ℓ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ℓ
  even : ∀ v, ℓ (-v) = ℓ v
  range : ∀ v, 0 ≤ ℓ v ∧ ℓ v ≤ 1
  one : ∀ v, max |v.1| |v.2| ≤ 1/2 → ℓ v = 1
  zero : ∀ v, 1 ≤ max |v.1| |v.2| → ℓ v = 0
/-- `λ_q` at scale `a`; `δ_{q0}` if `a < 2π/L` (in particular for `a = 0`) -/
def lam (ℓ : ℝ × ℝ → ℝ) (a : ℝ) {L : ℕ} (q : Site L) : ℝ :=
  if q = 0 then 1 else if a < 2 * Real.pi / L then 0 else ℓ (pj q false / a, pj q true / a)
/-- `f_i^>(x)` of (H17) -/
def fgt (ℓ : ℝ × ℝ → ℝ) (a : ℝ) {L : ℕ} [NeZero L] (i : Link L) (x : Site L) : ℂ :=
  ((Nn L)⁻¹ : ℂ) * ∑ q : Site L, if q = 0 then 0 else
    ((1 - lam ℓ a q : ℝ) : ℂ) * chi q (i.1 - x) * (1 - Complex.exp (Complex.I * (pj q i.2 : ℂ))) / (kap2 q : ℂ)
/-- `f_{ix} = f_i^>(x) e^{-ipx}` -/
def fker (ℓ : ℝ × ℝ → ℝ) (a : ℝ) {L : ℕ} [NeZero L] (p : Site L) (i : Link L) (x : Site L) : ℂ :=
  fgt ℓ a i x * conj (chi p x)
/-- admissible `(p, u)` of (H17), with `a_u = u⁸` -/
def PU {L : ℕ} (p : Site L) (u : ℝ) : Prop := (u/2 < pinf p ∧ pinf p ≤ u ∧ u ≤ 1/2) ∨ (p = 0 ∧ u = 0)

/-- Lemma H.11 (line 2348). -/
def H_11 (ℓ : ℝ × ℝ → ℝ) : Prop :=
  (∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : Site L) (u : ℝ), PU p u →
    (∀ (i : Link L) (x : Site L), let r : ℝ := 1 + dinf (i.1 - x)
      ‖fgt ℓ (u^8) i x‖ ≤ C * r⁻¹ * (1 + u^8 * r)^(-(K:ℤ)) ∧
      ∀ j, ‖fgt ℓ (u^8) i (x + e1 L j) - fgt ℓ (u^8) i x‖ ≤ C * (r^2)⁻¹ * (1 + u^8 * r)^(-(K:ℤ))) ∧
    (∀ (x : Site L) (j : Bool) (ϱ : ℝ), 1 ≤ ϱ →
      ∑ i : Link L, (if ϱ ≤ 1 + dinf (i.1 - x) ∧ (1 + dinf (i.1 - x) : ℝ) < 2 * ϱ then
        ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i (x + e1 L j)‖^2 else 0) ≤ (C * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2) ∧
    (∀ (i : Link L) (ϱ : ℝ), 1 ≤ ϱ →
      ∑ e : Link L, (if ϱ ≤ 1 + dinf (i.1 - e.1) ∧ (1 + dinf (i.1 - e.1) : ℝ) < 2 * ϱ then
        ‖fker ℓ (u^8) p i e.snd - fker ℓ (u^8) p i e.fst‖^2 else 0) ≤ (C * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2)) ∧
  (∀ q : ℝ, ∃ (K : ℕ) (C : ℝ), ∀ u, 0 ≤ u → u ≤ 1/2 → ∀ M : ℕ,
    ∑ k ∈ Finset.range M, (((2:ℝ)^k)⁻¹ + u) * (1 + u^8 * (2:ℝ)^k)^(-(K:ℤ)) * (Real.log (2 + (2:ℝ)^k)) ^ q
      ≤ C) ∧
  ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : Site L) (u : ℝ), PU p u → ∀ x y : Site L,
    ∑ i : Link L, ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i y‖^2 ≤ C * (dinf (x - y) : ℝ)^2

/-! ## H.13 -/
/-- `W_e = ∑_x f_{ex} n^{(2)}_x - d_e` -/
def Wfld {L : ℕ} [NeZero L] (f : Link L → Site L → ℝ) (d : Link L → ℝ) (e : Link L) :
    Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ :=
  ∑ x, (f e x : ℂ) • (l1 (nF x) + l2 (nF x)) - (d e : ℂ) • 1
/-- `F(W) = ½ ∑_e {W_e, J_e}` -/
def FW (D : Local) {L : ℕ} [NeZero L] (W : Link L → Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ) :=
  (1/2:ℂ) • ∑ e : Link L, (W e * Je D.bF e + Je D.bF e * W e)

/-- Theorem H.13 (line 2382).  `ε1` and `L1` come after `C_T2` ("after choosing `R_0` large, then `ε` small"). -/
def H_13 (D : Local) (ℓ : ℝ × ℝ → ℝ) (CT2 μs ε1 c Cβ : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) →
    ∀ μ, |μ| ≤ μs → ∀ (p : Site L) (u : ℝ), PU p u → ∀ f : Link L → Site L → ℝ,
      (f = (fun e x => (fker ℓ (u^8) p e x).re) ∨ f = fun e x => (fker ℓ (u^8) p e x).im) →
      ∀ d : Link L → ℝ, (∀ e, |d e| ≤ (Nn L)^5) →
        chiF β (two (Hmu D L ε μ)) (FW D (Wfld f d)) ≤
          CT2 * (Nn L + ∑ e, (gib β (two (Hmu D L ε μ)) (Wfld f d e * Wfld f d e)).re)

/-! ## H.14 -/
/-- `u_* = g/(128 t)` -/
def uStar (D : Local) (ε : ℝ) : ℝ := D.g / (128 * ε^2)
/-- `Pr_ρ(|S| ≥ m)` -/
def PrS (β : ℝ) {L : ℕ} [NeZero L] (H : FOp L) (m : ℕ) : ℝ :=
  (gib β H (diagonal fun s => if (m:ℝ) ≤ |spinS L s| then 1 else 0)).re
/-- Theorem H.14 (line 2413).  `o(1)`: for each `δ` a threshold that does not see `ε, μ`. -/
def H_14 (D : Local) (μs ε1 : ℝ) : Prop :=
  ∀ δ > 0, ∃ L1 : ℕ, ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β →
    Nn L ≤ β → β ≤ (Nn L)^4 → ∀ μ, |μ| ≤ μs → ∀ m : ℕ, 1 ≤ m →
      PrS β (Hmu D L ε μ) m ≤ 2 * (1 + δ) * Real.exp (-(β * uStar D ε * m))

/-! ## H.15 -/
/-- the order constant `m` -/
def mOrd : ℝ := 0.02
/-- the three bounds (H24) in the Gibbs state of `H` -/
def H24 {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (H : Matrix C C ℂ) (β K : ℝ) : Prop :=
  (gib β H (fcal (Pop b) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0)).re ≤ ((Nn L)^4)⁻¹ ∧
  mOrd ≤ (gib β H (Pop b)).re ∧
  ∀ u : ℝ, 0 < u → u ≤ 1/2 → ∑ q : Site L, (if 0 < pinf q ∧ pinf q ≤ u then
      (gib β H ((bp b q)ᴴ * bp b q)).re + (gib β H (bp b q * (bp b q)ᴴ)).re else 0) ≤ K * u^((1:ℝ)/2)
/-- Proposition H.15 (line 2438).  "given (H1)" is the hypothesis `H1at` for both `j` at the same parameters; it is needed
for all `β ∈ [N, N⁴]`, while Theorem H.1 stands under the two ranges of H.0. -/
def H_15 (D : Local) (CT1 K μs ε2 : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ ε2 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β → Nn L ≤ β → β ≤ (Nn L)^4 →
    ∀ μ, |μ| ≤ μs → (∀ j, H1at D CT1 ε μ β (hN L) L j) → H24 D.bF (Hmu D L ε μ) β K
def H_15_pure (K : ℝ) (L1 : ℕ) : Prop :=
  ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Nn L ≤ β → β ≤ (Nn L)^4 → H24 (bS L) (HX L) β K

/-! ## H.16, H.17 -/
def VarQ (D : Local) (L : ℕ) [NeZero L] (β ε μ : ℝ) : ℝ :=
  (gib β (Hmu D L ε μ) (Qop L * Qop L)).re - ((gib β (Hmu D L ε μ) (Qop L)).re)^2
/-- `n_p = N⁻¹ ∑ e^{-ipx}(n_x - ⟨Q⟩/N)` -/
def npt (D : Local) (L : ℕ) [NeZero L] (β ε μ : ℝ) (p : Site L) : FOp L :=
  ((Nn L)⁻¹ : ℂ) • ∑ x, (conj (chi p x)) • (nF x - (((gib β (Hmu D L ε μ) (Qop L)).re / Nn L : ℝ) : ℂ) • 1)
/-- `G = ∑_{p≠0} r_p²/κ(p)²` -/
def Gcost (D : Local) (L : ℕ) [NeZero L] (β ε μ : ℝ) : ℝ :=
  ∑ p : Site L, if p = 0 then 0 else
    (gib β (Hmu D L ε μ) ((npt D L β ε μ p)ᴴ * npt D L β ε μ p)).re / kap2 p
/-- Theorem H.16 (line 2482) -/
def H_16 (D : Local) (CT3 μs ε1 c Cβ : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) →
    ∀ μ, |μ| ≤ μs → VarQ D L β ε μ + Gcost D L β ε μ ≤ CT3

/-- Lemma H.17 (line 2495), for the Gibbs state of `H_μ`; `(1⊗⟨BΩ|)X Ω₂` is the partial contraction over layer 2 and
"the component that adds a pair to layer 1" keeps `i(b_{1z}†b_{2z'} - b_{1z'}†b_{2z})` of `J_e`. -/
def H_17 (D : Local) (ℓ : ℝ × ℝ → ℝ) : Prop :=
  ∀ (ε μ β : ℝ), 0 < ε → 0 < β → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L →
    let Ω : FOp L := fcal ((pf β (Hmu D L ε μ) : ℂ)⁻¹ • gexp β (Hmu D L ε μ)) fun t => (Real.sqrt t : ℂ)
    let Bm : FOp L := bp D.bF 0
    let nt := npt D L β ε μ
    let ntx : Site L → FOp L := fun x => nF x - (((gib β (Hmu D L ε μ) (Qop L)).re / Nn L : ℝ) : ℂ) • 1
    let a : ℝ := (gib β (Hmu D L ε μ) (Pop D.bF)).re
    let sy : FOp L → FOp L → FOp L := fun A B => (1/2:ℂ) • (A * B + B * A)
    let ctr : Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ → FOp L := fun X s s' =>
      ∑ t, ∑ t', conj ((Bm * Ω) t t') * (X * (Ω ⊗ₖ Ω)) (s,t) (s',t')
    let Jp : Link L → Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ := fun e =>
      Complex.I • ((D.bF e.fst)ᴴ ⊗ₖ D.bF e.snd - (D.bF e.snd)ᴴ ⊗ₖ D.bF e.fst)
    let Fp := fun W : Link L → Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ => (1/2:ℂ) • ∑ e, (W e * Jp e + Jp e * W e)
    let cc : Site L → Site L → ℂ := fun x z => ((Bm * Ω)ᴴ * (sy (ntx x) (D.bF z) * Ω)).trace
    let ch : Site L → ℂ := fun k => ((Nn L)⁻¹ : ℂ) * ∑ x, conj (chi k x) * cc x 0
    0 < a →
    (∀ (p : Site L) (u : ℝ), p ≠ 0 → PU p u →
      (-Complex.I) • ctr (Fp fun e =>
        ∑ x, fker ℓ (u^8) p e x • (l1 (ntx x) + l2 (ntx x)) -
          (∑ x, fker ℓ (u^8) p e x * (cc x e.fst + cc x e.snd) / (a:ℂ) +
            (∑ q, (lam ℓ (u^8) q : ℂ) * ch (p + q)) / (a:ℂ) * ∑ x, fgt ℓ 0 e x * conj (chi p x)) • 1)
        = -((Nn L * a : ℝ):ℂ) • ∑ q, (lam ℓ (u^8) q : ℂ) • (sy (nt (p + q)) (bp D.bF q)ᴴ * Ω)) ∧
    (-Complex.I) • ctr (Fp fun e => ∑ x, fgt ℓ 0 e x • (l1 (ntx x) + l2 (ntx x)))
      = -((Nn L * a : ℝ):ℂ) • (Bmᴴ * (nt 0 - ((gib β (Hmu D L ε μ) (Pop D.bF * nt 0)) / (a:ℂ)) • 1
          + ((Nn L)⁻¹ : ℂ) • 1) * Ω)

/-! ## H.18, H.19 -/
/-- `v` has definite numbers `N_↑ = a`, `N_↓ = b` -/
def Cnts {L : ℕ} [NeZero L] (v : Vec (Fock L)) (a b : ℤ) : Prop := ∀ s, v s ≠ 0 → (cnt nup s : ℤ) = a ∧ (cnt ndn s : ℤ) = b
/-- Lemma H.18 (line 2551); constants after `m0, C1` -/
def H_18 (D : Local) (ε1 m0 C1 C cm : ℝ) : Prop :=
  0 < cm ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 →
    ∀ (ψ : Vec (Fock L)) (E : ℝ) (a b : ℤ), ‖ψ‖ = 1 → act (Hmu D L ε μ) ψ = (E:ℂ) • ψ → Cnts ψ a b →
      E - gs (Hmu D L ε μ) ≤ C1 → m0 ≤ (ev ψ (Pop D.bF)).re →
      ∃ ζ : ℤ → Vec (Fock L), ∀ r : ℤ, |(r:ℝ)| ≤ cm * Nn L → ‖ζ r‖ = 1 ∧ Cnts (ζ r) (a + r) (b + r) ∧
        0 ≤ (ev (ζ r) (Hmu D L ε μ)).re - gs (Hmu D L ε μ) ∧
        (ev (ζ r) (Hmu D L ε μ)).re - gs (Hmu D L ε μ) ≤ 2 * (E - gs (Hmu D L ε μ)) + C * (1 + (r:ℝ)^2) / Nn L ∧
        (IsMom L ψ → IsMom L (ζ r))
/-- number of occupied sites -/
def occ {L : ℕ} [NeZero L] (s : Spin L) : ℕ := (Finset.univ.filter fun x => s x = true).card
/-- Lemma H.18 "without failures", used in H.20 -/
def H_18_pure (m0 C1 C cm : ℝ) : Prop :=
  0 < cm ∧ ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ (ψ : Vec (Spin L)) (E : ℝ) (k0 : ℤ), ‖ψ‖ = 1 →
    act (HX L) ψ = (E:ℂ) • ψ → (∀ s, ψ s ≠ 0 → (occ s : ℤ) = k0) → E - EX L ≤ C1 → m0 ≤ (ev ψ (Pop (bS L))).re →
      ∃ ζ : ℤ → Vec (Spin L), ∀ r : ℤ, |(r:ℝ)| ≤ cm * Nn L → ‖ζ r‖ = 1 ∧ (∀ s, ζ r s ≠ 0 → (occ s : ℤ) = k0 + r) ∧
        (ev (ζ r) (HX L)).re - EX L ≤ 2 * (E - EX L) + C * (1 + (r:ℝ)^2) / Nn L

/-- (H46) at one parameter point -/
def H46 (D : Local) (C ε μ β : ℝ) (L : ℕ) [NeZero L] (ψ : Vec (Fock L)) (E : ℝ) (a : ℤ) : Prop :=
  ‖ψ‖ = 1 ∧ act (Hmu D L ε μ) ψ = (E:ℂ) • ψ ∧ Cnts ψ a a ∧ IsMom L ψ ∧
  |((a:ℝ) - Nn L) - (gib β (Hmu D L ε μ) (Qop L)).re| ≤ C ∧
  E - gs (Hmu D L ε μ) ≤ C * Nn L / β ∧ mOrd / 8 ≤ (ev ψ (Pop D.bF)).re
/-- Lemma H.19 (line 2573).  `Q(ψ) = a - N` for `N_↑ = N_↓ = a`. -/
def H_19 (D : Local) (C μs ε1 c Cβ : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) →
    ∀ μ, |μ| ≤ μs → ∃ ψ E a, H46 D C ε μ β L ψ E a

/-! ## H.20, H.21, H.22 -/
/-- Lemma H.20 (line 2582) -/
def H_20 (c2 C : ℝ) (L1 : ℕ) : Prop :=
  0 < c2 ∧ ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, |μ| ≤ 1 →
    -eX L 0 + μ * Nn L / 2 + c2 * μ^2 * Nn L - C ≤ -eX L μ

/-- "trial": the excess of the canonical minimum at `μ` -/
def TrialAt (D : Local) (C ε μ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  0 ≤ secMin L (Hmu D L ε μ) - gs (Hmu D L ε μ) ∧ secMin L (Hmu D L ε μ) - gs (Hmu D L ε μ) ≤ C / Nn L
/-- Theorem H.21 (line 2587).  READING: `ε3` and `L3` are chosen before `β` and `L`; in the text "Let `β` … There is `ε_3`"
puts `β` first. -/
def H_21 (D : Local) (Ctr μs ε3 c Cβ : ℝ) (L3 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ ε3 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L3 ≤ L → ∀ β, Allowed D.τ L β → BHigh c Cβ L β →
    ∃ μL, |μL| < μs ∧ TrialAt D Ctr ε μL L
/-- Corollary H.22(a) -/
def H_22a (D : Local) (C μs ε1 : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, |μ| ≤ μs → ∀ j,
    ∀ v : Vec (Fock L × Fock L), -(C * Nn L * (hN L)^2) * ‖v‖^2 ≤
      (ev v (two (Hmu D L ε μ) - ((2 * gs (Hmu D L ε μ) : ℝ):ℂ) • 1 - (hN L : ℂ) • Jj D.bF j)).re
/-- `Π(μ) = β⁻¹ log Tr e^{-βH_μ}` -/
def PiF (D : Local) (ε β : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) : ℝ := β⁻¹ * Real.log (pf β (Hmu D L ε μ))
/-- Corollary H.22(b); `𝗉' = ⟨Q⟩/N` -/
def H_22b (D : Local) (cq C v0 μs ε1 : ℝ) (L1 : ℕ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β → BLow L β →
    ∀ μ v, |μ| ≤ μs → |μ + v| ≤ μs → |v| ≤ v0 →
      let R := PiF D ε β L (μ + v) / Nn L - PiF D ε β L μ / Nn L - (gib β (Hmu D L ε μ) (Qop L)).re / Nn L * v
      cq * v^2 - C / Nn L ≤ R ∧ R ≤ C * v^2
end FH.HI
