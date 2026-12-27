/-
FH.G_Defs: setting of Part G of the working text.md. One-layer Hamiltonians as finite matrices, pressures, the pure model
(concrete), constants in the order of 0.8, slope windows I_D, comparison side d, anchor R, small and large sides, D_*,
(G7), L_1, Part H at an anchor, prefixes, exact trace, P_d, P_d^+. No axioms, no `sorry`. MODEL marks a choice.
-/
import FH.G_Torus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.LiminfLimsup
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
noncomputable section
namespace FHG
open FH

/-! ## One layer (G.0, H.3) -/

/-- even torus `a × b` (`per`), or open rectangle -/
structure Shape where
  a : ℕ
  b : ℕ
  per : Bool
def tor (L : ℕ) : Shape := ⟨L, L, true⟩
abbrev Shape.V (s : Shape) := Fin s.a × Fin s.b
def Shape.N (s : Shape) : ℝ := (s.a : ℝ) * s.b
/-- shapes of Lemma G.1: even tori with sides at least 4, open rectangles -/
def Shape.Ok (s : Shape) : Prop := if s.per then Even s.a ∧ Even s.b ∧ 4 ≤ s.a ∧ 4 ≤ s.b else 1 ≤ s.a ∧ 1 ≤ s.b

/-- One layer in exchange units: real symmetric matrices in the site basis (Lemma A.5(5)). `H` is `A + ∑h_ι` at slope zero, `Q`
the symmetric charge, `S = N_↑ - N_↓`, `b x` the pair operator, `pi x` the projection on failure, `A` the on-site part. -/
structure Layer (s : Shape) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  A : Matrix ι ι ℝ
  H : Matrix ι ι ℝ
  Q : Matrix ι ι ℝ
  S : Matrix ι ι ℝ
  b : s.V → Matrix ι ι ℝ
  pi : s.V → Matrix ι ι ℝ
attribute [instance] Layer.fin Layer.dec

section Mat
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- `ψ·Aψ` -/
def qf (A : Matrix ι ι ℝ) (ψ : ι → ℝ) : ℝ := ψ ⬝ᵥ (A *ᵥ ψ)
/-- `min A` -/
def minE (A : Matrix ι ι ℝ) : ℝ := sInf {r | ∃ ψ : ι → ℝ, ψ ⬝ᵥ ψ = 1 ∧ r = qf A ψ}
/-- `Tr e^{-βA}` -/
def trE (β : ℝ) (A : Matrix ι ι ℝ) : ℝ := (NormedSpace.exp ℝ (-β • A)).trace
/-- Gibbs mean of `X` -/
def gib (β : ℝ) (A X : Matrix ι ι ℝ) : ℝ := (NormedSpace.exp ℝ (-β • A) * X).trace / trE β A
/-- `E` is a symmetric projection commuting with `B` on whose range the form of `B` is in `Ioc/Ici` as `p` says. A spectral
projection of `B` satisfies this, and a bound for all such `E` is the bound for the spectral projection. -/
def Proj (B E : Matrix ι ι ℝ) (p : ℝ → Prop) : Prop :=
  Eᵀ = E ∧ E * E = E ∧ E * B = B * E ∧ ∀ ψ, E *ᵥ ψ = ψ → ψ ⬝ᵥ ψ = 1 → p (qf B ψ)
end Mat

namespace Layer
variable {s : Shape} (l : Layer s)
/-- `H_{μ,u,g}` (G1) -/
def K (μ u g : ℝ) : Matrix l.ι l.ι ℝ := l.H - μ • l.Q - u • l.S - g • ∑ x, (l.b x + (l.b x)ᵀ)
/-- `p_{L,β}(μ,u,g)` (G1) -/
def pr (β μ u g : ℝ) : ℝ := Real.log (trE β (l.K μ u g)) / (β * s.N)
/-- `p_{L,∞}` -/
def pr0 (μ u g : ℝ) : ℝ := -minE (l.K μ u g) / s.N
/-- `B = N^{-1}∑b_x`, `P = B†B` -/
def B : Matrix l.ι l.ι ℝ := s.N⁻¹ • ∑ x, l.b x
def P : Matrix l.ι l.ι ℝ := l.Bᵀ * l.B
end Layer

/-- sum of reciprocal sides -/
def Shape.inv (s : Shape) : ℝ := (s.a : ℝ)⁻¹ + (s.b : ℝ)⁻¹

/-! ## The pure model (G.2), concrete -/

section Pure
variable (s : Shape)
/-- neighbour of `x` in direction 1 or 2; `none` if it leaves an open rectangle -/
def Shape.nb (x : s.V) (hor : Bool) : Option s.V :=
  if hor then
    if h : x.1.1 + 1 < s.a then some (⟨x.1.1 + 1, h⟩, x.2)
    else if s.per then some (⟨0, by have := x.1.2; omega⟩, x.2) else none
  else
    if h : x.2.1 + 1 < s.b then some (x.1, ⟨x.2.1 + 1, h⟩)
    else if s.per then some (x.1, ⟨0, by have := x.2.2; omega⟩) else none
/-- lowering matrix at `x` on `(ℂ²)^{⊗B}`, basis `V → Bool`, `true` = one pair -/
def lowr (x : s.V) : Matrix (s.V → Bool) (s.V → Bool) ℝ :=
  fun i j => if j x = true ∧ i = Function.update j x false then 1 else 0
def edgeSum {α : Type} [AddCommMonoid α] (f : s.V → s.V → α) (hor : Bool) : α :=
  ∑ x, match s.nb x hor with | some y => f x y | none => 0
/-- `H_B^X`, and `n_x = b_x†b_x`, no failures, no spin -/
def pureL : Layer s where
  ι := s.V → Bool
  A := 0
  H := -(1 / 2 : ℝ) • ∑ hor : Bool, edgeSum s (fun x y => (lowr s x)ᵀ * lowr s y + (lowr s y)ᵀ * lowr s x) hor
  Q := ∑ x, (lowr s x)ᵀ * lowr s x
  S := 0
  b := lowr s
  pi := fun _ => 0
end Pure

/-! ## Constants in the order of 0.8 -/

/-- Items 2, 3 of 0.8: `X` (with the exponents, `h₀, C₀, 𝖡, K, d, c_gap, C₁, C₂, C_adm`), the anchor fraction, `ϱ, ν_t, M, M₀`,
the ratio of period and side. `κ_s, δ_μ, A` are functions of them. -/
structure Fix3 where
  X : Fixd
  θ : ℝ
  rh : ℝ
  νt : ℝ
  M : ℝ
  M₀ : ℝ
  Cp : ℝ
namespace Fix3
variable (F : Fix3)
def γ : ℝ := F.X.P₀.γ
def σ : ℝ := F.X.P₀.σ
def ξ : ℝ := F.X.P₀.ξ₁
def κs : ℝ := F.σ / 20
def δμ : ℝ := F.γ / 2
def A : ℝ := 5 / F.γ
/-- `γ' = (1-20σ)/2` -/
def γ' : ℝ := (1 - 20 * F.σ) / 2
structure Ok : Prop where
  x : FixOk F.X
  θ : 0 < F.θ ∧ F.θ ≤ 1 / 8
  /-- (G2) -/
  g2 : 4 * F.κs / F.ξ < F.γ
  s : 0 < F.νt ∧ 1 < F.rh ∧ F.rh ^ F.νt < Real.sqrt 2 ∧ 4 < F.M * F.νt ∧ 1 < F.M₀ * F.νt ∧ F.M₀ ≤ F.M
  cp : 1 ≤ F.Cp
end Fix3

/-- Items 4, 5 without `L₁`. (`κ, c₀` of Part C are not read by any statement of Part G.) -/
structure Par where
  Df : ℝ
  Λ : ℝ
  r₀ : ℝ
  ε₀ : ℝ
  R₀ : ℝ
  ε : ℝ
/-- largeness conditions of items 4, 5: thresholds that may depend on items 1–3 only (`Rmin` on the constants chosen before `R₀`) -/
structure Thr where
  Df0 : ℝ
  Rmin : ℝ → ℝ → ℝ → ℝ → ℝ
  em : ℝ
  pos : 0 < em
/-- 0.5 **without** the bound that contains `L₁` -/
structure Par.Ok (F : Fix3) (t : Thr) (q : Par) : Prop where
  Df : t.Df0 ≤ q.Df ∧ 1 ≤ q.Df
  Λ : q.Df ^ 4 ≤ q.Λ
  r : Real.exp (2 * q.Λ ^ 2) ≤ q.r₀
  e0 : 0 < q.ε₀ ∧ q.ε₀ ≤ Real.exp (-(4 * q.Λ ^ 2)) ∧ q.ε₀ * q.Df ≤ 1
  R : q.r₀ ≤ q.R₀ ∧ t.Rmin q.Df q.Λ q.r₀ q.ε₀ ≤ q.R₀
  e : 0 < q.ε ∧ q.ε ≤ q.ε₀ ^ (4 * F.A) ∧ q.ε ≤ Real.exp (-q.R₀) ∧ q.ε ≤ t.em

/-- Item 1 with the families it fixes. MODEL: the rotated Hamiltonian of Part A, the exact doubled trace at real fields and
the prefix of Part C are data; what is used of them is listed as named assumptions, never hidden here. -/
structure Model where
  τ : ℝ
  /-- on-site gap, `A ≥ (g₀/t)∑π_x` -/
  g0 : ℝ
  /-- `μ_*` of Part H -/
  μs : ℝ
  /-- `c_μ` of (J1). The text does not say on what it depends; here it is in item 1 (see report). -/
  cμ : ℝ
  lay : (ε : ℝ) → (s : Shape) → Layer s
  /-- `Z_d(y,g)` on the torus of side `d`, period `J`, at slope `μ`, centre `ν`, centring included -/
  Zex : (ε μ ν : ℝ) → (d J : ℕ) → Fld → ℝ → ℝ
  /-- `Φ^{[j],y,g}` at slope `μ`, with the centre `ν = 2m` for the fixed subgradient `m = mOf` below (R3) -/
  pref : Fix3 → Par → ℝ → ℕ → Fld → ℝ → MPot
structure Model.Ok (M : Model) : Prop where
  pos : 0 < M.τ ∧ 0 < M.g0 ∧ 0 < M.μs ∧ M.μs ≤ 1 ∧ 0 < M.cμ
  dim : ∀ ε s, 0 < Fintype.card (M.lay ε s).ι
  gap : ∀ ε s ψ, 0 < ε → M.g0 / ε ^ 2 * ∑ x, qf ((M.lay ε s).pi x) ψ ≤ qf (M.lay ε s).A ψ

section Setting
variable (M : Model) (F : Fix3) (q : Par)

/-- `p_∞(μ)`: limit over even tori (exists by G.1) -/
def pinf (ε μ : ℝ) : ℝ := limUnder atTop fun k : ℕ => (M.lay ε (tor (2 * k))).pr0 μ 0 0
/-- `m ∈ ∂p_∞(μ)`, tested on `|μ'| ≤ 1`, where G.1 gives the limit; `p_∞` is convex, so this is the subdifferential -/
def IsSub (ε μ m : ℝ) : Prop := ∀ μ', |μ'| ≤ 1 → pinf M ε μ + m * (μ' - μ) ≤ pinf M ε μ'
open Classical in
/-- R3: "with a fixed `m ∈ ∂p_∞(μ)`" (G.0, l. 2646): ONE subgradient for each `(ε, μ)`. It depends on `M.lay` only. The prefix `M.pref F q μ` is the one built with `ν = 2 mOf M q.ε μ` -/
def mOf (ε μ : ℝ) : ℝ := if h : ∃ m, IsSub M ε μ m then h.choose else 0
theorem mOf_sub {ε μ : ℝ} (h : ∃ m, IsSub M ε μ m) : IsSub M ε μ (mOf M ε μ) := by unfold mOf; rw [dif_pos h]; exact h.choose_spec
/-- R3: `m` is THE fixed subgradient at `(ε, μ)`. All fields that speak of the prefix and of `ν = 2m` have this hypothesis, so both belong to the same `m` -/
def Sub (ε μ m : ℝ) : Prop := IsSub M ε μ m ∧ m = mOf M ε μ
theorem Sub.of {ε μ : ℝ} (h : ∃ m, IsSub M ε μ m) : Sub M ε μ (mOf M ε μ) := ⟨mOf_sub M h, rfl⟩
/-- `I_D` of G.3 = (J1); `μ_act = c_μ ε₀` -/
def InI (D μ : ℝ) : Prop := |μ| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * D ^ (-F.δμ)

/-- the parameters of all kernels at a slope: `ν = 2m`, `p = 2τ p_∞(μ)` -/
def prm (μ m : ℝ) : Params :=
  { F.X.P₀ with μ := μ, ν := 2 * m, p := 2 * F.X.P₀.τ * pinf M q.ε μ, ε₀ := q.ε₀ }
/-- radius of stage `j`, and `J(D)` -/
def Rj (j : ℕ) : ℝ := q.R₀ * F.rh ^ j
def Jd (D : ℝ) : ℕ := sInf {j | Real.log (2 + D) ^ F.M < Rj F q j}
/-- upper scale of the flags at the top, `R_{J-1}`. MODEL: at `J = 0` no flag is allowed (the text has no convention, see report) -/
def topR (D : ℝ) : ℝ := if Jd F q D = 0 then 0 else Rj F q (Jd F q D - 1)
/-- `w_d` (G2) -/
def wd (d : ℝ) : ℝ := Real.exp (-(d ^ F.κs))
/-- reference potential at side `s` -/
def Pref (μ s : ℝ) : MPot := M.pref F q μ (Jd F q s) Fld.zero 0

/-- F, P, Lemma F.1 and the prefix at one side. MODEL: Theorem C.11 enters as (A1), periods and symmetries of the prefix. -/
structure LocAt (rk : RankRule) (μ m s : ℝ) : Prop where
  asF : AssertF rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s
  asP : AssertP rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s
  low : LowerAt (prm M F q μ m) (Pref M F q μ s) F.X.Cadm s
  c11 : PotOkM q.ε₀ (Pref M F q μ s)
/-- at all sides in `[3D_f/2, S]` -/
def Loc (rk : RankRule) (μ m S : ℝ) : Prop := ∀ s, 3 / 2 * q.Df ≤ s → s ≤ S → LocAt M F q rk μ m s
/-- Theorem D.4 at all sides `≥ s₀`, for every potential with (A1) -/
def D4 (s₀ μ m : ℝ) : Prop := ∀ Φ, PotOkM q.ε₀ Φ → ∀ s, s₀ ≤ s → TermAt (prm M F q μ m) Φ F.X.C4 s

/-! ## Comparison side, anchor, small and large sides, (G7) -/

/-- `D_* = max(ε₀^{-A}, 4L₁/θ)` -/
def Dst (L₁ : ℝ) : ℝ := max (q.ε₀ ^ (-F.A)) (4 * L₁ / F.θ)
/-- (G7) -/
def G7 (L₁ : ℝ) : Prop := q.ε ≤ Dst F q L₁ ^ (-4 : ℝ)
/-- anchor for `d`: even `R ∈ [θd/2, θd]`, `β_R ∈ [R²,2R²]`, `β_R/τ` a multiple of `2R` (allowed by G.10) -/
structure Anchor (d : ℕ) (R : ℕ) (β : ℝ) : Prop where
  ev : Even R
  lo : F.θ * d / 2 ≤ R
  hi : (R : ℝ) ≤ F.θ * d
  β1 : (R : ℝ) ^ 2 ≤ β ∧ β ≤ 2 * (R : ℝ) ^ 2
  β2 : ∃ k : ℕ, β / M.τ = 2 * R * k
/-- `[ε]` of (G8) -/
def brk (L₁ : ℝ) (d : ℕ) : ℝ := if (d : ℝ) ≤ Dst F q L₁ then q.ε else 0

/-! ## Part H at an anchor: what Part G uses -/

/-- (H46) for a layer at `(μ,β)`: joint eigenvector of `H_μ, Q, S`, `S = 0` if `spin`. MODEL: translations are not recorded (not used in G). -/
def H46 {s : Shape} (l : Layer s) (μ β C mo : ℝ) (spin : Bool) : Prop :=
  ∃ (ψ : l.ι → ℝ) (E k : ℝ), ψ ⬝ᵥ ψ = 1 ∧ l.K μ 0 0 *ᵥ ψ = E • ψ ∧ l.Q *ᵥ ψ = k • ψ ∧
    (if spin then l.S *ᵥ ψ = 0 else True) ∧ |k - gib β (l.K μ 0 0) l.Q| ≤ C ∧
    E - minE (l.K μ 0 0) ≤ C * s.N / β ∧ mo / 8 ≤ qf l.P ψ
/-- (H48) for one pair of slopes -/
def H48 {s : Shape} (l : Layer s) (β μ v c C : ℝ) : Prop :=
  c * v ^ 2 - C / s.N ≤ l.pr β (μ + v) 0 0 - l.pr β μ 0 0 - deriv (fun x => l.pr β x 0 0) μ * v ∧
  l.pr β (μ + v) 0 0 - l.pr β μ 0 0 - deriv (fun x => l.pr β x 0 0) μ * v ≤ C * v ^ 2
/-- (Z1), `u_* = g₀/(128 t)`. MODEL: `2(1+o(1))` is read as `3` ("at most `3e^{-βu_*}`", proof of H.19) -/
def Z1 {s : Shape} (l : Layer s) (β μ us : ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → ∀ E, Proj (l.S * l.S) E (fun x => (k : ℝ) ^ 2 ≤ x) →
  gib β (l.K μ 0 0) E ≤ 3 * Real.exp (-(β * us * k))

/-- microscopic constants of Part H -/
structure HC where
  c : ℝ
  C : ℝ
  v0 : ℝ
  mo : ℝ
  pos : 0 < c ∧ 0 < C ∧ 0 < v0 ∧ 0 < mo
/-- Theorem H.14, Lemma H.19 and Corollary H.22(b) at `R` for all slopes in `I_R` -/
structure PartH (h : HC) (R : ℕ) (β : ℝ) : Prop where
  z1 : ∀ μ, InI M F q R μ → Z1 (M.lay q.ε (tor R)) β μ (M.g0 / (128 * q.ε ^ 2))
  h46 : ∀ μ, InI M F q R μ → H46 (M.lay q.ε (tor R)) μ β h.C h.mo true
  h48 : ∀ μ v, InI M F q R μ → InI M F q R (μ + v) → |v| ≤ h.v0 → H48 (M.lay q.ε (tor R)) β μ v h.c h.C

/-! ## Traces -/

/-- `P_d(b,v,g,s) = V^{-1} log Z_d` -/
def Pd (μ m : ℝ) (d J : ℕ) (y : Fld) (g : ℝ) : ℝ := Real.log (M.Zex q.ε μ (2 * m) d J y g) / tvol d J
/-- `Z_d^+(b,v)`: no pins, `Φ^{[J(d)]}` -/
def Zp (μ m : ℝ) (d J : ℕ) (z : Fin 3 → ℝ) : ℝ≥0∞ := Zper (prm M F q μ m) 0 (Fld.of z) (Pref M F q μ d) d J
def Pp (μ m : ℝ) (d J : ℕ) (z : Fin 3 → ℝ) : ℝ := Real.log (Zp M F q μ m d J z).toReal / tvol d J
/-- `Z^Φ_per(y)` at rate `g` with the actual prefix `Φ^{[J(d)],y,g}` -/
def ZPhi (μ m : ℝ) (d J : ℕ) (y : Fld) (g : ℝ) : ℝ≥0∞ :=
  Zper (prm M F q μ m) g y (M.pref F q μ (Jd F q d) y g) d J
/-- a torus of G.0, G.9: even side, even integer period in `[d, C_p d]` -/
def TorOk (d J : ℕ) : Prop := Even d ∧ Even J ∧ d ≤ J ∧ (J : ℝ) ≤ F.Cp * d

/-- NAMED: the exact doubled trace at `b = s = 0` is the square of a one-layer trace (G.0, proof of (G9)):
slope `μ + v/τ`, pin rate `g`, `β = τJ`, centring `e^{-vνV}`. -/
def ExactLink : Prop := ∀ ε μ ν d J v g, 0 < ε → Even d → 4 ≤ d → 1 ≤ J →
  M.Zex ε μ ν d J { v := v } g = Real.exp (-(v * ν * tvol d J)) *
    trE (M.τ * J) ((M.lay ε (tor d)).K (μ + v / M.τ) 0 g) ^ 2
end Setting

/-- Euclidean square of a field `(b,v)` -/
def sq3 (z : Fin 3 → ℝ) : ℝ := n3 z ^ 2

end FHG
