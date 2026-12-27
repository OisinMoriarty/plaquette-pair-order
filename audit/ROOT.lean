/-
ROOT: the statement of the fixed-hopping theorem. Statement only, no proof.
Private. Lean 4.24, Mathlib (local build).

Everything below is defined from scratch on the finite electronic Fock space, so that the statement
can be read without trusting any other file.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Complex.BigOperators

open scoped BigOperators
open Matrix

noncomputable section
namespace FixedHopping

/-! ## 1. Fermions on a finite set of modes -/

section Fock
variable {M : Type} [Fintype M] [DecidableEq M]

/-- Fock space: complex amplitudes on the finite sets of occupied modes. -/
abbrev Fock (M : Type) [Fintype M] [DecidableEq M] := EuclideanSpace ℂ (Finset M)

/-- Operators, as matrices in the occupation basis. -/
abbrev Op (M : Type) [Fintype M] [DecidableEq M] := Matrix (Finset M) (Finset M) ℂ

/-- Annihilation of mode `i`. The sign is the parity of the occupied modes before `i`
in the order given by `idx`. -/
def ann (idx : M → ℕ) (i : M) : Op M := fun A B =>
  if i ∈ B ∧ A = B.erase i then (-1 : ℂ) ^ (B.filter fun j => idx j < idx i).card else 0

/-- Creation is the adjoint of annihilation. -/
def cre (idx : M → ℕ) (i : M) : Op M := (ann idx i)ᴴ

/-- Number operator of a mode. -/
def num (idx : M → ℕ) (i : M) : Op M := cre idx i * ann idx i

/-- `⟨ψ, A φ⟩`. -/
def sand (ψ : Fock M) (A : Op M) (φ : Fock M) : ℂ := inner ℂ ψ (Matrix.toEuclideanLin A φ)

/-- Lowest energy of `H` among unit vectors of the subspace `S`. -/
def floor (H : Op M) (S : Submodule ℂ (Fock M)) : ℝ :=
  sInf {x | ∃ ψ ∈ S, ‖ψ‖ = 1 ∧ x = (sand ψ H ψ).re}

/-- The whole lowest eigenspace of `H` in `S`. -/
def groundSpace (H : Op M) (S : Submodule ℂ (Fock M)) : Submodule ℂ (Fock M) :=
  S ⊓ LinearMap.ker (Matrix.toEuclideanLin H - ((floor H S : ℝ) : ℂ) • LinearMap.id)

/-- Expectation in the normalised projection onto a subspace `G`:
trace of `A` over an orthonormal basis of `G`, divided by its dimension. -/
def meanOn (G : Submodule ℂ (Fock M)) (A : Op M) : ℂ :=
  (∑ i, sand ((stdOrthonormalBasis ℂ G i : G) : Fock M) A (stdOrthonormalBasis ℂ G i : G))
    / (Module.finrank ℂ G : ℂ)

/-- Vectors supported on configurations satisfying `p`. -/
def supportedOn (p : Finset M → Prop) : Submodule ℂ (Fock M) where
  carrier := {ψ | ∀ A, ¬ p A → ψ A = 0}
  add_mem' := by
    intro a b ha hb A hA
    simp [ha A hA, hb A hA]
  zero_mem' := by intro A _; simp
  smul_mem' := by
    intro c a ha A hA
    simp [ha A hA]

end Fock

/-! ## 2. The array of four-site plaquettes -/

/-- A mode: a plaquette label in `P`, one of its four sites in cyclic order, a spin
(`true` is up). -/
abbrev Mode (P : Type) := P × ZMod 4 × Bool

section Model
variable {P : Type} [Fintype P] [DecidableEq P] (idx : Mode P → ℕ)

/-- One plaquette: hopping `-1` on the perimeter and repulsion `2`. -/
def plaquette (x : P) : Op (Mode P) :=
  - (∑ j : ZMod 4, ∑ s : Bool,
        (cre idx (x, j, s) * ann idx (x, j + 1, s) + cre idx (x, j + 1, s) * ann idx (x, j, s)))
  + (2 : ℂ) • ∑ j : ZMod 4, num idx (x, j, true) * num idx (x, j, false)

/-- The real link matrix `T = 1/4 + (r/√8)(1_{j=i+2} - 1_{j=i})`. -/
def link (r : ℝ) (i j : ZMod 4) : ℝ :=
  1 / 4 + r / Real.sqrt 8 * ((if j = i + 2 then 1 else 0) - (if j = i then 1 else 0))

/-- Hopping `-(T + adjoint)` between plaquettes `x` and `y`, both spins. -/
def linkHop (r : ℝ) (x y : P) : Op (Mode P) :=
  - ∑ i : ZMod 4, ∑ j : ZMod 4, ∑ s : Bool,
      ((link r i j : ℝ) : ℂ) • (cre idx (x, i, s) * ann idx (y, j, s)
                                + cre idx (y, j, s) * ann idx (x, i, s))

/-- The alternating pair operator of one plaquette. -/
def pairOp (x : P) : Op (Mode P) :=
  ∑ j : Fin 4, ((-1 : ℂ) ^ (j : ℕ)) •
    (ann idx (x, ((j : ℕ) : ZMod 4), true) * ann idx (x, ((j : ℕ) : ZMod 4) + 1, false)
     - ann idx (x, ((j : ℕ) : ZMod 4), false) * ann idx (x, ((j : ℕ) : ZMod 4) + 1, true))

end Model

/-! ## 3. Two plaquettes: the condition fixing the link -/

/-- Order of the sixteen modes of two plaquettes. -/
def idx2 (m : Mode (Fin 2)) : ℕ :=
  (m.1.val * 4 + m.2.1.val) * 2 + (if m.2.2 then 0 else 1)

/-- Two plaquettes without the link. -/
def pairH0 : Op (Mode (Fin 2)) := plaquette idx2 0 + plaquette idx2 1

/-- `n` electrons on the first plaquette and `m` on the second. -/
def charge2 (n m : ℕ) : Submodule ℂ (Fock (Mode (Fin 2))) :=
  supportedOn fun A => (A.filter fun q => q.1 = 0).card = n ∧ (A.filter fun q => q.1 = 1).card = m

/-- Second-order energy in the link of the state with `n` and `m` electrons:
the minimum over one-electron-transferred vectors `φ` of `⟨φ,(H₀-E)φ⟩ + 2 Re⟨φ,Wψ⟩`,
which is `-⟨Wψ,(H₀-E)⁻¹Wψ⟩`. -/
def secondOrder (r : ℝ) (n m : ℕ) : ℝ :=
  sInf {x | ∃ ψ ∈ groundSpace pairH0 (charge2 n m), ‖ψ‖ = 1 ∧
      ∃ φ ∈ charge2 (n + 1) (m - 1) ⊔ charge2 (n - 1) (m + 1),
        x = (sand φ pairH0 φ).re - floor pairH0 (charge2 n m) * ‖φ‖ ^ 2
              + 2 * (sand φ (linkHop idx2 r 0 1) ψ).re}

/-- The second-order density coupling `V = h₂₂ + h₄₄ - h₂₄ - h₄₂`. -/
def densityCoupling (r : ℝ) : ℝ :=
  secondOrder r 2 2 + secondOrder r 4 4 - secondOrder r 2 4 - secondOrder r 4 2

/-- The certified root: in the bracket, with vanishing second-order density coupling. -/
def IsRoot (r : ℝ) : Prop := 1 / 1200 < r ∧ r < 1 / 1000 ∧ densityCoupling r = 0

/-! ## 4. The periodic array -/

section Torus
variable (L : ℕ) [NeZero L]

/-- Plaquettes of the `L × L` torus. -/
abbrev Torus := ZMod L × ZMod L

def idxT (m : Mode (Torus L)) : ℕ :=
  ((m.1.1.val * L + m.1.2.val) * 4 + m.2.1.val) * 2 + (if m.2.2 then 0 else 1)

/-- The full Hamiltonian: plaquettes plus `ε` times the hopping on every nearest-neighbour link. -/
def hamiltonian (r ε : ℝ) : Op (Mode (Torus L)) :=
  ∑ x : Torus L, plaquette (idxT L) x
  + (ε : ℂ) • ∑ x : Torus L, (linkHop (idxT L) r x (x.1 + 1, x.2) + linkHop (idxT L) r x (x.1, x.2 + 1))

/-- Exactly `3N/2` electrons of each spin, `N = L²`. -/
def filling : Submodule ℂ (Fock (Mode (Torus L))) :=
  supportedOn fun A => ∀ s : Bool, 2 * (A.filter fun q => q.2.2 = s).card = 3 * L ^ 2

/-- Expectation in the normalised projection onto the whole canonical ground space. -/
def rho (r ε : ℝ) (A : Op (Mode (Torus L))) : ℂ :=
  meanOn (groundSpace (hamiltonian L r ε) (filling L)) A

/-- `Re ρ(D_x† D_y)`. -/
def pairCorr (r ε : ℝ) (x y : Torus L) : ℝ :=
  (rho L r ε ((pairOp (idxT L) x)ᴴ * pairOp (idxT L) y)).re

/-- Normalised pair intensity `N⁻² ρ(|Σ D_x|²)`, with `N² = L⁴`. -/
def pairIntensity (r ε : ℝ) : ℝ :=
  (rho L r ε ((∑ x, pairOp (idxT L) x)ᴴ * ∑ x, pairOp (idxT L) x)).re / (L : ℝ) ^ 4

end Torus

/-! ## 5. The theorem -/

/-- The liminf over even sides is at least `a`. The side is `2(k+1)`. Written out, so that no
convention for unbounded sequences enters. -/
def LiminfEvenGE (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ c < a, ∃ K, ∀ k ≥ K, c ≤ f k

/-- For one link matrix and one hopping: order on the whole array, and at every displacement.
The hopping is fixed before the size grows. -/
def PairOrder (r ε : ℝ) : Prop :=
  LiminfEvenGE (fun k => pairIntensity (2 * (k + 1)) r ε) (21 / 100) ∧
  ∀ c < (9 / 100 : ℝ), ∃ K, ∀ k ≥ K, ∀ y : Torus (2 * (k + 1)),
    c ≤ pairCorr (2 * (k + 1)) r ε 0 y

/-- **ROOT.** The root exists, and at every root in the bracket there is a threshold below which
every fixed positive hopping gives pair order. -/
def ROOT : Prop :=
  (∃ r, IsRoot r) ∧
  ∀ r, IsRoot r → ∃ εstar : ℝ, 0 < εstar ∧ ∀ ε, 0 < ε → ε < εstar → PairOrder r ε

/-- The original target: a strictly positive liminf of the normalised pair intensity. -/
def TARGET : Prop :=
  ∀ r, IsRoot r → ∃ εstar : ℝ, 0 < εstar ∧ ∀ ε, 0 < ε → ε < εstar →
    ∃ a > 0, LiminfEvenGE (fun k => pairIntensity (2 * (k + 1)) r ε) a

theorem target_of_root (h : ROOT) : TARGET := by
  intro r hr
  obtain ⟨e, he, H⟩ := h.2 r hr
  exact ⟨e, he, fun ε h0 h1 => ⟨21 / 100, by norm_num, (H ε h0 h1).1⟩⟩

end FixedHopping
