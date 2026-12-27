/-
FH.A_Model: the electron Hamiltonian, Theorem 0.1 and Lemma A.1 of the working text.md, on finite Fock spaces.
Lines 5-32 (Part 0), 164-216 (A.1). Uses only FH.A_Fock (where the CAR are proved).
All operators are matrices on `Finset (P × I)`. Everything is parameterised by an embedding
`emb : I1 → I` of the eight modes of a plaquette, so the same formulas give the copies in two layers.
-/
import FH.A_Fock
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Bounds.Basic

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.A
open Matrix

/-- modes of a plaquette in one layer: site `j ∈ ℤ₄`, spin (`true` = up) -/
abbrev I1 := Fin 4 × Bool
/-- two layers -/
abbrev I2 := Fin 2 × I1

def rkI1 (i : I1) : ℕ := 2 * i.1.val + if i.2 then 0 else 1
def rkI2 (i : I2) : ℕ := 8 * i.1.val + rkI1 i.2
/-- modes ordered by plaquette first -/
def rkM {P I : Type} (rP : P → ℕ) (rI : I → ℕ) (m : P × I) : ℕ := 16 * rP m.1 + rI m.2

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- ambient data: the order and the layer -/
structure Lay (P I : Type) where
  rk : P × I → ℕ
  emb : I1 → I

variable (l : Lay P I)

def cc (x : P) (j : Fin 4) (s : Bool) : Op (P × I) := ann l.rk (x, l.emb (j, s))
def nn (x : P) (j : Fin 4) (s : Bool) : Op (P × I) := (cc l x j s)ᴴ * cc l x j s
/-- `N_{x,ς}` -/
def NN (x : P) (s : Bool) : Op (P × I) := ∑ j, nn l x j s
def Ntot (x : P) : Op (P × I) := NN l x true + NN l x false

/-- `h^raw_x`: perimeter hopping `-1`, `U = 2`. -/
def hraw (x : P) : Op (P × I) :=
  - ∑ j : Fin 4, ∑ s : Bool, ((cc l x j s)ᴴ * cc l x (j+1) s + (cc l x (j+1) s)ᴴ * cc l x j s)
  + (2:ℂ) • ∑ j : Fin 4, nn l x j true * nn l x j false

/-- `T_ij = 1/4 + (r/√8)(1_{j=i+2} - 1_{j=i})` -/
def TT (r : ℝ) (i j : Fin 4) : ℝ :=
  1/4 + r / Real.sqrt 8 * ((if j = i + 2 then 1 else 0) - (if j = i then 1 else 0))

/-- `W_e`, `e = {x,y}` (A1) -/
def WW (r : ℝ) (x y : P) : Op (P × I) :=
  - ∑ s : Bool, ∑ i : Fin 4, ∑ j : Fin 4,
      ((TT r i j : ℝ) : ℂ) • ((cc l x i s)ᴴ * cc l y j s + (cc l y j s)ᴴ * cc l x i s)

theorem TT_symm (r : ℝ) (i j : Fin 4) : TT r i j = TT r j i := by
  have h1 : ∀ i j : Fin 4, (j = i + 2) ↔ (i = j + 2) := by decide
  have h2 : (if j = i + 2 then (1:ℝ) else 0) = if i = j + 2 then 1 else 0 := if_congr (h1 i j) rfl rfl
  have h3 : (if j = i then (1:ℝ) else 0) = if i = j then 1 else 0 := if_congr eq_comm rfl rfl
  unfold TT; rw [h2, h3]

/-- "`T` is symmetric, so `W_e` does not depend on the order of `x, y`" (line 171). -/
theorem WW_symm (r : ℝ) (x y : P) : WW l r x y = WW l r y x := by
  unfold WW; rw [neg_inj]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [TT_symm, add_comm]

/-- the local pair operator `D_x` (line 20) -/
def DD (x : P) : Op (P × I) :=
  ∑ j : Fin 4, ((-1:ℂ) ^ j.val) • (cc l x j true * cc l x (j+1) false - cc l x j false * cc l x (j+1) true)

/-! ## The torus and Theorem 0.1 -/

section torus
variable (L : ℕ) [NeZero L]
abbrev Tor := ZMod L × ZMod L
def rTor (x : Tor L) : ℕ := x.1.val * L + x.2.val
/-- one layer on the torus -/
def lay1 : Lay (Tor L) I1 := ⟨rkM (rTor L) rkI1, id⟩
def step (b : Bool) (x : Tor L) : Tor L := if b then (x.1 + 1, x.2) else (x.1, x.2 + 1)
end torus

/-- `H^el_L(ε)` with parameter `r`. The `2N` links are `(x, direction)`; at `L = 2` this counts double links twice,
which is the reading "`2N` nearest-neighbour links". -/
def Hel (L : ℕ) [NeZero L] (r ε : ℝ) : Op (Tor L × I1) :=
  ∑ x, hraw (lay1 L) x + (ε : ℂ) • ∑ x, ∑ b : Bool, WW (lay1 L) r x (step L b x)

abbrev Vec (M : Type) := Finset M → ℂ

/-- number of electrons of spin `s` in a basis state (one layer) -/
def cnt (s : Bool) (S : Finset (P × I1)) : ℕ := (S.filter (fun m => m.2.2 = s)).card

/-- the sector with `u` up and `d` down electrons -/
def sector (P : Type) [Fintype P] [DecidableEq P] (u d : ℕ) : Submodule ℂ (Vec (P × I1)) where
  carrier := {v | ∀ S, v S ≠ 0 → cnt true S = u ∧ cnt false S = d}
  zero_mem' := fun S h => absurd rfl h
  add_mem' := fun {v w} hv hw S h => by
    by_cases h1 : v S = 0
    · exact hw S (by intro h2; apply h; simp [h1, h2])
    · exact hv S h1
  smul_mem' := fun c v hv S h => hv S (by intro h1; apply h; simp [h1])

/-- eigenvectors of `H` at `E` inside `V` -/
def eig {M : Type} [Fintype M] [DecidableEq M] (H : Op M) (V : Submodule ℂ (Vec M)) (E : ℝ) : Submodule ℂ (Vec M) where
  carrier := {v | v ∈ V ∧ H *ᵥ v = (E:ℂ) • v}
  zero_mem' := ⟨V.zero_mem, by simp⟩
  add_mem' := fun {v w} hv hw => ⟨V.add_mem hv.1 hw.1, by rw [mulVec_add, hv.2, hw.2, smul_add]⟩
  smul_mem' := fun c v hv => ⟨V.smul_mem c hv.1, by rw [mulVec_smul, hv.2, smul_comm]⟩

/-- `E` is the lowest eigenvalue of `H` in `V` -/
def Lowest {M : Type} [Fintype M] [DecidableEq M] (H : Op M) (V : Submodule ℂ (Vec M)) (E : ℝ) : Prop :=
  IsLeast {E : ℝ | ∃ v ∈ eig H V E, v ≠ 0} E

/-- orthonormal basis of a subspace -/
structure ONB {M : Type} [Fintype M] [DecidableEq M] (G : Submodule ℂ (Vec M)) (n : ℕ) (b : Fin n → Vec M) : Prop where
  ortho : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0
  span : Submodule.span ℂ (Set.range b) = G

/-- expectation in (projection onto the span of `b`)/dimension -/
def expect {M : Type} [Fintype M] [DecidableEq M] {n : ℕ} (b : Fin n → Vec M) (A : Op M) : ℂ :=
  (∑ i, star (b i) ⬝ᵥ (A *ᵥ b i)) / n

/-- `b` spans the WHOLE lowest eigenspace of `H^el_L(ε)` with exactly `3N/2` electrons of each spin. -/
def IsGround (L : ℕ) [NeZero L] (r ε : ℝ) (n : ℕ) (b : Fin n → Vec (Tor L × I1)) : Prop :=
  ∃ E, Lowest (Hel L r ε) (sector (Tor L) (3*L^2/2) (3*L^2/2)) E ∧
    ONB (eig (Hel L r ε) (sector (Tor L) (3*L^2/2) (3*L^2/2)) E) n b

/-! ## Lemma A.1: one and two plaquettes -/

/-- one plaquette -/
def lU : Lay Unit I1 := ⟨rkM (fun _ => 0) rkI1, id⟩
/-- two plaquettes -/
def l2 : Lay (Fin 2) I1 := ⟨rkM Fin.val rkI1, id⟩

/-- `n`-electron subspace of one plaquette -/
def nsec (n : ℕ) : Submodule ℂ (Vec (Unit × I1)) where
  carrier := {v | ∀ S, v S ≠ 0 → S.card = n}
  zero_mem' := fun S h => absurd rfl h
  add_mem' := fun {v w} hv hw S h => by
    by_cases h1 : v S = 0
    · exact hw S (by intro h2; apply h; simp [h1, h2])
    · exact hv S h1
  smul_mem' := fun c v hv S h => hv S (by intro h1; apply h; simp [h1])

/-- the local data of A.1: energies and real unit ground vectors with 2 and 4 electrons -/
structure Loc where
  E2 : ℝ
  E4 : ℝ
  φ : Bool → Finset (Unit × I1) → ℝ       -- `false ↦ |2⟩`, `true ↦ |4⟩`

/-- vector as a complex vector -/
def Loc.v (d : Loc) (a : Bool) : Vec (Unit × I1) := fun S => (d.φ a S : ℂ)
def Loc.μat (d : Loc) : ℝ := (d.E4 - d.E2) / 2

structure Loc.OK (d : Loc) : Prop where
  low2 : Lowest (hraw lU ()) (nsec 2) d.E2
  low4 : Lowest (hraw lU ()) (nsec 4) d.E4
  mem2 : d.v false ∈ eig (hraw lU ()) (nsec 2) d.E2
  mem4 : d.v true ∈ eig (hraw lU ()) (nsec 4) d.E4
  unit : ∀ a, ∑ S, d.φ a S ^ 2 = 1

/-- `h_x` of (A2) -/
def hh (l : Lay P I) (d : Loc) (x : P) : Op (P × I) :=
  hraw l x - (d.E2 : ℂ) • 1 - (d.μat : ℂ) • (Ntot l x - (2:ℂ) • 1)

/-- the part of a configuration at plaquette `x`, layer of `l` -/
def at' (l : Lay P I) (x : P) (S : Finset (P × I)) : Finset (Unit × I1) :=
  Finset.univ.filter (fun m => (x, l.emb m.2) ∈ S)

/-- `|ab⟩ = |a⟩ ⊗ |b⟩` on two plaquettes; no sign, because the modes of plaquette 0 come first. -/
def two (d : Loc) (a b : Bool) : Vec (Fin 2 × I1) := fun S => d.v a (at' l2 0 S) * d.v b (at' l2 1 S)

/-- `v_{a'b',ab} = -⟨a'b'|W (h₀+h₁)⁻¹ W|ab⟩` (A3). The inverse is encoded by a solution `z` of
`(h₀+h₁) z = W|ab⟩`; the value does not depend on the solution, since the kernel of `h₀+h₁` (both even)
is orthogonal to `W|a'b'⟩` (both odd). -/
def SecOrd (d : Loc) (r : ℝ) (a' b' a b : Bool) (v : ℝ) : Prop :=
  ∃ z : Vec (Fin 2 × I1), (hh l2 d 0 + hh l2 d 1) *ᵥ z = WW l2 r 0 1 *ᵥ two d a b ∧
    (v : ℂ) = - (star (WW l2 r 0 1 *ᵥ two d a' b') ⬝ᵥ z)

def IsV (d : Loc) (r V : ℝ) : Prop := ∃ v22 v44 v24 v42,
  SecOrd d r false false false false v22 ∧ SecOrd d r true true true true v44 ∧
  SecOrd d r false true false true v24 ∧ SecOrd d r true false true false v42 ∧ V = v22 + v44 - v24 - v42
/-- `J(r) = v_{42,24}` -/
def IsJ (d : Loc) (r J : ℝ) : Prop := SecOrd d r true false false true J

/-- `r` is the root `r_*` of §0.1: the zero of `V` in `(1/1200, 1/1000)`. -/
def IsRoot (r : ℝ) : Prop := 1/1200 < r ∧ r < 1/1000 ∧ ∃ d : Loc, d.OK ∧ IsV d r 0

/-- total spin raising operator of one plaquette -/
def Splus : Op (Unit × I1) := ∑ j, (cc lU () j true)ᴴ * cc lU () j false

/-- **Lemma A.1.** Deviation: "to the digits shown" in item 2 is encoded as an error below `10⁻¹²`. -/
def A_1 : Prop := ∃ d : Loc, d.OK ∧
  -- simplicity, stated before the Lemma ("Suppose the ground levels are simple") and proved in it
  (∀ v ∈ eig (hraw lU ()) (nsec 2) d.E2, ∃ c : ℂ, v = c • d.v false) ∧
  (∀ v ∈ eig (hraw lU ()) (nsec 4) d.E4, ∃ c : ℂ, v = c • d.v true) ∧
  -- 1
  (∀ v, hh lU d () *ᵥ v = 0 ↔ ∃ c c' : ℂ, v = c • d.v false + c' • d.v true) ∧
  (∀ a, Splus *ᵥ d.v a = 0 ∧ (NN lU () true - NN lU () false) *ᵥ d.v a = 0) ∧
  (∀ (E : ℝ) v, v ≠ 0 → hh lU d () *ᵥ v = (E:ℂ) • v → E = 0 ∨ 0.0180 < E) ∧
  -- 2
  (∃ ds : ℝ, (ds : ℂ) = star (d.v false) ⬝ᵥ (DD lU () *ᵥ d.v true) ∧ 2.71 < |ds| ∧ |(|ds| - 2.725820971188)| < 1e-12) ∧
  -- 3
  (∃ a b c : ℝ, ∀ r, IsV d r (a + b * r + c * r^2)) ∧ (∃ a b c : ℝ, ∀ r, IsJ d r (a + b * r + c * r^2)) ∧
  ∃ rs : ℝ, 1/1200 < rs ∧ rs < 1/1000 ∧ IsV d rs 0 ∧ (∀ r, 1/1200 < r → r < 1/1000 → IsV d r 0 → r = rs) ∧
    0.00090682904034 < rs ∧ rs < 0.00090682904041 ∧
  -- 4
  (∃ Js, IsJ d rs Js ∧ -2.0658118e-5 < Js ∧ Js < -2.0658117e-5) ∧
  -- 5
  (∃ v0 f : ℝ, |v0| < 0.0174 ∧ |f| < 0.0032 ∧
    ∀ a b : Bool, SecOrd d rs a b a b (v0 + f * ((if a then 1 else 0) + (if b then 1 else 0))))

/-- Item 4, second half: from the bounds on `J_*`, `a_* = 2|J_*| ∈ (4.13162, 4.13163)·10⁻⁵` and
`g = 0.0180/a_* ∈ (435.6, 435.7)`. -/
theorem A_1_item4 {Js : ℝ} (h1 : -2.0658118e-5 < Js) (h2 : Js < -2.0658117e-5) :
    4.13162e-5 < 2 * |Js| ∧ 2 * |Js| < 4.13163e-5 ∧ 435.6 < 0.0180 / (2 * |Js|) ∧ 0.0180 / (2 * |Js|) < 435.7 := by
  have : |Js| = -Js := abs_of_neg (by linarith)
  rw [this]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- **Theorem 0.1**, on the electron Hamiltonian. `liminf ≥ c` over even `L → ∞` is written
"for every `η > 0` the value is `≥ c - η` for all large even `L`". `ε_*` may depend on `r` only, and `r` is unique
by A.1. The first operator is `(ΣD)†(ΣD)`. The minimum over `y` is a "for all `y`", including all growing distances. -/
def Theorem_0_1 : Prop := ∀ r, IsRoot r → ∃ εs > 0, ∀ ε, 0 < ε → ε < εs →
  (∀ η > 0, ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L → ∀ n b, IsGround L r ε n b →
    0.21 - η ≤ (expect b ((∑ x, DD (lay1 L) x)ᴴ * ∑ x, DD (lay1 L) x)).re / ((L:ℝ)^2)^2) ∧
  (∀ η > 0, ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L → ∀ n b, IsGround L r ε n b →
    ∀ y : Tor L, 0.09 - η ≤ (expect b ((DD (lay1 L) 0)ᴴ * DD (lay1 L) y)).re)

/-! Sanity -/

theorem rkI1_inj : Function.Injective rkI1 := by decide
theorem rkI2_inj : Function.Injective rkI2 := by decide
theorem rkM_inj {P : Type} {rP : P → ℕ} (h : Function.Injective rP) : Function.Injective (rkM rP rkI1) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hxy
  have hb : ∀ i, rkI1 i < 16 := by decide
  unfold rkM at hxy; simp only at hxy
  have h1 := hb i; have h2 := hb j
  have h3 : rP x = rP y := by omega
  have h4 : rkI1 i = rkI1 j := by omega
  rw [h h3, rkI1_inj h4]
theorem rTor_inj (L : ℕ) [NeZero L] : Function.Injective (rTor L) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  unfold rTor at h; simp only at h
  have hb := ZMod.val_lt b; have hd := ZMod.val_lt d
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : a.val = c.val := by
    have := congrArg (· / L) h
    simp only [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hL,
      Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd, add_zero] at this
    exact this
  have h2 : b.val = d.val := by rw [h1] at h; omega
  rw [ZMod.val_injective L h1, ZMod.val_injective L h2]
/-- so the operators of the model satisfy the CAR (`FH.A.car_*`) -/
theorem lay1_inj (L : ℕ) [NeZero L] : Function.Injective (lay1 L).rk := rkM_inj (rTor_inj L)

/-- the number of `|0.21|`-type constants: `0.0305·2.71² > 0.21`, `0.0137·2.71² > 0.09` (used in I.16). -/
theorem margins : (0.21:ℝ) < 0.0305 * 2.71^2 ∧ (0.09:ℝ) < 0.0137 * 2.71^2 := by norm_num

#print axioms WW_symm
#print axioms lay1_inj
#print axioms A_1_item4
end FH.A
