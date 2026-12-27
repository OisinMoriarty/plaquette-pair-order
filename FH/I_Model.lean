/-
FH.I_Model: the concrete finite-torus operators of Parts 0, A, H, I of the working text.md (0.1, A.1-A.4, H.0, I.0).
Everything is an explicit matrix.  Modelling choices are marked MODEL.
-/
import FH.I_Spec
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

open Matrix
open scoped ComplexConjugate Kronecker

noncomputable section
namespace FH.HI

/-! ## Torus and momenta -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- the unit vectors `e_1`, `e_2`; `j = false, true` stands for `j = 1, 2` -/
def e1 (L : ℕ) (j : Bool) : Site L := if j then (0, 1) else (1, 0)

/-- `N = L²` -/
def Nn (L : ℕ) : ℝ := (L:ℝ)^2
/-- `h_N = N^{-3/4}` -/
def hN (L : ℕ) : ℝ := (Nn L) ^ (-(3/4) : ℝ)

/-- representative in `(-L/2, L/2]` -/
def rep (L : ℕ) (k : ZMod L) : ℤ := if 2 * k.val ≤ L then (k.val : ℤ) else (k.val : ℤ) - L
/-- momentum coordinate in `(-π, π]`; the grid `(2π/L)ℤ²` is indexed by `Site L` -/
def mom (L : ℕ) (k : ZMod L) : ℝ := 2 * Real.pi * (rep L k : ℝ) / L
def co {L : ℕ} (k : Site L) (j : Bool) : ZMod L := if j then k.2 else k.1
def pj {L : ℕ} (k : Site L) (j : Bool) : ℝ := mom L (co k j)
/-- `|p|_∞` -/
def pinf {L : ℕ} (k : Site L) : ℝ := max |pj k false| |pj k true|
/-- periodic maximum norm of a displacement -/
def dinf {L : ℕ} (y : Site L) : ℕ := max (rep L y.1).natAbs (rep L y.2).natAbs
/-- `p·x`, defined modulo `2π` -/
def pdot {L : ℕ} (k x : Site L) : ℝ := pj k false * (x.1.val : ℝ) + pj k true * (x.2.val : ℝ)
/-- `e^{i p·x}` -/
def chi {L : ℕ} (k x : Site L) : ℂ := Complex.exp (Complex.I * (pdot k x : ℂ))

/-! ## One-site operators on a product of local spaces -/
section Emb
variable {S V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- `⊗_x O_x` in the ordered product basis.  For even `O_x` this is the product of the local fermion
operators: MODEL, no reordering signs since the modes of one site are consecutive (Lemma A.6). -/
def prodEmb (O : S → Matrix V V ℂ) : Matrix (S → V) (S → V) ℂ := fun s s' => ∏ x, O x (s x) (s' x)
/-- one-site operator -/
def emb (x : S) (O : Matrix V V ℂ) : Matrix (S → V) (S → V) ℂ :=
  prodEmb (fun y => if y = x then O else 1)
end Emb

/-! ## The plaquette (0.1, A.1) -/
/-- modes of a plaquette: site `j ∈ ℤ₄` and spin (`true` = up) -/
abbrev LMode := ZMod 4 × Bool
/-- occupation patterns; dimension 256 -/
abbrev Loc := LMode → Bool
def mord (m : LMode) : ℕ := 2 * m.1.val + (if m.2 then 0 else 1)
def nocc (s : Loc) : ℕ := (Finset.univ.filter (fun m => s m = true)).card
def nup (s : Loc) : ℕ := (Finset.univ.filter (fun j : ZMod 4 => s (j, true) = true)).card
def ndn (s : Loc) : ℕ := (Finset.univ.filter (fun j : ZMod 4 => s (j, false) = true)).card
def sgn (k : ℕ) : ℂ := (-1)^k
/-- local annihilator with its local string -/
def cLoc (m : LMode) : Matrix Loc Loc ℂ := fun s s' =>
  if s' m = true ∧ s = Function.update s' m false then
    sgn (Finset.univ.filter (fun m' => mord m' < mord m ∧ s' m' = true)).card else 0

section Ferm
variable {S : Type*} [Fintype S] [DecidableEq S] (o : S → ℕ)
/-- Jordan-Wigner annihilator `c_{x,m}` on the Fock space over the plaquettes `S`, ordered by `o`. -/
def cOp (x : S) (m : LMode) : Matrix (S → Loc) (S → Loc) ℂ :=
  diagonal (fun s => ∏ y, if o y < o x then sgn (nocc (s y)) else 1) * emb x (cLoc m)

/-- `h^raw_x`, first bracket of 0.1 -/
def hRaw (x : S) : Matrix (S → Loc) (S → Loc) ℂ :=
  -(∑ j : ZMod 4, ∑ σ : Bool, ((cOp o x (j,σ))ᴴ * cOp o x (j+1,σ) + ((cOp o x (j,σ))ᴴ * cOp o x (j+1,σ))ᴴ))
  + (2:ℂ) • ∑ j : ZMod 4, ((cOp o x (j,true))ᴴ * cOp o x (j,true)) * ((cOp o x (j,false))ᴴ * cOp o x (j,false))

/-- `T_ij` with parameter `r` -/
def Tm (r : ℝ) (i j : ZMod 4) : ℝ :=
  1/4 + r / Real.sqrt 8 * ((if j = i + 2 then 1 else 0) - (if j = i then 1 else 0))
/-- `W_e`, (A1) -/
def Wop (r : ℝ) (x y : S) : Matrix (S → Loc) (S → Loc) ℂ :=
  -(∑ i : ZMod 4, ∑ j : ZMod 4, ∑ σ : Bool, (Tm r i j : ℂ) •
      ((cOp o x (i,σ))ᴴ * cOp o y (j,σ) + ((cOp o x (i,σ))ᴴ * cOp o y (j,σ))ᴴ))
/-- `D_x`, the alternating pair operator -/
def Dop (x : S) : Matrix (S → Loc) (S → Loc) ℂ :=
  ∑ j : ZMod 4, sgn j.val • (cOp o x (j,true) * cOp o x (j+1,false) - cOp o x (j,false) * cOp o x (j+1,true))
end Ferm

def cnt {S : Type*} [Fintype S] (f : Loc → ℕ) (s : S → Loc) : ℕ := ∑ x, f (s x)
/-- total up / down numbers -/
def Nup (S : Type*) [Fintype S] [DecidableEq S] : Matrix (S → Loc) (S → Loc) ℂ := diagonal fun s => (cnt nup s : ℂ)
def Ndn (S : Type*) [Fintype S] [DecidableEq S] : Matrix (S → Loc) (S → Loc) ℂ := diagonal fun s => (cnt ndn s : ℂ)

/-- Data of Lemma A.1.  `v2`, `v4` are the real local ground vectors, `u` stands for one plaquette. -/
structure Local where
  r : ℝ
  E2 : ℝ
  E4 : ℝ
  v2 : Loc → ℝ
  v4 : Loc → ℝ
  dstar : ℝ
  v0 : ℝ
  f : ℝ
  Js : ℝ
  /-- slab length of Part A, fixed with the microscopic units -/
  τ : ℝ

def o1 : Unit → ℕ := fun _ => 0
/-- a vector of one plaquette as a function on `Unit → Loc` -/
def lift1 (v : Loc → ℝ) : EuclideanSpace ℂ (Unit → Loc) := WithLp.toLp 2 fun s => (v (s ()) : ℂ)
/-- `|v⟩⟨w|` on one plaquette -/
def kb (v w : Loc → ℝ) : Matrix Loc Loc ℂ := fun s s' => (v s * w s' : ℂ)

namespace Local
variable (D : Local)
def muAt : ℝ := (D.E4 - D.E2) / 2
def aStar : ℝ := 2 * |D.Js|
/-- `g = 0.018/a_*` -/
def g : ℝ := 0.018 / D.aStar
section
variable {S : Type*} [Fintype S] [DecidableEq S] (o : S → ℕ)
/-- projection on success, `p_x` -/
def pS (x : S) : Matrix (S → Loc) (S → Loc) ℂ := emb x (kb D.v2 D.v2 + kb D.v4 D.v4)
/-- `q_x = 1 - p_x`, the same as `π_x` in Part H -/
def qF (x : S) : Matrix (S → Loc) (S → Loc) ℂ := 1 - D.pS x
/-- `b_x = |2⟩⟨4|` -/
def bF (x : S) : Matrix (S → Loc) (S → Loc) ℂ := emb x (kb D.v2 D.v4)
/-- `h_x` of (A2) -/
def hx (x : S) : Matrix (S → Loc) (S → Loc) ℂ :=
  hRaw o x - (D.E2 : ℂ) • 1 - (D.muAt : ℂ) • emb x (diagonal fun s => ((nocc s : ℂ) - 2))
def PX (X : Finset S) : Matrix (S → Loc) (S → Loc) ℂ :=
  prodEmb fun x => if x ∈ X then kb D.v2 D.v2 + kb D.v4 D.v4 else 1
def QX (X : Finset S) : Matrix (S → Loc) (S → Loc) ℂ := 1 - D.PX X
/-- `R_X` of (A6): inverse of `∑ h_x` off its kernel (`0⁻¹ = 0`). -/
def RX (X : Finset S) : Matrix (S → Loc) (S → Loc) ℂ := fcal (∑ x ∈ X, D.hx o x) fun t => ((t⁻¹ : ℝ) : ℂ)
def offX (X : Finset S) (A : Matrix (S → Loc) (S → Loc) ℂ) := D.PX X * A * D.QX X + D.QX X * A * D.PX X
def SX (X : Finset S) (A : Matrix (S → Loc) (S → Loc) ℂ) := D.RX o X * A * D.PX X - D.PX X * A * D.RX o X
end

/-- two plaquettes -/
def o2 : Bool → ℕ := fun b => if b then 1 else 0
def pairV (a b : Bool) : EuclideanSpace ℂ (Bool → Loc) :=
  WithLp.toLp 2 fun s => ((if a then D.v4 else D.v2) (s false) * (if b then D.v4 else D.v2) (s true) : ℂ)
/-- (A3), `v_{a'b',ab}`; `true` = 4 -/
def vEnt (a' b' a b : Bool) : ℂ :=
  -(inner ℂ (D.pairV a' b') (act (Wop o2 D.r false true *
      fcal (D.hx o2 false + D.hx o2 true) (fun t => ((t⁻¹:ℝ):ℂ)) * Wop o2 D.r false true) (D.pairV a b)))

/-- Lemma A.1, exactly the items used later. -/
structure Good : Prop where
  root : 1/1200 < D.r ∧ D.r < 1/1000
  τpos : 0 < D.τ
  unit2 : ‖lift1 D.v2‖ = 1
  unit4 : ‖lift1 D.v4‖ = 1
  orth : ∑ s, D.v2 s * D.v4 s = 0
  /-- two and four electrons, singlets (equal up and down counts) -/
  two : ∀ s, D.v2 s ≠ 0 → nup s = 1 ∧ ndn s = 1
  four : ∀ s, D.v4 s ≠ 0 → nup s = 2 ∧ ndn s = 2
  eig2 : act (hRaw o1 ()) (lift1 D.v2) = (D.E2 : ℂ) • lift1 D.v2
  eig4 : act (hRaw o1 ()) (lift1 D.v4) = (D.E4 : ℂ) • lift1 D.v4
  herm : Herm (hRaw o1 ())
  /-- item 1: all other eigenvalues of `h` exceed `0.018` -/
  gap : ∀ v : EuclideanSpace ℂ (Unit → Loc), inner ℂ (lift1 D.v2) v = (0:ℂ) → inner ℂ (lift1 D.v4) v = (0:ℂ) →
    0.018 * ‖v‖^2 ≤ (ev v (D.hx o1 ())).re
  /-- item 2, with the phase chosen so that `d_* > 0` (I.0) -/
  dval : inner ℂ (lift1 D.v2) (act (Dop o1 ()) (lift1 D.v4)) = (D.dstar : ℂ)
  dbound : 2.71 < D.dstar ∧ D.dstar ≤ 8
  /-- items 3 and 5: diagonal entries (A4) -/
  diag : ∀ a b : Bool, D.vEnt a b a b = ((D.v0 + D.f * ((if a then 1 else 0) + (if b then 1 else 0)) : ℝ) : ℂ)
  /-- item 4 -/
  exch : D.vEnt true false false true = (D.Js : ℂ)
  Jval : -2.0658118e-5 < D.Js ∧ D.Js < -2.0658117e-5
end Local

/-! ## The rotated torus Hamiltonian, (A7)-(A13) -/
section Torus
variable (D : Local) (L : ℕ) [NeZero L]
abbrev Fock (L : ℕ) := Site L → Loc
abbrev FOp (L : ℕ) := Matrix (Fock L) (Fock L) ℂ
/-- order of the plaquettes -/
def oT (L : ℕ) : Site L → ℕ := fun x => x.1.val * L + x.2.val
/-- oriented links `(x, x+e_j)`, `2N` labels -/
abbrev Link (L : ℕ) := Site L × Bool
def Link.fst {L : ℕ} (e : Link L) : Site L := e.1
def Link.snd {L : ℕ} (e : Link L) : Site L := e.1 + e1 L e.2
def Link.set {L : ℕ} (e : Link L) : Finset (Site L) := {e.fst, e.snd}

/-- the electron Hamiltonian of 0.1 -/
def Hel (ε : ℝ) : FOp L := ∑ x, hRaw (oT L) x + (ε:ℂ) • ∑ e : Link L, Wop (oT L) D.r e.fst e.snd

def We (e : Link L) : FOp L := Wop (oT L) D.r e.fst e.snd
def S1e (e : Link L) : FOp L := D.SX (oT L) e.set (We D L e)
def S1 : FOp L := ∑ e : Link L, S1e D L e
/-- (A7) -/
def A2 (e e' : Link L) : FOp L :=
  let B := We D L e' - (1/2:ℂ) • D.offX e'.set (We D L e')
  S1e D L e * B - B * S1e D L e
def S2 : FOp L := ∑ e : Link L, ∑ e' : Link L,
  if (e.set ∩ e'.set).Nonempty then D.SX (oT L) (e.set ∪ e'.set) (A2 D L e e') else 0
/-- `exp S` for anti-Hermitian `S`, through the Hermitian matrix `-iS` -/
def uexp {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) : Matrix n n ℂ :=
  fcal (-Complex.I • S) fun t => Complex.exp (Complex.I * t)
/-- `U = e^{ε²S₂} e^{εS₁}` -/
def Urot (ε : ℝ) : FOp L := uexp (((ε^2:ℝ):ℂ) • S2 D L) * uexp ((ε:ℂ) • S1 D L)

/-- the charge on a configuration, `q = (N_↑+N_↓)/2 - N` -/
def qtot (s : Fock L) : ℝ := ((cnt nup s : ℝ) + cnt ndn s) / 2 - Nn L
/-- `Q` -/
def Qop : FOp L := diagonal fun s => (qtot L s : ℂ)
/-- `S = N_↑ - N_↓` -/
def spinS (s : Fock L) : ℝ := (cnt nup s : ℝ) - cnt ndn s
def Sop : FOp L := diagonal fun s => (spinS L s : ℂ)

/-- `Ĥ` of (A13).  The subtracted terms are `N E₂ + μ_at(𝒩-2N)` (A.2) and `ε² ∑ φ_e` in the closed form (A12);
`𝒩 - 2N = 2Q`. -/
def Hhat (ε : ℝ) : FOp L :=
  (((D.aStar * ε^2)⁻¹ : ℝ) : ℂ) •
   (Urot D L ε * (Hel D L ε - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L) * (Urot D L ε)ᴴ
     - ((ε^2 : ℝ):ℂ) • (((2 * Nn L * D.v0 : ℝ):ℂ) • 1 + ((4 * D.f : ℝ):ℂ) • Qop L))
/-- `H_μ = Ĥ - μ Q` -/
def Hmu (ε μ : ℝ) : FOp L := Hhat D L ε - (μ:ℂ) • Qop L
end Torus

/-! ## Quantities that make sense for electrons and for spins -/
section Gen
variable {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ)

/-- `b_p`, (I1) -/
def bp (k : Site L) : Matrix C C ℂ := ((Nn L)⁻¹ : ℂ) • ∑ x, (starRingEnd ℂ (chi k x)) • b x
/-- `P = B†B`, `B = b_0` -/
def Pop : Matrix C C ℂ := (bp b 0)ᴴ * bp b 0
/-- zero-field exchange `-½∑(b_x†b_y + h.c.)` -/
def Exch : Matrix C C ℂ :=
  -((1/2:ℂ) • ∑ e : Link L, ((b e.fst)ᴴ * b e.snd + (b e.snd)ᴴ * b e.fst))

/-- layer embeddings.  MODEL: two layers = tensor product; legitimate for even operators (H.0). -/
def l1 (A : Matrix C C ℂ) : Matrix (C × C) (C × C) ℂ := A ⊗ₖ (1 : Matrix C C ℂ)
def l2 (A : Matrix C C ℂ) : Matrix (C × C) (C × C) ℂ := (1 : Matrix C C ℂ) ⊗ₖ A
/-- `Y` for a one-layer Hamiltonian -/
def two (H : Matrix C C ℂ) : Matrix (C × C) (C × C) ℂ := l1 H + l2 H
/-- `J_e = i(b_{1z}†b_{2z'} + b_{2z}†b_{1z'} - h.c.)` -/
def Je (e : Link L) : Matrix (C × C) (C × C) ℂ :=
  let A := (l1 (b e.fst))ᴴ * l2 (b e.snd) + (l2 (b e.fst))ᴴ * l1 (b e.snd)
  Complex.I • (A - Aᴴ)
/-- `J_j` -/
def Jj (j : Bool) : Matrix (C × C) (C × C) ℂ := ∑ x : Site L, Je b (x, j)
end Gen

/-! ## Spins -/
abbrev Spin (L : ℕ) := Site L → Bool
abbrev SOp (L : ℕ) := Matrix (Spin L) (Spin L) ℂ
section Sp
variable (L : ℕ) [NeZero L]
/-- `false = |2⟩`, `true = |4⟩`; `b = |2⟩⟨4|` -/
def bS (x : Site L) : SOp L := emb x (fun s s' => if s = false ∧ s' = true then 1 else 0)
def s1 (x : Site L) : SOp L := (1/2:ℂ) • (bS L x + (bS L x)ᴴ)
/-- `b = S¹ - iS²`, so `S² = (i/2)(b - b†)` -/
def s2 (x : Site L) : SOp L := (Complex.I/2) • (bS L x - (bS L x)ᴴ)
def s3 (x : Site L) : SOp L := (bS L x)ᴴ * bS L x - (1/2:ℂ) • 1
def HX : SOp L := Exch (bS L)
/-- `∑ n_x` on spins -/
def nS : SOp L := ∑ x, (bS L x)ᴴ * bS L x
/-- `E_X = min H_X` -/
def EX : ℝ := gs (HX L)
/-- `e_X(μ) = min(H_X - μ ∑n_x)` (Lemma H.3) -/
def eX (μ : ℝ) : ℝ := gs (HX L - (μ:ℂ) • nS L)
end Sp

/-! ## States -/
section St
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- density matrix -/
structure IsState (ρ : Matrix n n ℂ) : Prop where
  herm : Herm ρ
  pos : ∀ v : Vec n, 0 ≤ (ev v ρ).re
  tr : ρ.trace = 1
/-- `ρ(O)` -/
def ex (ρ O : Matrix n n ℂ) : ℂ := (ρ * O).trace
/-- vector state -/
def vst (v : Vec n) : Matrix n n ℂ := fun i j => v i * starRingEnd ℂ (v j)
/-- `ρ` is the normalised projection onto the span of `G` -/
def IsNormProj (ρ : Matrix n n ℂ) (G : Set (Vec n)) : Prop :=
  ∃ (d : ℕ) (χ : Fin d → Vec n), 0 < d ∧ Orthonormal ℂ χ ∧ (∀ i, χ i ∈ G) ∧
    (∀ v ∈ G, v ∈ Submodule.span ℂ (Set.range χ)) ∧ ρ = ((d:ℂ)⁻¹) • ∑ i, vst (χ i)
end St

section Can
variable (D : Local) (L : ℕ) [NeZero L]
/-- the canonical sector `N_↑ = N_↓ = 3N/2` -/
def Sector (v : Vec (Fock L)) : Prop := ∀ s, v s ≠ 0 → 2 * cnt nup s = 3 * L^2 ∧ 2 * cnt ndn s = 3 * L^2
/-- lowest energy of `H` in the sector -/
def secMin (H : FOp L) : ℝ := sInf {r | ∃ v : Vec (Fock L), ‖v‖ = 1 ∧ Sector L v ∧ r = (ev v H).re}
/-- `ρ_L`: normalised projection onto the whole lowest eigenspace at this filling (0.1) -/
def IsRhoL (ε : ℝ) (ρ : FOp L) : Prop :=
  IsNormProj ρ {v | Sector L v ∧ act (Hel D L ε) v = (secMin L (Hel D L ε) : ℂ) • v}
/-- the space `𝒢` of I.0 at slope `μ` -/
def GG (ε μ : ℝ) : Set (Vec (Fock L)) := {v | Sector L v ∧ act (Hmu D L ε μ) v = (secMin L (Hmu D L ε μ) : ℂ) • v}
/-- translation of the plaquettes by `a` with internal labels fixed: `(T_a v)`; the reordering sign is the
one of the even/odd content.  MODEL: `τ` is any unitary implementing `c_{x,m} ↦ c_{x+a,m}`, fixing the vacuum. -/
def Implements (g : Site L → Site L) (U : FOp L) : Prop :=
  U * Uᴴ = 1 ∧ (∀ x m, U * cOp (oT L) x m * Uᴴ = cOp (oT L) (g x) m) ∧
    act U (WithLp.toLp 2 fun s => if s = (fun _ _ => false) then 1 else 0) = WithLp.toLp 2 fun s => if s = (fun _ _ => false) then 1 else 0
/-- momentum vector: normalised common eigenvector of all translations -/
def IsMom (v : Vec (Fock L)) : Prop :=
  ‖v‖ = 1 ∧ ∀ a U, Implements L (fun x => x + a) U → ∃ z : ℂ, act U v = z • v
/-- `n_x = (N_{↑x}+N_{↓x})/2 - 1` -/
def nF {L : ℕ} [NeZero L] (x : Site L) : FOp L := diagonal fun s => (((nup (s x) : ℝ) + ndn (s x)) / 2 - 1 : ℝ)
/-- even operator supported in `X`: it commutes with the total parity and with every `c_{y,m}`, `y ∉ X`. -/
def EvenOn {L : ℕ} [NeZero L] (X : Finset (Site L)) (A : FOp L) : Prop :=
  A * diagonal (fun s => sgn (cnt nocc s)) = diagonal (fun s => sgn (cnt nocc s)) * A ∧
  ∀ y ∉ X, ∀ m, A * cOp (oT L) y m = cOp (oT L) y m * A
/-- the filled spin state (I3), as the density matrix with `ρ^fill_{s s'} = ω^fill(|s'⟩⟨s|)`.
The same object is `σ^f` of H.3. -/
def fill {L : ℕ} [NeZero L] (D : Local) (ρ : FOp L) : SOp L := fun s s' =>
  ∑ F : Finset (Site L), (if ∀ x ∈ F, s x = false ∧ s' x = false then 1 else 0) *
    ex ρ (prodEmb fun x => if x ∈ F then 1 - (kb D.v2 D.v2 + kb D.v4 D.v4)
      else kb (if s' x then D.v4 else D.v2) (if s x then D.v4 else D.v2))
end Can
end FH.HI
