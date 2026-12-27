/-
FH.PA_Let: **the letters of Lemma A.5 for the plaquette `D`, written out** (A.3, A.4 of the working text.md): the series (A9) as a countable family of nested commutators with their assigned sets and
degrees, each hop with its spin and direction (so that a tilt multiplies a letter by `e^{θ·displacement}`, Remark (c) and ), the two-layer copies, the failed parts of `φ_e`, of the exchange, of the crossed term and of the
pins (Remark (b)). `SBas`: the site basis of A.4 (a CHOICE in the text). PROVED: `ZexP_site`: the exact trace `ZexP D` is the trace of the exponential of the same generator in the site basis (the sign `K` of the common mode
order is a unitary, so nothing is lost). NOT proved: its event expansion. NAMED: `A16_tilt` (A.4 + A.5: the letters add up to the generator). No axioms, no `sorry`.
-/
import FH.PA_Pure
import FH.AR_StmtA
import FH.C_Stmt

open MeasureTheory Matrix FH.HX.Pm FH.HI FH.HX FH.P
open scoped ENNReal Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PA

/-! ## one layer: hops and nested commutators -/
section layer
variable (D : Local) (s : FHG.Shape)
abbrev M1 (s : FHG.Shape) := Matrix (s.V → Loc) (s.V → Loc) ℂ
/-- a hop: bond, spin (`true` = up), direction (`true`: `c†_x c_y` with `x = bfs`, from `bsn` to `bfs`) -/
abbrev At (s : FHG.Shape) := Bd s × Bool × Bool
/-- `W_e` restricted to one spin and direction -/
def Wh (a : At s) : M1 s := -∑ i : ZMod 4, ∑ j : ZMod 4, (Tm D.r i j : ℂ) • (let h := (cOp (ord s) (bfs a.1) (i, a.2.1))ᴴ * cOp (ord s) (bsn a.1) (j, a.2.1); if a.2.2 then h else hᴴ)
/-- displacement of the up count along the bond -/
def dA (a : At s) : ℤ := if a.2.1 then (if a.2.2 then -1 else 1) else 0
def XA (a : At s) : Finset s.V := {bfs a.1, bsn a.1}
def SA (a : At s) : M1 s := D.SX (ord s) (XA s a) (Wh D s a)
/-- an assigned operator -/
abbrev As (s : FHG.Shape) := Finset s.V × M1 s
/-- `[A, B]` assigned to the union; zero (no pair) if the sets are disjoint -/
def br (A B : As s) : As s := (A.1 ∪ B.1, if Disjoint A.1 B.1 then 0 else A.2 * B.2 - B.2 * A.2)
/-- (A7), hop by hop -/
def A2h (a a' : At s) : As s := br s (XA s a, SA D s a) (XA s a', Wh D s a' - (1/2:ℂ) • D.offX (XA s a') (Wh D s a'))
def S2h (p : At s × At s) : As s := let A := A2h D s p.1 p.2; (A.1, D.SX (ord s) A.1 A.2)
/-- `ad_{S₂}^l ad_{S₁}^k` on a start -/
def nst (A : As s) (l1 : List (At s)) (l2 : List (At s × At s)) : As s :=
  l2.foldl (fun B p => br s (S2h D s p) B) (l1.foldl (fun B a => br s (XA s a, SA D s a) B) A)
/-- first series of (A9), degree `k + 2l + 1` -/
def ser1 (a : At s) (l1 : List (At s)) (l2 : List (At s × At s)) : As s :=
  let A := nst D s (XA s a, Wh D s a - ((l1.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a)) l1 l2
  (A.1, (((l1.length.factorial * l2.length.factorial : ℕ) : ℂ)⁻¹) • A.2)
/-- second series of (A9), degree `2(l+1)`, `l = l2.length` -/
def ser2 (p : At s × At s) (l2 : List (At s × At s)) : As s :=
  let A := A2h D s p.1 p.2
  let B := nst D s (A.1, D.offX A.1 A.2) [] l2
  (B.1, -((((l2.length + 1).factorial : ℕ) : ℂ)⁻¹) • B.2)
/-- the tilted `W_e` is the sum over the hops -/
theorem gW_hops (θ : Bd s → ℝ) (e : Bd s) : gW D (ord s) bfs bsn θ e = ∑ q : Bool × Bool, (Real.exp (θ e * dA s (e, q)) : ℂ) • Wh D s (e, q) := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  unfold gW WT Wh dA FH.P.tl
  simp only [if_true, Bool.false_eq_true, if_false, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
  simp only [Finset.smul_sum, smul_neg, ← neg_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]; simp only [if_true, Bool.false_eq_true, if_false, Complex.ofReal_one, one_smul]
  module
end layer

/-! ## two layers -/
section letters
variable (D : Local) (ε : ℝ) (s : FHG.Shape)
abbrev M2 (s : FHG.Shape) := Matrix ((s.V → Loc) × (s.V → Loc)) ((s.V → Loc) × (s.V → Loc)) ℂ
/-- `B^{(1)} + B^{(2)}` -/
abbrev tw2 (A : M1 s) : M2 s := two A
/-- doubled `P_X`, `Q_X` -/
def PP (X : Finset s.V) : M2 s := l1 (D.PX X) * l2 (D.PX X)
def QQ' (X : Finset s.V) : M2 s := 1 - PP D s X
def Xe (e : Bd s) : Finset s.V := {bfs e, bsn e}
/-- names of the marked letters: `D₁`: `Q_e W Q_e`; `D₂`: `Q_X A₂ Q_X`, `Q φ Q`, exchange with a failure of the other layer, crossed term on failures, pin on a failed site; `V`: the two series -/
abbrev Lt (s : FHG.Shape) := At s ⊕ (At s × At s) ⊕ Bd s ⊕ (Bd s × Bool) ⊕ (Bd s × Bool) ⊕ (s.V × Bool) ⊕ (At s × List (At s) × List (At s × At s)) ⊕ ((At s × At s) × List (At s × At s))
instance : Countable (Lt s) := by
  haveI : Countable (Bd s) := Finite.to_countable
  haveI : Countable (At s) := inferInstance
  haveI : Countable (List (At s × At s)) := inferInstance
  haveI h7 : Countable ((At s × List (At s) × List (At s × At s)) ⊕ ((At s × At s) × List (At s × At s))) := inferInstance
  haveI h6 : Countable ((s.V × Bool) ⊕ (At s × List (At s) × List (At s × At s)) ⊕ ((At s × At s) × List (At s × At s))) := @instCountableSum _ _ _ h7
  haveI h5 : Countable ((Bd s × Bool) ⊕ (s.V × Bool) ⊕ (At s × List (At s) × List (At s × At s)) ⊕ ((At s × At s) × List (At s × At s))) := @instCountableSum _ _ _ h6
  haveI h4 : Countable ((Bd s × Bool) ⊕ (Bd s × Bool) ⊕ (s.V × Bool) ⊕ (At s × List (At s) × List (At s × At s)) ⊕ ((At s × At s) × List (At s × At s))) := @instCountableSum _ _ _ h5
  haveI h3 := @instCountableSum (Bd s) _ _ h4
  haveI h2 := @instCountableSum (At s × At s) _ _ h3
  exact @instCountableSum (At s) _ _ h2
variable {s}
def Lt.X : Lt s → Finset s.V
  | .inl a => XA s a
  | .inr (.inl p) => (A2h D s p.1 p.2).1
  | .inr (.inr (.inl e)) => Xe s e
  | .inr (.inr (.inr (.inl p))) => Xe s p.1
  | .inr (.inr (.inr (.inr (.inl p)))) => Xe s p.1
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => {p.1}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (ser1 D s p.1 p.2.1 p.2.2).1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => (ser2 D s p.1 p.2).1
def Lt.deg : Lt s → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 2
  | .inr (.inr (.inr (.inr (.inl _)))) => 2
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => p.2.1.length + 2 * p.2.2.length + 1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => 2 * (p.2.length + 1)
/-- hops of a letter, for the displacement -/
def Lt.hops : Lt s → List (At s)
  | .inl a => [a]
  | .inr (.inl p) => [p.1, p.2]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => p.1 :: p.2.1 ++ p.2.2.flatMap fun q => [q.1, q.2]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => p.1.1 :: p.1.2 :: p.2.flatMap fun q => [q.1, q.2]
  | _ => []
/-- displacement along the axis `hor` -/
def Lt.dsp (hor : Bool) : Lt s → ℤ
  | .inr (.inr (.inr (.inl p))) => if p.1.1.2 = hor then (if p.2 then 1 else -1) else 0
  | .inr (.inr (.inr (.inr (.inl p)))) => if p.1.1.2 = hor then (if p.2 then 1 else -1) else 0
  | l => (l.hops.map fun a => if a.1.1.2 = hor then dA s a else 0).sum
/-- is it a crossed letter (coefficient of the skew field)? -/
def Lt.skew : Lt s → Bool | .inr (.inr (.inr (.inr (.inl _)))) => true | _ => false
/-- the source of a pin letter: change of the count, `b_x† ` raises -/
def Lt.src : Lt s → ℤ | .inr (.inr (.inr (.inr (.inr (.inl p))))) => if p.2 then 1 else -1 | _ => 0
/-- **the letters**, at tilt 0, in units of exchange time; the factor `g` of a pin is NOT included (it is kept in the path measure, Input C.0) -/
def Lt.mat (hor : Bool) : Lt s → M2 s
  | .inl a => (-(D.aStar * ε)⁻¹ : ℂ) • tw2 s (D.QX (XA s a) * Wh D s a * D.QX (XA s a))
  | .inr (.inl p) => let A := A2h D s p.1 p.2; (-(D.aStar : ℂ)⁻¹) • tw2 s (D.QX A.1 * A.2 * D.QX A.1)
  | .inr (.inr (.inl e)) => ((D.aStar : ℂ)⁻¹) • tw2 s (D.QX (Xe s e) * ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs e) + qq (bsn e))) * D.QX (Xe s e))
  | .inr (.inr (.inr (.inl p))) =>
      let h : M1 s := (D.bF (bsn p.1))ᴴ * D.bF (bfs p.1); let h := if p.2 then h else hᴴ
      (1/2:ℂ) • (l1 h * (1 - l2 (D.PX (Xe s p.1))) + l2 h * (1 - l1 (D.PX (Xe s p.1))))
  | .inr (.inr (.inr (.inr (.inl p)))) => if p.1.1.2 = hor then
      QQ' D s (Xe s p.1) * (if p.2 then Cxy D (bsn p.1) (bfs p.1) else -(Cxy D (bsn p.1) (bfs p.1))ᴴ) * QQ' D s (Xe s p.1) else 0
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => QQ' D s {p.1} * tw2 s (if p.2 then (D.bF p.1)ᴴ else D.bF p.1) * QQ' D s {p.1}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => let k := p.2.1.length + 2 * p.2.2.length + 1
      if 3 ≤ k then (-(D.aStar * ε ^ 2)⁻¹ * ε ^ k : ℂ) • tw2 s (ser1 D s p.1 p.2.1 p.2.2).2 else 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) => if p.2.length = 0 then 0 else (-(D.aStar * ε ^ 2)⁻¹ * ε ^ (2 * (p.2.length + 1)) : ℂ) • tw2 s (ser2 D s p.1 p.2).2
/-- field factor of a letter at `y = (b₁, b₂, v, s)`; at `y` complex -/
def Lt.fy (y : FH.C.Fld) (l : Lt s) : ℂ := Complex.exp (y 0 * (l.dsp true : ℂ) + y 1 * (l.dsp false : ℂ)) * if l.skew then y 3 else 1
end letters

/-! ## the site basis of A.4 -/
section basis
/-- number of electrons of an occupation pattern, as parity -/
def pL (a : Loc) : ℕ := nocc a
/-- **a site basis** (A.4): "Choose a common real orthonormal eigenbasis at `x` and multiply each vector with `𝒮_x = -1` by `i`". The basis is not unique in degenerate eigenspaces. The local space is `Loc × Loc`
(layer 1 first), 65536 labels. `lab` = the four successes (A15) -/
structure SBas (D : Local) where
  Λ : Type
  [fin : Fintype Λ]
  [dec : DecidableEq Λ]
  cardE : Λ ≃ Loc × Loc
  u : Λ → Loc × Loc → ℂ
  ortho : ∀ i j, ∑ p, star (u i p) * u j p = if i = j then 1 else 0
  lab : Letter → Λ
  lab_inj : Function.Injective lab
  he : ∀ p, u (lab .e) p = D.v2 p.1 * D.v2 p.2
  hd : ∀ p, u (lab .d) p = D.v4 p.1 * D.v4 p.2
  hc : ∀ p, u (lab .c) p = ((Real.sqrt 2)⁻¹ : ℝ) * (D.v4 p.1 * D.v2 p.2 + D.v2 p.1 * D.v4 p.2)
  hs : ∀ p, u (lab .s) p = Complex.I * ((Real.sqrt 2)⁻¹ : ℝ) * (D.v4 p.1 * D.v2 p.2 - D.v2 p.1 * D.v4 p.2)
  /-- eigenvalue of `h⁽¹⁾ + h⁽²⁾` -/
  en : Λ → ℝ
  hen : ∀ i p, ∑ q : Loc, (D.hx o1 () (fun _ => p.1) (fun _ => q) * u i (q, p.2) + D.hx o1 () (fun _ => p.2) (fun _ => q) * u i (p.1, q)) = en i * u i p
  en0 : ∀ a, en (lab a) = 0
  /-- doubled up count and down count, minus 2 -/
  nu' : Λ → ℤ
  nd' : Λ → ℤ
  hnu : ∀ i p, u i p ≠ 0 → (nup p.1 + nup p.2 : ℤ) - 2 = nu' i
  hnd : ∀ i p, u i p ≠ 0 → (ndn p.1 + ndn p.2 : ℤ) - 2 = nd' i
  /-- `𝒮_x = -1`; `𝒮_x |a b⟩ = (-1)^{|a||b|} |b a⟩` -/
  od : Λ → Bool
  hod : ∀ i p, (-1 : ℂ) ^ (pL p.1 * pL p.2) * u i (p.2, p.1) = (if od i then -1 else 1) * u i p
  real : ∀ i p, if od i then (u i p).re = 0 else (u i p).im = 0
attribute [instance] SBas.fin SBas.dec
variable {D : Local} (b : SBas D)
def SBas.par (i : b.Λ) : ZMod 2 := (b.nu' i + b.nd' i : ℤ)
def SBas.q (i : b.Λ) : ℝ := (b.nu' i + b.nd' i : ℝ) / 2
open Classical in
def SBas.succ (i : b.Λ) : Bool := decide (∃ a, b.lab a = i)
open Classical in
/-- the letter on the ordinary path: `e` for a failed label -/
def SBas.prox (i : b.Λ) : Letter := if h : ∃ a, b.lab a = i then h.choose else .e

variable (s : FHG.Shape)
/-- sign that brings the modes of both layers of each plaquette together (layer 1 first) -/
def Ks (p : (s.V → Loc) × (s.V → Loc)) : ℂ := ∏ x : s.V, ∏ y : s.V, if ord s y < ord s x then (-1) ^ (pL (p.1 x) * pL (p.2 y)) else 1
lemma Ks_sq (p) : Ks s p * Ks s p = 1 := by
  unfold Ks; rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun x _ => ?_
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun y _ => ?_
  split_ifs
  · rw [← mul_pow]; norm_num
  · norm_num
lemma Ks_star (p) : star (Ks s p) = Ks s p := by
  unfold Ks; simp only [Complex.star_def, map_prod]; refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
  split_ifs <;> simp
/-- rows: product vectors `Ψ_α` in the common order -/
def Um : Matrix (s.V → b.Λ) ((s.V → Loc) × (s.V → Loc)) ℂ := fun α p => star (Ks s p * ∏ x, b.u (α x) (p.1 x, p.2 x))
theorem Um1 : Um b s * (Um b s)ᴴ = 1 := by
  ext α β
  rw [mul_apply]
  have h : ∀ p : (s.V → Loc) × (s.V → Loc), Um b s α p * (Um b s)ᴴ p β = ∏ x, star (b.u (α x) (p.1 x, p.2 x)) * b.u (β x) (p.1 x, p.2 x) := fun p => by
    rw [conjTranspose_apply]; unfold Um; rw [star_star, star_mul', Ks_star, star_prod, Finset.prod_mul_distrib]
    calc _ = (Ks s p * Ks s p) * ((∏ x, star (b.u (α x) (p.1 x, p.2 x))) * ∏ x, b.u (β x) (p.1 x, p.2 x)) := by ring
      _ = _ := by rw [Ks_sq, one_mul]
  simp only [h]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow s.V (fun _ => Loc) (fun _ => Loc))]
  show ∑ p : s.V → Loc × Loc, ∏ x, star (b.u (α x) (p x)) * b.u (β x) (p x) = _
  rw [← Fintype.prod_sum fun x (p : Loc × Loc) => star (b.u (α x) p) * b.u (β x) p]
  simp only [b.ortho, one_apply, funext_iff]
  by_cases k : ∀ x, α x = β x
  · simp [k]
  · rw [if_neg k]; push_neg at k; obtain ⟨x, hx⟩ := k
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
theorem Um2 : (Um b s)ᴴ * Um b s = 1 := by
  let κ : (s.V → b.Λ) ≃ (s.V → Loc) × (s.V → Loc) := (Equiv.arrowCongr (Equiv.refl _) b.cardE).trans (Equiv.arrowProdEquivProdArrow s.V (fun _ => Loc) (fun _ => Loc))
  exact (Matrix.mul_eq_one_comm_of_equiv κ).mp (Um1 b s)
/-- entries in the site basis, `⟨Ψ_β, B Ψ_α⟩` -/
def sit (A : M2 s) : Matrix (s.V → b.Λ) (s.V → b.Λ) ℂ := Um b s * A * (Um b s)ᴴ
end basis

/-! ## the exact trace in the site basis -/
section trace
variable {D : Local} (b : SBas D) (ε μ : ℝ)
/-- the doubled generator of `ZexP` -/
def Gen (D : Local) (ε μ : ℝ) (s : FHG.Shape) (y : FHG.Fld) (g : ℝ) : M2 s := two (FH.P.KP D ε μ s y g) + (y.s : ℂ) • SkP D s y
theorem ZexP_site (ν : ℝ) (d J : ℕ) (y : FHG.Fld) (g : ℝ) :
    ZexP D ε μ ν d J y g = Real.exp (-(y.v * ν * FHG.tvol d J)) * (E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g))).trace.re := by
  unfold ZexP sit
  rw [← tr_unit (Um1 b (FHG.tor d)) (Um2 b (FHG.tor d)), Matrix.mul_smul, Matrix.smul_mul]; rfl
/-- diagonal part `-A + μ Q + (v/τ) Q` of (A16) with Remark (a), in exchange units -/
def Dg (s : FHG.Shape) (y : FHG.Fld) : Matrix (s.V → b.Λ) (s.V → b.Λ) ℂ :=
  diagonal fun α => ((∑ x, (-(b.en (α x) / (D.aStar * ε ^ 2)) + (μ + y.v / D.τ) * b.q (α x)) : ℝ) : ℂ)
open Classical in
/-- the successful part: the moves of the pure model and the pins `√2 g (P_c + P_c†)` on successes, between successful labels; `C = P C P` -/
def Og (s : FHG.Shape) (y : FHG.Fld) (g : ℝ) : Matrix (s.V → b.Λ) (s.V → b.Λ) ℂ :=
  sit b s (∑ e : Bd s, PP D s (Xe s e) * ((1/2:ℂ) • two ((Real.exp (tiltB s y e) : ℂ) • ((D.bF (bsn e))ᴴ * D.bF (bfs e)) + (Real.exp (-tiltB s y e) : ℂ) • ((D.bF (bsn e))ᴴ * D.bF (bfs e))ᴴ) +
      (if e.1.2 = y.hor then (y.s : ℂ) • ((Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ) else 0)) * PP D s (Xe s e) +
    (g:ℂ) • ∑ x : s.V, PP D s {x} * two (D.bF x + (D.bF x)ᴴ) * PP D s {x})
/-- **NAMED: Lemma A.4 (A8), (A9), (A11), (A12) with Lemma A.5 (A16) and Remarks (a), (b), (c)**: at every real field the letters, with their field factors, add up to the generator. `ρ ε < 1`, `ρ = 2520`; on every even torus -/
def A16_tilt (D : Local) : Prop := ∀ (b : SBas D) (ε : ℝ), 0 < ε → ε ≤ 1e-5 → ∀ (μ : ℝ) (d : ℕ), 4 ≤ d → Even d → ∀ (y : FHG.Fld) (g : ℝ), y.nm ≤ 1 / 8 → 0 ≤ g → g ≤ 1 →
  HasSum (fun l : Lt (FHG.tor d) => ((if l.src = 0 then 1 else (g:ℂ)) * l.fy ![y.b1, y.b2, y.v, y.s]) • sit b (FHG.tor d) (l.mat D ε y.hor))
    (sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g) - Dg b ε μ (FHG.tor d) y - Og b (FHG.tor d) y g)
end trace
end FH.PA
#print axioms FH.PA.gW_hops
#print axioms FH.PA.ZexP_site
