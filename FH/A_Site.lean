/-
FH.A_Site: two layers, site basis, Lemma A.5 and Lemma A.6 of the working text.md (lines 285-343). 
Statements only, except the elementary facts at the end. Matrix elements are those of the full space in the product
site basis; since a letter supported in `X` is determined by them up to the sign (A19), which is symmetric under
`α ↔ β`, "local matrix real symmetric" is the same as "full matrix real symmetric".
-/
import FH.A_Rot
import FH.A_Arith

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.A
open Matrix

/-- layer `k` of a doubled system; 16 modes per plaquette, consecutive -/
def layD {P : Type} (rP : P → ℕ) (k : Fin 2) : Lay P I2 := ⟨rkM rP rkI2, fun i => (k, i)⟩

section ops
variable {P : Type} [Fintype P] [DecidableEq P] (rP : P → ℕ)

/-- `J_xy = i(b₁ₓ†b₂ᵧ + b₂ₓ†b₁ᵧ - h.c.)` (A14) -/
def JJ (d : Loc) (x y : P) : Op (P × I2) :=
  let b := fun k z => bb (layD rP k) d z
  let B := (b 0 x)ᴴ * b 1 y + (b 1 x)ᴴ * b 0 y
  Complex.I • (B - Bᴴ)

/-- `𝒮_x = ∏_m (1 - f_m†f_m)`, `f_m = c_{1m} - c_{2m}` (product over a fixed list; the factors commute) -/
def SS (x : P) : Op (P × I2) :=
  (((List.finRange 4).flatMap fun j => [(j, true), (j, false)]).map fun i : I1 =>
    let f := ann (rkM rP rkI2) (x, ((0 : Fin 2), i)) - ann (rkM rP rkI2) (x, ((1 : Fin 2), i))
    1 - fᴴ * f).prod

/-- doubled `p_x = p_x^{(1)} p_x^{(2)}` -/
def ppD (d : Loc) (x : P) : Op (P × I2) := pp (layD rP 0) d x * pp (layD rP 1) d x
def IsPXD (d : Loc) (X : Finset P) (B : Op (P × I2)) : Prop :=
  ∃ xs : List P, xs.Nodup ∧ xs.toFinset = X ∧ B = (xs.map (ppD rP d)).prod
end ops

/-- index set of the site basis: `2^16` labels -/
abbrev Lab := Finset I2
abbrev V1 := Finset (Unit × I2) → ℂ

/-- **The site basis** (lines 291-297) of one doubled plaquette, `e, 𝖽, c, s` as in (A15). -/
structure SiteBasis (d : Loc) where
  u : Lab → V1
  up : Lab → ℤ
  dn : Lab → ℤ
  odd : Lab → Bool        -- `true` iff `𝒮_x = -1`
  en : Lab → ℝ            -- eigenvalue of `h^{(1)} + h^{(2)}`
  e : Lab
  dd : Lab
  a : Bool → Lab          -- `false ↦ c`, `true ↦ s`
  ortho : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0
  hup : ∀ i, (∑ k, NN (layD (fun _ => 0) k) () true) *ᵥ u i = (up i : ℂ) • u i
  hdn : ∀ i, (∑ k, NN (layD (fun _ => 0) k) () false) *ᵥ u i = (dn i : ℂ) • u i
  hS : ∀ i, SS (fun _ => 0) () *ᵥ u i = (if odd i then (-1:ℂ) else 1) • u i
  hh_ : ∀ i, (∑ k, hh (layD (fun _ => 0) k) d ()) *ᵥ u i = (en i : ℂ) • u i
  real : ∀ i S, if odd i then (u i S).re = 0 else (u i S).im = 0
  succ : ∀ i, ppD (fun _ => 0) d () *ᵥ u i = (if i = e ∨ i = dd ∨ i = a false ∨ i = a true then (1:ℂ) else 0) • u i
  distinct : [e, dd, a false, a true].Nodup
  he : ∀ S, u e S = d.v false (at' (layD (fun _ => 0) 0) () S) * d.v false (at' (layD (fun _ => 0) 1) () S)
  hd : ∀ S, u dd S = d.v true (at' (layD (fun _ => 0) 0) () S) * d.v true (at' (layD (fun _ => 0) 1) () S)
  hc : ∀ S, u (a false) S = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (d.v true (at' (layD (fun _ => 0) 0) () S) * d.v false (at' (layD (fun _ => 0) 1) () S)
      + d.v false (at' (layD (fun _ => 0) 0) () S) * d.v true (at' (layD (fun _ => 0) 1) () S))
  hs : ∀ S, u (a true) S = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I *
    (d.v true (at' (layD (fun _ => 0) 0) () S) * d.v false (at' (layD (fun _ => 0) 1) () S)
      - d.v false (at' (layD (fun _ => 0) 0) () S) * d.v true (at' (layD (fun _ => 0) 1) () S))

namespace SiteBasis
variable {d : Loc} (sb : SiteBasis d)
def IsSucc (i : Lab) : Prop := i = sb.e ∨ i = sb.dd ∨ i = sb.a false ∨ i = sb.a true
instance (i : Lab) : Decidable (sb.IsSucc i) := inferInstanceAs (Decidable (_ ∨ _))

variable {P : Type} [Fintype P] [DecidableEq P]
/-- product vector `Ψ_α`; the occupation vectors are ordered products in the same order, so there is no sign -/
def Ψ (α : P → Lab) : Vec (P × I2) := fun S => ∏ x, sb.u (α x) (Finset.univ.filter fun m : Unit × I2 => (x, m.2) ∈ S)
/-- `⟨Ψ_β, B Ψ_α⟩` -/
def me (B : Op (P × I2)) (β α : P → Lab) : ℂ := star (sb.Ψ β) ⬝ᵥ (B *ᵥ sb.Ψ α)

/-- the raising moves of channel `a` at `(x,y)`: `ea→ae`, `e𝖽→aa`, `aa→𝖽e`, `a𝖽→𝖽a` (one unit moves from `y` to `x`) -/
def Up (k : Bool) (i j i' j' : Lab) : Prop :=
  (i = sb.e ∧ j = sb.a k ∧ i' = sb.a k ∧ j' = sb.e) ∨ (i = sb.e ∧ j = sb.dd ∧ i' = sb.a k ∧ j' = sb.a k) ∨
  (i = sb.a k ∧ j = sb.a k ∧ i' = sb.dd ∧ j' = sb.e) ∨ (i = sb.a k ∧ j = sb.dd ∧ i' = sb.dd ∧ j' = sb.a k)
instance (k i j i' j') : Decidable (sb.Up k i j i' j') := Classical.propDecidable _

/-- the entry of `C_xy(h)` for `(i,j) → (i',j')`: `½(1+ihu)`, `u = 2 c_e χ`, with `χ = +1` for raising in channel `c`
and lowering in channel `s`, `-1` otherwise. The text prints `u = ±2c_e`; the sign here is read off (A14), (A18). -/
def Centry (ce : ℝ) (h : ℂ) (i j i' j' : Lab) : ℂ :=
  ∑ k : Bool, ((if sb.Up k i j i' j' then (1/2 : ℂ) * (1 + Complex.I * h * (2 * ce * (if k then -1 else 1) : ℝ)) else 0)
    + (if sb.Up k i' j' i j then (1/2 : ℂ) * (1 - Complex.I * h * (2 * ce * (if k then -1 else 1) : ℝ)) else 0))
end SiteBasis

/-- a finite family of letters affine in `h`: `B0 + h B1` -/
structure AFam (S κ : Type) where
  ι : Type
  fin : Fintype ι
  B0 : ι → Matrix κ κ ℂ
  B1 : ι → Matrix κ κ ℂ
  X : ι → Finset S
attribute [instance] AFam.fin

def AFam.sum {S κ : Type} (F : AFam S κ) (h : ℂ) : Matrix κ κ ℂ := ∑ i, (F.B0 i + h • F.B1 i)
/-- incident sums of `‖B0‖ + ‖B1‖`; this bounds `‖B0 + hB1‖` for all `|h| ≤ 1`, and is what the proof of A.8 uses -/
def AFam.LocLe {S κ : Type} [DecidableEq S] [Fintype κ] [DecidableEq κ] (F : AFam S κ) (β : ℝ) : Prop :=
  ∃ c c' : F.ι → ℝ, (∀ i, OpLe (F.B0 i) (c i) ∧ OpLe (F.B1 i) (c' i)) ∧
    ∀ x, ∑ i ∈ Finset.univ.filter (fun i => x ∈ F.X i), (c i + c' i) ≤ β

section torus
variable (L : ℕ) [NeZero L]
abbrev OpD := Op (Tor L × I2)
def lk (k : Fin 2) : Lay (Tor L) I2 := layD (rTor L) k

/-- items 5, 6, 7 of A.5 for a family of degree `n` -/
structure LetterOK {d : Loc} (sb : SiteBasis d) (n : ℕ) (F : AFam (Tor L) (Finset (Tor L × I2))) : Prop where
  conn : ∀ i, Conn L (F.X i)
  card : ∀ i, (F.X i).card ≤ n + 1
  supp : ∀ i B, (B = F.B0 i ∨ B = F.B1 i) → B ∈ Algebra.adjoin ℂ
    ({B | ∃ x ∈ F.X i, ∃ m, B = ann (rkM (rTor L) rkI2) (x, m) ∨ B = cre (rkM (rTor L) rkI2) (x, m)} : Set (OpD L))
  even : ∀ i, EvenOp (F.B0 i) ∧ EvenOp (F.B1 i)
  real0 : ∀ i β α, (sb.me (F.B0 i) β α).im = 0
  symm0 : ∀ i β α, sb.me (F.B0 i) β α = sb.me (F.B0 i) α β
  imag1 : ∀ i β α, (sb.me (F.B1 i) β α).re = 0
  cons : ∀ i B, (B = F.B0 i ∨ B = F.B1 i) → ∀ β α, sb.me B β α ≠ 0 →
    (∑ x, sb.up (β x) = ∑ x, sb.up (α x)) ∧ (∑ x, sb.dn (β x) = ∑ x, sb.dn (α x)) ∧
    ((F.X i).filter fun x => sb.odd (β x)).card % 2 = ((F.X i).filter fun x => sb.odd (α x)).card % 2
  flow : ∀ i B, (B = F.B0 i ∨ B = F.B1 i) → ∀ β α, sb.me B β α ≠ 0 → ∀ up ∈ [sb.up, sb.dn], ∃ φ : Edge L → ℤ,
    (∀ e, φ e ≠ 0 → eset L e ⊆ F.X i) ∧ (∑ e, |φ e| ≤ n) ∧
    ∀ x, up (β x) - up (α x) = (∑ e, if step L e.2 e.1 = x then φ e else 0) - ∑ e, if e.1 = x then φ e else 0

/-- the unitary of a permutation of plaquettes with internal labels fixed -/
def IsPermU (π : Equiv.Perm (Tor L)) (U : OpD L) : Prop :=
  Uᴴ * U = 1 ∧ (∀ x m, U * ann (rkM (rTor L) rkI2) (x, m) = ann (rkM (rTor L) rkI2) (π x, m) * U) ∧
  U *ᵥ Pi.single ∅ 1 = Pi.single ∅ 1
/-- item 8 at `h = 0` -/
def Cov (F : AFam (Tor L) (Finset (Tor L × I2))) : Prop :=
  ∀ π : Equiv.Perm (Tor L), (∀ x y, Adj L x y ↔ Adj L (π x) (π y)) → ∀ U, IsPermU L π U →
    ∃ σ : Equiv.Perm F.ι, ∀ i, F.X (σ i) = (F.X i).image π ∧ F.B0 (σ i) * U = U * F.B0 i

/-- `φ_e = v₀ + f(q_x+q_y)` in layer `k`, `q_x = (𝒩_x-2)/2` -/
def phi (k : Fin 2) (v0 f : ℝ) (e : Edge L) : OpD L :=
  (v0 : ℂ) • 1 + ((f/2 : ℝ) : ℂ) • (Ntot (lk L k) e.1 + Ntot (lk L k) (step L e.2 e.1) - (4:ℂ) • 1)

open Classical in
/-- **Lemma A.5**, all eight items, at `r = r_*`, for every even `L ≥ 4` and `0 < ε ≤ 10⁻⁵`.
`as = a_* = 2|J_*|`, `t = ε²`, `g = 0.0180/a_*`. The families are chosen before `h`. `C` is not an existential: its
entries are given. Item 8 is encoded at `h = 0` only (NOT ENCODED: transport of `c_e` and orientations at `h ≠ 0`). -/
def A_5 : Prop := ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ (d : Loc), d.OK → ∀ (sb : SiteBasis d) (r Js v0 f ε : ℝ), IsRoot r →
  IsJ d r Js → (∀ a b : Bool, SecOrd d r a b a b (v0 + f * ((if a then 1 else 0) + (if b then 1 else 0)))) →
  0 < ε → ε ≤ 1e-5 →
  ∀ (D : ∀ k, RotData L (lk L k) d), (∀ k, (D k).r = r) → ∀ (Hr : Fin 2 → OpD L), (∀ k, (D k).IsHr ε (Hr k)) →
  ∀ ce : Edge L → ℝ, (∀ e, |ce e| ≤ 1) →
  let as := 2 * |Js|
  let A : OpD L := ((1 / (as * ε^2) : ℝ) : ℂ) • ∑ x, ∑ k, hh (lk L k) d x
  let mH : ℂ → OpD L := fun h =>
    - ∑ k, ((1 / (as * ε^2) : ℝ) : ℂ) • (Hr k - (ε:ℂ)^2 • ∑ e, phi L k v0 f e) + h • ∑ e : Edge L, (ce e : ℂ) • JJ (rTor L) d e.1 (step L e.2 e.1)
  -- item 1
  (∃ en : (Tor L → Lab) → ℝ, (∀ β α, sb.me A β α = if β = α then (en α : ℂ) else 0) ∧
    (∀ α, (∀ x, sb.IsSucc (α x)) → en α = 0) ∧
    ∀ α, 0.0180 / as / ε^2 * (Finset.univ.filter fun x => ¬ sb.IsSucc (α x)).card ≤ en α) ∧
  ∃ (C : Edge L → ℂ → OpD L) (D1 D2 : AFam (Tor L) (Finset (Tor L × I2))) (V : ℕ → AFam (Tor L) (Finset (Tor L × I2))),
    -- (A16)
    (∀ h, HasSum (fun n => (V n).sum h) (mH h + A - ∑ e, C e h - D1.sum h - D2.sum h)) ∧
    -- item 2: the entries are those of (A17), hence `C = PCP`
    (∀ e h β α, sb.me (C e h) β α = if (∀ z, z ≠ e.1 → z ≠ step L e.2 e.1 → β z = α z)
      then sb.Centry (ce e) h (α e.1) (α (step L e.2 e.1)) (β e.1) (β (step L e.2 e.1)) else 0) ∧
    -- item 3
    LetterOK L sb 1 D1 ∧ LetterOK L sb 2 D2 ∧ D1.LocLe (4e5 / ε) ∧ D2.LocLe 7e8 ∧
    (∀ F ∈ [D1, D2], ∀ i Pr, IsPXD (rTor L) d (F.X i) Pr →
      (1 - Pr) * F.B0 i * (1 - Pr) = F.B0 i ∧ (1 - Pr) * F.B1 i * (1 - Pr) = F.B1 i) ∧
    -- item 4 (`V n` has degree `n + 3`)
    (∀ n, LetterOK L sb (n+3) (V n) ∧ (V n).LocLe ((6e4)^(n+3) * ε^(n+1))) ∧
    -- item 8
    Cov L D1 ∧ Cov L D2 ∧ ∀ n, Cov L (V n)
end torus

/-- **Lemma A.6**, in the occupation basis (a product basis with definite parities). The local entry on `X` is the entry
between states empty off `X`, for which the sign (A19) is `+1`. -/
def A_6 : Prop := ∀ (P I : Type) [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] (rP : P → ℕ) (rI : I → ℕ),
  Function.Injective rP → Function.Injective rI → (∀ i, rI i < 16) → ∀ (X : Finset P) (B : Op (P × I)),
  B ∈ Algebra.adjoin ℂ ({B | ∃ x ∈ X, ∃ i, B = ann (rkM rP rI) (x, i) ∨ B = cre (rkM rP rI) (x, i)} : Set (Op (P × I))) →
  EvenOp B → ∀ T S : Finset (P × I),
  let π := fun (S : Finset (P × I)) (x : P) => (S.filter fun m => m.1 = x).card
  let res := fun (S : Finset (P × I)) => S.filter fun m => m.1 ∈ X
  B T S = if T.filter (fun m => m.1 ∉ X) = S.filter (fun m => m.1 ∉ X) then
    (-1)^(∑ x ∈ X, (π T x + π S x) * ∑ y ∈ Finset.univ.filter (fun y => y ∉ X ∧ rP y < rP x), π S y) * B (res T) (res S) else 0

/-- item 2 of A.5: at `h = 0` the entry is `½` on the moves (A17) and zero otherwise, given distinct labels. -/
theorem Centry_zero {d : Loc} (sb : SiteBasis d) (ce : ℝ) (i j i' j' : Lab) :
    sb.Centry ce 0 i j i' j' = if ∃ k, sb.Up k i j i' j' ∨ sb.Up k i' j' i j then 1/2 else 0 := by
  have hd := sb.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hd
  -- at most one of the four indicators is nonzero
  have ex : ∀ k, sb.Up k i j i' j' → ¬ sb.Up (!k) i j i' j' ∧ ¬ sb.Up k i' j' i j ∧ ¬ sb.Up (!k) i' j' i j := by
    intro k hk
    unfold SiteBasis.Up at hk ⊢
    cases k <;> rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp_all [eq_comm]
  have ex' : ∀ k, sb.Up k i' j' i j → ¬ sb.Up (!k) i' j' i j := by
    intro k hk
    unfold SiteBasis.Up at hk ⊢
    cases k <;> rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp_all [eq_comm]
  have a1 := ex true; have a2 := ex false; have a3 := ex' true
  simp only [Bool.not_true, Bool.not_false] at a1 a2 a3
  unfold SiteBasis.Centry
  simp only [Fintype.sum_bool, mul_zero, zero_mul, add_zero, sub_zero, mul_one, Bool.exists_bool]
  by_cases b1 : sb.Up true i j i' j' <;> by_cases b2 : sb.Up false i j i' j' <;>
    by_cases b3 : sb.Up true i' j' i j <;> by_cases b4 : sb.Up false i' j' i j <;> simp_all

#print axioms Centry_zero
end FH.A
