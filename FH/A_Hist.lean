/-
FH.A_Hist: Lemmas A.7-A.11 of the working text.md (lines 345-447), the parts that can be separated from the construction of the
space of marked configurations. 
NOT ENCODED: (A20) itself (Lemma A.7) and A.10(1),(5). They need the measure space of marked configurations and ordinary
paths. What is proved here: the sign factorisation of A.7; the slab inequality of A.8 in integrated form; A.9 from (A22);
A.10(2),(3) from (A25) and the count of connected sets; A.11 for the piecewise constant histories of one component.
-/
import FH.A_Arith
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace FH.A.Hist
open scoped ENNReal

/-! ## A.7: signs -/
section signs
variable {S : Type} [Fintype S] [LinearOrder S]
/-- `I_{BC} = Σ_{x>y} π^B_x π^C_y` -/
def II (a b : S → ZMod 2) : ZMod 2 := ∑ x, ∑ y, if y < x then a x * b y else 0

/-- At a vertex of `C`: its `B`-part `Σ_{x>y} Δπ^C_x π^B_y` equals `ΔI_{BC} = Σ_{x>y} π^B_x Δπ^C_y`,
because the letter is even and `π^B = 0` where `Δπ^C ≠ 0`. -/
theorem vertex_C (πB Δ : S → ZMod 2) (hdisj : ∀ x, πB x * Δ x = 0) (heven : ∑ x, Δ x = 0) :
    II Δ πB = II πB Δ := by
  have h : II Δ πB + II πB Δ = (∑ x, Δ x) * ∑ y, πB y := by
    have e1 : II πB Δ = ∑ x, ∑ y, if x < y then πB y * Δ x else 0 := by unfold II; rw [Finset.sum_comm]
    rw [e1, Finset.sum_mul_sum]; unfold II
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | h | h
    · rw [if_neg h.not_gt, if_pos h]; ring
    · subst h; rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), mul_comm, hdisj]; ring
    · rw [if_pos h, if_neg h.not_gt]; ring
  rw [heven, zero_mul] at h
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 _ _ h

/-- One step of the pair `(π^B, π^C)`: a vertex of `B` or a vertex of `C`, even, not touching the other component. `σ` is
the cross exponent of (A19). -/
inductive Step : (S → ZMod 2) × (S → ZMod 2) → (S → ZMod 2) × (S → ZMod 2) → ZMod 2 → Prop
  | B (b c Δ) : Step (b, c) (b + Δ, c) (II Δ c)
  | C (b c Δ) : (∀ x, b x * Δ x = 0) → ∑ x, Δ x = 0 → Step (b, c) (b, c + Δ) (II Δ b)

theorem step_eq {p q : (S → ZMod 2) × (S → ZMod 2)} {σ} (h : Step p q σ) : σ = II q.1 q.2 - II p.1 p.2 := by
  cases h with
  | B b c Δ => simp only [II, Pi.add_apply, ← Finset.sum_sub_distrib]
               refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
               split_ifs <;> ring
  | C b c Δ h1 h2 =>
    rw [vertex_C b Δ h1 h2]
    simp only [II, Pi.add_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring

/-- **The signs of Lemma A.7.** All cross exponents of two components sum to zero around the period (also between
successful end vectors, where the two parities are zero at both ends). -/
theorem A_7_signs (n : ℕ) (p : ℕ → (S → ZMod 2) × (S → ZMod 2)) (σ : ℕ → ZMod 2)
    (h : ∀ k < n, Step (p k) (p (k+1)) (σ k)) (hper : p n = p 0) : ∑ k ∈ Finset.range n, σ k = 0 := by
  rw [Finset.sum_congr rfl fun k hk => step_eq (h k (Finset.mem_range.1 hk)),
    Finset.sum_range_sub (fun k => II (p k).1 (p k).2), hper, sub_self]
end signs

/-! ## A.8: the differential inequality of one slab -/
/-- `F' ≤ cF` on `[0,τ]` gives `F(τ) ≤ F(0) e^{cτ}`. -/
theorem slab {F F' : ℝ → ℝ} {c τ : ℝ} (hτ : 0 ≤ τ) (hd : ∀ u, HasDerivAt F (F' u) u) (h : ∀ u ∈ Set.Icc 0 τ, F' u ≤ c * F u) :
    F τ ≤ F 0 * Real.exp (c * τ) := by
  have hG : ∀ u, HasDerivAt (fun u => F u * Real.exp (-c*u)) (F' u * Real.exp (-c*u) + F u * (Real.exp (-c*u) * (-c*1))) u :=
    fun u => (hd u).mul (((hasDerivAt_id u).const_mul (-c)).exp)
  have hanti : AntitoneOn (fun u => F u * Real.exp (-c*u)) (Set.Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun u _ => (hG u).continuousAt.continuousWithinAt)
      (fun u _ => (hG u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [(hG u).deriv]
    have h1 := h u (interior_subset hu)
    have h2 := Real.exp_pos (-c*u)
    nlinarith
  have := hanti (Set.left_mem_Icc.2 hτ) (Set.right_mem_Icc.2 hτ) hτ
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  calc F τ = F τ * Real.exp (-c*τ) * Real.exp (c*τ) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

/-! ## A.8-A.10: the book -/

/-- the data of one footprint: configurations with their absolute measure `ν_Z`, `d_tot`, `T_f` -/
structure Foot where
  Ω : Type
  mΩ : MeasurableSpace Ω
  ν : MeasureTheory.Measure Ω
  d : Ω → ℕ
  T : Ω → ℝ
  n : ℕ                 -- `|Z|`
  hT : ∀ ω, 0 ≤ T ω
  hn : 1 ≤ n
attribute [instance] Foot.mΩ

/-- (A22) for `Z`, `gt = g/t` -/
def A22 (F : Foot) (al lam gt : ℝ) : Prop :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (al*lam*(F.n + F.d ω) + gt * F.T ω / 4)) ∂F.ν ≤ ENNReal.ofReal (Real.exp (-(al*lam*F.n)))
/-- (A24) -/
def kZ (F : Foot) (Cs τ : ℝ) (ω : F.Ω) : ℝ := (⌈Cs * (F.d ω + F.T ω / τ)⌉ : ℝ) + F.n
/-- `Γ_Z` with extra factor `X` -/
def Gam (F : Foot) (κ Cs τ gt : ℝ) (X : F.Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (κ * kZ F Cs τ ω + gt * F.T ω / 16)) * X ω ∂F.ν

/-- **Lemma A.9**, from (A22). `X` = product of the extra factors, at most `e^{c₁ d_tot + c₂ T_f}`. -/
theorem A_9 (F : Foot) {al lam κ Cs c₁ c₂ gt τ : ℝ} (hκ : 0 < κ) (h22 : A22 F al lam gt) (X : F.Ω → ℝ≥0∞)
    (hX : ∀ ω, X ω ≤ ENNReal.ofReal (Real.exp (c₁ * F.d ω + c₂ * F.T ω)))
    (h1 : 2*κ ≤ al*lam) (h2 : κ*Cs + c₁ ≤ al*lam) (h3 : κ*Cs/τ + c₂ ≤ 3*gt/16) :
    Gam F κ Cs τ gt X ≤ ENNReal.ofReal (Real.exp (-(al*lam*F.n))) := by
  refine le_trans (MeasureTheory.lintegral_mono fun ω => ?_) h22
  calc _ ≤ ENNReal.ofReal (Real.exp (κ * kZ F Cs τ ω + gt * F.T ω / 16)) * ENNReal.ofReal (Real.exp (c₁ * F.d ω + c₂ * F.T ω)) :=
        mul_le_mul' le_rfl (hX ω)
    _ = ENNReal.ofReal (Real.exp (κ * kZ F Cs τ ω + gt * F.T ω / 16 + (c₁ * F.d ω + c₂ * F.T ω))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := Num.A_9_exponent (Cs := Cs) (c₁ := c₁) (c₂ := c₂) (dt := F.d ω) F.hn hκ (F.hT ω) h1 h2 h3
        unfold kZ; linarith

/-! ### A.10(3) -/
section count
variable {C : Type} [DecidableEq C]
def CConn (adj : C → C → Prop) (Z : Finset C) : Prop :=
  Z.Nonempty ∧ ∀ x ∈ Z, ∀ y ∈ Z, Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ adj a b) x y
/-- "there are at most `36^{m-1}` such sets" (graph of degree at most 6); a statement, not proved here -/
def CountConn (adj : C → C → Prop) : Prop := ∀ (z : C) (m : ℕ), 1 ≤ m → ∀ 𝒵 : Finset (Finset C),
  (∀ Z ∈ 𝒵, CConn adj Z ∧ z ∈ Z ∧ Z.card = m) → 𝒵.card ≤ 36^(m-1)

/-- the sum over connected `Z ∋ z` of `Γ_Z e^{λ₀|Z|}` -/
theorem one_cell (adj : C → C → Prop) (hc : CountConn adj) (Γ : Finset C → ℝ) {lam0 al : ℝ}
    (hΓ : ∀ Z, Γ Z ≤ Real.exp (-(al * Z.card))) (h : lam0 + Real.log 38 ≤ al) (z : C) (𝒵 : Finset (Finset C))
    (h𝒵 : ∀ Z ∈ 𝒵, CConn adj Z ∧ z ∈ Z) : ∑ Z ∈ 𝒵, Γ Z * Real.exp (lam0 * Z.card) ≤ 1/2 := by
  classical
  set q := Real.exp (lam0 - al) with hq
  obtain ⟨hs, hle⟩ := Num.A_10_sum h
  have hq0 : 0 < q := Real.exp_pos _
  have b1 : ∀ Z ∈ 𝒵, Γ Z * Real.exp (lam0 * Z.card) ≤ q ^ Z.card := fun Z _ => by
    calc _ ≤ Real.exp (-(al * Z.card)) * Real.exp (lam0 * Z.card) := by gcongr; exact hΓ Z
      _ = q ^ Z.card := by rw [hq, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  refine (Finset.sum_le_sum b1).trans ?_
  set N := 𝒵.sup Finset.card
  have hcard : ∀ Z ∈ 𝒵, Z.card - 1 ∈ Finset.range (N+1) := fun Z hZ => by
    have : Z.card ≤ N := Finset.le_sup (f := Finset.card) hZ
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  have b2 : ∀ m ∈ Finset.range (N+1), ∑ Z ∈ 𝒵.filter (fun Z => Z.card - 1 = m), q ^ Z.card ≤ (36:ℝ)^m * q^(m+1) := fun m _ => by
    have hc' : ∀ Z ∈ 𝒵.filter (fun Z => Z.card - 1 = m), Z.card = m + 1 := fun Z hZ => by
      have h1 := (Finset.mem_filter.1 hZ).2
      have h2 := Finset.card_pos.2 ⟨z, (h𝒵 Z (Finset.mem_filter.1 hZ).1).2⟩
      omega
    rw [Finset.sum_congr rfl fun Z hZ => by rw [hc' Z hZ], Finset.sum_const, nsmul_eq_mul]
    have := hc z (m+1) (by omega) (𝒵.filter fun Z => Z.card - 1 = m) fun Z hZ =>
      ⟨(h𝒵 Z (Finset.mem_filter.1 hZ).1).1, (h𝒵 Z (Finset.mem_filter.1 hZ).1).2, hc' Z hZ⟩
    rw [Nat.add_sub_cancel] at this
    have h3 : (((𝒵.filter fun Z => Z.card - 1 = m).card : ℕ) : ℝ) ≤ 36^m := by exact_mod_cast this
    gcongr
  refine (Finset.sum_le_sum b2).trans ?_
  have h4 := sum_le_hasSum (Finset.range (N+1)) (fun i _ => by positivity) hs
  have h5 : ∑ m ∈ Finset.range (N+1), 2 * (36:ℝ)^m * q^(m+1) = 2 * ∑ m ∈ Finset.range (N+1), (36:ℝ)^m * q^(m+1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [← hq] at h4 hle
  linarith

/-- **Lemma A.10(3)**, `B₀ ≤ 1`, from the count: a cell lies in `Z`, a midpoint of `{a,b}` has `a ∈ Z` or `b ∈ Z`. The
family `𝒵` is any finite set of connected `Z` with `z ∈ S_Z`. Hypothesis (A28). -/
theorem A_10_3 (adj : C → C → Prop) (hc : CountConn adj) (Γ : Finset C → ℝ) {lam0 al : ℝ}
    (hΓ : ∀ Z, Γ Z ≤ Real.exp (-(al * Z.card))) (h : lam0 + Real.log 38 ≤ al) (a b : C) (𝒵 : Finset (Finset C))
    (h𝒵 : ∀ Z ∈ 𝒵, CConn adj Z ∧ (a ∈ Z ∨ b ∈ Z)) : ∑ Z ∈ 𝒵, Γ Z * Real.exp (lam0 * Z.card) ≤ 1 := by
  classical
  have h1 := one_cell adj hc Γ hΓ h a (𝒵.filter fun Z => a ∈ Z) fun Z hZ =>
    ⟨(h𝒵 Z (Finset.mem_filter.1 hZ).1).1, (Finset.mem_filter.1 hZ).2⟩
  have h2 := one_cell adj hc Γ hΓ h b (𝒵.filter fun Z => ¬ a ∈ Z) fun Z hZ =>
    ⟨(h𝒵 Z (Finset.mem_filter.1 hZ).1).1, ((h𝒵 Z (Finset.mem_filter.1 hZ).1).2).resolve_left (Finset.mem_filter.1 hZ).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not 𝒵 (fun Z => a ∈ Z)]; linarith
end count

/-! ## A.11 -/
/-- A component in one period: `K ≥ 1` pieces between its vertices, of lengths `len k`, with `S_x` and the failed sites.
`cons`: every letter preserves the total of `S_x`, and sites changing at a vertex belong to the component. -/
structure Comp (S : Type) [Fintype S] (K : ℕ) where
  len : ℕ → ℝ
  failed : ℕ → Finset S
  Sx : ℕ → S → ℤ
  len_nonneg : ∀ k, 0 ≤ len k
  bound : ∀ k x, |Sx k x| ≤ 8
  zero : ∀ k x, x ∉ failed k → Sx k x = 0
  cons : ∀ k, k + 1 < K → ∑ x, Sx (k+1) x = ∑ x, Sx k x

variable {S : Type} [Fintype S] {K : ℕ}
def Comp.Tf (c : Comp S K) : ℝ := ∑ k ∈ Finset.range K, c.len k * (c.failed k).card
/-- `Θ_u = exp(u ∫ Σ_x S_x)` -/
def Comp.Θ (c : Comp S K) (u : ℝ) : ℝ := Real.exp (u * ∑ k ∈ Finset.range K, c.len k * ((∑ x, c.Sx k x : ℤ) : ℝ))

/-- **A.11(1)**: if at some time no site is failed (the footprint misses a slab), the factor is 1 for every `u`. -/
theorem A_11_1 (c : Comp S K) (u : ℝ) {j : ℕ} (hj : j < K) (hmiss : c.failed j = ∅) : c.Θ u = 1 := by
  have h0 : ∀ k < K, ∑ x, c.Sx k x = ∑ x, c.Sx 0 x := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [c.cons k hk, ih (by omega)]
  have hz : ∑ x, c.Sx j x = 0 := Finset.sum_eq_zero fun x _ => c.zero j x (by rw [hmiss]; simp)
  have : ∀ k ∈ Finset.range K, c.len k * ((∑ x, c.Sx k x : ℤ) : ℝ) = 0 := fun k hk => by
    rw [h0 k (Finset.mem_range.1 hk), ← h0 j hj, hz]; simp
  unfold Comp.Θ; rw [Finset.sum_eq_zero this, mul_zero, Real.exp_zero]

/-- **A.11(2)**: `Θ_u ≤ e^{gT_f/(16t)}` for `|u| ≤ u_* = g/(128t)`. Conservation is not needed. -/
theorem A_11_2 (c : Comp S K) {u g t : ℝ} (ht : 0 < t) (hu : |u| ≤ g/(128*t)) :
    c.Θ u ≤ Real.exp (g * c.Tf / (16*t)) := by
  have h1 : |∑ k ∈ Finset.range K, c.len k * ((∑ x, c.Sx k x : ℤ) : ℝ)| ≤ 8 * c.Tf := by
    unfold Comp.Tf; rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (c.len_nonneg k)]
    have h2 : |∑ x, c.Sx k x| ≤ 8 * (c.failed k).card := by
      rw [← Finset.sum_subset (Finset.subset_univ (c.failed k)) fun x _ hx => c.zero k x hx]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => c.bound k x).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]; linarith
    have h3 : |((∑ x, c.Sx k x : ℤ) : ℝ)| ≤ 8 * (c.failed k).card := by exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h3 (c.len_nonneg k)
    linarith
  have hT : 0 ≤ c.Tf := Finset.sum_nonneg fun k _ => mul_nonneg (c.len_nonneg k) (Nat.cast_nonneg _)
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  calc _ ≤ g/(128*t) * (8 * c.Tf) := mul_le_mul hu h1 (abs_nonneg _) ((abs_nonneg u).trans hu)
    _ = _ := by field_simp; ring

/-- **A.11(3)**: a footprint that meets all `M` slabs has at least `M = β/τ` cells. -/
theorem A_11_3 {S : Type} [DecidableEq S] {M : ℕ} (Z : Finset (S × Fin M)) (h : ∀ j, ∃ x, (x, j) ∈ Z) : M ≤ Z.card := by
  have : (Finset.univ : Finset (Fin M)) ⊆ Z.image Prod.snd := fun j _ => by
    obtain ⟨x, hx⟩ := h j; exact Finset.mem_image.2 ⟨_, hx, rfl⟩
  have := (Finset.card_le_card this).trans Finset.card_image_le
  simpa using this

#print axioms A_7_signs
#print axioms slab
#print axioms A_9
#print axioms A_10_3
#print axioms A_11_1
#print axioms A_11_2
#print axioms A_11_3
end FH.A.Hist
