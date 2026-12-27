/-
FH.HX_TS: the contraction identity of Lemma H.17 for the pure model in Fourier form, tested with an arbitrary operator `A` of charge 1: `contr`.
-/
import FH.HX_TR
import FH.HR_All

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section S
variable {L : ℕ} [NeZero L]
/-- symmetrised product -/
def sy (X Y : SOp L) : SOp L := (1/2:ℂ) • (X * Y + Y * X)
lemma sy_chg {k l : ℤ} {X Y : SOp L} (h : Chg k X) (h' : Chg l Y) : Chg (k + l) (sy X Y) := by
  unfold sy; have a := h.mul h'; have b := h'.mul h; rw [add_comm l k] at b
  refine Chg.smul ?_ _; unfold Chg at *; rw [brk_add', a, b, smul_add]
lemma sy_mom {k l : HI.Site L} {X Y : SOp L} (h : Mom k X) (h' : Mom l Y) : Mom (k + l) (sy X Y) := by
  unfold sy; have a := h.mul h'; have b := h'.mul h; rw [add_comm l k] at b
  refine Mom.smul ?_ _; intro c; rw [smul_add, ← a c, ← b c]; rfl
lemma sy_suml {ι : Type*} (s : Finset ι) (c : ι → ℂ) (X : ι → SOp L) (Y : SOp L) : sy (∑ i ∈ s, c i • X i) Y = ∑ i ∈ s, c i • sy (X i) Y := by
  unfold sy; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]
lemma sy_sumr {ι : Type*} (s : Finset ι) (c : ι → ℂ) (X : ι → SOp L) (Y : SOp L) : sy Y (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i • sy Y (X i) := by
  unfold sy; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]
variable (ρ : SOp L)
/-- `⟨B†½{V,b_z}⟩` -/
def cB (V : SOp L) (z : HI.Site L) : ℂ := ex ρ ((bq 0)ᴴ * sy V (bS L z))
def aP : ℂ := ex ρ ((bq 0)ᴴ * bq (0 : HI.Site L))
/-- `𝒢` tested with `A` -/
def Gc (A V : SOp L) (z : HI.Site L) : ℂ := aP ρ * ex ρ (Aᴴ * sy V (bS L z)ᴴ) - cB ρ V z * ex ρ (Aᴴ * (bS L z)ᴴ)
variable {ρ}
lemma cB_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (V : ι → SOp L) (z : HI.Site L) : cB ρ (∑ i ∈ s, c i • V i) z = ∑ i ∈ s, c i * cB ρ (V i) z := by
  unfold cB; rw [sy_suml, Finset.mul_sum, ex_sum']; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, ex_smul']
lemma Gc_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (V : ι → SOp L) (A : SOp L) (z : HI.Site L) : Gc ρ A (∑ i ∈ s, c i • V i) z = ∑ i ∈ s, c i * Gc ρ A (V i) z := by
  unfold Gc; rw [cB_sum, sy_suml, Finset.mul_sum, ex_sum', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, ex_smul']; ring
lemma Bb (hm : Mom 0 ρ) (z : HI.Site L) : ex ρ ((bq 0)ᴴ * bS L z) = aP ρ := by
  rw [bp_inv (b := bS L) z, Finset.mul_sum, ex_sum', Finset.sum_eq_single 0]
  · rw [mul_smul_comm, ex_smul', chi_symm, chi_zero, one_mul]; rfl
  · intro q _ h; rw [mul_smul_comm, ex_smul', ex_mom hm ((bp_mom 0).star.mul (bp_mom q)) (by simpa using h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma nx_b' (x : HI.Site L) : (nx x : SOp L) * bS L x = 0 := by
  have := congrArg conjTranspose (bs_nx (L := L) x); rwa [conjTranspose_mul, conjTranspose_conjTranspose, nx_h, conjTranspose_zero] at this
lemma b_nx' (x : HI.Site L) : bS L x * (nx x : SOp L) = bS L x := by
  have := congrArg conjTranspose (nx_bs (L := L) x); rwa [conjTranspose_mul, conjTranspose_conjTranspose, nx_h] at this
/-- on-site cancellation -/
lemma Gc_diag (hm : Mom 0 ρ) (A : SOp L) (ν : ℂ) (z : HI.Site L) : Gc ρ A (nx z - ν • 1) z = 0 := by
  have e1 : sy (nx z - ν • 1) (bS L z)ᴴ = (1/2 - ν) • (bS L z)ᴴ := by
    unfold sy; rw [sub_mul, mul_sub, nx_bs, bs_nx, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have e2 : sy (nx z - ν • 1) (bS L z) = (1/2 - ν) • bS L z := by
    unfold sy; rw [sub_mul, mul_sub, nx_b', b_nx', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  unfold Gc cB; rw [e1, e2, mul_smul_comm, mul_smul_comm, ex_smul', ex_smul', Bb hm]; ring

/-- two-layer weight -/
def Wc (V : SOp L) (o : ℂ) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := l1 V + l2 V - o • 1
lemma half_W (V P R : SOp L) (o : ℂ) : (1/2:ℂ) • (Wc V o * (P ⊗ₖ R) + (P ⊗ₖ R) * Wc V o) = sy V P ⊗ₖ R + P ⊗ₖ sy V R - o • (P ⊗ₖ R) := by
  unfold Wc l1 l2 sy; simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_kronecker_mul]
  rw [smul_kronecker, kronecker_smul, add_kronecker, kronecker_add]; module
variable {β μ : ℝ}
lemma ex_kr (P R A B : SOp L) : HI.gib β (two (Hm L μ)) ((A ⊗ₖ B)ᴴ * (P ⊗ₖ R)) = ex (rG β (Hm L μ)) (Aᴴ * P) * ex (rG β (Hm L μ)) (Bᴴ * R) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, gib_two (Hm_h μ), gib_rG, gib_rG]
/-- one edge -/
lemma edge {A V : SOp L} (hA : Chg 1 A) (hV : Chg 0 V) {o : ℂ} (e : Link L) (ho : o * aP (rG β (Hm L μ)) = cB (rG β (Hm L μ)) V e.fst + cB (rG β (Hm L μ)) V e.snd) :
    HI.gib β (two (Hm L μ)) ((A ⊗ₖ bq 0)ᴴ * ((1/2:ℂ) • (Wc V o * Je (bS L) e + Je (bS L) e * Wc V o))) =
      Complex.I * (Gc (rG β (Hm L μ)) A V e.fst - Gc (rG β (Hm L μ)) A V e.snd) := by
  have hm := rG_mom (L := L) β μ
  have hc := rG_chg (L := L) β μ
  set ρ := rG β (Hm L μ) with hρ
  set z := e.fst; set z' := e.snd
  have J : Je (bS L) e = Complex.I • (((bS L z)ᴴ ⊗ₖ bS L z' + bS L z' ⊗ₖ (bS L z)ᴴ) - (bS L z ⊗ₖ (bS L z')ᴴ + (bS L z')ᴴ ⊗ₖ bS L z)) := by
    show Complex.I • (_ - _) = _
    unfold l1 l2; simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    rfl
  have e1 : (1/2:ℂ) • (Wc V o * Je (bS L) e + Je (bS L) e * Wc V o) = Complex.I • (((1/2:ℂ) • (Wc V o * ((bS L z)ᴴ ⊗ₖ bS L z') + ((bS L z)ᴴ ⊗ₖ bS L z') * Wc V o) + (1/2:ℂ) • (Wc V o * (bS L z' ⊗ₖ (bS L z)ᴴ) + (bS L z' ⊗ₖ (bS L z)ᴴ) * Wc V o))
      - ((1/2:ℂ) • (Wc V o * (bS L z ⊗ₖ (bS L z')ᴴ) + (bS L z ⊗ₖ (bS L z')ᴴ) * Wc V o) + (1/2:ℂ) • (Wc V o * ((bS L z')ᴴ ⊗ₖ bS L z) + ((bS L z')ᴴ ⊗ₖ bS L z) * Wc V o))) := by
    rw [J, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, mul_add, add_mul]; module
  have z0 : ∀ y, ex ρ (Aᴴ * bS L y) = 0 := fun y => ex_chg hc (hA.star.mul (bS_chg y)) (by norm_num)
  have z1 : ∀ y, ex ρ (Aᴴ * sy V (bS L y)) = 0 := fun y => ex_chg hc (hA.star.mul (sy_chg hV (bS_chg y))) (by norm_num)
  have ga : ∀ X Y : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ, HI.gib β (two (Hm L μ)) (X - Y) = HI.gib β (two (Hm L μ)) X - HI.gib β (two (Hm L μ)) Y := fun X Y => by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, gib_add', gib_smul']; ring
  rw [e1, mul_smul_comm, gib_smul', half_W, half_W, half_W, half_W]
  simp only [mul_sub, mul_add, ga, gib_add', mul_smul_comm, gib_smul', ex_kr, ← hρ, z0, z1, Bb hm]
  have c1 : ex ρ ((bq 0)ᴴ * sy V (bS L z)) = cB ρ V z := rfl
  have c2 : ex ρ ((bq 0)ᴴ * sy V (bS L z')) = cB ρ V z' := rfl
  rw [c1, c2]; unfold Gc
  linear_combination (-(ex ρ (Aᴴ * (bS L z)ᴴ)) + ex ρ (Aᴴ * (bS L z')ᴴ)) * Complex.I * ho

/-! ## Summation over the edges -/
/-- `κ(q)²` in terms of characters -/
lemma kap2_chi (q : HI.Site L) : (kap2 q : ℂ) = ∑ j : Bool, (1 - chi q (e1 L j)) * (1 - conj (chi q (e1 L j))) := by
  unfold kap2; push_cast; refine Finset.sum_congr rfl fun j _ => ?_
  have : Complex.exp (Complex.I * (pj q j : ℂ)) = chi q (e1 L j) := by
    rw [chi_om, dt_e1]; unfold pj
    have h2 := exp_mom (L := L) (co q j) 1
    by_cases h1 : L = 1
    · subst h1
      have a : co q j = 0 := Subsingleton.elim _ _
      rw [a, om_zero]; unfold mom rep; simp
    · haveI : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
      rw [ZMod.val_one, Nat.cast_one, mul_one, mul_one] at h2; exact h2
  rw [this, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub, map_one]; ring
/-- multiplier of the kernel -/
def mk (lm : HI.Site L → ℝ) (j : Bool) (q : HI.Site L) : ℂ := if q = 0 then 0 else ((1 - lm q : ℝ):ℂ) * ((1 - chi q (e1 L j)) / (kap2 q : ℂ))
lemma mk_div {lm : HI.Site L → ℝ} (l0 : lm 0 = 1) (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (q : HI.Site L) :
    ∑ j, mk lm j q * (1 - conj (chi q (e1 L j))) = ((1 - lm q : ℝ):ℂ) := by
  unfold mk; by_cases h : q = 0
  · subst h; rw [l0]; simp
  · simp only [if_neg h]; have := kap2_chi q; have k : (kap2 q : ℂ) ≠ 0 := by exact_mod_cast hk q h
    have : ∀ j, ((1 - lm q : ℝ):ℂ) * ((1 - chi q (e1 L j)) / (kap2 q : ℂ)) * (1 - conj (chi q (e1 L j))) = ((1 - lm q : ℝ):ℂ) / (kap2 q : ℂ) * ((1 - chi q (e1 L j)) * (1 - conj (chi q (e1 L j)))) := fun j => by ring
    simp only [this]; rw [← Finset.mul_sum, ← kap2_chi, div_mul_cancel₀ _ k]
/-- the field `V_e` -/
def Vf (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) : SOp L := ∑ q, (mk lm e.2 q * chi q e.1) • nt ν (p + q)
/-- the contracted number -/
def Tn (ρ : SOp L) (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) (A : SOp L) : ℂ :=
  ∑ q, (lm q : ℂ) * (aP ρ * ex ρ (Aᴴ * sy (nt ν (p + q)) (bq q)ᴴ) - ex ρ ((bq 0)ᴴ * sy (nt ν (p + q)) (bq (-(p + q)))) * ex ρ (Aᴴ * (bq (-p))ᴴ))
/-- **(H35), (H36)** -/
theorem contr {ρ : SOp L} (hm : Mom 0 ρ) {ν : ℝ} {lm : HI.Site L → ℝ} (l0 : lm 0 = 1) (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (p : HI.Site L) (A : SOp L) :
    ∑ e : Link L, (Gc ρ A (Vf ν lm p e) e.fst - Gc ρ A (Vf ν lm p e) e.snd) = -((Nn L : ℂ) * Tn ρ ν lm p A) := by
  have a1 : ∀ e : Link L, Gc ρ A (Vf ν lm p e) e.fst = ∑ q, mk lm e.2 q * chi q e.1 * Gc ρ A (nt ν (p + q)) e.1 := fun e => Gc_sum _ _ _ _ _
  have a2 : ∀ e : Link L, Gc ρ A (Vf ν lm p e) e.snd = ∑ q, mk lm e.2 q * conj (chi q (e1 L e.2)) * chi q (e.1 + e1 L e.2) * Gc ρ A (nt ν (p + q)) (e.1 + e1 L e.2) := fun e => by
    unfold Vf; rw [Gc_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    have := chi_unit q (e1 L e.2)
    show mk lm e.2 q * chi q e.1 * Gc ρ A (nt ν (p + q)) (e.1 + e1 L e.2) = _
    rw [chi_add]; linear_combination (-(mk lm e.2 q * chi q e.1 * Gc ρ A (nt ν (p + q)) (e.1 + e1 L e.2))) * this
  rw [Finset.sum_sub_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [a1, a2]
  have a3 : ∀ j : Bool, ∑ x : HI.Site L, ∑ q, mk lm j q * conj (chi q (e1 L j)) * chi q (x + e1 L j) * Gc ρ A (nt ν (p + q)) (x + e1 L j) = ∑ x : HI.Site L, ∑ q, mk lm j q * conj (chi q (e1 L j)) * chi q x * Gc ρ A (nt ν (p + q)) x := fun j =>
    Equiv.sum_comp (Equiv.addRight (e1 L j)) fun x => ∑ q, mk lm j q * conj (chi q (e1 L j)) * chi q x * Gc ρ A (nt ν (p + q)) x
  simp only [a3]
  rw [← Finset.sum_sub_distrib]; simp only [← Finset.sum_sub_distrib]
  have a4 : ∑ j : Bool, ∑ x : HI.Site L, ∑ q, (mk lm j q * chi q x * Gc ρ A (nt ν (p + q)) x - mk lm j q * conj (chi q (e1 L j)) * chi q x * Gc ρ A (nt ν (p + q)) x) =
      ∑ x : HI.Site L, ∑ q, ((1 - lm q : ℝ):ℂ) * chi q x * Gc ρ A (nt ν (p + q)) x := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mk_div l0 hk q, Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [a4]
  have a5 : ∀ x : HI.Site L, ∑ q, chi q x * Gc ρ A (nt ν (p + q)) x = 0 := fun x => by
    rw [← Gc_sum]
    have : ∑ q, chi q x • nt ν (p + q) = conj (chi p x) • ((nx x : SOp L) - (ν:ℂ) • 1) := by
      rw [nt_inv, ← Equiv.sum_comp (Equiv.addLeft p) (fun k => chi k x • nt ν k), Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      show _ = conj (chi p x) • chi (p + q) x • nt ν (p + q)
      rw [smul_smul, chi_add', ← mul_assoc, chi_unit, one_mul]
    rw [this]
    have := Gc_sum (ρ := ρ) (Finset.univ : Finset Unit) (fun _ => conj (chi p x)) (fun _ => (nx x : SOp L) - (ν:ℂ) • 1) A x
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at this; rw [this, Gc_diag hm, mul_zero]
  have a6 : ∀ x : HI.Site L, ∑ q, ((1 - lm q : ℝ):ℂ) * chi q x * Gc ρ A (nt ν (p + q)) x = -∑ q, (lm q : ℂ) * (chi q x * Gc ρ A (nt ν (p + q)) x) := fun x => by
    have := a5 x; rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]; refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) this; push_cast; ring
  simp only [a6]; rw [Finset.sum_neg_distrib, Finset.sum_comm]; congr 1
  unfold Tn; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]; congr 1
  -- one momentum
  set k := p + q with hkk
  have cb : ∀ x, cB ρ (nt ν k) x = conj (chi k x) * ex ρ ((bq 0)ᴴ * sy (nt ν k) (bq (-k))) := fun x => by
    unfold cB; rw [bp_inv (b := bS L) x, sy_sumr, Finset.mul_sum, ex_sum', Finset.sum_eq_single (-k)]
    · rw [mul_smul_comm, ex_smul', chi_negl]
    · intro r _ hr; rw [mul_smul_comm, ex_smul', ex_mom hm ((bp_mom 0).star.mul (sy_mom (nt_mom ν k) (bp_mom r))) (by rw [neg_zero, zero_add]; exact fun h => hr (eq_neg_of_add_eq_zero_right h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s1 : ∑ x, chi q x * ex ρ (Aᴴ * sy (nt ν k) (bS L x)ᴴ) = (Nn L : ℂ) * ex ρ (Aᴴ * sy (nt ν k) (bq q)ᴴ) := by
    rw [bqs, Finset.smul_sum]; simp only [smul_smul]; rw [sy_sumr, Finset.mul_sum, ex_sum', Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, ex_smul', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ NnC, one_mul]
  have s2 : ∑ x, conj (chi p x) * ex ρ (Aᴴ * (bS L x)ᴴ) = (Nn L : ℂ) * ex ρ (Aᴴ * (bq (-p))ᴴ) := by
    rw [bqs, mul_smul_comm, ex_smul', ← mul_assoc, mul_inv_cancel₀ NnC, one_mul, Finset.mul_sum, ex_sum']; refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, ex_smul', chi_negl]
  have : ∀ x, chi q x * Gc ρ A (nt ν k) x = aP ρ * (chi q x * ex ρ (Aᴴ * sy (nt ν k) (bS L x)ᴴ)) - ex ρ ((bq 0)ᴴ * sy (nt ν k) (bq (-k))) * (conj (chi p x) * ex ρ (Aᴴ * (bS L x)ᴴ)) := fun x => by
    unfold Gc; rw [cb, hkk, chi_add', map_mul]
    linear_combination (-(conj (chi p x) * ex ρ ((bq 0)ᴴ * sy (nt ν (p + q)) (bq (-(p + q)))) * ex ρ (Aᴴ * (bS L x)ᴴ))) * chi_unit q x
  simp only [this]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s1, s2]; ring
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.contr
#print axioms FH.HX.Pm.edge
