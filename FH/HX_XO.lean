/-
FH.HX_XO: the contraction identity (Lemma H.17) for an abstract system (`contr`, `edge`); port of FH.HX_TS.
-/
import FH.HX_XN
import FH.HX_TS

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (mk_div kap2_chi)
open FH.HX.Pm (brk_star mul3)

section S
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
/-- symmetrised product -/
def sy (X Y : Matrix n n ℂ) : Matrix n n ℂ := (1/2:ℂ) • (X * Y + Y * X)
lemma sy_chg {k l : ℤ} {X Y : Matrix n n ℂ} (h : Chg L k X) (h' : Chg L l Y) : Chg L (k + l) (sy X Y) := by
  unfold sy; have a := h.mul h'; have b := h'.mul h; rw [add_comm l k] at b
  refine Chg.smul ?_ _; unfold Chg at *; rw [brk_add', a, b, smul_add]
lemma sy_mom {k l : HI.Site L} {X Y : Matrix n n ℂ} (h : Mom k X) (h' : Mom l Y) : Mom (k + l) (sy X Y) := by
  unfold sy; have a := h.mul h'; have b := h'.mul h; rw [add_comm l k] at b
  refine Mom.smul ?_ _; intro c; rw [smul_add, ← a c, ← b c, mul_add, add_mul]
lemma sy_suml {ι : Type*} (s : Finset ι) (c : ι → ℂ) (X : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) : sy (∑ i ∈ s, c i • X i) Y = ∑ i ∈ s, c i • sy (X i) Y := by
  unfold sy; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]
lemma sy_sumr {ι : Type*} (s : Finset ι) (c : ι → ℂ) (X : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) : sy Y (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i • sy Y (X i) := by
  unfold sy; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]
def aP (L : ℕ) [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n] (ρ : Matrix n n ℂ) : ℂ := ex ρ ((bq n (0 : HI.Site L))ᴴ * bq n (0 : HI.Site L))
variable (ρ : Matrix n n ℂ)
/-- `⟨B†½{V,b_z}⟩` -/
def cB (V : Matrix n n ℂ) (z : HI.Site L) : ℂ := ex ρ ((bq n (0 : HI.Site L))ᴴ * sy V (bs L n z))
/-- `𝒢` tested with `A` -/
def Gc (A V : Matrix n n ℂ) (z : HI.Site L) : ℂ := aP L ρ * ex ρ (Aᴴ * sy V (bs L n z)ᴴ) - cB ρ V z * ex ρ (Aᴴ * (bs L n z)ᴴ)
variable {ρ}
lemma cB_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (V : ι → Matrix n n ℂ) (z : HI.Site L) : cB ρ (∑ i ∈ s, c i • V i) z = ∑ i ∈ s, c i * cB ρ (V i) z := by
  unfold cB; rw [sy_suml, Finset.mul_sum, ex_sum']; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, ex_smul']
lemma Gc_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (V : ι → Matrix n n ℂ) (A : Matrix n n ℂ) (z : HI.Site L) : Gc ρ A (∑ i ∈ s, c i • V i) z = ∑ i ∈ s, c i * Gc ρ A (V i) z := by
  unfold Gc; rw [cB_sum, sy_suml, Finset.mul_sum, ex_sum', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, ex_smul']; ring
lemma Bb (hm : Mom (0 : HI.Site L) ρ) (z : HI.Site L) : ex ρ ((bq n (0 : HI.Site L))ᴴ * bs L n z) = aP L ρ := by
  rw [bp_inv (b := bs L n) z, Finset.mul_sum, ex_sum', Finset.sum_eq_single 0]
  · rw [mul_smul_comm, ex_smul', chi_symm, chi_zero, one_mul]; rfl
  · intro q _ h; rw [mul_smul_comm, ex_smul', ex_mom hm ((bp_mom 0).star.mul (bp_mom q)) (by simpa using h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma nx_b' (x : HI.Site L) : (nx n x : Matrix n n ℂ) * bs L n x = 0 := by
  have := congrArg conjTranspose (bs_nx (L := L) (n := n) x); rwa [conjTranspose_mul, conjTranspose_conjTranspose, nx_h, conjTranspose_zero] at this
lemma b_nx' (x : HI.Site L) : bs L n x * (nx n x : Matrix n n ℂ) = bs L n x := by
  have := congrArg conjTranspose (nx_bs (L := L) (n := n) x); rwa [conjTranspose_mul, conjTranspose_conjTranspose, nx_h] at this
/-- on-site cancellation -/
lemma Gc_diag (hm : Mom (0 : HI.Site L) ρ) (A : Matrix n n ℂ) (ν : ℂ) (z : HI.Site L) : Gc ρ A (nx n z - ν • 1) z = 0 := by
  have e1 : sy (nx n z - ν • 1) (bs L n z)ᴴ = (1/2 - ν) • (bs L n z)ᴴ := by
    unfold sy; rw [sub_mul, mul_sub, nx_bs, bs_nx, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have e2 : sy (nx n z - ν • 1) (bs L n z) = (1/2 - ν) • bs L n z := by
    unfold sy; rw [sub_mul, mul_sub, nx_b', b_nx', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  unfold Gc cB; rw [e1, e2, mul_smul_comm, mul_smul_comm, ex_smul', ex_smul', Bb hm]; ring

/-- two-layer weight -/
def Wc (V : Matrix n n ℂ) (o : ℂ) : Matrix (n × n) (n × n) ℂ := l1 V + l2 V - o • 1
lemma half_W (V P R : Matrix n n ℂ) (o : ℂ) : (1/2:ℂ) • (Wc V o * (P ⊗ₖ R) + (P ⊗ₖ R) * Wc V o) = sy V P ⊗ₖ R + P ⊗ₖ sy V R - o • (P ⊗ₖ R) := by
  unfold Wc l1 l2 sy; simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_kronecker_mul]
  rw [smul_kronecker, kronecker_smul, add_kronecker, kronecker_add]; module
variable {β : ℝ}
lemma ex_kr (P R A B : Matrix n n ℂ) : HI.gib β (two (Hs L n)) ((A ⊗ₖ B)ᴴ * (P ⊗ₖ R)) = ex (rG β (Hs L n)) (Aᴴ * P) * ex (rG β (Hs L n)) (Bᴴ * R) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, gib_two Hs_h, gib_rG, gib_rG]
/-- one edge -/
lemma edge {A V : Matrix n n ℂ} (hA : Chg L 1 A) (hV : Chg L 0 V) {o : ℂ} (e : Link L) (ho : o * aP L (rG β (Hs L n)) = cB (rG β (Hs L n)) V e.fst + cB (rG β (Hs L n)) V e.snd) :
    HI.gib β (two (Hs L n)) ((A ⊗ₖ bq n (0 : HI.Site L))ᴴ * ((1/2:ℂ) • (Wc V o * Je (bs L n) e + Je (bs L n) e * Wc V o))) =
      Complex.I * (Gc (rG β (Hs L n)) A V e.fst - Gc (rG β (Hs L n)) A V e.snd) := by
  have hm := rG_mom (L := L) (n := n) β
  have hc := rG_chg (L := L) (n := n) β
  set ρ := rG β (Hs L n) with hρ
  set z := e.fst; set z' := e.snd
  have J : Je (bs L n) e = Complex.I • (((bs L n z)ᴴ ⊗ₖ bs L n z' + bs L n z' ⊗ₖ (bs L n z)ᴴ) - (bs L n z ⊗ₖ (bs L n z')ᴴ + (bs L n z')ᴴ ⊗ₖ bs L n z)) := by
    show Complex.I • (_ - _) = _
    unfold l1 l2; simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    rfl
  have e1 : (1/2:ℂ) • (Wc V o * Je (bs L n) e + Je (bs L n) e * Wc V o) = Complex.I • (((1/2:ℂ) • (Wc V o * ((bs L n z)ᴴ ⊗ₖ bs L n z') + ((bs L n z)ᴴ ⊗ₖ bs L n z') * Wc V o) + (1/2:ℂ) • (Wc V o * (bs L n z' ⊗ₖ (bs L n z)ᴴ) + (bs L n z' ⊗ₖ (bs L n z)ᴴ) * Wc V o))
      - ((1/2:ℂ) • (Wc V o * (bs L n z ⊗ₖ (bs L n z')ᴴ) + (bs L n z ⊗ₖ (bs L n z')ᴴ) * Wc V o) + (1/2:ℂ) • (Wc V o * ((bs L n z')ᴴ ⊗ₖ bs L n z) + ((bs L n z')ᴴ ⊗ₖ bs L n z) * Wc V o))) := by
    rw [J, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, mul_add, add_mul]; module
  have z0 : ∀ y, ex ρ (Aᴴ * bs L n y) = 0 := fun y => ex_chg hc (hA.star.mul (bs_chg y)) (by norm_num)
  have z1 : ∀ y, ex ρ (Aᴴ * sy V (bs L n y)) = 0 := fun y => ex_chg hc (hA.star.mul (sy_chg hV (bs_chg y))) (by norm_num)
  have ga : ∀ X Y : Matrix (n × n) (n × n) ℂ, HI.gib β (two (Hs L n)) (X - Y) = HI.gib β (two (Hs L n)) X - HI.gib β (two (Hs L n)) Y := fun X Y => by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, gib_add', gib_smul']; ring
  rw [e1, mul_smul_comm, gib_smul', half_W, half_W, half_W, half_W]
  simp only [mul_sub, mul_add, ga, gib_add', mul_smul_comm, gib_smul', ex_kr, ← hρ, z0, z1, Bb hm]
  have c1 : ex ρ ((bq n (0 : HI.Site L))ᴴ * sy V (bs L n z)) = cB ρ V z := rfl
  have c2 : ex ρ ((bq n (0 : HI.Site L))ᴴ * sy V (bs L n z')) = cB ρ V z' := rfl
  rw [c1, c2]; unfold Gc
  linear_combination (-(ex ρ (Aᴴ * (bs L n z)ᴴ)) + ex ρ (Aᴴ * (bs L n z')ᴴ)) * Complex.I * ho

/-! ## Summation over the edges -/
/-- the field `V_e` -/
def Vf (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) : Matrix n n ℂ := ∑ q, (Pm.mk lm e.2 q * chi q e.1) • nt n ν (p + q)
/-- the contracted number -/
def Tn (ρ : Matrix n n ℂ) (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) (A : Matrix n n ℂ) : ℂ :=
  ∑ q, (lm q : ℂ) * (aP L ρ * ex ρ (Aᴴ * sy (nt n ν (p + q)) (bq n q)ᴴ) - ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nt n ν (p + q)) (bq n (-(p + q)))) * ex ρ (Aᴴ * (bq n (-p))ᴴ))
/-- **(H35), (H36)** -/
theorem contr {ρ : Matrix n n ℂ} (hm : Mom (0 : HI.Site L) ρ) {ν : ℝ} {lm : HI.Site L → ℝ} (l0 : lm 0 = 1) (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (p : HI.Site L) (A : Matrix n n ℂ) :
    ∑ e : Link L, (Gc ρ A (Vf n ν lm p e) e.fst - Gc ρ A (Vf n ν lm p e) e.snd) = -((Nn L : ℂ) * Tn ρ ν lm p A) := by
  have a1 : ∀ e : Link L, Gc ρ A (Vf n ν lm p e) e.fst = ∑ q, Pm.mk lm e.2 q * chi q e.1 * Gc ρ A (nt n ν (p + q)) e.1 := fun e => Gc_sum _ _ _ _ _
  have a2 : ∀ e : Link L, Gc ρ A (Vf n ν lm p e) e.snd = ∑ q, Pm.mk lm e.2 q * conj (chi q (e1 L e.2)) * chi q (e.1 + e1 L e.2) * Gc ρ A (nt n ν (p + q)) (e.1 + e1 L e.2) := fun e => by
    unfold Vf; rw [Gc_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    have := chi_unit q (e1 L e.2)
    show Pm.mk lm e.2 q * chi q e.1 * Gc ρ A (nt n ν (p + q)) (e.1 + e1 L e.2) = _
    rw [chi_add]; linear_combination (-(Pm.mk lm e.2 q * chi q e.1 * Gc ρ A (nt n ν (p + q)) (e.1 + e1 L e.2))) * this
  rw [Finset.sum_sub_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [a1, a2]
  have a3 : ∀ j : Bool, ∑ x : HI.Site L, ∑ q, Pm.mk lm j q * conj (chi q (e1 L j)) * chi q (x + e1 L j) * Gc ρ A (nt n ν (p + q)) (x + e1 L j) = ∑ x : HI.Site L, ∑ q, Pm.mk lm j q * conj (chi q (e1 L j)) * chi q x * Gc ρ A (nt n ν (p + q)) x := fun j =>
    Equiv.sum_comp (Equiv.addRight (e1 L j)) fun x => ∑ q, Pm.mk lm j q * conj (chi q (e1 L j)) * chi q x * Gc ρ A (nt n ν (p + q)) x
  simp only [a3]
  rw [← Finset.sum_sub_distrib]; simp only [← Finset.sum_sub_distrib]
  have a4 : ∑ j : Bool, ∑ x : HI.Site L, ∑ q, (Pm.mk lm j q * chi q x * Gc ρ A (nt n ν (p + q)) x - Pm.mk lm j q * conj (chi q (e1 L j)) * chi q x * Gc ρ A (nt n ν (p + q)) x) =
      ∑ x : HI.Site L, ∑ q, ((1 - lm q : ℝ):ℂ) * chi q x * Gc ρ A (nt n ν (p + q)) x := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mk_div l0 hk q, Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [a4]
  have a5 : ∀ x : HI.Site L, ∑ q, chi q x * Gc ρ A (nt n ν (p + q)) x = 0 := fun x => by
    rw [← Gc_sum]
    have : ∑ q, chi q x • nt n ν (p + q) = conj (chi p x) • ((nx n x : Matrix n n ℂ) - (ν:ℂ) • 1) := by
      rw [nt_inv, ← Equiv.sum_comp (Equiv.addLeft p) (fun k => chi k x • nt n ν k), Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      show _ = conj (chi p x) • chi (p + q) x • nt n ν (p + q)
      rw [smul_smul, chi_add', ← mul_assoc, chi_unit, one_mul]
    rw [this]
    have := Gc_sum (ρ := ρ) (Finset.univ : Finset Unit) (fun _ => conj (chi p x)) (fun _ => (nx n x : Matrix n n ℂ) - (ν:ℂ) • 1) A x
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at this; rw [this, Gc_diag hm, mul_zero]
  have a6 : ∀ x : HI.Site L, ∑ q, ((1 - lm q : ℝ):ℂ) * chi q x * Gc ρ A (nt n ν (p + q)) x = -∑ q, (lm q : ℂ) * (chi q x * Gc ρ A (nt n ν (p + q)) x) := fun x => by
    have := a5 x; rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]; refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) this; push_cast; ring
  simp only [a6]; rw [Finset.sum_neg_distrib, Finset.sum_comm]; congr 1
  unfold Tn; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]; congr 1
  -- one momentum
  set k := p + q with hkk
  have cb : ∀ x, cB ρ (nt n ν k) x = conj (chi k x) * ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nt n ν k) (bq n (-k))) := fun x => by
    unfold cB; rw [bp_inv (b := bs L n) x, sy_sumr, Finset.mul_sum, ex_sum', Finset.sum_eq_single (-k)]
    · rw [mul_smul_comm, ex_smul', chi_negl]
    · intro r _ hr; rw [mul_smul_comm, ex_smul', ex_mom hm ((bp_mom 0).star.mul (sy_mom (nt_mom ν k) (bp_mom r))) (by rw [neg_zero, zero_add]; exact fun h => hr (eq_neg_of_add_eq_zero_right h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s1 : ∑ x, chi q x * ex ρ (Aᴴ * sy (nt n ν k) (bs L n x)ᴴ) = (Nn L : ℂ) * ex ρ (Aᴴ * sy (nt n ν k) (bq n q)ᴴ) := by
    rw [bqs, Finset.smul_sum]; simp only [smul_smul]; rw [sy_sumr, Finset.mul_sum, ex_sum', Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, ex_smul', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ NnC, one_mul]
  have s2 : ∑ x, conj (chi p x) * ex ρ (Aᴴ * (bs L n x)ᴴ) = (Nn L : ℂ) * ex ρ (Aᴴ * (bq n (-p))ᴴ) := by
    rw [bqs, mul_smul_comm, ex_smul', ← mul_assoc, mul_inv_cancel₀ NnC, one_mul, Finset.mul_sum, ex_sum']; refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, ex_smul', chi_negl]
  have : ∀ x, chi q x * Gc ρ A (nt n ν k) x = aP L ρ * (chi q x * ex ρ (Aᴴ * sy (nt n ν k) (bs L n x)ᴴ)) - ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nt n ν k) (bq n (-k))) * (conj (chi p x) * ex ρ (Aᴴ * (bs L n x)ᴴ)) := fun x => by
    unfold Gc; rw [cb, hkk, chi_add', map_mul]
    linear_combination (-(conj (chi p x) * ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nt n ν (p + q)) (bq n (-(p + q)))) * ex ρ (Aᴴ * (bs L n x)ᴴ))) * chi_unit q x
  simp only [this]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s1, s2]; ring
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.contr
#print axioms FH.HX.Pe.edge
