/-
FH.HX_Dist: the disturbance estimate (I22) for a symmetric state, in the entries of the `S¹` basis.
`4 N V²` in place of the `2 N V²` of the text (rougher count of the exponents), enough for (I20).
-/
import FH.HX_Meas

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section
variable {n κ ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq κ]
/-- scalar expansion of the damping -/
lemma damp1 {x a N : ℝ} (hx : |x| ≤ N) (ha : 0 ≤ a) : x * Real.exp (-a) ≤ x - x * a + N * (a^2 / 2) := by
  have h1 := Real.add_one_le_exp (-a)
  have h2 : Real.exp (-a) ≤ 1 - a + a^2/2 := by
    have q := Real.quadratic_le_exp_of_nonneg ha
    have e : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have p := Real.exp_pos (-a)
    have : Real.exp (-a) * (1 + a + a^2/2) ≤ 1 := (mul_le_mul_of_nonneg_left q p.le).trans_eq e
    have k : (1 - a + a^2/2) * (1 + a + a^2/2) = 1 + (a^2/2)^2 := by ring
    have : Real.exp (-a) * (1 + a + a^2/2) ≤ (1 - a + a^2/2) * (1 + a + a^2/2) := by rw [k]; nlinarith [sq_nonneg (a^2/2)]
    exact le_of_mul_le_mul_right this (by positivity)
  have n0 := (abs_nonneg x).trans hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx; have := sq_nonneg a; nlinarith
  · have := sq_nonneg a; nlinarith
/-- first order of the damping is the double bracket -/
lemma first_ord (σ H : Matrix n n ℂ) (o : n → ℝ) : (ex σ (brk (diagonal fun s => (o s : ℂ)) (brk H (diagonal fun s => (o s : ℂ))))).re =
    -∑ i : n × n, (σ i.1 i.2 * H i.2 i.1).re * (o i.1 - o i.2)^2 := by
  unfold ex; rw [trace, Complex.re_sum, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s' _ => ?_
  have : brk (diagonal fun s => (o s : ℂ)) (brk H (diagonal fun s => (o s : ℂ))) s' s = ((-(o s - o s')^2 : ℝ) : ℂ) * H s' s := by
    unfold brk; rw [mul_sub, sub_mul]; simp only [sub_apply, ← mul_assoc]
    simp only [mul_assoc, mul_diagonal, diagonal_mul]
    push_cast; ring
  rw [this, mul_left_comm, Complex.re_ofReal_mul]; ring
/-- the damped energy, for a matrix whose off-diagonal part is a sum of flips -/
theorem disturb {σ H : Matrix n n ℂ} (hσ : IsState σ) (J : Finset κ) (l : κ → ℝ) (hl : ∀ j ∈ J, 0 < l j) (o : κ → n → ℝ) (E : Finset ι)
    (F : ι → n → n) (hF : ∀ e, Function.Injective (F e)) (hH : ∀ s s', s ≠ s' → ‖H s' s‖ ≤ ∑ e ∈ E, if s' = F e s then 1/4 else 0) (A : ℝ)
    (hA : ∀ e ∈ E, ∀ s, dmp J l o s (F e s) ≤ A) :
    ∑ i : n × n, (σ i.1 i.2 * H i.2 i.1).re * Real.exp (-dmp J l o i.1 i.2) ≤
      (ex σ H).re + ∑ j ∈ J, l j / 8 * (ex σ (brk (diagonal fun s => (o j s : ℂ)) (brk H (diagonal fun s => (o j s : ℂ))))).re + E.card * (A^2 / 8) := by
  have d0 : ∀ s s', 0 ≤ dmp J l o s s' := fun s s' => Finset.sum_nonneg fun j hj => by have := (hl j hj).le; positivity
  have tr1 : ∑ s, (σ s s).re = 1 := by have := congrArg Complex.re hσ.tr; rw [trace, Complex.re_sum] at this; simpa using this
  have pt : ∀ i : n × n, (σ i.1 i.2 * H i.2 i.1).re * Real.exp (-dmp J l o i.1 i.2) ≤ (σ i.1 i.2 * H i.2 i.1).re - (σ i.1 i.2 * H i.2 i.1).re * dmp J l o i.1 i.2 +
      ∑ e ∈ E, if i.2 = F e i.1 then ((σ i.1 i.1).re + (σ i.2 i.2).re) / 8 * (A^2/2) else 0 := by
    rintro ⟨s, s'⟩
    by_cases h : s = s'
    · subst h
      have : dmp J l o s s = 0 := by unfold dmp; exact Finset.sum_eq_zero fun j _ => by simp
      simp only [this]; simp
      refine Finset.sum_nonneg fun e _ => ?_
      have := (norm_nonneg _).trans (st_off hσ s s)
      split_ifs
      · exact mul_nonneg (by linarith) (by positivity)
      · exact le_rfl
    · have h1 := damp1 (x := (σ s s' * H s' s).re) (N := ‖σ s s'‖ * ‖H s' s‖) (by rw [← norm_mul]; exact Complex.abs_re_le_norm _) (d0 s s')
      refine h1.trans (add_le_add_left ?_ _)
      have a2 : 0 ≤ dmp J l o s s' ^ 2 / 2 := by positivity
      calc _ ≤ ‖σ s s'‖ * (∑ e ∈ E, if s' = F e s then 1/4 else 0) * (dmp J l o s s' ^ 2 / 2) := by gcongr; exact hH s s' h
        _ = ∑ e ∈ E, if s' = F e s then ‖σ s s'‖ * (1/4) * (dmp J l o s s' ^ 2 / 2) else 0 := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
        _ ≤ _ := Finset.sum_le_sum fun e he => by
          split_ifs with hs
          · have b1 := st_off hσ s s'; have b2 := hA e he s; rw [← hs] at b2
            have b3 := pow_le_pow_left₀ (d0 s s') b2 2
            calc _ ≤ ((σ s s).re + (σ s' s').re) / 2 * (1/4) * (A^2/2) := by
                  have := (norm_nonneg _).trans b1
                  exact mul_le_mul (mul_le_mul_of_nonneg_right b1 (by norm_num)) (by linarith) (by positivity) (by positivity)
              _ = _ := by ring
          · exact le_rfl
  refine (Finset.sum_le_sum fun i _ => pt i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i : n × n, (σ i.1 i.2 * H i.2 i.1).re = (ex σ H).re := by
    unfold ex; rw [trace, Complex.re_sum, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun s _ => by rw [diag_apply, mul_apply, Complex.re_sum]
  have e2 : ∑ j ∈ J, l j / 8 * (ex σ (brk (diagonal fun s => (o j s : ℂ)) (brk H (diagonal fun s => (o j s : ℂ))))).re = -∑ i : n × n, (σ i.1 i.2 * H i.2 i.1).re * dmp J l o i.1 i.2 := by
    simp only [first_ord]; unfold dmp; simp only [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_neg, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i : n × n, (∑ e ∈ E, if i.2 = F e i.1 then ((σ i.1 i.1).re + (σ i.2 i.2).re) / 8 * (A^2/2) else 0) = E.card * (A^2 / 8) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul]; refine Finset.sum_eq_card_nsmul fun e _ => ?_
    rw [Fintype.sum_prod_type]; simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∑ s, (σ (F e s) (F e s)).re = 1 := by
      rw [← tr1]; exact Equiv.sum_comp (Equiv.ofBijective (F e) (Finite.injective_iff_bijective.mp (hF e))) fun s => (σ s s).re
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, tr1, this]; ring
  rw [e1, e2, e3]; ring
end

/-! ## the `S¹` basis -/
section
variable {L : ℕ} [NeZero L]
def ht : Matrix Bool Bool ℂ := fun a b => if a = true ∧ b = true then -1 else 1
def hd : Matrix Bool Bool ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ht
def sv (b : Bool) : ℝ := if b then -(1/2) else 1/2
def tau : Matrix Bool Bool ℂ := hdᴴ * σ2 * hd
lemma hd_c (O : Matrix Bool Bool ℂ) : hdᴴ * O * hd = (1/2:ℂ) • (htᴴ * O * ht) := by
  unfold hd; rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, smul_mul_smul_comm, r2]
lemma hd_u : hdᴴ * hd = 1 := by
  have := hd_c 1; rw [mul_one, mul_one] at this; rw [this]
  ext a b; cases a <;> cases b <;> simp [mul_apply, conjTranspose_apply, ht] <;> norm_num
lemma hd_1 : hdᴴ * σ1 * hd = diagonal fun b => (sv b : ℂ) := by
  rw [hd_c]; ext a b; cases a <;> cases b <;> simp [mul_apply, conjTranspose_apply, ht, σ1, sv] <;> norm_num
lemma tau_ap (a b : Bool) : ‖tau a b‖ = if a = b then 0 else 1/2 := by
  unfold tau; rw [hd_c]; cases a <;> cases b <;> simp [mul_apply, conjTranspose_apply, ht, σ2] <;> ring_nf <;> simp
def Vh (L : ℕ) [NeZero L] : SOp L := prodEmb fun _ => hd
lemma Vh_u : (Vh L)ᴴ * Vh L = 1 := by unfold Vh; rw [prodEmb_star, prodEmb_mul]; simp only [hd_u]; exact prodEmb_one
lemma Vh_u' : Vh L * (Vh L)ᴴ = 1 := mul_eq_one_comm.mp Vh_u
lemma Vh_emb (x : Site L) (O : Matrix Bool Bool ℂ) : (Vh L)ᴴ * emb x O * Vh L = emb x (hdᴴ * O * hd) := by
  unfold Vh emb; rw [prodEmb_star, prodEmb_mul, prodEmb_mul]; congr 1; funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h, hd_u]
/-- conjugation -/
def cV (A : SOp L) : SOp L := (Vh L)ᴴ * A * Vh L
lemma cV_mul (A B : SOp L) : cV (A * B) = cV A * cV B := by
  unfold cV; calc _ = (Vh L)ᴴ * A * 1 * B * Vh L := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← Vh_u']; simp only [mul_assoc]
lemma cV_sub (A B : SOp L) : cV (A - B) = cV A - cV B := by unfold cV; rw [mul_sub, sub_mul]
lemma cV_smul (c : ℂ) (A : SOp L) : cV (c • A) = c • cV A := by unfold cV; rw [mul_smul_comm, smul_mul_assoc]
lemma cV_sum {ι : Type*} (s : Finset ι) (A : ι → SOp L) : cV (∑ i ∈ s, A i) = ∑ i ∈ s, cV (A i) := by unfold cV; rw [Finset.mul_sum, Finset.sum_mul]
lemma cV_brk (A B : SOp L) : cV (brk A B) = brk (cV A) (cV B) := by unfold brk; rw [cV_sub, cV_mul, cV_mul]
lemma cV_ex (σ A : SOp L) : ex (cV σ) (cV A) = ex σ A := by
  unfold ex; rw [← cV_mul]; unfold cV; rw [trace_mul_comm, ← mul_assoc, Vh_u', one_mul]
lemma cV_st {σ : SOp L} (h : IsState σ) : IsState (cV σ) := by
  have := h.herm
  refine ⟨?_, fun v => ?_, ?_⟩
  · unfold Herm cV; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, this, mul_assoc]
  · have : ev v (cV σ) = ev (act (Vh L) v) σ := by unfold ev cV; rw [mul_assoc, act_mul, act_mul, ← inner_act_left]
    rw [this]; exact h.pos _
  · unfold cV; rw [trace_mul_comm, ← mul_assoc, Vh_u', one_mul]; exact h.tr
/-- value of `O_f` -/
def ov (f : Site L → ℝ) (s : Spin L) : ℝ := ∑ x, f x * sv (s x)
lemma emb_diag (x : Site L) (g : Bool → ℂ) : (emb x (diagonal g) : SOp L) = diagonal fun s => g (s x) := by
  ext s s'; rw [emb_entry, diagonal_apply]
  by_cases h : s = s'
  · subst h; simp
  · rw [diagonal_apply_ne _ h]; split_ifs with h2 h3
    · exfalso; apply h; funext y; by_cases hy : y = x
      · rw [hy]; exact h3
      · exact h2 y hy
    · rfl
    · rfl
lemma cV_O (f : Site L → ℝ) : cV (OO f) = diagonal fun s => (ov f s : ℂ) := by
  unfold OO; rw [cV_sum]
  have : ∀ x : Site L, cV ((f x : ℂ) • S1 x) = diagonal fun s => ((f x * sv (s x) : ℝ) : ℂ) := fun x => by
    rw [cV_smul]; unfold cV S1; rw [Vh_emb, hd_1, emb_diag, ← diagonal_smul]; congr 1; funext s; simp
  simp only [this]; ext s s'
  rw [sum_apply]; by_cases h : s = s'
  · subst h; simp [ov]
  · simp [h]
/-- flip of two sites -/
def fl2 (x y : Site L) (s : Spin L) : Spin L := fun z => if z = x ∨ z = y then !s z else s z
lemma fl2_inj (x y : Site L) : Function.Injective (fl2 x y) := by
  intro s t h; funext z; have := congrFun h z; unfold fl2 at this; split_ifs at this <;> simpa using this
lemma pair_ap {x y : Site L} (h : x ≠ y) (s s' : Spin L) : ‖(cV (S2 x * S2 y)) s' s‖ ≤ if s' = fl2 x y s then 1/4 else 0 := by
  have e : cV (S2 x * S2 y) = emb x tau * emb y tau := by rw [cV_mul]; unfold cV S2; rw [Vh_emb, Vh_emb]; rfl
  rw [e, mul_apply]
  have z : ∀ t, emb x tau s' t * emb y tau t s ≠ 0 → s' = fl2 x y s ∧ t = fl2 x x s' := by
    intro t ht
    obtain ⟨a1, a2⟩ := emb_ne (left_ne_zero_of_mul ht); obtain ⟨b1, b2⟩ := emb_ne (right_ne_zero_of_mul ht)
    have a3 : s' x ≠ t x := fun h => a1 (by have := tau_ap (s' x) (t x); rw [if_pos h] at this; simpa using this)
    have b3 : t y ≠ s y := fun h => b1 (by have := tau_ap (t y) (s y); rw [if_pos h] at this; simpa using this)
    constructor
    · funext z; unfold fl2; by_cases hx : z = x
      · subst hx; rw [if_pos (Or.inl rfl), ← b2 z h]; revert a3; cases s' z <;> cases t z <;> simp
      · by_cases hy : z = y
        · subst hy; rw [if_pos (Or.inr rfl), a2 z hx]; revert b3; cases s z <;> cases t z <;> simp
        · rw [if_neg (by tauto), a2 z hx, b2 z hy]
    · funext z; unfold fl2; by_cases hx : z = x
      · subst hx; rw [if_pos (Or.inl rfl)]; revert a3; cases s' z <;> cases t z <;> simp
      · rw [if_neg (by tauto), a2 z hx]
  split_ifs with hs
  · rw [Finset.sum_eq_single (fl2 x x s') (fun t _ ht => by by_contra hc; exact ht (z t hc).2) (fun h => absurd (Finset.mem_univ _) h), norm_mul]
    have b : ∀ (x : Site L) (s s' : Spin L), ‖emb x tau s s'‖ ≤ 1/2 := fun x s s' => by
      rw [emb_entry]; split_ifs
      · rw [tau_ap]; split_ifs <;> norm_num
      · simp
    have := mul_le_mul (b x s' (fl2 x x s')) (b y (fl2 x x s') s) (norm_nonneg _) (by norm_num); linarith
  · rw [Finset.sum_eq_zero fun t _ => by by_contra hc; exact hs (z t hc).1]; simp
lemma cV_HX_off (h4 : 4 ≤ L) {s s' : Spin L} (h : s ≠ s') : ‖cV (HX L) s' s‖ ≤ ∑ e : Link L, if s' = fl2 e.fst e.snd s then 1/4 else 0 := by
  rw [HX_S h4, cV_sum, sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hne : e.fst ≠ e.snd := by
    intro h; have h0 : e1 L e.2 = 0 := by simpa [Link.fst, Link.snd] using h
    haveI : Fact (1 < L) := ⟨by omega⟩
    cases h2 : e.2 <;> rw [h2] at h0 <;> simp [e1] at h0
  have d : cV (S1 e.fst * S1 e.snd) s' s = 0 := by
    rw [cV_mul]; unfold cV S1; rw [Vh_emb, Vh_emb, hd_1, emb_diag, emb_diag, diagonal_mul_diagonal, diagonal_apply_ne _ (Ne.symm h)]
  have e1 : cV (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) s' s = -cV (S2 e.fst * S2 e.snd) s' s := by
    have : -(S1 e.fst * S1 e.snd) = (-1:ℂ) • (S1 e.fst * S1 e.snd : SOp L) := by simp
    rw [cV_sub, this, cV_smul, sub_apply, smul_apply, d]; simp
  rw [e1, norm_neg]; exact pair_ap hne _ _
/-- the change of `o_f` under a flip of two sites -/
lemma ov_fl {x y : Site L} (h : x ≠ y) (f : Site L → ℝ) (s : Spin L) : (ov f s - ov f (fl2 x y s))^2 ≤ 2 * (f x^2 + f y^2) := by
  have : ov f s - ov f (fl2 x y s) = f x * (2 * sv (s x)) + f y * (2 * sv (s y)) := by
    unfold ov; rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {x, y}), Finset.sum_pair h]
    · have a : ∀ b, sv b - sv (!b) = 2 * sv b := fun b => by cases b <;> simp [sv] <;> norm_num
      simp only [fl2, true_or, or_true, if_true]; rw [← a, ← a]; ring
    · intro z _ hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; simp [fl2, hz]
  have b : ∀ b, (2 * sv b)^2 = 1 := fun b => by cases b <;> simp [sv]
  rw [this]; nlinarith [sq_nonneg (f x * (2 * sv (s x)) - f y * (2 * sv (s y))), b (s x), b (s y)]
end
#print axioms disturb
#print axioms cV_HX_off
end FH.HX
