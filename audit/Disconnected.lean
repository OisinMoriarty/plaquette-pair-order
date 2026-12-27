import FH.Final
/-! Audit: Theorem 0.1 with a coupling factor `κ` in front of the links, and variable constants.
`κ = 1` is Theorem 0.1. `κ = 0` removes every link between squares and is FALSE. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Audit
open Matrix FH.A FH.AR

/-- the Hamiltonian without any link: separate squares -/
def Hsep (L : ℕ) [NeZero L] : Op (Tor L × I1) := ∑ x, hraw (lay1 L) x
theorem Hel_zero (L : ℕ) [NeZero L] (r : ℝ) : Hel L r 0 = Hsep L := by simp [Hel, Hsep]

def Part1 (κ c r ε : ℝ) : Prop := ∀ η > 0, ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L → ∀ n b, IsGround L r (κ*ε) n b →
    c - η ≤ (expect b ((∑ x, DD (lay1 L) x)ᴴ * ∑ x, DD (lay1 L) x)).re / ((L:ℝ)^2)^2
def Part2 (κ c r ε : ℝ) : Prop := ∀ η > 0, ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L → ∀ n b, IsGround L r (κ*ε) n b →
    ∀ y : Tor L, c - η ≤ (expect b ((DD (lay1 L) 0)ᴴ * DD (lay1 L) y)).re
def Claim (κ c c' : ℝ) : Prop := ∀ r, IsRoot r → ∃ εs > 0, ∀ ε, 0 < ε → ε < εs → Part1 κ c r ε ∧ Part2 κ c' r ε

theorem claim_one : Claim 1 0.21 0.09 ↔ Theorem_0_1 := by
  unfold Claim Part1 Part2 Theorem_0_1; simp only [one_mul]

section charge
variable {P : Type} [Fintype P] [DecidableEq P]
/-- electrons on square `y` -/
def q (y : P) (S : Finset (P × I1)) : ℕ := (S.filter fun m => m.1 = y).card
/-- `A` changes the number of electrons on `y` by `k` -/
def Q (y : P) (k : ℤ) (A : Op (P × I1)) : Prop := ∀ T S, A T S ≠ 0 → (q y T : ℤ) = q y S + k
variable {y : P} {k k' : ℤ} {A B : Op (P × I1)}
theorem Q.mul (hA : Q y k A) (hB : Q y k' B) : Q y (k + k') (A * B) := fun T S h => by
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA T U (left_ne_zero_of_mul hU), hB U S (right_ne_zero_of_mul hU)]; ring
theorem Q.add (hA : Q y k A) (hB : Q y k B) : Q y k (A + B) := fun T S h => by
  by_cases h1 : A T S = 0
  · exact hB T S (by intro h2; apply h; simp [h1, h2])
  · exact hA T S h1
theorem Q.neg (hA : Q y k A) : Q y k (-A) := fun T S h => hA T S (by simpa using h)
theorem Q.sub (hA : Q y k A) (hB : Q y k B) : Q y k (A - B) := by rw [sub_eq_add_neg]; exact hA.add hB.neg
theorem Q.smul (c : ℂ) (hA : Q y k A) : Q y k (c • A) := fun T S h => hA T S (by intro h1; apply h; simp [h1])
theorem Q.sum {ι : Type*} {A : ι → Op (P × I1)} (F : Finset ι) (h : ∀ i ∈ F, Q y k (A i)) : Q y k (∑ i ∈ F, A i) := fun T S hT => by
  rw [Matrix.sum_apply] at hT
  obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT; exact h i hi T S h1
theorem Q.star (hA : Q y k A) : Q y (-k) Aᴴ := fun T S h => by
  have := hA S T (by rw [conjTranspose_apply] at h; exact fun h1 => h (by rw [h1, star_zero]))
  omega
theorem ann_Q (rk : P × I1 → ℕ) (m : P × I1) (y : P) : Q y (if m.1 = y then -1 else 0) (ann rk m) := fun T S h => by
  unfold ann at h
  have h1 : m ∈ S ∧ T = S.erase m := by by_contra hc; rw [if_neg hc] at h; exact h rfl
  obtain ⟨h1, rfl⟩ := h1
  unfold q; rw [Finset.filter_erase]
  split_ifs with hs
  · have hm : m ∈ S.filter fun m => m.1 = y := Finset.mem_filter.2 ⟨h1, hs⟩
    rw [← Finset.card_erase_add_one hm]; push_cast; ring
  · rw [Finset.erase_eq_of_notMem (by simp [hs])]; simp
theorem hop_Q (l : Lay P I1) (x : P) (i j : Fin 4) (s s' : Bool) (y : P) : Q y 0 ((cc l x i s)ᴴ * cc l x j s') := by
  have := (ann_Q l.rk (x, l.emb (i,s)) y).star.mul (ann_Q l.rk (x, l.emb (j,s')) y)
  unfold cc; convert this using 1; simp
/-- one square keeps its own charge and does not touch the others -/
theorem hraw_Q (l : Lay P I1) (x y : P) : Q y 0 (hraw l x) := by
  unfold hraw
  refine (Q.sum _ fun j _ => Q.sum _ fun s' _ => Q.add (hop_Q _ _ _ _ _ _ _) (hop_Q _ _ _ _ _ _ _)).neg.add (Q.smul _ (Q.sum _ fun j _ => ?_))
  have := (hop_Q l x j j true true y).mul (hop_Q l x j j false false y); rwa [add_zero] at this
theorem DD_Q (l : Lay P I1) (x y : P) : Q y (if x = y then -2 else 0) (DD l x) := by
  have h : ∀ i j s s', Q y (if x = y then -2 else 0) (cc l x i s * cc l x j s') := fun i j s s' => by
    have := (ann_Q l.rk (x, l.emb (i,s)) y).mul (ann_Q l.rk (x, l.emb (j,s')) y)
    unfold cc; convert this using 1; dsimp only; split_ifs <;> norm_num
  exact Q.sum _ fun j _ => Q.smul _ (Q.sub (h _ _ _ _) (h _ _ _ _))

/-- the phase `i^{N_y}` -/
def Θ (y : P) : Op (P × I1) := diagonal fun S => Complex.I ^ q y S
theorem Θ_unit (y : P) : (Θ y)ᴴ * Θ y = 1 := by
  unfold Θ; rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext S
  simp [← mul_pow]
theorem Θ_unit' (y : P) : Θ y * (Θ y)ᴴ = 1 := by
  unfold Θ; rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext S
  simp [← mul_pow]
theorem comm_of_Q (hA : Q y 0 A) (f : ℕ → ℂ) : A * diagonal (fun S => f (q y S)) = diagonal (fun S => f (q y S)) * A := by
  ext T S; rw [mul_diagonal, diagonal_mul]
  by_cases h : A T S = 0
  · simp [h]
  · have := hA T S h; rw [show q y T = q y S by omega]; ring
theorem anti_of_Q (hA : Q y (-2) A) : A * Θ y = -(Θ y * A) := by
  unfold Θ; ext T S; rw [neg_apply, mul_diagonal, diagonal_mul]
  by_cases h : A T S = 0
  · simp [h]
  · have := hA T S h; rw [show q y S = q y T + 2 by omega, pow_add, Complex.I_sq]; ring
end charge

variable {L : ℕ} [NeZero L]

theorem diag_eig {H : Op (Tor L × I1)} {u d : ℕ} {E : ℝ} {f : Finset (Tor L × I1) → ℂ} (hc : H * diagonal f = diagonal f * H)
    {v : Vec (Tor L × I1)} (hv : v ∈ eig H (sector (Tor L) u d) E) : diagonal f *ᵥ v ∈ eig H (sector (Tor L) u d) E := by
  refine ⟨fun S hS => hv.1 S fun h => hS (by rw [mulVec_diagonal, h, mul_zero]), ?_⟩
  rw [mulVec_mulVec, hc, ← mulVec_mulVec, hv.2, mulVec_smul]

/-- the phase maps a ground basis of separate squares to a ground basis -/
theorem rot_ground {r : ℝ} {n : ℕ} {b : Fin n → Vec (Tor L × I1)} (h : IsGround L r 0 n b) (y : Tor L) :
    IsGround L r 0 n fun i => Θ y *ᵥ b i := by
  obtain ⟨E, hE, ho, hs⟩ := h
  have hQ : Q y 0 (Hel L r 0) := by rw [Hel_zero]; exact Q.sum _ fun x _ => hraw_Q _ x y
  have c1 := comm_of_Q hQ fun k => Complex.I ^ k
  have c2 := comm_of_Q hQ fun k => star (Complex.I ^ k)
  have e2 : (Θ y)ᴴ = diagonal fun S : Finset (Tor L × I1) => star (Complex.I ^ q y S) := by unfold Θ; rw [diagonal_conjTranspose]; rfl
  refine ⟨E, hE, fun i j => ?_, le_antisymm ?_ fun v hv => ?_⟩
  · rw [adj_dot, mulVec_mulVec, Θ_unit, one_mulVec]; exact ho i j
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact diag_eig c1 (by rw [← hs]; exact Submodule.subset_span ⟨i, rfl⟩)
  · have h1 : (Θ y)ᴴ *ᵥ v ∈ Submodule.span ℂ (Set.range b) := by rw [hs, e2]; exact diag_eig c2 hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
    have : v = ∑ i, c i • (Θ y *ᵥ b i) := by
      have := congrArg (Θ y *ᵥ ·) hc; simp only [mulVec_mulVec, Θ_unit', one_mulVec, mulVec_sum, mulVec_smul] at this; exact this.symm
    rw [this]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Separate squares have NO pair correlation at any nonzero displacement**, exactly, in every size. -/
theorem corr_zero {r : ℝ} {n : ℕ} {b : Fin n → Vec (Tor L × I1)} (h : IsGround L r 0 n b) {x y : Tor L} (hxy : x ≠ y) :
    expect b ((DD (lay1 L) x)ᴴ * DD (lay1 L) y) = 0 := by
  set O := (DD (lay1 L) x)ᴴ * DD (lay1 L) y
  have hO : Q y (-2) O := by
    have := (DD_Q (lay1 L) x y).star.mul (DD_Q (lay1 L) y y); rw [if_neg hxy, if_pos rfl] at this; simpa using this
  have e := ground_value_indep L r 0 h (rot_ground h y) O
  have e2 : ∀ i, star (Θ y *ᵥ b i) ⬝ᵥ (O *ᵥ (Θ y *ᵥ b i)) = - (star (b i) ⬝ᵥ (O *ᵥ b i)) := fun i => by
    rw [adj_dot, mulVec_mulVec, mulVec_mulVec, mul_assoc, anti_of_Q hO, mul_neg, ← mul_assoc, Θ_unit, one_mul, neg_mulVec, dotProduct_neg]
  simp only [e2, Finset.sum_neg_distrib] at e
  have : ∑ i, star (b i) ⬝ᵥ (O *ᵥ b i) = 0 := by linear_combination (1/2) * e
  unfold expect; rw [this, zero_div]

/-! norm bound: the pair operator has norm at most 8 -/
theorem ann_le {M : Type} [Fintype M] [DecidableEq M] (rk : M → ℕ) (m : M) : OpLe (ann rk m) 1 := OpLe_of_sq zero_le_one fun v => by
  have h := congrArg (fun A : Op M => (star v ⬝ᵥ (A *ᵥ v)).re) (car_same rk m)
  simp only [add_mulVec, dotProduct_add, Complex.add_re, one_mulVec] at h
  have h1 : (star v ⬝ᵥ ((cre rk m * ann rk m) *ᵥ v)).re = nrm (ann rk m *ᵥ v) ^ 2 := by
    rw [nrm_sq, adj_dot, mulVec_mulVec]; rfl
  have h2 : (star v ⬝ᵥ ((ann rk m * cre rk m) *ᵥ v)).re = nrm (cre rk m *ᵥ v) ^ 2 := by
    rw [nrm_sq, adj_dot, mulVec_mulVec]; unfold cre; rw [conjTranspose_conjTranspose]
  rw [h1, h2, ← nrm_sq] at h; nlinarith [sq_nonneg (nrm (cre rk m *ᵥ v))]
theorem DD_le {P : Type} [Fintype P] [DecidableEq P] (l : Lay P I1) (x : P) : OpLe (DD l x) 8 := by
  have h : ∀ i j s s', OpLe (cc l x i s * cc l x j s') 1 := fun i j s s' => by
    have := (ann_le l.rk (x, l.emb (i,s))).mul (ann_le l.rk (x, l.emb (j,s'))); rwa [one_mul] at this
  have t : ∀ j : Fin 4, OpLe (((-1:ℂ) ^ j.val) • (cc l x j true * cc l x (j+1) false - cc l x j false * cc l x (j+1) true)) 2 := fun j => by
    have h2 := (h j (j+1) true false).sub (h j (j+1) false true)
    refine ⟨by norm_num, fun v => ?_⟩
    rw [smul_mulVec, nrm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; have := h2.2 v; norm_num at this ⊢; exact this
  unfold DD; rw [Fin.sum_univ_four]
  have := ople_add (ople_add (ople_add (t 0) (t 1)) (t 2)) (t 3); norm_num at this ⊢; exact this
theorem expect_sq_le {M : Type} [Fintype M] [DecidableEq M] {G : Submodule ℂ (Vec M)} {n : ℕ} {b : Fin n → Vec M} (h : ONB G n b)
    {A : Op M} {c : ℝ} (hA : OpLe A c) : (expect b (Aᴴ * A)).re ≤ c^2 := by
  have h1 : ∀ i, (star (b i) ⬝ᵥ ((Aᴴ * A) *ᵥ b i)).re ≤ c^2 := fun i => by
    have e : (nrm (b i))^2 = 1 := by rw [nrm_sq, h.ortho, if_pos rfl, Complex.one_re]
    have := pow_le_pow_left₀ (nrm_nonneg _) (hA.2 (b i)) 2
    rw [mul_pow, e, mul_one, nrm_sq, adj_dot, mulVec_mulVec] at this; exact this
  unfold expect; rw [Complex.div_natCast_re, Complex.re_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  · rw [div_le_iff₀ (by exact_mod_cast hn)]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    simp [mul_comm]

theorem expect_sum {M ι : Type} [Fintype M] [DecidableEq M] {n : ℕ} (b : Fin n → Vec M) (F : Finset ι) (A : ι → Op M) :
    expect b (∑ i ∈ F, A i) = ∑ i ∈ F, expect b (A i) := by
  unfold expect; simp only [sum_mulVec, dotProduct_sum]; rw [Finset.sum_comm, Finset.sum_div]

/-- **Separate squares: the pair intensity is at most `64/L²`.** -/
theorem intensity_le {r : ℝ} {n : ℕ} {b : Fin n → Vec (Tor L × I1)} (h : IsGround L r 0 n b) :
    (expect b ((∑ x, DD (lay1 L) x)ᴴ * ∑ x, DD (lay1 L) x)).re ≤ 64 * (L:ℝ)^2 := by
  have e : (∑ x, DD (lay1 L) x)ᴴ * ∑ x, DD (lay1 L) x = ∑ x, ∑ y, (DD (lay1 L) x)ᴴ * DD (lay1 L) y := by
    rw [conjTranspose_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
  rw [e, expect_sum]
  have e2 : ∀ x : Tor L, expect b (∑ y, (DD (lay1 L) x)ᴴ * DD (lay1 L) y) = expect b ((DD (lay1 L) x)ᴴ * DD (lay1 L) x) := fun x => by
    rw [expect_sum]; exact Finset.sum_eq_single x (fun y _ hy => corr_zero h hy.symm) (fun h => absurd (Finset.mem_univ _) h)
  simp only [e2]; rw [Complex.re_sum]
  obtain ⟨E, hE, ho⟩ := h
  refine (Finset.sum_le_sum fun x _ => expect_sq_le ho (DD_le _ x)).trans (le_of_eq ?_)
  simp [ZMod.card]; ring

/-- the correlation bound fails for every positive constant, at every `r` and `ε` -/
theorem not_part2 {c : ℝ} (hc : 0 < c) (r ε : ℝ) : ¬ Part2 0 c r ε := fun h => by
  obtain ⟨L₀, h⟩ := h (c/2) (by positivity)
  haveI : NeZero (2*(L₀+1)) := ⟨by omega⟩
  haveI : Fact (1 < 2*(L₀+1)) := ⟨by omega⟩
  obtain ⟨n, b, -, g⟩ := isGround_exists (2*(L₀+1)) r (0*ε)
  have k := h (2*(L₀+1)) (by omega) (even_two_mul _) n b g (1, 0)
  rw [zero_mul] at g
  rw [corr_zero g (by intro h; exact zero_ne_one (congrArg Prod.fst h)), Complex.zero_re] at k
  linarith
/-- the long-range order bound fails for every positive constant, at every `r` and `ε` -/
theorem not_part1 {c : ℝ} (hc : 0 < c) (r ε : ℝ) : ¬ Part1 0 c r ε := fun h => by
  obtain ⟨L₀, h⟩ := h (c/2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (128/c)
  set L := 2*(L₀+m+1) with hL
  haveI : NeZero L := ⟨by omega⟩
  obtain ⟨n, b, -, g⟩ := isGround_exists L r (0*ε)
  have k := h L (by omega) (even_two_mul _) n b g
  rw [zero_mul] at g
  have i := intensity_le g
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have Lm : (m:ℝ) ≤ L := by exact_mod_cast (by omega : m ≤ L)
  have p : (0:ℝ) < (L:ℝ)^2 := by positivity
  rw [le_div_iff₀ (by positivity)] at k
  have k2 : (c - c/2) * (L:ℝ)^2 ≤ 64 := by
    have : ((c - c/2) * (L:ℝ)^2) * (L:ℝ)^2 ≤ 64 * (L:ℝ)^2 := by nlinarith
    exact le_of_mul_le_mul_right this p
  rw [div_lt_iff₀ hc] at hm
  nlinarith

/-- **For disconnected squares Theorem 0.1 is false**, and each half is false by itself. -/
theorem disconnected_false : ¬ Claim 0 0.21 0.09 := fun h => by
  obtain ⟨r, hr⟩ := FH.Main.final.1.exists
  obtain ⟨e, he, h⟩ := h r hr
  exact not_part2 (by norm_num) r (e/2) (h (e/2) (by linarith) (by linarith)).2
theorem disconnected_false_each (r ε : ℝ) : ¬ Part1 0 0.21 r ε ∧ ¬ Part2 0 0.09 r ε :=
  ⟨not_part1 (by norm_num) r ε, not_part2 (by norm_num) r ε⟩

/-- Not trivially true for want of an upper bound: with links present, constants above 64 are false. -/
theorem large_false {κ c c' : ℝ} (hc : 64 < c) : ¬ Claim κ c c' := fun h => by
  obtain ⟨r, hr⟩ := FH.Main.final.1.exists
  obtain ⟨e, he, h⟩ := h r hr
  obtain ⟨L₀, h⟩ := (h (e/2) (by linarith) (by linarith)).1 ((c-64)/2) (by linarith)
  haveI : NeZero (2*(L₀+1)) := ⟨by omega⟩
  obtain ⟨n, b, -, g⟩ := isGround_exists (2*(L₀+1)) r (κ*(e/2))
  have k := h (2*(L₀+1)) (by omega) (even_two_mul _) n b g
  obtain ⟨E, -, ho⟩ := g
  have big : ∀ F : Finset (Tor (2*(L₀+1))), OpLe (∑ x ∈ F, DD (lay1 (2*(L₀+1))) x) (8 * F.card) := fun F => by
    classical
    induction F using Finset.induction_on with
    | empty => exact ⟨by simp, fun v => by simp [nrm]⟩
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have := ople_add (DD_le (lay1 (2*(L₀+1))) a) ih; convert this using 1; push_cast; ring
  have i := expect_sq_le ho (big Finset.univ)
  have cd : ((Finset.univ : Finset (Tor (2*(L₀+1)))).card : ℝ) = ((2*(L₀+1) : ℕ):ℝ)^2 := by
    rw [Finset.card_univ]; simp [ZMod.card]; ring
  rw [cd] at i
  have p : (0:ℝ) < (((2*(L₀+1) : ℕ):ℝ)^2)^2 := by positivity
  rw [le_div_iff₀ p] at k
  nlinarith

#print axioms claim_one
#print axioms corr_zero
#print axioms disconnected_false
#print axioms disconnected_false_each
#print axioms large_false
end Audit
