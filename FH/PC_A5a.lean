/-
FH.PC_A5a: **Lemma A.5(1) and the sandwich of A.5(3) in the site basis, for the true letters**: `P_X` is diagonal in every site basis, with entry 1 exactly on the labels that succeed on `X` (`Um_PP`); a failed label has energy at least `0.018` (`en_gap`); every letter of degree at most 2 has a failed input and a failed output (`sand_of`).
No axioms, no `sorry`.
-/
import FH.PC_A6
import FH.HX_UF
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PC
open FH.PB (k1_mul k2_mul k12 sitL sitL_ap)
section
variable {D : Local} (b : SBas D)
/-- projection on successes of one plaquette, one layer -/
abbrev p0 (D : Local) : Matrix Loc Loc ℂ := kb D.v2 D.v2 + kb D.v4 D.v4
lemma ov (i : b.Λ) (a : Letter) : ∑ p, star (b.u i p) * b.u (b.lab a) p = if i = b.lab a then 1 else 0 := b.ortho i _
/-- `(p ⊗ p) u_i` -/
lemma pp_u (i : b.Λ) (q : Loc × Loc) : ∑ c, ∑ c', star (b.u i (c, c')) * p0 D c q.1 * p0 D c' q.2 = if b.succ i then star (b.u i q) else 0 := by
  have s2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1/2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hr
  have r2 : r * r = 1/2 := by rw [hr, ← Complex.ofReal_mul, s2]; norm_num
  set I : (Loc → ℝ) → (Loc → ℝ) → ℂ := fun v w => ∑ c, ∑ c', star (b.u i (c, c')) * (v c * w c' : ℂ) with hI
  have e0 : ∑ c, ∑ c', star (b.u i (c, c')) * p0 D c q.1 * p0 D c' q.2 = I D.v2 D.v2 * (D.v2 q.1 * D.v2 q.2) + I D.v4 D.v4 * (D.v4 q.1 * D.v4 q.2) + I D.v4 D.v2 * (D.v4 q.1 * D.v2 q.2) + I D.v2 D.v4 * (D.v2 q.1 * D.v4 q.2) := by
    rw [hI]; simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    unfold p0 kb; simp only [Matrix.add_apply]; ring
  have he := ov b i .e; have hd := ov b i .d; have hc := ov b i .c; have hs := ov b i .s
  simp only [b.he, b.hd, b.hc, b.hs, Fintype.sum_prod_type] at he hd hc hs
  have he : I D.v2 D.v2 = if i = b.lab .e then 1 else 0 := he
  have hd : I D.v4 D.v4 = if i = b.lab .d then 1 else 0 := hd
  have hc : r * (I D.v4 D.v2 + I D.v2 D.v4) = if i = b.lab .c then 1 else 0 := by
    rw [← hc, hI]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [hr]; ring
  have hs : Complex.I * r * (I D.v4 D.v2 - I D.v2 D.v4) = if i = b.lab .s then 1 else 0 := by
    rw [← hs, hI]; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [hr]; ring
  have I2 := Complex.I_mul_I
  have a1 : I D.v4 D.v2 = r * (if i = b.lab .c then 1 else 0) - Complex.I * r * (if i = b.lab .s then 1 else 0) := by
    rw [← hc, ← hs]
    linear_combination (-(I D.v4 D.v2 + I D.v2 D.v4) - (I D.v4 D.v2 - I D.v2 D.v4)) * r2 + r * r * (I D.v4 D.v2 - I D.v2 D.v4) * I2
  have a2 : I D.v2 D.v4 = r * (if i = b.lab .c then 1 else 0) + Complex.I * r * (if i = b.lab .s then 1 else 0) := by
    rw [← hc, ← hs]
    linear_combination (-(I D.v4 D.v2 + I D.v2 D.v4) + (I D.v4 D.v2 - I D.v2 D.v4)) * r2 - r * r * (I D.v4 D.v2 - I D.v2 D.v4) * I2
  rw [e0, he, hd, a1, a2]
  have li := b.lab_inj
  have sr : star r = r := by rw [hr]; exact Complex.conj_ofReal _
  have sv : ∀ (v : Loc → ℝ) (x : Loc), star ((v x : ℝ) : ℂ) = v x := fun v x => Complex.conj_ofReal _
  have sI : star Complex.I = -Complex.I := Complex.conj_I
  by_cases h : b.succ i
  · rw [if_pos h]
    obtain ⟨a, rfl⟩ := of_decide_eq_true h
    cases a
    · simp only [li.eq_iff, reduceCtorEq, if_true, if_false, b.he, star_mul', sv]; ring
    · simp only [li.eq_iff, reduceCtorEq, if_true, if_false, b.hd, star_mul', sv]; ring
    · simp only [li.eq_iff, reduceCtorEq, if_true, if_false, b.hc, star_mul', star_add, sv, ← hr, sr]; ring
    · simp only [li.eq_iff, reduceCtorEq, if_true, if_false, b.hs, star_mul', star_sub, sv, ← hr, sr, sI]; ring
  · have n : ∀ a, i ≠ b.lab a := fun a e => h (decide_eq_true ⟨a, e.symm⟩)
    rw [if_neg h]; simp [n]
variable (s : FHG.Shape)
lemma p0_par (hD : D.Good) {a c : Loc} (h : p0 D a c ≠ 0) : pL a = pL c := by
  unfold p0 kb at h; rw [Matrix.add_apply] at h
  have : (D.v2 a ≠ 0 ∧ D.v2 c ≠ 0) ∨ (D.v4 a ≠ 0 ∧ D.v4 c ≠ 0) := by
    by_contra k; push_neg at k; apply h
    have x1 : (D.v2 a * D.v2 c : ℂ) = 0 := by by_cases u : D.v2 a = 0 <;> simp [u]; exact k.1 u
    have x2 : (D.v4 a * D.v4 c : ℂ) = 0 := by by_cases u : D.v4 a = 0 <;> simp [u]; exact k.2 u
    rw [x1, x2, add_zero]
  rw [FH.PB.nocc_eq, FH.PB.nocc_eq]
  rcases this with ⟨x, y⟩ | ⟨x, y⟩
  · rw [(hD.two a x).1, (hD.two a x).2, (hD.two c y).1, (hD.two c y).2]
  · rw [(hD.four a x).1, (hD.four a x).2, (hD.four c y).1, (hD.four c y).2]
/-- one place -/
lemma Um_p (hD : D.Good) (x : s.V) : Um b s * (l1 (D.pS x) * l2 (D.pS x)) = diagonal (fun α => if b.succ (α x) then (1:ℂ) else 0) * Um b s := by
  ext α p
  rw [← Matrix.mul_assoc, FH.PB.l2_row, diagonal_mul]
  have e1 : ∀ u, (Um b s * l1 (D.pS x)) α (p.1, u) = ∑ c, Um b s α (Function.update p.1 x c, u) * p0 D c (p.1 x) := fun u => by
    rw [FH.PB.l1_row]; exact FH.PB.emb_sum s x _ (fun w => Um b s α (w, u)) p.1
  simp only [e1]
  have e2 := FH.PB.emb_sum s x (p0 D) (fun u => ∑ c, Um b s α (Function.update p.1 x c, u) * p0 D c (p.1 x)) p.2
  refine e2.trans ?_
  have e3 : ∀ c' c, Um b s α (Function.update p.1 x c, Function.update p.2 x c') * p0 D c (p.1 x) * p0 D c' (p.2 x) = FH.PB.rs b s α x p * (star (b.u (α x) (c, c')) * p0 D c (p.1 x) * p0 D c' (p.2 x)) := fun c' c => by
    by_cases h1 : p0 D c (p.1 x) = 0
    · rw [h1]; ring
    by_cases h2 : p0 D c' (p.2 x) = 0
    · rw [h2]; ring
    rw [FH.PB.Um_rs b s α x]
    have k1 := FH.PB.Ks2 s x (Function.update p.1 x c, p.2) c' (p0_par hD h2)
    have k2 := FH.PB.Ks1 s x p c (p0_par hD h1)
    unfold FH.PB.rs; dsimp only at k1 ⊢; rw [k1, k2, Function.update_self, Function.update_self]
    have : ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (Function.update p.1 x c y, Function.update p.2 x c' y)) = ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (p.1 y, p.2 y)) :=
      Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy), Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [this]; ring
  simp only [Finset.sum_mul, e3]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [pp_u b (α x) (p.1 x, p.2 x), FH.PB.Um_rs b s α x p]
  split_ifs <;> ring
/-- **`P_X` in the site basis** -/
theorem Um_PP (hD : D.Good) (X : Finset s.V) : Um b s * PP D s X = diagonal (fun α => if ∀ x ∈ X, b.succ (α x) = true then (1:ℂ) else 0) * Um b s := by
  induction X using Finset.induction_on with
  | empty => unfold PP; rw [PX_emp, l1_one', l2_one', Matrix.mul_one, Matrix.mul_one]; simp
  | insert x X hx ih =>
    have e : PP D s (insert x X) = (l1 (D.pS x) * l2 (D.pS x)) * PP D s X := by
      unfold PP; rw [PX_ins hD hx, k1_mul, k2_mul]
      calc _ = l1 (D.pS x) * (l1 (D.PX X) * l2 (D.pS x)) * l2 (D.PX X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [k12]; simp only [Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, Um_p b s hD, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2; funext α; simp only [Finset.mem_insert, forall_eq_or_imp]
    by_cases h1 : b.succ (α x) <;> by_cases h2 : ∀ y ∈ X, b.succ (α y) = true <;> simp [h1, h2]
theorem sit_PP (hD : D.Good) (X : Finset s.V) : sit b s (PP D s X) = diagonal (fun α => if ∀ x ∈ X, b.succ (α x) = true then (1:ℂ) else 0) := by
  unfold sit; rw [Um_PP b s hD, Matrix.mul_assoc, Um1, Matrix.mul_one]
/-- an operator that vanishes on `P_X` from both sides has only entries with a failed input and a failed output -/
lemma sand_op (hD : D.Good) {X : Finset s.V} {M : M2 s} (h1 : M * PP D s X = 0) (h2 : PP D s X * M = 0) {β α : s.V → b.Λ} (h : sit b s M β α ≠ 0) :
    (∃ x ∈ X, b.succ (α x) = false) ∧ ∃ x ∈ X, b.succ (β x) = false := by
  have z : sit b s 0 = 0 := by rw [← sitL_ap, map_zero]
  constructor
  · by_contra k; push_neg at k
    have := congrFun (congrFun (congrArg (sit b s) h1) β) α
    rw [sit_mul, sit_PP b s hD, mul_diagonal, if_pos fun x hx => by simpa using k x hx, mul_one, z] at this
    exact h this
  · by_contra k; push_neg at k
    have := congrFun (congrFun (congrArg (sit b s) h2) β) α
    rw [sit_mul, sit_PP b s hD, diagonal_mul, if_pos fun x hx => by simpa using k x hx, one_mul, z] at this
    exact h this
lemma QP (hD : D.Good) (X : Finset s.V) : D.QX X * D.PX X = (0 : M1 s) ∧ D.PX X * D.QX X = (0 : M1 s) := by
  unfold Local.QX; rw [sub_mul, mul_sub, one_mul, mul_one, PX_sq hD, sub_self]; exact ⟨rfl, rfl⟩
lemma two_sand (hD : D.Good) (X : Finset s.V) (A : M1 s) : two (D.QX X * A * D.QX X) * PP D s X = 0 ∧ PP D s X * two (D.QX X * A * D.QX X) = 0 := by
  have a : (D.QX X * A * D.QX X) * D.PX X = (0 : M1 s) := by rw [mul_assoc, (QP s hD X).1, mul_zero]
  have c : D.PX X * (D.QX X * A * D.QX X) = (0 : M1 s) := by rw [← mul_assoc, ← mul_assoc, (QP s hD X).2, zero_mul, zero_mul]
  have z1 : l1 (0 : M1 s) = 0 := by unfold l1; exact zero_kronecker _
  have z2 : l2 (0 : M1 s) = 0 := by unfold l2; exact kronecker_zero _
  set B := D.QX X * A * D.QX X
  have p1 := FH.PB.PP1 hD s (X := X) (A := B) (by rw [a, c]); have p2 := FH.PB.PP2 hD s (X := X) (A := B) (by rw [a, c])
  have r1 : l1 B * PP D s X = 0 := by unfold PP; rw [← mul_assoc, ← k1_mul, a, z1, zero_mul]
  have r2 : l2 B * PP D s X = 0 := by unfold PP; rw [k12 (D.PX X) (D.PX X), ← mul_assoc, ← k2_mul, a, z2, zero_mul]
  unfold two; rw [add_mul, mul_add, r1, r2, ← p1, ← p2, r1, r2, add_zero]; exact ⟨rfl, rfl⟩
lemma QQ_sand (hD : D.Good) (X : Finset s.V) (A : M2 s) : (QQ' D s X * A * QQ' D s X) * PP D s X = 0 ∧ PP D s X * (QQ' D s X * A * QQ' D s X) = 0 := by
  have h := FH.PB.PP_sq hD s X
  have a : QQ' D s X * PP D s X = 0 := by unfold QQ'; rw [sub_mul, one_mul, h, sub_self]
  have c : PP D s X * QQ' D s X = 0 := by unfold QQ'; rw [mul_sub, mul_one, h, sub_self]
  exact ⟨by rw [mul_assoc, a, mul_zero], by rw [← mul_assoc, ← mul_assoc, c, zero_mul, zero_mul]⟩
lemma ex_sand (hD : D.Good) (X : Finset s.V) {h : M1 s} (c : h * D.PX X = D.PX X * h) : (l1 h * (1 - l2 (D.PX X)) + l2 h * (1 - l1 (D.PX X))) * PP D s X = 0 ∧ PP D s X * (l1 h * (1 - l2 (D.PX X)) + l2 h * (1 - l1 (D.PX X))) = 0 := by
  have h2 := PX_sq hD X
  have a : (1 - l2 (D.PX X)) * PP D s X = 0 := by unfold PP; rw [k12 (D.PX X) (D.PX X), ← mul_assoc, sub_mul, one_mul, ← k2_mul, h2, sub_self, zero_mul]
  have a' : (1 - l1 (D.PX X)) * PP D s X = 0 := by unfold PP; rw [← mul_assoc, sub_mul, one_mul, ← k1_mul, h2, sub_self, zero_mul]
  have p1 := FH.PB.PP1 hD s (X := X) (A := D.PX X) rfl; have p2 := FH.PB.PP2 hD s (X := X) (A := D.PX X) rfl
  have q1 := FH.PB.PP1 hD s c; have q2 := FH.PB.PP2 hD s c
  have b1 : PP D s X * (1 - l2 (D.PX X)) = 0 := by rw [mul_sub, mul_one, ← p2]; rw [sub_mul, one_mul] at a; exact a
  have b2 : PP D s X * (1 - l1 (D.PX X)) = 0 := by rw [mul_sub, mul_one, ← p1]; rw [sub_mul, one_mul] at a'; exact a'
  constructor
  · rw [add_mul, mul_assoc, mul_assoc, a, a', mul_zero, mul_zero, add_zero]
  · rw [mul_add, ← mul_assoc, ← mul_assoc, ← q1, ← q2, mul_assoc, mul_assoc, b1, b2, mul_zero, mul_zero, add_zero]
/-- **the sandwich of A.5(3)** for every letter of degree at most 2 -/
theorem sand_of (hD : D.Good) (ε : ℝ) (hor : Bool) (l : Lt s) (hl : l.deg ≤ 2) {β α : s.V → b.Λ} (h : sit b s (l.mat D ε hor) β α ≠ 0) :
    (∃ x ∈ l.X D, b.succ (α x) = false) ∧ ∃ x ∈ l.X D, b.succ (β x) = false := by
  have sm : ∀ {X : Finset s.V} {M : M2 s} (c : ℂ), (M * PP D s X = 0 ∧ PP D s X * M = 0) → ((c • M) * PP D s X = 0 ∧ PP D s X * (c • M) = 0) := fun c h => by
    rw [smul_mul_assoc, mul_smul_comm, h.1, h.2, smul_zero]; exact ⟨rfl, rfl⟩
  have z : sit b s 0 = 0 := by rw [← sitL_ap, map_zero]
  suffices k : (l.mat D ε hor) * PP D s (l.X D) = 0 ∧ PP D s (l.X D) * (l.mat D ε hor) = 0 from sand_op b s hD k.1 k.2 h
  rcases l with a | p | e | p | p | p | p | p
  · exact sm _ (two_sand s hD _ _)
  · exact sm _ (two_sand s hD _ _)
  · exact sm _ (two_sand s hD _ _)
  · refine sm _ (ex_sand s hD _ ?_)
    have h0 : ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) * D.PX (Xe s p.1) = D.PX (Xe s p.1) * ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1)) := by rw [mul_assoc, b_PX hD, ← mul_assoc, FH.PB.bs_PX hD, mul_assoc]
    have h1 := congrArg conjTranspose h0
    rw [conjTranspose_mul, conjTranspose_mul (D.PX _), PX_herm D] at h1
    split_ifs; exacts [h0, h1.symm]
  · show (if p.1.1.2 = hor then _ else _) * _ = _ ∧ _ * (if p.1.1.2 = hor then _ else _) = _
    split_ifs
    · exact QQ_sand s hD _ _
    · exact QQ_sand s hD _ _
    · rw [zero_mul, mul_zero]; exact ⟨rfl, rfl⟩
  · exact QQ_sand s hD _ _
  · exfalso; apply h
    have hk : p.2.1.length + 2 * p.2.2.length + 1 ≤ 2 := hl
    show sit b s (if 3 ≤ p.2.1.length + 2 * p.2.2.length + 1 then _ else 0) β α = 0
    rw [if_neg (by omega), z]; rfl
  · exfalso; apply h
    have hk : 2 * (p.2.length + 1) ≤ 2 := hl
    show sit b s (if p.2.length = 0 then 0 else _) β α = 0
    rw [if_pos (by omega), z]; rfl
/-! ## the gap -/
lemma sit_diag (A : M2 s) (α : s.V → b.Λ) : sit b s A α α = ev (WithLp.toLp 2 fun p => star (Um b s α p)) A := by
  unfold sit ev; rw [PiLp.inner_apply]
  simp only [act_apply, RCLike.inner_apply, mul_apply, conjTranspose_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [starRingEnd_apply]; show _ = A p q * star (Um b s α q) * star (star (Um b s α p)); rw [star_star]; ring
/-- **a failed label has energy at least `0.018`** (gap of item 1 of Lemma A.1 in the site basis) -/
theorem en_gap (hD : D.Good) [Nonempty s.V] (i : b.Λ) (h : b.succ i = false) : 0.018 ≤ b.en i := by
  classical
  obtain ⟨x⟩ := ‹Nonempty s.V›
  set α : s.V → b.Λ := fun _ => i
  set w : Vec ((s.V → Loc) × (s.V → Loc)) := WithLp.toLp 2 fun p => star (Um b s α p)
  have e1 : (ev w (two (D.hx (ord s) x))).re = b.en i := by
    rw [← sit_diag b s]; unfold sit; rw [FH.PB.Um_h b s x, Matrix.mul_assoc, Um1, Matrix.mul_one, diagonal_apply_eq, Complex.ofReal_re]
  have g : FH.HX.U.Le (((0.018:ℝ):ℂ) • D.qF x - D.hx (ord s) x : M1 s) 0 := fun v => by
    have := hx_gap hD (o := ord s) x v
    have e : ev v (((0.018:ℝ):ℂ) • D.qF x - D.hx (ord s) x : M1 s) = ((0.018:ℝ):ℂ) * ev v (D.qF x) - ev v (D.hx (ord s) x) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
    rw [e, Complex.sub_re, Complex.re_ofReal_mul]; linarith
  have g2 := g.two w
  have t : two (((0.018:ℝ):ℂ) • D.qF x - D.hx (ord s) x : M1 s) = ((0.018:ℝ):ℂ) • two (D.qF x) - two (D.hx (ord s) x) := by
    simp only [← FH.PB.twoL_ap]; rw [map_sub, map_smul]
  have e2 : ev w (((0.018:ℝ):ℂ) • two (D.qF x) - two (D.hx (ord s) x)) = ((0.018:ℝ):ℂ) * ev w (two (D.qF x)) - ev w (two (D.hx (ord s) x)) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
  rw [t, e2, Complex.sub_re, Complex.re_ofReal_mul, e1] at g2
  set N : M2 s := l1 (D.qF x) * l2 (D.qF x) with hN
  have hq : D.pS x * D.pS x = (D.pS x : M1 s) := pS_sq hD x
  have qq : D.qF x * D.qF x = (D.qF x : M1 s) := by unfold Local.qF; rw [sub_mul, mul_sub, mul_sub, hq]; simp
  have qs : (D.qF x : M1 s)ᴴ = D.qF x := by unfold Local.qF; rw [conjTranspose_sub, conjTranspose_one, pS_star]
  have e3 : two (D.qF x) = (1 - l1 (D.pS x) * l2 (D.pS x)) + Nᴴ * N := by
    have c : Nᴴ * N = N := by
      rw [hN, conjTranspose_mul, ← l1_star', ← l2_star', qs]
      calc _ = l2 (D.qF x) * (l1 (D.qF x) * l1 (D.qF x)) * l2 (D.qF x) := by simp only [Matrix.mul_assoc]
        _ = l1 (D.qF x) * (l2 (D.qF x) * l2 (D.qF x)) := by rw [← k1_mul, qq, ← k12, Matrix.mul_assoc]
        _ = _ := by rw [← k2_mul, qq]
    rw [c, hN]; unfold two Local.qF
    have s1 : l1 (1 - D.pS x : M1 s) = 1 - l1 (D.pS x) := by rw [sub_eq_add_neg, ← neg_one_smul ℂ, l1_add', l1_smul', l1_one', neg_one_smul, ← sub_eq_add_neg]
    have s2 : l2 (1 - D.pS x : M1 s) = 1 - l2 (D.pS x) := by rw [sub_eq_add_neg, ← neg_one_smul ℂ, l2_add', l2_smul', l2_one', neg_one_smul, ← sub_eq_add_neg]
    rw [s1, s2]; noncomm_ring
  have e4 : ev w (two (D.qF x)) = ev w (1 - l1 (D.pS x) * l2 (D.pS x)) + ev w (Nᴴ * N) := by rw [e3]; unfold ev; rw [act_add, inner_add_right]
  have e5 : ev w (1 - l1 (D.pS x) * l2 (D.pS x)) = 1 := by
    have h1 : sit b s (1 - l1 (D.pS x) * l2 (D.pS x)) = 1 - diagonal (fun α => if b.succ (α x) then (1:ℂ) else 0) := by
      rw [← sitL_ap, map_sub, sitL_ap, sitL_ap, sit_one]; congr 1
      unfold sit; rw [Um_p b s hD, Matrix.mul_assoc, Um1, Matrix.mul_one]
    have h2 := sit_diag b s (1 - l1 (D.pS x) * l2 (D.pS x)) α
    rw [← h2, h1, Matrix.sub_apply, one_apply_eq, diagonal_apply_eq, if_neg (by simp [α, h]), sub_zero]
  have e6 : 0 ≤ (ev w (Nᴴ * N)).re := by rw [ev_self]; exact sq_nonneg _
  rw [e4, e5, Complex.add_re, Complex.one_re] at g2
  linarith
end
end FH.PC
#print axioms FH.PC.sand_of
#print axioms FH.PC.en_gap
