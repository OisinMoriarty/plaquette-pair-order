/-
FH.PC_A5c: **Lemma A.5(2), (A17), (A18), with Remarks (b), (c): the entries of the successful part `Og` in the site basis are the rates of the path model**, for every shape, every real field `y` and every `g`:
`Og_entry`: a bond gives `mvW` (rate `1/2`, tilt `e^{θ·disp}`, factor `1 + s·skw`), a site gives the pin rate `√2 g`; an entry is zero unless the labels on the bond (site) are successes before and after, and the labels elsewhere (failed or not) agree.
No axioms, no `sorry`.
-/
import FH.PC_A5a
import FH.PA_Pure
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PC
section
variable {D : Local} (b : SBas D)
/-- `1/√2` -/
def rh : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
local notation "𝐫" => rh
lemma rh_s : star rh = rh := Complex.conj_ofReal _
/-- `b ⊗ 1` and `1 ⊗ b` in the folded letters -/
def C1 : Matrix V4 V4 ℂ := 𝐫 • (pp + Complex.I • rr')
def C2 : Matrix V4 V4 ℂ := 𝐫 • (pp - Complex.I • rr')
lemma r_sq : 𝐫 * 𝐫 = 1 / 2 := by
  unfold rh; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma C1s (a c : V4) : C1ᴴ a c = 𝐫 * (ppᴴ a c - Complex.I * rr'ᴴ a c) := by
  unfold C1; simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_mul', star_add, rh_s]; simp only [Complex.star_def, Complex.conj_I]; ring
lemma C2s (a c : V4) : C2ᴴ a c = 𝐫 * (ppᴴ a c + Complex.I * rr'ᴴ a c) := by
  unfold C2; simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_sub, rh_s]; simp only [Complex.star_def, Complex.conj_I]; ring
lemma C_hop (a b c d : V4) : C1ᴴ a c * C1 b d + C2ᴴ a c * C2 b d = ((pX a b c d + pZ a b c d : ℝ) : ℂ) := by
  rw [C1s, C2s]; push_cast; rw [← pX_e, ← pZ_e]; unfold C1 C2; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination (2 * ppᴴ a c * pp b d - 2 * rr'ᴴ a c * rr' b d * Complex.I ^ 2) * r_sq - rr'ᴴ a c * rr' b d * Complex.I_sq
lemma C_crs (a b c d : V4) : C1ᴴ a c * C2 b d + C2ᴴ a c * C1 b d = ((pX a b c d - pZ a b c d : ℝ) : ℂ) := by
  rw [C1s, C2s]; push_cast; rw [← pX_e, ← pZ_e]; unfold C1 C2; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination (2 * ppᴴ a c * pp b d + 2 * rr'ᴴ a c * rr' b d * Complex.I ^ 2) * r_sq + rr'ᴴ a c * rr' b d * Complex.I_sq
/-- the four successes as `V4` -/
def lb (a : V4) : b.Λ := b.lab (lt a)
lemma lb_inj : Function.Injective (lb b) := fun a c h => ltE.injective (b.lab_inj h)
lemma lb_of {i : b.Λ} (h : b.succ i = true) : ∃ a, i = lb b a := by
  obtain ⟨a, rfl⟩ := of_decide_eq_true h; exact ⟨ltE.symm a, by unfold lb; congr 1; exact (ltE.apply_symm_apply a).symm⟩
lemma lb_succ (a : V4) : b.succ (lb b a) = true := decide_eq_true ⟨_, rfl⟩
lemma prox_lb (a : V4) : b.prox (lb b a) = lt a := by
  have h : ∃ c, b.lab c = lb b a := ⟨_, rfl⟩
  unfold SBas.prox; rw [dif_pos h]; exact b.lab_inj h.choose_spec
/-! ## rows -/
section rows
variable (hD : D.Good)
/-- `∑_c v(c) O(c,q)` for `O = |v'⟩⟨w|` -/
lemma dtK (v v' w : Loc → ℝ) (q : Loc) : ∑ c, (v c : ℂ) * kb v' w c q = ((∑ c, v c * v' c : ℝ) : ℂ) * w q := by
  unfold kb; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
lemma sv (v : Loc → ℝ) (x : Loc) : star ((v x : ℝ) : ℂ) = v x := Complex.conj_ofReal _
include hD in
lemma ips : (∑ c, D.v2 c * D.v2 c) = 1 ∧ (∑ c, D.v4 c * D.v4 c) = 1 ∧ (∑ c, D.v2 c * D.v4 c) = 0 ∧ (∑ c, D.v4 c * D.v2 c) = 0 := by
  have h2 := congrArg (fun t => t ^ 2) hD.unit2; have h4 := congrArg (fun t => t ^ 2) hD.unit4
  have k : ∀ v : Loc → ℝ, ‖lift1 v‖ ^ 2 = ∑ c, v c * v c := fun v => by
    unfold lift1; rw [EuclideanSpace.norm_sq_eq]
    rw [← (Equiv.funUnique Unit Loc).symm.sum_comp]
    exact Finset.sum_congr rfl fun c _ => by simp [pow_two]
  refine ⟨by rw [← k]; simpa using h2, by rw [← k]; simpa using h4, hD.orth, by rw [← hD.orth]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _⟩
/-- conjugate vectors of the four successes -/
lemma us (a : V4) (q : Loc × Loc) : star (b.u (lb b a) q) = match a with
    | (false, false) => (D.v2 q.1 * D.v2 q.2 : ℂ) | (true, true) => D.v4 q.1 * D.v4 q.2
    | (true, false) => 𝐫 * (D.v4 q.1 * D.v2 q.2 + D.v2 q.1 * D.v4 q.2) | (false, true) => -Complex.I * 𝐫 * (D.v4 q.1 * D.v2 q.2 - D.v2 q.1 * D.v4 q.2) := by
  have sI : star Complex.I = -Complex.I := Complex.conj_I
  have rr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = rh := rfl
  obtain ⟨a, c⟩ := a
  cases a <;> cases c <;> simp only [lb, lt, b.he, b.hd, b.hc, b.hs, star_mul', star_add, star_sub, rr, sv, sI, rh_s]
/-- row identity, layer 1, layer 2 -/
def R1 (O : Matrix Loc Loc ℂ) (C : Matrix V4 V4 ℂ) : Prop := ∀ a (q : Loc × Loc), ∑ c, star (b.u (lb b a) (c, q.2)) * O c q.1 = ∑ a', C a a' * star (b.u (lb b a') q)
def R2 (O : Matrix Loc Loc ℂ) (C : Matrix V4 V4 ℂ) : Prop := ∀ a (q : Loc × Loc), ∑ c, star (b.u (lb b a) (q.1, c)) * O c q.2 = ∑ a', C a a' * star (b.u (lb b a') q)
lemma lin1 (v w v' w' : Loc → ℝ) (k l : ℂ) (O : Matrix Loc Loc ℂ) (q : Loc × Loc) : ∑ c, (k * (v c * w q.2 : ℂ) + l * (v' c * w' q.2)) * O c q.1 = k * (∑ c, (v c : ℂ) * O c q.1) * w q.2 + l * (∑ c, (v' c : ℂ) * O c q.1) * w' q.2 := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
lemma lin2 (v w v' w' : Loc → ℝ) (k l : ℂ) (O : Matrix Loc Loc ℂ) (q : Loc × Loc) : ∑ c, (k * (v q.1 * w c : ℂ) + l * (v' q.1 * w' c)) * O c q.2 = k * (∑ c, (w c : ℂ) * O c q.2) * v q.1 + l * (∑ c, (w' c : ℂ) * O c q.2) * v' q.1 := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
/-- the four vectors as combinations of two products -/
def ku : V4 → ℂ × ℂ | (false, false) => (1, 0) | (true, true) => (1, 0) | (true, false) => (𝐫, 𝐫) | (false, true) => (-Complex.I * 𝐫, Complex.I * 𝐫)
def kv (D : Local) : V4 → (Loc → ℝ) × (Loc → ℝ) | (false, false) => (D.v2, D.v2) | (true, true) => (D.v4, D.v4) | (true, false) => (D.v4, D.v2) | (false, true) => (D.v4, D.v2)
lemma us' (a : V4) (q : Loc × Loc) : star (b.u (lb b a) q) = (ku a).1 * ((kv D a).1 q.1 * (kv D a).2 q.2 : ℂ) + (ku a).2 * ((kv D a).2 q.1 * (kv D a).1 q.2) := by
  rw [us]; obtain ⟨a, c⟩ := a; cases a <;> cases c <;> simp only [ku, kv] <;> ring
include hD in
theorem R1_b : R1 b (kb D.v2 D.v4) C1 ∧ R1 b (kb D.v4 D.v2) C1ᴴ ∧ R2 b (kb D.v2 D.v4) C2 ∧ R2 b (kb D.v4 D.v2) C2ᴴ := by
  obtain ⟨n2, n4, o1, o2⟩ := ips hD
  have I2 := Complex.I_mul_I; have r2 := r_sq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a q <;> simp only [us'] <;> (first | rw [lin1] | rw [lin2]) <;>
    simp only [dtK, C1s, C2s] <;> (try unfold C1) <;> (try unfold C2) <;> simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    obtain ⟨a, c⟩ := a <;> cases a <;> cases c <;>
    simp [ku, kv, n2, n4, o1, o2, pp, rr', conjTranspose_apply] <;>
    first | ring1 | skip
  · linear_combination (-(D.v4 q.1 * D.v2 q.2 + D.v2 q.1 * D.v4 q.2 : ℂ) - (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2) * Complex.I ^ 2) * r2 - (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2 : ℂ) / 2 * Complex.I_sq
  · linear_combination (-(D.v4 q.1 * D.v2 q.2 + D.v2 q.1 * D.v4 q.2 : ℂ) + (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2) * Complex.I ^ 2) * r2 + (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2 : ℂ) / 2 * Complex.I_sq
  · linear_combination (-(D.v4 q.1 * D.v2 q.2 + D.v2 q.1 * D.v4 q.2 : ℂ) + (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2) * Complex.I ^ 2) * r2 + (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2 : ℂ) / 2 * Complex.I_sq
  · linear_combination (-(D.v4 q.1 * D.v2 q.2 + D.v2 q.1 * D.v4 q.2 : ℂ) - (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2) * Complex.I ^ 2) * r2 - (D.v2 q.1 * D.v4 q.2 - D.v4 q.1 * D.v2 q.2 : ℂ) / 2 * Complex.I_sq
end rows

/-! ## operators at one place -/
section op
variable (s : FHG.Shape) (hD : D.Good)
lemma m1c {a c : ℕ} (h : a % 2 = c % 2) (n : ℕ) : ((-1:ℂ)) ^ (a * n) = (-1) ^ (c * n) ∧ ((-1:ℂ)) ^ (n * a) = (-1) ^ (n * c) := by
  have k : ∀ m : ℕ, ((-1:ℂ)) ^ m = (-1) ^ (m % 2) := fun m => by conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]; norm_num
  have e : ((-1:ℂ)) ^ a = (-1) ^ c := by rw [k a, k c, h]
  exact ⟨by rw [pow_mul, pow_mul, e], by rw [mul_comm n a, mul_comm n c, pow_mul, pow_mul, e]⟩
lemma Ksp1 (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) (c : Loc) (h : pL c % 2 = pL (p.1 x) % 2) : Ks s (Function.update p.1 x c, p.2) = Ks s p := by
  unfold PA.Ks; refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun z _ => ?_
  have : pL (Function.update p.1 x c y) % 2 = pL (p.1 y) % 2 := by
    by_cases e : y = x
    · subst e; simpa using h
    · simp [e]
  dsimp only; rw [(m1c this _).1]
lemma Ksp2 (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) (c : Loc) (h : pL c % 2 = pL (p.2 x) % 2) : Ks s (p.1, Function.update p.2 x c) = Ks s p := by
  unfold PA.Ks; refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun z _ => ?_
  have : pL (Function.update p.2 x c z) % 2 = pL (p.2 z) % 2 := by
    by_cases e : z = x
    · subst e; simpa using h
    · simp [e]
  dsimp only; rw [(m1c this _).2]
/-- the operator `M` acts at `x` on successes with the matrix `C`, all other labels unchanged -/
def Row (x : s.V) (M : M2 s) (C : Matrix V4 V4 ℂ) : Prop := ∀ (β : s.V → b.Λ) a, β x = lb b a → ∀ p, (Um b s * M) β p = ∑ a', C a a' * Um b s (Function.update β x (lb b a')) p
lemma rs_up (β : s.V → b.Λ) (x : s.V) (i : b.Λ) (p) : FH.PB.rs b s (Function.update β x i) x p = FH.PB.rs b s β x p := by
  unfold FH.PB.rs; congr 1; exact Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
lemma Row_1 {O : Matrix Loc Loc ℂ} {C} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) (h : R1 b O C) (x : s.V) : Row b s x (l1 (emb x O)) C := fun β a hβ p => by
  rw [FH.PB.l1_row]
  refine (FH.PB.emb_sum s x O (fun w => Um b s β (w, p.2)) p.1).trans ?_
  have e : ∀ c, Um b s β (Function.update p.1 x c, p.2) * O c (p.1 x) = FH.PB.rs b s β x p * (star (b.u (lb b a) (c, p.2 x)) * O c (p.1 x)) := fun c => by
    by_cases h1 : O c (p.1 x) = 0
    · rw [h1]; ring
    rw [FH.PB.Um_rs b s β x]
    unfold FH.PB.rs; rw [Ksp1 s x p c (hO _ _ h1)]; dsimp only; rw [Function.update_self, hβ]
    have : ∏ y ∈ Finset.univ.erase x, star (b.u (β y) (Function.update p.1 x c y, p.2 y)) = ∏ y ∈ Finset.univ.erase x, star (b.u (β y) (p.1 y, p.2 y)) :=
      Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [this]; ring
  simp only [e]; rw [← Finset.mul_sum, h a (p.1 x, p.2 x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => by rw [FH.PB.Um_rs b s _ x p, rs_up, Function.update_self]; ring
lemma Row_2 {O : Matrix Loc Loc ℂ} {C} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) (h : R2 b O C) (x : s.V) : Row b s x (l2 (emb x O)) C := fun β a hβ p => by
  rw [FH.PB.l2_row]
  refine (FH.PB.emb_sum s x O (fun w => Um b s β (p.1, w)) p.2).trans ?_
  have e : ∀ c, Um b s β (p.1, Function.update p.2 x c) * O c (p.2 x) = FH.PB.rs b s β x p * (star (b.u (lb b a) (p.1 x, c)) * O c (p.2 x)) := fun c => by
    by_cases h1 : O c (p.2 x) = 0
    · rw [h1]; ring
    rw [FH.PB.Um_rs b s β x]
    unfold FH.PB.rs; rw [Ksp2 s x p c (hO _ _ h1)]; dsimp only; rw [Function.update_self, hβ]
    have : ∏ y ∈ Finset.univ.erase x, star (b.u (β y) (p.1 y, Function.update p.2 x c y)) = ∏ y ∈ Finset.univ.erase x, star (b.u (β y) (p.1 y, p.2 y)) :=
      Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [this]; ring
  simp only [e]; rw [← Finset.mul_sum, h a (p.1 x, p.2 x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => by rw [FH.PB.Um_rs b s _ x p, rs_up, Function.update_self]; ring
include hD in
lemma par24 (a c : Loc) : (kb D.v2 D.v4 a c ≠ 0 → pL a % 2 = pL c % 2) ∧ (kb D.v4 D.v2 a c ≠ 0 → pL a % 2 = pL c % 2) := by
  constructor <;> intro h <;> unfold kb at h <;> have h1 := left_ne_zero_of_mul h <;> have h2 := right_ne_zero_of_mul h <;> rw [Complex.ofReal_ne_zero] at h1 h2 <;> rw [FH.PB.nocc_eq, FH.PB.nocc_eq]
  · rw [(hD.two a h1).1, (hD.two a h1).2, (hD.four c h2).1, (hD.four c h2).2]
  · rw [(hD.four a h1).1, (hD.four a h1).2, (hD.two c h2).1, (hD.two c h2).2]
include hD in
/-- the four operators `b_x`, `b_x†` of the two layers -/
theorem rows (x : s.V) : Row b s x (l1 (D.bF x)) C1 ∧ Row b s x (l2 (D.bF x)) C2 ∧ Row b s x ((l1 (D.bF x))ᴴ) C1ᴴ ∧ Row b s x ((l2 (D.bF x))ᴴ) C2ᴴ := by
  obtain ⟨h1, h2, h3, h4⟩ := R1_b b hD
  have e : (D.bF x : M1 s)ᴴ = emb x (kb D.v4 D.v2) := by unfold Local.bF; rw [emb_star, kb_star]
  refine ⟨Row_1 b s (fun a c => (par24 hD a c).1) h1 x, Row_2 b s (fun a c => (par24 hD a c).1) h3 x, ?_, ?_⟩
  · rw [← l1_star', e]; exact Row_1 b s (fun a c => (par24 hD a c).2) h2 x
  · rw [← l2_star', e]; exact Row_2 b s (fun a c => (par24 hD a c).2) h4 x
lemma ent (M : M2 s) (β α : s.V → b.Λ) : sit b s M β α = ∑ p, (Um b s * M) β p * (Um b s)ᴴ p α := by unfold sit; rw [mul_apply]
lemma orth (β α : s.V → b.Λ) : ∑ p, Um b s β p * (Um b s)ᴴ p α = if β = α then 1 else 0 := by rw [← mul_apply, Um1, one_apply]
open Classical in
lemma Row.sit1 {x : s.V} {M : M2 s} {C} (h : Row b s x M C) {β α : s.V → b.Λ} {a c : V4} (hb : β x = lb b a) (ha : α x = lb b c) :
    sit b s M β α = if ∀ z, z ≠ x → β z = α z then C a c else 0 := by
  rw [ent]; simp only [h β a hb, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; simp only [← Finset.mul_sum, orth]
  have k : ∀ a', (Function.update β x (lb b a') = α) ↔ (a' = c ∧ ∀ z, z ≠ x → β z = α z) := fun a' => by
    rw [Function.update_eq_iff, ha, (lb_inj b).eq_iff]
  simp only [k]
  rw [Finset.sum_eq_single c]
  · by_cases q : ∀ z, z ≠ x → β z = α z
    · rw [if_pos ⟨rfl, q⟩, if_pos q, mul_one]
    · rw [if_neg fun r => q r.2, if_neg q, mul_zero]
  · intro a' _ n; rw [if_neg fun r => n r.1, mul_zero]
  · intro n; exact absurd (Finset.mem_univ _) n
open Classical in
lemma Row.sit2 {x y : s.V} (ne : x ≠ y) {M N : M2 s} {C C'} (h : Row b s x M C) (h' : Row b s y N C') {β α : s.V → b.Λ} {a c d e : V4} (hb : β x = lb b a) (ha : α x = lb b c) (hb' : β y = lb b d) (ha' : α y = lb b e) :
    sit b s (M * N) β α = if ∀ z, z ≠ x → z ≠ y → β z = α z then C a c * C' d e else 0 := by
  have e1 : sit b s (M * N) β α = ∑ a', C a a' * sit b s N (Function.update β x (lb b a')) α := by
    rw [ent]; simp only [ent, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (Um b s * (M * N)) β p = ∑ a', C a a' * (Um b s * N) (Function.update β x (lb b a')) p := by
      rw [← Matrix.mul_assoc, mul_apply]; simp only [h β a hb, mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  have e2 : ∀ a', sit b s N (Function.update β x (lb b a')) α = if ∀ z, z ≠ y → Function.update β x (lb b a') z = α z then C' d e else 0 := fun a' => h'.sit1 b s (by rw [Function.update_of_ne ne.symm]; exact hb') ha'
  have k : ∀ a', (∀ z, z ≠ y → Function.update β x (lb b a') z = α z) ↔ (a' = c ∧ ∀ z, z ≠ x → z ≠ y → β z = α z) := fun a' => by
    constructor
    · intro q; refine ⟨?_, fun z h1 h2 => by have := q z h2; rwa [Function.update_of_ne h1] at this⟩
      have := q x ne; rw [Function.update_self, ha] at this; exact lb_inj b this
    · rintro ⟨rfl, q⟩ z h2
      by_cases h1 : z = x
      · subst h1; rw [Function.update_self, ha]
      · rw [Function.update_of_ne h1]; exact q z h1 h2
  simp only [e2, k]
  rw [Finset.sum_eq_single c]
  · by_cases q : ∀ z, z ≠ x → z ≠ y → β z = α z
    · rw [if_pos ⟨rfl, q⟩, if_pos q]
    · rw [if_neg fun r => q r.2, if_neg q, mul_zero]
  · intro a' _ n; rw [if_neg fun r => n r.1, mul_zero]
  · intro n; exact absurd (Finset.mem_univ _) n
lemma sit_add' (A B : M2 s) : sit b s (A + B) = sit b s A + sit b s B := by unfold sit; rw [Matrix.mul_add, Matrix.add_mul]
lemma sit_smul' (c : ℂ) (A : M2 s) : sit b s (c • A) = c • sit b s A := by unfold sit; rw [Matrix.mul_smul, Matrix.smul_mul]
lemma sit_sum' {ι : Type} (I : Finset ι) (f : ι → M2 s) : sit b s (∑ i ∈ I, f i) = ∑ i ∈ I, sit b s (f i) := by unfold sit; rw [Matrix.mul_sum, Matrix.sum_mul]
include hD in
/-- between projections on successes -/
lemma sit_PMP (X : Finset s.V) (M : M2 s) (β α : s.V → b.Λ) : sit b s (PP D s X * M * PP D s X) β α = if (∀ x ∈ X, b.succ (β x) = true) ∧ ∀ x ∈ X, b.succ (α x) = true then sit b s M β α else 0 := by
  rw [sit_mul, sit_mul, sit_PP b s hD, mul_diagonal, diagonal_mul]
  split_ifs <;> first | (exfalso; tauto) | simp
/-! ## bonds and pins -/
/-- skew field on the bond -/
def skB (y : FHG.Fld) (e : Bd s) : ℝ := if e.1.2 = y.hor then y.s else 0
/-- the operator of the bond in `Og` -/
def Bnd (D : Local) (y : FHG.Fld) (e : Bd s) : M2 s := (1/2:ℂ) • two ((Real.exp (tiltB s y e) : ℂ) • ((D.bF (bsn e))ᴴ * D.bF (bfs e)) + (Real.exp (-tiltB s y e) : ℂ) • ((D.bF (bsn e))ᴴ * D.bF (bfs e))ᴴ) +
      (if e.1.2 = y.hor then (y.s : ℂ) • ((Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ) else 0)
include hD in
open Classical in
theorem bond_entry (y : FHG.Fld) (e : Bd s) (ne : bfs e ≠ bsn e) (β α : s.V → b.Λ) : sit b s (PP D s (Xe s e) * Bnd s D y e * PP D s (Xe s e)) β α =
    if ((∀ x ∈ Xe s e, b.succ (β x) = true) ∧ ∀ x ∈ Xe s e, b.succ (α x) = true) ∧ ∀ z, z ∉ Xe s e → β z = α z then
      ((mvW e.1.2 (tiltB s y e) (skB s y e) (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e))) : ℝ) : ℂ) else 0 := by
  rw [sit_PMP b s hD]
  by_cases h : (∀ x ∈ Xe s e, b.succ (β x) = true) ∧ ∀ x ∈ Xe s e, b.succ (α x) = true
  swap
  · rw [if_neg h, if_neg fun k => h k.1]
  rw [if_pos h]
  have m1 : bfs e ∈ Xe s e := by simp [PA.Xe]
  have m2 : bsn e ∈ Xe s e := by simp [PA.Xe]
  obtain ⟨a, ha⟩ := lb_of b (h.1 _ m2); obtain ⟨b', hb⟩ := lb_of b (h.1 _ m1)
  obtain ⟨c, hc⟩ := lb_of b (h.2 _ m2); obtain ⟨d, hd⟩ := lb_of b (h.2 _ m1)
  have offe : ∀ β α : s.V → b.Λ, (∀ z, z ≠ bsn e → z ≠ bfs e → β z = α z) ↔ ∀ z, z ∉ Xe s e → β z = α z := fun β α => by
    refine forall_congr' fun z => ?_
    simp only [PA.Xe, Finset.mem_insert, Finset.mem_singleton, not_or]; tauto
  obtain ⟨x1, x2, x3, x4⟩ := rows b s hD (bsn e); obtain ⟨y1, y2, y3, y4⟩ := rows b s hD (bfs e)
  have H : ∀ {β α : s.V → b.Λ} {a b' c d : V4}, β (bsn e) = lb b a → β (bfs e) = lb b b' → α (bsn e) = lb b c → α (bfs e) = lb b d →
      sit b s (two ((D.bF (bsn e))ᴴ * D.bF (bfs e))) β α = (if ∀ z, z ∉ Xe s e → β z = α z then ((pX a b' c d + pZ a b' c d : ℝ) : ℂ) else 0) ∧
      sit b s (Cxy D (bsn e) (bfs e)) β α = if ∀ z, z ∉ Xe s e → β z = α z then ((pX a b' c d - pZ a b' c d : ℝ) : ℂ) else 0 := fun {β α a b' c d} ha hb hc hd => by
    constructor
    · unfold two; rw [FH.PB.k1_mul, FH.PB.k2_mul, l1_star', l2_star', sit_add', Matrix.add_apply, x3.sit2 b s ne.symm y1 ha hc hb hd, x4.sit2 b s ne.symm y2 ha hc hb hd, ← C_hop]
      simp only [offe]; split_ifs <;> simp
    · unfold Cxy; rw [sit_add', Matrix.add_apply, x3.sit2 b s ne.symm y2 ha hc hb hd, x4.sit2 b s ne.symm y1 ha hc hb hd, ← C_crs]
      simp only [offe]; split_ifs <;> simp
  have tw : two ((Real.exp (tiltB s y e) : ℂ) • ((D.bF (bsn e))ᴴ * D.bF (bfs e)) + (Real.exp (-tiltB s y e) : ℂ) • ((D.bF (bsn e))ᴴ * D.bF (bfs e))ᴴ : M1 s) =
      (Real.exp (tiltB s y e) : ℂ) • two ((D.bF (bsn e))ᴴ * D.bF (bfs e)) + (Real.exp (-tiltB s y e) : ℂ) • (two ((D.bF (bsn e))ᴴ * D.bF (bfs e)))ᴴ := by
    unfold two; rw [l1_add', l2_add', l1_smul', l1_smul', l2_smul', l2_smul', l1_star', l2_star', conjTranspose_add]; module
  have sk : (if e.1.2 = y.hor then (y.s : ℂ) • ((Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ) else 0 : M2 s) =
      (skB s y e : ℂ) • ((Real.exp (tiltB s y e) : ℂ) • Cxy D (bsn e) (bfs e) + (-(Real.exp (-tiltB s y e) : ℂ)) • (Cxy D (bsn e) (bfs e))ᴴ) := by
    unfold skB; split_ifs with k
    · have : tiltB s y e = bax y := by unfold tiltB bax; rw [k]
      rw [this, neg_smul, sub_eq_add_neg]
    · simp
  have h1 := H ha hb hc hd; have h2 := H hc hd ha hb
  have sy : (∀ z, z ∉ Xe s e → α z = β z) ↔ ∀ z, z ∉ Xe s e → β z = α z := ⟨fun k z hz => (k z hz).symm, fun k z hz => (k z hz).symm⟩
  unfold Bnd
  rw [tw, sk]
  simp only [sit_add', sit_smul', Matrix.add_apply, Matrix.smul_apply, sit_star, conjTranspose_apply, smul_eq_mul]
  rw [h1.1, h1.2, h2.1, h2.2]
  simp only [sy]
  by_cases k : ∀ z, z ∉ Xe s e → β z = α z
  · rw [if_pos (And.intro h k)]; simp only [if_pos k, Complex.star_def, Complex.conj_ofReal]
    rw [ha, hb, hc, hd, prox_lb, prox_lb, prox_lb, prox_lb, ← loc_mv]; push_cast; ring
  · rw [if_neg (show ¬ (((∀ x ∈ PA.Xe s e, b.succ (β x) = true) ∧ ∀ x ∈ PA.Xe s e, b.succ (α x) = true) ∧ ∀ z, z ∉ PA.Xe s e → β z = α z) from fun q => k q.2)]; simp only [if_neg k, star_zero, mul_zero, add_zero]
lemma C_pin (a c : V4) : C1 a c + C1ᴴ a c + (C2 a c + C2ᴴ a c) = if pinMove (lt c) (lt a) = true then ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have q : 𝐫 + 𝐫 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    unfold rh; rw [← Complex.ofReal_add]; congr 1
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); have p : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  rw [C1s, C2s, ← q]; unfold C1 C2; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  obtain ⟨a1, a2⟩ := a; obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases c1 <;> cases c2 <;> simp [pp, rr', lt, pinMove, conjTranspose_apply]
include hD in
open Classical in
theorem pin_entry (x : s.V) (β α : s.V → b.Λ) : sit b s (PP D s {x} * two (D.bF x + (D.bF x)ᴴ) * PP D s {x}) β α =
    if (b.succ (β x) = true ∧ b.succ (α x) = true) ∧ (∀ z, z ≠ x → β z = α z) ∧ pinMove (b.prox (α x)) (b.prox (β x)) = true then ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  rw [sit_PMP b s hD]; simp only [Finset.mem_singleton, forall_eq]
  by_cases h : b.succ (β x) = true ∧ b.succ (α x) = true
  swap
  · rw [if_neg h, if_neg fun k => h k.1]
  rw [if_pos h]
  obtain ⟨a, ha⟩ := lb_of b h.1; obtain ⟨c, hc⟩ := lb_of b h.2
  obtain ⟨x1, x2, x3, x4⟩ := rows b s hD x
  unfold two; rw [l1_add', l2_add', l1_star', l2_star']
  simp only [sit_add', Matrix.add_apply]
  rw [x1.sit1 b s ha hc, x2.sit1 b s ha hc, x3.sit1 b s ha hc, x4.sit1 b s ha hc, ha, hc, prox_lb, prox_lb]
  by_cases k : ∀ z, z ≠ x → β z = α z
  · simp only [if_pos k]; rw [C_pin]; refine if_congr ⟨fun q => ⟨⟨lb_succ b a, lb_succ b c⟩, k, q⟩, fun q => q.2.2⟩ rfl rfl
  · simp only [if_neg k, add_zero]; rw [if_neg fun q => k q.2.1]
include hD in
open Classical in
/-- **Lemma A.5(2) with Remarks (b), (c)**: every entry of `Og` in the site basis; first letter of `mvW` at `bfs e`, as in `FreeEvent.move` -/
theorem Og_entry (ne : ∀ e : Bd s, bfs e ≠ bsn e) (y : FHG.Fld) (g : ℝ) (β α : s.V → b.Λ) : Og b s y g β α =
    (∑ e : Bd s, if ((∀ x ∈ Xe s e, b.succ (β x) = true) ∧ ∀ x ∈ Xe s e, b.succ (α x) = true) ∧ ∀ z, z ∉ Xe s e → β z = α z then
      ((mvW e.1.2 (tiltB s y e) (skB s y e) (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e))) : ℝ) : ℂ) else 0) +
    ∑ x : s.V, if (b.succ (β x) = true ∧ b.succ (α x) = true) ∧ (∀ z, z ≠ x → β z = α z) ∧ pinMove (b.prox (α x)) (b.prox (β x)) = true then ((Real.sqrt 2 * g : ℝ) : ℂ) else 0 := by
  have e0 : Og b s y g = sit b s (∑ e : Bd s, PP D s (Xe s e) * Bnd s D y e * PP D s (Xe s e) + (g:ℂ) • ∑ x : s.V, PP D s {x} * two (D.bF x + (D.bF x)ᴴ) * PP D s {x}) := by unfold Og Bnd; congr!
  rw [e0, sit_add', sit_smul', sit_sum', sit_sum', Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun e _ => bond_entry b s hD y e (ne e) β α) (Finset.sum_congr rfl fun x _ => ?_)
  rw [pin_entry b s hD]; split_ifs
  · push_cast; ring
  · rw [mul_zero]
end op
include b in
/-- on the even torus: `P.τ · Og` between successful states has the amplitudes of `FreeEvent` (`amplitude`, tilt, `1 + s·skw`) -/
theorem Og_tor (hD : D.Good) (P : FH.Params) {d : ℕ} (hev : Even d) (hd : 4 ≤ d) (y : FHG.Fld) (g : ℝ) (β α : (FHG.tor d).V → b.Λ) (e : Bd (FHG.tor d))
    (h : (∀ x ∈ PA.Xe (FHG.tor d) e, b.succ (β x) = true) ∧ ∀ x ∈ PA.Xe (FHG.tor d) e, b.succ (α x) = true) (off : ∀ z, z ∉ PA.Xe (FHG.tor d) e → β z = α z)
    (hm : ordMove (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e))) = true) :
    (P.τ : ℂ) * sit b (FHG.tor d) (PP D (FHG.tor d) (PA.Xe _ e) * Bnd (FHG.tor d) D y e * PP D (FHG.tor d) (PA.Xe _ e)) β α =
      ((amplitude P g (.move (0,0) e.1.2 (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e)))) *
        Real.exp (tiltB (FHG.tor d) y e * (((b.prox (α (bfs e))).n - (b.prox (β (bfs e))).n : ℤ) : ℝ)) *
        (1 + skB (FHG.tor d) y e * FHG.skw e.1.2 (.move (0,0) e.1.2 (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e))))) : ℝ) : ℂ) := by
  classical
  have ok : (FHG.tor d).Ok := by unfold FHG.Shape.Ok; rw [if_pos (show (FHG.tor d).per = true from rfl)]; exact ⟨hev, hev, hd, hd⟩
  rw [bond_entry b _ hD y e ((gr_ok ok).ne e), if_pos (And.intro h off), ← Complex.ofReal_mul, mvW_amp P _ _ _ g _ _ _ _ hm]
end
end FH.PC
#print axioms FH.PC.Og_entry
#print axioms FH.PC.Og_tor
