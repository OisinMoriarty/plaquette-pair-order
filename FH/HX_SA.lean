/-
FH.HX_SA: real symmetric matrices as complex ones (`cx`), and **`UpX` from Theorem G.4** (`UpX_of : FHG.G_4 → UpX`): the bridge from `FHG.pureL (tor L)` to `HX L`.
-/
import FH.HX_RE
import FH.HX_I13

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section cx
variable {n : Type} [Fintype n] [DecidableEq n]
/-- a real matrix as a complex one -/
def cx (A : Matrix n n ℝ) : Matrix n n ℂ := A.map Complex.ofReal
lemma cx_ap (A : Matrix n n ℝ) (i j) : cx A i j = (A i j : ℂ) := rfl
lemma cx_add (A B : Matrix n n ℝ) : cx (A + B) = cx A + cx B := by ext i j; simp [cx_ap]
lemma cx_sub (A B : Matrix n n ℝ) : cx (A - B) = cx A - cx B := by ext i j; simp [cx_ap]
lemma cx_neg (A : Matrix n n ℝ) : cx (-A) = -cx A := by ext i j; simp [cx_ap]
lemma cx_smul (c : ℝ) (A : Matrix n n ℝ) : cx (c • A) = (c:ℂ) • cx A := by ext i j; simp [cx_ap]
lemma cx_mul (A B : Matrix n n ℝ) : cx (A * B) = cx A * cx B := by ext i j; simp [cx_ap, Matrix.mul_apply]
lemma cx_T (A : Matrix n n ℝ) : cx Aᵀ = (cx A)ᴴ := by ext i j; simp [cx_ap, conjTranspose_apply]
lemma cx_one : cx (1 : Matrix n n ℝ) = 1 := by ext i j; by_cases h : i = j <;> simp [cx_ap, one_apply, h]
lemma cx_zero : cx (0 : Matrix n n ℝ) = 0 := by ext i j; simp [cx_ap]
lemma cx_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℝ) : cx (∑ i ∈ s, A i) = ∑ i ∈ s, cx (A i) := by ext i j; simp [cx_ap, Matrix.sum_apply]
lemma cx_inj {A B : Matrix n n ℝ} (h : cx A = cx B) : A = B := by ext i j; exact Complex.ofReal_injective (congrFun (congrFun h i) j)
lemma cx_tr (A : Matrix n n ℝ) : (cx A).trace = (A.trace : ℂ) := by simp [Matrix.trace, cx_ap]
/-- a real vector as a complex one -/
def cv (ψ : n → ℝ) : Vec n := WithLp.toLp 2 fun i => (ψ i : ℂ)
lemma act_cv (A : Matrix n n ℝ) (ψ : n → ℝ) : act (cx A) (cv ψ) = cv (A *ᵥ ψ) := by
  ext i; rw [act_apply]; show ∑ j, (A i j : ℂ) * (ψ j : ℂ) = ((∑ j, A i j * ψ j : ℝ):ℂ); push_cast; rfl
lemma inner_cv (ψ φ : n → ℝ) : (Inner.inner ℂ (cv ψ) (cv φ) : ℂ) = ((ψ ⬝ᵥ φ : ℝ):ℂ) := by
  rw [PiLp.inner_apply]; unfold dotProduct; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply]; show (φ i : ℂ) * (starRingEnd ℂ) (ψ i : ℂ) = _; rw [Complex.conj_ofReal, mul_comm]
lemma norm_cv (ψ : n → ℝ) : ‖cv ψ‖^2 = ψ ⬝ᵥ ψ := by
  have h := inner_cv ψ ψ; rw [inner_self_eq_norm_sq_to_K] at h; exact Complex.ofReal_injective (by rw [← h]; push_cast; rfl)
lemma ev_cv (A : Matrix n n ℝ) (ψ : n → ℝ) : ev (cv ψ) (cx A) = ((FHG.qf A ψ : ℝ):ℂ) := by unfold ev FHG.qf; rw [act_cv, inner_cv]
def reV (v : Vec n) : n → ℝ := fun i => (v i).re
def imV (v : Vec n) : n → ℝ := fun i => (v i).im
lemma split_v (v : Vec n) : v = cv (reV v) + Complex.I • cv (imV v) := by
  ext i; show v i = ((v i).re : ℂ) + Complex.I * ((v i).im : ℂ); rw [mul_comm]; exact (Complex.re_add_im _).symm
lemma qf_symm {A : Matrix n n ℝ} (h : Aᵀ = A) (u w : n → ℝ) : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]
lemma ev_cx {A : Matrix n n ℝ} (h : Aᵀ = A) (v : Vec n) : (ev v (cx A)).re = FHG.qf A (reV v) + FHG.qf A (imV v) := by
  have e : ev v (cx A) = ((FHG.qf A (reV v) + FHG.qf A (imV v) : ℝ):ℂ) := by
    unfold ev; nth_rewrite 1 [split_v v]; nth_rewrite 3 [split_v v]
    rw [act_vadd, act_vsmul, act_cv, act_cv, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_cv, inner_cv, inner_cv, inner_cv,
      Complex.conj_I, qf_symm h (imV v) (reV v)]
    unfold FHG.qf; push_cast; linear_combination -(((imV v ⬝ᵥ A *ᵥ imV v : ℝ)):ℂ) * Complex.I_mul_I
  rw [e, Complex.ofReal_re]
lemma norm_split (v : Vec n) : ‖v‖^2 = reV v ⬝ᵥ reV v + imV v ⬝ᵥ imV v := by
  rw [EuclideanSpace.norm_sq_eq]; unfold dotProduct; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
/-- the form bound extends from real unit vectors to all complex vectors -/
lemma form_cx {A : Matrix n n ℝ} (h : Aᵀ = A) {m : ℝ} (hm : ∀ ψ : n → ℝ, ψ ⬝ᵥ ψ = 1 → m ≤ FHG.qf A ψ) (v : Vec n) : m * ‖v‖^2 ≤ (ev v (cx A)).re := by
  have k : ∀ ψ : n → ℝ, m * (ψ ⬝ᵥ ψ) ≤ FHG.qf A ψ := fun ψ => by
    have p : 0 ≤ ψ ⬝ᵥ ψ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases p.eq_or_lt with p | p
    · have : ψ = 0 := funext fun i => mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (ψ i)).mp p.symm i (Finset.mem_univ i))
      subst this; simp [FHG.qf]
    · set c := (Real.sqrt (ψ ⬝ᵥ ψ))⁻¹ with hc
      have c2 : c * c * (ψ ⬝ᵥ ψ) = 1 := by rw [hc, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
      have := hm (c • ψ) (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, c2])
      have e : FHG.qf A (c • ψ) = c * c * FHG.qf A ψ := by unfold FHG.qf; rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [e] at this
      have q := mul_le_mul_of_nonneg_right this p.le
      calc _ ≤ c * c * FHG.qf A ψ * (ψ ⬝ᵥ ψ) := q
        _ = (c * c * (ψ ⬝ᵥ ψ)) * FHG.qf A ψ := by ring
        _ = _ := by rw [c2, one_mul]
  rw [ev_cx h, norm_split, mul_add]; exact add_le_add (k _) (k _)
lemma herm_cx {A : Matrix n n ℝ} (h : Aᵀ = A) : Herm (cx A) := by show (cx A)ᴴ = cx A; rw [← cx_T, h]
lemma minE_bdd {A : Matrix n n ℝ} (h : Aᵀ = A) : BddBelow {r | ∃ ψ : n → ℝ, ψ ⬝ᵥ ψ = 1 ∧ r = FHG.qf A ψ} :=
  ⟨gs (cx A), by
    rintro r ⟨ψ, h1, rfl⟩
    have n1 : ‖cv ψ‖ = 1 := by have := norm_cv ψ; rw [h1] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    have := gs_le (cx A) (cv ψ) n1; rwa [ev_cv, Complex.ofReal_re] at this⟩
/-- `min` of a real symmetric matrix is the ground energy of its complexification -/
lemma minE_gs [Nonempty n] {A : Matrix n n ℝ} (h : Aᵀ = A) : FHG.minE A = gs (cx A) := by
  apply le_antisymm
  · exact gs_ge_of (herm_cx h) fun v hv => by
      have := form_cx h (m := FHG.minE A) (fun ψ hψ => csInf_le (minE_bdd h) ⟨ψ, hψ, rfl⟩) v
      rwa [hv, one_pow, mul_one] at this
  · refine le_csInf ?_ ?_
    · obtain ⟨i⟩ := ‹Nonempty n›
      exact ⟨_, Pi.single i 1, by simp, rfl⟩
    · rintro r ⟨ψ, h1, rfl⟩
      have n1 : ‖cv ψ‖ = 1 := by have := norm_cv ψ; rw [h1] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
      have := gs_le (cx A) (cv ψ) n1; rwa [ev_cv, Complex.ofReal_re] at this
end cx

/-! ## The torus of Part G and the torus of Part H -/
section torus
variable {L : ℕ} [NeZero L]
/-- `ZMod L ≃ Fin L` by values -/
def zf (L : ℕ) [NeZero L] : ZMod L ≃ Fin L where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.1 : ZMod L)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_cast_of_lt i.2)
/-- the sites -/
def vE (L : ℕ) [NeZero L] : HI.Site L ≃ (FHG.tor L).V := Equiv.prodCongr (zf L) (zf L)
lemma zf_succ (h2 : 2 ≤ L) (x : ZMod L) : (x + 1).val = if x.val + 1 < L then x.val + 1 else 0 := by
  have h1 : (1 : ZMod L).val = 1 := by haveI : Fact (1 < L) := ⟨h2⟩; exact ZMod.val_one L
  have := ZMod.val_lt x
  rw [ZMod.val_add, h1]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x.val + 1 = L by omega, Nat.mod_self]
/-- neighbours agree; `hor` is the first direction -/
lemma nb_vE (h2 : 2 ≤ L) (x : HI.Site L) (j : Bool) : (FHG.tor L).nb (vE L x) (!j) = some (vE L (x + e1 L j)) := by
  cases j
  · show (FHG.tor L).nb (vE L x) true = _
    unfold FHG.Shape.nb; rw [if_pos rfl]
    have e : (x + e1 L false).1.val = _ := zf_succ h2 x.1
    have e' : (x + e1 L false).2 = x.2 := add_zero _
    by_cases h : x.1.val + 1 < L
    · rw [dif_pos (show (vE L x).1.1 + 1 < (FHG.tor L).a from h)]; congr 1
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show x.1.val + 1 = (x + e1 L false).1.val; rw [e, if_pos h]
      · show x.2.val = (x + e1 L false).2.val; rw [e']
    · rw [dif_neg (show ¬ (vE L x).1.1 + 1 < (FHG.tor L).a from h), if_pos (show (FHG.tor L).per = true from rfl)]; congr 1
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show 0 = (x + e1 L false).1.val; rw [e, if_neg h]
      · show x.2.val = (x + e1 L false).2.val; rw [e']
  · show (FHG.tor L).nb (vE L x) false = _
    unfold FHG.Shape.nb; rw [if_neg (by decide)]
    have e : (x + e1 L true).2.val = _ := zf_succ h2 x.2
    have e' : (x + e1 L true).1 = x.1 := add_zero _
    by_cases h : x.2.val + 1 < L
    · rw [dif_pos (show (vE L x).2.1 + 1 < (FHG.tor L).b from h)]; congr 1
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show x.1.val = (x + e1 L true).1.val; rw [e']
      · show x.2.val + 1 = (x + e1 L true).2.val; rw [e, if_pos h]
    · rw [dif_neg (show ¬ (vE L x).2.1 + 1 < (FHG.tor L).b from h), if_pos (show (FHG.tor L).per = true from rfl)]; congr 1
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show x.1.val = (x + e1 L true).1.val; rw [e']
      · show 0 = (x + e1 L true).2.val; rw [e, if_neg h]
/-- configurations -/
def sE (L : ℕ) [NeZero L] : Spin L ≃ ((FHG.tor L).V → Bool) := Equiv.arrowCongr (vE L) (Equiv.refl _)
lemma sE_ap (s : Spin L) (x : HI.Site L) : sE L s (vE L x) = s x := by show s ((vE L).symm (vE L x)) = s x; rw [Equiv.symm_apply_apply]
/-- transport to `Spin L` -/
def ts (A : Matrix ((FHG.tor L).V → Bool) ((FHG.tor L).V → Bool) ℝ) : SOp L := (cx A).submatrix (sE L) (sE L)
lemma ts_mul (A B) : ts (L := L) (A * B) = ts A * ts B := by unfold ts; rw [cx_mul]; exact (submatrix_mul_equiv _ _ _ (sE L) _).symm
lemma ts_add (A B) : ts (L := L) (A + B) = ts A + ts B := by unfold ts; rw [cx_add]; rfl
lemma ts_T (A) : ts (L := L) Aᵀ = (ts A)ᴴ := by unfold ts; rw [cx_T]; rfl
lemma ts_smul (c : ℝ) (A) : ts (L := L) (c • A) = (c:ℂ) • ts A := by unfold ts; rw [cx_smul]; rfl
lemma ts_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix ((FHG.tor L).V → Bool) ((FHG.tor L).V → Bool) ℝ) : ts (L := L) (∑ i ∈ s, A i) = ∑ i ∈ s, ts (A i) := by
  unfold ts; rw [cx_sum]; ext a b; simp [Matrix.sum_apply]
lemma ts_lowr (x : HI.Site L) : ts (L := L) (FHG.lowr (FHG.tor L) (vE L x)) = bS L x := by
  ext s s'
  show ((FHG.lowr (FHG.tor L) (vE L x) (sE L s) (sE L s') : ℝ):ℂ) = _
  unfold FHG.lowr bS; rw [emb_entry, sE_ap]
  have u : (sE L s = Function.update (sE L s') (vE L x) false) ↔ s x = false ∧ ∀ y, y ≠ x → s y = s' y := by
    constructor
    · intro h
      refine ⟨by have := congrFun h (vE L x); rwa [sE_ap, Function.update_self] at this, fun y hy => ?_⟩
      have := congrFun h (vE L y); rwa [sE_ap, Function.update_of_ne ((vE L).injective.ne hy), sE_ap] at this
    · rintro ⟨h1, h2⟩; funext z; obtain ⟨y, rfl⟩ := (vE L).surjective z
      by_cases hy : y = x
      · subst hy; rw [sE_ap, Function.update_self, h1]
      · rw [sE_ap, Function.update_of_ne ((vE L).injective.ne hy), sE_ap, h2 y hy]
  by_cases h : ∀ y, y ≠ x → s y = s' y
  · rw [if_pos h]
    by_cases a : s x = false ∧ s' x = true
    · rw [if_pos a, if_pos ⟨a.2, u.mpr ⟨a.1, h⟩⟩]; simp
    · rw [if_neg a, if_neg (fun g => a ⟨(u.mp g.2).1, g.1⟩)]; simp
  · rw [if_neg h, if_neg (fun g => h (u.mp g.2).2)]; simp
lemma ts_H (h2 : 2 ≤ L) : ts (L := L) (FHG.pureL (FHG.tor L)).H = HX L := by
  have e : ∀ j : Bool, ts (L := L) (FHG.edgeSum (FHG.tor L) (fun x y => (FHG.lowr (FHG.tor L) x)ᵀ * FHG.lowr (FHG.tor L) y + (FHG.lowr (FHG.tor L) y)ᵀ * FHG.lowr (FHG.tor L) x) (!j)) =
      ∑ x : HI.Site L, ((bS L x)ᴴ * bS L (x + e1 L j) + (bS L (x + e1 L j))ᴴ * bS L x) := fun j => by
    unfold FHG.edgeSum; rw [ts_sum, ← Equiv.sum_comp (vE L)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [nb_vE h2]; show ts _ = _; rw [ts_add, ts_mul, ts_mul, ts_T, ts_T, ts_lowr, ts_lowr]
  show ts (L := L) (-(1/2:ℝ) • ∑ hor : Bool, _) = _
  rw [ts_smul, ts_sum, Fintype.sum_bool]
  have a := e false; have b := e true
  simp only [Bool.not_false, Bool.not_true] at a b
  rw [a, b]; unfold HX Exch
  have t : ∀ F : HI.Site L × Bool → SOp L, ∑ e, F e = ∑ x, F (x, false) + ∑ x, F (x, true) := fun F => by
    rw [Fintype.sum_prod_type_right F, Fintype.sum_bool, add_comm]
  rw [t, ← neg_smul]; push_cast; rfl
lemma ts_Q : ts (L := L) (FHG.pureL (FHG.tor L)).Q = nS L := by
  show ts (L := L) (∑ x, (FHG.lowr (FHG.tor L) x)ᵀ * FHG.lowr (FHG.tor L) x) = _
  rw [ts_sum, ← Equiv.sum_comp (vE L)]; unfold nS
  exact Finset.sum_congr rfl fun x _ => by rw [ts_mul, ts_T, ts_lowr]
/-- forms after the transport -/
lemma ev_ts (A : Matrix ((FHG.tor L).V → Bool) ((FHG.tor L).V → Bool) ℝ) (v : Vec (Spin L)) :
    ev v (ts A) = ev (WithLp.toLp 2 fun s => v ((sE L).symm s) : Vec ((FHG.tor L).V → Bool)) (cx A) := by
  unfold ev; rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp (sE L)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [act_apply, act_apply, ← Equiv.sum_comp (sE L)]
  show Inner.inner ℂ (v s) _ = Inner.inner ℂ (v ((sE L).symm (sE L s))) _
  rw [Equiv.symm_apply_apply]; congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  show _ = cx A (sE L s) (sE L t) * v ((sE L).symm (sE L t)); rw [Equiv.symm_apply_apply]; rfl
end torus

lemma pureH_symm (s : FHG.Shape) : ((FHG.pureL s).H)ᵀ = (FHG.pureL s).H := by
  show (-(1/2:ℝ) • ∑ hor : Bool, FHG.edgeSum s _ hor)ᵀ = -(1/2:ℝ) • ∑ hor : Bool, FHG.edgeSum s _ hor
  rw [transpose_smul, transpose_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  unfold FHG.edgeSum; rw [transpose_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  cases s.nb x j with
  | none => exact transpose_zero
  | some y => show (_ + _)ᵀ = _; rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]
lemma pureQ_symm (s : FHG.Shape) : ((FHG.pureL s).Q)ᵀ = (FHG.pureL s).Q := by
  show (∑ x, (FHG.lowr s x)ᵀ * FHG.lowr s x)ᵀ = _
  rw [transpose_sum]; exact Finset.sum_congr rfl fun x _ => by rw [transpose_mul, transpose_transpose]
/-- **`UpX` from Theorem G.4** ((G5) for the square even torus) -/
theorem UpX_of (h : FHG.G_4) : UpX := by
  obtain ⟨a, ha, C, hC, LX, h⟩ := h
  refine ⟨1 / (4 * a), C, by positivity, 4, fun L nz hev hL v hv => ?_⟩
  have hN := Nn_pos (L := L)
  have sN : (FHG.tor L).N = Nn L := by unfold FHG.Shape.N FHG.tor Nn; ring
  have lB : (FHG.tor L).lB = L := by show min (L:ℝ) (L:ℝ) = L; rw [min_self]
  have ok : (FHG.tor L).B2 := by
    refine ⟨?_, by show L ≤ 2 * L; omega, by show L ≤ 2 * L; omega⟩
    unfold FHG.Shape.Ok; rw [if_pos (show (FHG.tor L).per = true from rfl)]; exact ⟨hev, hev, hL, hL⟩
  obtain ⟨h5, -, -⟩ := h (FHG.tor L) ok (C * (FHG.tor L).lB) (Or.inl rfl)
  rw [sN, lB] at h5
  let H : Matrix ((FHG.tor L).V → Bool) ((FHG.tor L).V → Bool) ℝ := (FHG.pureL (FHG.tor L)).H
  let Q : Matrix ((FHG.tor L).V → Bool) ((FHG.tor L).V → Bool) ℝ := (FHG.pureL (FHG.tor L)).Q
  have hH : Hᵀ = H := pureH_symm _
  have hQ : Qᵀ = Q := pureQ_symm _
  have tr1 : ∀ A : Matrix ((FHG.tor L).V → Bool) ((FHG.tor L).V → Bool) ℝ, Aᵀ = A → ∀ m, (∀ ψ : ((FHG.tor L).V → Bool) → ℝ, ψ ⬝ᵥ ψ = 1 → m ≤ FHG.qf A ψ) → ∀ w : Vec (Spin L), ‖w‖ = 1 → m ≤ (ev w (ts A)).re := fun A hA m hm w hw => by
    have := form_cx hA hm (WithLp.toLp 2 fun s => w ((sE L).symm s))
    rw [← ev_ts] at this
    have n : ‖(WithLp.toLp 2 fun s => w ((sE L).symm s) : Vec ((FHG.tor L).V → Bool))‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (sE L)]
      have : ‖w‖^2 = 1 := by rw [hw, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at this; rw [← this]
      exact Finset.sum_congr rfl fun s _ => by show ‖w ((sE L).symm (sE L s))‖^2 = _; rw [Equiv.symm_apply_apply]
    rwa [n, mul_one] at this
  have mE : EX L ≤ FHG.minE H := by
    refine le_csInf ⟨_, Pi.single (fun _ => false) 1, by simp, rfl⟩ ?_
    rintro r ⟨ψ, p1, rfl⟩
    have e : ev (WithLp.toLp 2 fun s => (cv ψ) (sE L s) : Vec (Spin L)) (ts H) = ((FHG.qf H ψ : ℝ):ℂ) := by
      rw [ev_ts, ← ev_cv]; congr 1; ext s; show cv ψ (sE L ((sE L).symm s)) = _; rw [Equiv.apply_symm_apply]
    have n1 : ‖(WithLp.toLp 2 fun s => (cv ψ) (sE L s) : Vec (Spin L))‖ = 1 := by
      have a1 := norm_cv ψ; rw [p1, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (sE L)] at a1
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
      rw [EuclideanSpace.norm_sq_eq]; exact a1
    have := gs_le (HX L) _ n1
    rw [← ts_H (by omega), show ts (L := L) (FHG.pureL (FHG.tor L)).H = ts H from rfl, e, Complex.ofReal_re] at this
    unfold EX; rwa [← ts_H (by omega)]
  have key : ∀ ψ : ((FHG.tor L).V → Bool) → ℝ, ψ ⬝ᵥ ψ = 1 → EX L - v / 2 * Nn L - 1 / (4 * a) * v ^ 2 * Nn L - C * L ≤ FHG.qf (H + (-v) • Q) ψ := fun ψ p1 => by
    have g := h5 ψ p1
    set Z := FHG.ZB (FHG.tor L) with hZ
    have ZT : Zᵀ = Z := by rw [hZ]; unfold FHG.ZB; rw [transpose_sub, transpose_smul, transpose_one]; congr 1
    set z := FHG.qf Z ψ with hz
    have q1 : FHG.qf Q ψ = z + Nn L / 2 := by
      have : Q = Z + (Nn L / 2) • 1 := by rw [hZ]; unfold FHG.ZB; rw [sN]; show Q = Q - _ + _; rw [sub_add_cancel]
      rw [this, hz]; unfold FHG.qf; rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, p1, smul_eq_mul, mul_one]
    have q2 : z^2 ≤ FHG.qf (Z * Z) ψ := by
      have e : FHG.qf (Z * Z) ψ = (Z *ᵥ ψ) ⬝ᵥ (Z *ᵥ ψ) := by unfold FHG.qf; rw [← mulVec_mulVec, qf_symm ZT]
      have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ψ (Z *ᵥ ψ)
      have p1' : ∑ i, ψ i ^ 2 = 1 := by rw [← p1]; exact Finset.sum_congr rfl fun i _ => pow_two _
      rw [p1', one_mul] at c
      rw [e, hz]; unfold FHG.qf dotProduct; exact c.trans (le_of_eq (Finset.sum_congr rfl fun i _ => pow_two _))
    have q3 : FHG.qf (H + (-v) • Q) ψ = FHG.qf H ψ - v * FHG.qf Q ψ := by unfold FHG.qf; rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    have g' : FHG.minE H + a / Nn L * FHG.qf (Z * Z) ψ - C * L ≤ FHG.qf H ψ := g
    have g2 : a / Nn L * z^2 ≤ a / Nn L * FHG.qf (Z * Z) ψ := mul_le_mul_of_nonneg_left q2 (by positivity)
    have sq : 0 ≤ a / Nn L * (z - v * Nn L / (2 * a))^2 := by positivity
    have sq' : a / Nn L * (z - v * Nn L / (2 * a))^2 = a / Nn L * z^2 - v * z + 1 / (4 * a) * v^2 * Nn L := by field_simp; ring
    rw [q3, q1]; rw [sq'] at sq; linarith
  have hS : (H + (-v) • Q)ᵀ = H + (-v) • Q := by rw [transpose_add, transpose_smul, hH, hQ]
  have e : HX L - (v:ℂ) • nS L = ts (H + (-v) • Q) := by rw [ts_add, ts_smul, ts_H (by omega), ts_Q]; push_cast; rw [neg_smul, sub_eq_add_neg]
  have he : Herm (HX L - (v:ℂ) • nS L) := by rw [e]; show (ts _)ᴴ = _; rw [← ts_T, hS]
  exact gs_ge_of he fun w hw => by rw [e]; exact tr1 _ hS _ key w hw
end FH.HX
#print axioms FH.HX.UpX_of
#print axioms FH.HX.minE_gs
