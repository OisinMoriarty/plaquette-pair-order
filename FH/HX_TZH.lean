/-
FH.HX_TZH: **Theorem G.4** (`FHG.G_4`): (G5), the sharpening on large square tori, two layers, (G6).
-/
import FH.HX_TZG

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

/-! ## From sectors to the form -/
section sec
variable {n : Type} [Fintype n] [DecidableEq n]
/-- a matrix that conserves `q` and is nonnegative in every sector is nonnegative -/
lemma sec_nn {M : Matrix n n ℂ} {q : n → ℝ} (hc : ∀ s t, q s ≠ q t → M s t = 0) (h : ∀ (v : Vec n) (y : ℝ), (∀ s, v s ≠ 0 → q s = y) → 0 ≤ (ev v M).re) (v : Vec n) : 0 ≤ (ev v M).re := by
  classical
  let Y := Finset.univ.image q
  let p : ℝ → Vec n := fun y => WithLp.toLp 2 fun s => if q s = y then v s else 0
  have ex : ∀ w : Vec n, ev w M = ∑ s, ∑ t, conj (w s) * (M s t * w t) := fun w => by
    unfold ev; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, act_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
  have e : ev v M = ∑ y ∈ Y, ev (p y) M := by
    simp only [ex]; rw [Finset.sum_comm (s := Y)]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm (s := Y)]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (q s)]
    · show _ = conj (if q s = q s then v s else 0) * (M s t * if q t = q s then v t else 0)
      rw [if_pos rfl]; by_cases k : q t = q s
      · rw [if_pos k]
      · rw [hc s t (Ne.symm k), if_neg k]; ring
    · intro y _ hy; show conj (if q s = y then v s else 0) * _ = 0; rw [if_neg (Ne.symm hy)]; simp
    · intro k; exact absurd (Finset.mem_image_of_mem q (Finset.mem_univ s)) k
  rw [e, Complex.re_sum]
  refine Finset.sum_nonneg fun y _ => h (p y) y fun s hs => ?_
  by_contra k; exact hs (if_neg k)
end sec

section shp
variable (s : FHG.Shape)
abbrev Cf := s.V → Bool
def Hr : Matrix (Cf s) (Cf s) ℝ := (FHG.pureL s).H
def Qr : Matrix (Cf s) (Cf s) ℝ := (FHG.pureL s).Q
lemma Hr_T : (Hr s)ᵀ = Hr s := pureH_symm s
lemma Qr_T : (Qr s)ᵀ = Qr s := pureQ_symm s
lemma cx_lowr (x : s.V) : cx (FHG.lowr s x) = bg x := by
  ext i j; rw [cx_ap]; unfold FHG.lowr bg; rw [emb_ap]
  by_cases h : ∀ y, y ≠ x → i y = j y
  · rw [if_pos h]; unfold sm
    by_cases a : i x = false ∧ j x = true
    · have u : i = Function.update j x false := by
        funext y; by_cases hy : y = x
        · subst hy; rw [Function.update_self, a.1]
        · rw [Function.update_of_ne hy, h y hy]
      rw [if_pos a, if_pos ⟨a.2, u⟩, Complex.ofReal_one]
    · rw [if_neg a, if_neg]; · simp
      rintro ⟨g1, g2⟩; exact a ⟨by rw [g2, Function.update_self], g1⟩
  · rw [if_neg h, if_neg]; · simp
    rintro ⟨g1, g2⟩; exact h fun y hy => by rw [g2, Function.update_of_ne hy]
lemma cx_Hr : cx (Hr s) = HN s.nb := by
  show cx (-(1/2:ℝ) • ∑ hor : Bool, FHG.edgeSum s (fun x y => (FHG.lowr s x)ᵀ * FHG.lowr s y + (FHG.lowr s y)ᵀ * FHG.lowr s x) hor) = _
  unfold HN; rw [cx_smul, cx_sum, Fintype.sum_prod_type_right]; congr 1
  · push_cast; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold FHG.edgeSum; rw [cx_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    cases s.nb x j with
    | none => exact cx_zero
    | some y => show cx (_ + _) = XX x y; unfold XX; rw [cx_add, cx_mul, cx_mul, cx_T, cx_T, cx_lowr, cx_lowr]
lemma cx_Qr : cx (Qr s) = nG s.V := by
  show cx (∑ x, (FHG.lowr s x)ᵀ * FHG.lowr s x) = _
  rw [cx_sum]; unfold nG; exact Finset.sum_congr rfl fun x _ => by rw [cx_mul, cx_T, cx_lowr]
end shp
section oc
variable {S : Type} [Fintype S] [DecidableEq S]
def oc (s : S → Bool) : ℝ := ∑ x, if s x = true then 1 else 0
lemma nG_diag : nG S = diagonal fun s => ((oc s : ℝ):ℂ) := by
  have k : ∀ x : S, (bg x)ᴴ * bg x = diagonal fun s : S → Bool => if s x = true then (1:ℂ) else 0 := fun x => by
    unfold bg; rw [emb_star, emb_mul]; ext s t; rw [emb_entry]
    have e : ∀ a b, (smᴴ * sm) a b = if a = true ∧ b = true then (1:ℂ) else 0 := fun a b => by
      rw [Matrix.mul_apply, Fintype.sum_bool]; simp only [conjTranspose_apply, sm]; cases a <;> cases b <;> simp
    rw [e]
    by_cases h : s = t
    · subst h; rw [diagonal_apply_eq, if_pos fun _ _ => rfl]; simp
    · rw [diagonal_apply_ne _ h]; split_ifs with h1 h2
      · exact absurd (funext fun y => by
          by_cases hy : y = x
          · subst hy; rw [h2.1, h2.2]
          · exact h1 y hy) h
      · rfl
      · rfl
  unfold nG; simp only [k]; ext s t; rw [Matrix.sum_apply]
  by_cases h : s = t
  · subst h; simp only [diagonal_apply_eq]; unfold oc; rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  · simp only [diagonal_apply_ne _ h, Finset.sum_const_zero]
lemma HN_nG (nb : S → Bool → Option S) : nG S * HN nb = HN nb * nG S := by
  have k : ∀ x y : S, nG S * XX x y = XX x y * nG S := fun x y => by
    have a := bg_brk x; have b := bg_brk y
    have nh : (nG S)ᴴ = nG S := by unfold nG; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have a' := congrArg conjTranspose a; have b' := congrArg conjTranspose b
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_neg, nh] at a' b'
    rw [← sub_eq_zero]; unfold XX
    have : nG S * ((bg x)ᴴ * bg y + (bg y)ᴴ * bg x) - ((bg x)ᴴ * bg y + (bg y)ᴴ * bg x) * nG S
      = -((bg x)ᴴ * nG S - nG S * (bg x)ᴴ) * bg y + (bg x)ᴴ * (nG S * bg y - bg y * nG S) + (-((bg y)ᴴ * nG S - nG S * (bg y)ᴴ) * bg x + (bg y)ᴴ * (nG S * bg x - bg x * nG S)) := by noncomm_ring
    rw [this, a, b, a', b']; noncomm_ring
  unfold HN; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  cases nb p.1 p.2 with
  | none => dsimp only; rw [mul_zero, zero_mul]
  | some y => exact k _ _
end oc
/-- the operator of (G5) minus its bound -/
def MrG (s : FHG.Shape) (c D : ℝ) : Matrix (Cf s) (Cf s) ℝ := Hr s - (FHG.minE (Hr s) - D) • 1 - (c / s.N) • ((Qr s - (s.N/2) • 1) * (Qr s - (s.N/2) • 1))
lemma Mr_nn {s : FHG.Shape} {c D : ℝ} (h : SB s.nb c D) (ψ : Cf s → ℝ) : 0 ≤ FHG.qf (MrG s c D) ψ := by
  haveI : Nonempty (Cf s) := ⟨fun _ => false⟩
  have cN : ((Fintype.card s.V : ℕ) : ℝ) = s.N := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have mg : FHG.minE (Hr s) = gs (HN s.nb) := by rw [minE_gs (Hr_T s), cx_Hr]
  have dZ : cx ((Qr s - (s.N/2) • 1) * (Qr s - (s.N/2) • 1)) = diagonal fun t : Cf s => (((oc t - s.N/2)^2 : ℝ):ℂ) := by
    have : cx (Qr s - (s.N/2) • 1) = diagonal fun t : Cf s => ((oc t - s.N/2 : ℝ):ℂ) := by
      rw [cx_sub, cx_smul, cx_one, cx_Qr, nG_diag]; ext a b; rw [Matrix.sub_apply, Matrix.smul_apply]
      by_cases e : a = b
      · subst e; simp
      · rw [diagonal_apply_ne _ e, diagonal_apply_ne _ e, one_apply_ne e]; simp
    rw [cx_mul, this, diagonal_mul_diagonal]; congr 1; funext t; push_cast; ring
  have eM : cx (MrG s c D) = HN s.nb + (-(((gs (HN s.nb) - D : ℝ)):ℂ)) • 1 + (-((c / s.N : ℝ):ℂ)) • diagonal fun t : Cf s => (((oc t - s.N/2)^2 : ℝ):ℂ) := by
    unfold MrG; rw [cx_sub, cx_sub, cx_smul, cx_smul, dZ, cx_one, cx_Hr, mg, neg_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg]
  have := sec_nn (M := cx (MrG s c D)) (q := oc) (fun a b hab => ?_) (fun v y hv => ?_) (cv ψ)
  · rwa [ev_cv, Complex.ofReal_re] at this
  · have k := congrFun (congrFun (HN_nG s.nb) a) b
    rw [nG_diag, diagonal_mul, mul_diagonal] at k
    have z : HN s.nb a b = 0 := by
      have : (((oc a : ℝ):ℂ) - ((oc b : ℝ):ℂ)) * HN s.nb a b = 0 := by linear_combination k
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun e => hab (Complex.ofReal_injective e))
    have ab : a ≠ b := fun e => hab (by rw [e])
    rw [eM, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, z, one_apply_ne ab, diagonal_apply_ne _ ab]; simp
  · have dg : ∀ f : ℝ → ℝ, act (diagonal fun t : Cf s => ((f (oc t) : ℝ):ℂ)) v = ((f y : ℝ):ℂ) • v := fun f => by
      ext t; rw [act_apply, Finset.sum_eq_single t (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
      show _ = ((f y : ℝ):ℂ) * v t
      by_cases k : v t = 0
      · rw [k, mul_zero, mul_zero]
      · rw [hv t k]
    have b := h v y (by rw [nG_diag]; exact dg id)
    have e3 : ev v (diagonal fun t : Cf s => (((oc t - s.N/2)^2 : ℝ):ℂ)) = (((y - s.N/2)^2 * ‖v‖^2 : ℝ):ℂ) := by
      unfold ev; rw [dg fun z => (z - s.N/2)^2, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [eM, ev_add', ev_add', ev_smul', ev_smul', ev_1', e3, Complex.add_re, Complex.add_re, neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    rw [cN] at b
    have : c * (y - s.N/2)^2 / s.N * ‖v‖^2 = c / s.N * ((y - s.N/2)^2 * ‖v‖^2) := by ring
    linarith

/-! ## Quadratic forms -/
section qfs
variable {n : Type} [Fintype n] [DecidableEq n]
lemma qf_add (A B : Matrix n n ℝ) (ψ : n → ℝ) : FHG.qf (A + B) ψ = FHG.qf A ψ + FHG.qf B ψ := by unfold FHG.qf; rw [add_mulVec, dotProduct_add]
lemma qf_sub (A B : Matrix n n ℝ) (ψ : n → ℝ) : FHG.qf (A - B) ψ = FHG.qf A ψ - FHG.qf B ψ := by unfold FHG.qf; rw [sub_mulVec, dotProduct_sub]
lemma qf_smul (c : ℝ) (A : Matrix n n ℝ) (ψ : n → ℝ) : FHG.qf (c • A) ψ = c * FHG.qf A ψ := by unfold FHG.qf; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma qf_one (ψ : n → ℝ) : FHG.qf 1 ψ = ψ ⬝ᵥ ψ := by unfold FHG.qf; rw [one_mulVec]
lemma qf_sq {A : Matrix n n ℝ} (h : Aᵀ = A) (ψ : n → ℝ) : FHG.qf (A * A) ψ = (A *ᵥ ψ) ⬝ᵥ (A *ᵥ ψ) := by
  unfold FHG.qf; rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h]
lemma qf_sq_nn {A : Matrix n n ℝ} (h : Aᵀ = A) (ψ : n → ℝ) : 0 ≤ FHG.qf (A * A) ψ := by
  rw [qf_sq h]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
lemma qf_cs {A : Matrix n n ℝ} (h : Aᵀ = A) {ψ : n → ℝ} (h1 : ψ ⬝ᵥ ψ = 1) : FHG.qf A ψ ^ 2 ≤ FHG.qf (A * A) ψ := by
  rw [qf_sq h]; have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ψ (A *ᵥ ψ)
  have e : ∀ f : n → ℝ, ∑ i, f i ^ 2 = f ⬝ᵥ f := fun f => Finset.sum_congr rfl fun i _ => pow_two _
  rw [e, e, h1, one_mul] at this; exact this
lemma qf_k1 (A : Matrix n n ℝ) (ψ : n × n → ℝ) : FHG.qf (A ⊗ₖ (1 : Matrix n n ℝ)) ψ = ∑ j, FHG.qf A fun i => ψ (i, j) := by
  unfold FHG.qf dotProduct mulVec dotProduct; rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by dsimp only; rw [kroneckerMap_apply, one_apply_ne (Ne.symm hb)]; ring) (by simp)]; dsimp only; rw [kroneckerMap_apply, one_apply_eq, mul_one]
lemma qf_k2 (A : Matrix n n ℝ) (ψ : n × n → ℝ) : FHG.qf ((1 : Matrix n n ℝ) ⊗ₖ A) ψ = ∑ i, FHG.qf A fun j => ψ (i, j) := by
  unfold FHG.qf dotProduct mulVec dotProduct; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single i (fun b _ hb => by dsimp only; rw [kroneckerMap_apply, one_apply_ne (Ne.symm hb)]; ring) (by simp)]; dsimp only; rw [kroneckerMap_apply, one_apply_eq, one_mul]
end qfs
/-- two layers -/
lemma two_nn {s : FHG.Shape} {c D : ℝ} (hc : 0 ≤ c / s.N) (h : ∀ ψ, 0 ≤ FHG.qf (MrG s c D) ψ) (ψ : FHG.I2 s → ℝ) (h1 : ψ ⬝ᵥ ψ = 1) :
    2 * FHG.minE (Hr s) + c / 2 / s.N * FHG.qf ((FHG.Q2X s - s.N • 1) * (FHG.Q2X s - s.N • 1)) ψ - 2 * D ≤ FHG.qf (FHG.H2X s) ψ := by
  set Z := Qr s - (s.N/2) • 1 with hZ
  have ZT : Zᵀ = Z := by rw [hZ, transpose_sub, transpose_smul, transpose_one, Qr_T]
  have eW : FHG.Q2X s - s.N • 1 = Z ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) + (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ Z := by
    show Qr s ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) + (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ Qr s - s.N • 1 = _
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [hZ, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.smul_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases e1 : a = a' <;> by_cases e2 : b = b' <;> simp [e1, e2] <;> ring
  have eH : FHG.H2X s = MrG s c D ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) + (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ MrG s c D + (2 * (FHG.minE (Hr s) - D)) • 1
      + (c / s.N) • ((Z * Z) ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) + (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ (Z * Z)) := by
    show Hr s ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) + (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ Hr s = _
    have : Hr s = MrG s c D + (FHG.minE (Hr s) - D) • 1 + (c / s.N) • (Z * Z) := by unfold MrG; rw [← hZ]; abel
    nth_rewrite 1 2 [this]
    generalize FHG.minE (Hr s) - D = e; generalize MrG s c D = M; generalize Z * Z = Y; generalize c / s.N = r
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.add_apply, kroneckerMap_apply, Matrix.smul_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases e1 : a = a' <;> by_cases e2 : b = b' <;> simp [e1, e2] <;> ring
  set A := Z ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) with hA
  set B := (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ Z with hB
  have AT : Aᵀ = A := by rw [hA, ← kroneckerMap_transpose, ZT, transpose_one]
  have BT : Bᵀ = B := by rw [hB, ← kroneckerMap_transpose, ZT, transpose_one]
  have A2 : (Z * Z) ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) = A * A := by rw [hA, ← mul_kronecker_mul, one_mul]
  have B2 : (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ (Z * Z) = B * B := by rw [hB, ← mul_kronecker_mul, one_mul]
  have par : (A + B) * (A + B) + (A - B) * (A - B) = (2:ℝ) • (A * A + B * B) := by rw [two_smul]; noncomm_ring
  have p1 := congrArg (fun M => FHG.qf M ψ) par
  simp only [qf_add, qf_smul] at p1
  have p2 := qf_sq_nn (A := A - B) (by rw [transpose_sub, AT, BT]) ψ
  rw [eW, eH, A2, B2, qf_add, qf_add, qf_add, qf_smul, qf_smul, qf_one, h1, qf_add, qf_k1, qf_k2]
  have q1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h fun i => ψ (i, j)
  have q2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h fun j => ψ (i, j)
  have r := mul_le_mul_of_nonneg_left (show FHG.qf ((A + B) * (A + B)) ψ ≤ 2 * (FHG.qf (A * A) ψ + FHG.qf (B * B) ψ) by linarith) hc
  have : c / 2 / s.N * FHG.qf ((A + B) * (A + B)) ψ = c / s.N * FHG.qf ((A + B) * (A + B)) ψ / 2 := by ring
  rw [this]; linarith
/-- (G6) -/
lemma g6 {c N x v ν e D h q2 : ℝ} (hc : 0 < c) (hN : 0 < N) (h2 : 2 * e + c / 2 / N * q2 - 2 * D ≤ h) (hx : (x - N)^2 ≤ q2) :
    v * (x - ν * N) - h ≤ -(2 * e) + v^2 * N / (2 * c) + |v| * |ν - 1| * N + 2 * D := by
  have a : c / 2 / N * (x - N)^2 ≤ c / 2 / N * q2 := mul_le_mul_of_nonneg_left hx (by positivity)
  have b : v * (x - N) ≤ c / 2 / N * (x - N)^2 + v^2 * N / (2 * c) := by
    have : c / 2 / N * (x - N)^2 + v^2 * N / (2 * c) - v * (x - N) = (c * (x - N) - v * N)^2 / (2 * c * N) := by field_simp; ring
    have p : 0 ≤ (c * (x - N) - v * N)^2 / (2 * c * N) := by positivity
    linarith
  have d : v * (N - ν * N) ≤ |v| * |ν - 1| * N := by
    have : v * (N - ν * N) = -(v * (ν - 1)) * N := by ring
    rw [this, ← abs_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hN.le
  have : v * (x - ν * N) = v * (x - N) + v * (N - ν * N) := by ring
  linarith

/-- **Theorem G.4** -/
theorem G_4_proof : FHG.G_4 := by
  obtain ⟨c, c0, c1, C, hC, LX, HT, HA⟩ := SB_all
  refine ⟨c, c0, C + 9, by linarith, LX, fun s hs D hD => ?_⟩
  obtain ⟨ok, r1, r2⟩ := hs
  have pos : 1 ≤ s.a ∧ 1 ≤ s.b := by
    unfold FHG.Shape.Ok at ok; split_ifs at ok
    · exact ⟨by omega, by omega⟩
    · exact ok
  have a1 : (1:ℝ) ≤ s.a := by exact_mod_cast pos.1
  have b1 : (1:ℝ) ≤ s.b := by exact_mod_cast pos.2
  have N0 : 0 < s.N := by unfold FHG.Shape.N; positivity
  have sb : SB s.nb c D := by
    rcases hD with rfl | ⟨p, q, l, rfl⟩
    · have k := HA s pos.1 pos.2
      have m : C + 3 * ((s.a:ℝ) + s.b) ≤ (C + 9) * s.lB := by
        have r1' : (s.a:ℝ) ≤ 2 * s.b := by exact_mod_cast r1
        have r2' : (s.b:ℝ) ≤ 2 * s.a := by exact_mod_cast r2
        unfold FHG.Shape.lB; rcases min_cases (s.a:ℝ) (s.b:ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
      intro v y hv; have := k v y hv; nlinarith [mul_le_mul_of_nonneg_right m (sq_nonneg ‖v‖)]
    · obtain ⟨a, b, per⟩ := s
      simp only [] at p q l; subst p; subst q
      have ev' : Even a := by unfold FHG.Shape.Ok at ok; rw [if_pos rfl] at ok; exact ok.1
      have k := HT a ev' l
      intro v y hv; have := k v y hv
      have z : gs (HN (FHG.Shape.nb ⟨a, a, true⟩)) = gs (HN (FHG.tor a).nb) := rfl
      refine le_trans ?_ this
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      show gs (HN (FHG.tor a).nb) + _ - (C + 9) ≤ gs (HN (FHG.tor a).nb) + _ - C
      exact sub_le_sub_left (by linarith) _
  have M := Mr_nn sb
  have hc : 0 ≤ c / s.N := by positivity
  refine ⟨fun ψ h1 => ?_, fun ψ h1 => two_nn hc M ψ h1, fun v ν ψ h1 => ?_⟩
  · have := M ψ
    unfold MrG at this; rw [qf_sub, qf_sub, qf_smul, qf_smul, qf_one, h1] at this
    show FHG.minE (Hr s) + c / s.N * FHG.qf ((Qr s - (s.N/2) • 1) * (Qr s - (s.N/2) • 1)) ψ - D ≤ FHG.qf (Hr s) ψ
    linarith
  · have t := two_nn hc M ψ h1
    have WT : (FHG.Q2X s - s.N • 1)ᵀ = FHG.Q2X s - s.N • 1 := by
      show (Qr s ⊗ₖ (1 : Matrix (Cf s) (Cf s) ℝ) + (1 : Matrix (Cf s) (Cf s) ℝ) ⊗ₖ Qr s - s.N • 1)ᵀ = _
      rw [transpose_sub, transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, Qr_T, transpose_one, transpose_smul, transpose_one]; rfl
    have cs := qf_cs WT h1
    have e : FHG.qf (FHG.Q2X s - s.N • 1) ψ = FHG.qf (FHG.Q2X s) ψ - s.N := by rw [qf_sub, qf_smul, qf_one, h1, mul_one]
    rw [e] at cs
    exact g6 c0 N0 t cs
end FH.HX.Pm
#print axioms FH.HX.Pm.G_4_proof
