/-
FH.HX_SC: the link `TieS` between a plaquette `D` and the data `M` of Part G, as an operator statement: a real orthogonal matrix intertwines `H, Q, S, b, π`,
with an additive constant of size `O(ε) N` in `H`. It gives `Tie` and `TieN`.
-/
import FH.HX_SA
import FH.HR_H1

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## Real exponentials and the functional calculus -/
section exp
variable {n : Type} [Fintype n] [DecidableEq n]
lemma fcal_pow {B : Matrix n n ℂ} (hB : Herm B) (k : ℕ) : B ^ k = HI.fcal B fun x => ((x ^ k : ℝ) : ℂ) := by
  induction k with
  | zero => rw [pow_zero]; simp only [pow_zero, Complex.ofReal_one]; exact (fcal_one hB).symm
  | succ k ih =>
    rw [pow_succ, ih]; nth_rewrite 2 [← fcal_id hB]
    rw [fcal_mul hB]; congr 1; funext x; push_cast; ring
lemma gexp_sum {B : Matrix n n ℂ} (hB : Herm B) (β : ℝ) (i j : n) : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (B ^ k) i j) (gexp β B i j) := by
  have e : ∀ f : ℝ → ℂ, HI.fcal B f i j = ∑ l, eU B hB i l * f (eE B hB l) * star (eU B hB j l) := fun f => by
    rw [fcal_def hB, Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [mul_diagonal, conjTranspose_apply]
  have t : ∀ l, HasSum (fun k : ℕ => eU B hB i l * (((k.factorial : ℝ)⁻¹ * (-β * eE B hB l) ^ k : ℝ) : ℂ) * star (eU B hB j l)) (eU B hB i l * ((Real.exp (-β * eE B hB l) : ℝ) : ℂ) * star (eU B hB j l)) := fun l => by
    refine HasSum.mul_right _ (HasSum.mul_left _ ?_)
    refine Complex.hasSum_ofReal.mpr ?_
    have := NormedSpace.expSeries_div_hasSum_exp ℝ (-β * eE B hB l)
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 2 with k; rw [div_eq_inv_mul]
  have := hasSum_sum (s := Finset.univ) fun l _ => t l
  unfold gexp; rw [e]; convert this using 2 with k
  rw [fcal_pow hB, e, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mul_pow]; push_cast; ring
lemma cx_gexp {A : Matrix n n ℝ} (h : Aᵀ = A) (β : ℝ) : cx (NormedSpace.exp ℝ (-β • A)) = gexp β (cx A) := by
  have hs := gexp_sum (herm_cx h) β
  have cp : ∀ k : ℕ, cx A ^ k = cx (A ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, cx_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, cx_mul]
  have r : ∀ i j, HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (-β) ^ k * (A ^ k) i j) (gexp β (cx A) i j).re ∧ gexp β (cx A) i j = ((gexp β (cx A) i j).re : ℂ) := fun i j => by
    have a := hs i j
    have e : (fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (cx A ^ k) i j) = fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (-β) ^ k * (A ^ k) i j : ℝ) : ℂ) := by
      funext k; rw [cp, cx_ap]; push_cast; ring
    rw [e] at a
    have b : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (-β) ^ k * (A ^ k) i j) (gexp β (cx A) i j).re := by
      have := ((Complex.hasSum_iff _ _).mp a).1; simpa only [Complex.ofReal_re] using this
    exact ⟨b, a.unique (Complex.hasSum_ofReal.mpr b)⟩
  have m : NormedSpace.exp ℝ (-β • A) = Matrix.of fun i j => (gexp β (cx A) i j).re := by
    rw [NormedSpace.exp_eq_tsum]
    refine HasSum.tsum_eq (Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_)
    convert (r i j).1 using 2 with k
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [m]; ext i j; exact (r i j).2.symm
lemma trE_pf {A : Matrix n n ℝ} (h : Aᵀ = A) (β : ℝ) : FHG.trE β A = pf β (cx A) := by unfold FHG.trE pf; rw [← cx_gexp h, cx_tr, Complex.ofReal_re]
lemma gib_cx {A : Matrix n n ℝ} (h : Aᵀ = A) (β : ℝ) (X : Matrix n n ℝ) : HI.gib β (cx A) (cx X) = (FHG.gib β A X : ℂ) := by
  unfold HI.gib FHG.gib; rw [← trE_pf h, ← cx_gexp h, ← cx_mul, cx_tr]; push_cast; rfl
end exp

/-! ## Intertwiners -/
section tw
variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
/-- complexification of a rectangular real matrix -/
def cxr (W : Matrix m n ℝ) : Matrix m n ℂ := W.map Complex.ofReal
lemma fcal_tw {A : Matrix n n ℂ} {B : Matrix m m ℂ} {W : Matrix m n ℂ} (hA : Herm A) (hB : Herm B) (h : W * A = B * W) (f : ℝ → ℂ) : W * HI.fcal A f = HI.fcal B f * W := by
  have key : HI.fcal B f * (W * eU A hA) = (W * eU A hA) * diagonal fun i => f (eE A hA i) := by
    have e0 : B * (W * eU A hA) = (W * eU A hA) * diagonal fun i => (eE A hA i : ℂ) := by
      rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]; nth_rewrite 1 [eU_spec A hA]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, eU_mul', Matrix.mul_one, Matrix.mul_assoc]
    ext i j
    have a := fcal_eigv hB f (v := WithLp.toLp 2 fun k => (W * eU A hA) k j) (c := eE A hA j) (by
      ext k; rw [act_apply]; have := congrFun (congrFun e0 k) j
      rw [mul_diagonal] at this; rw [Matrix.mul_apply] at this; show _ = (eE A hA j : ℂ) * (W * eU A hA) k j; rw [mul_comm]; exact this)
    have b := congrArg (fun v : Vec m => v i) a
    simp only [] at b
    rw [act_apply] at b; rw [mul_diagonal, Matrix.mul_apply]; rw [mul_comm]; exact b
  calc W * HI.fcal A f = ((W * eU A hA) * diagonal fun i => f (eE A hA i)) * (eU A hA)ᴴ := by rw [fcal_def hA]; simp only [Matrix.mul_assoc]
    _ = HI.fcal B f * W * (eU A hA * (eU A hA)ᴴ) := by rw [← key]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [eU_mul, Matrix.mul_one]
variable {W : Matrix m n ℂ} (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1)
include h1 h2
lemma tr_tw {X : Matrix n n ℂ} {Y : Matrix m m ℂ} (h : W * X = Y * W) : Y.trace = X.trace := by
  calc Y.trace = (Y * (W * Wᴴ)).trace := by rw [h2, Matrix.mul_one]
    _ = (W * X * Wᴴ).trace := by rw [← Matrix.mul_assoc, ← h]
    _ = X.trace := by rw [trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
lemma pf_tw {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : Herm A) (hB : Herm B) (h : W * A = B * W) (β : ℝ) : pf β B = pf β A := by
  unfold pf gexp; rw [tr_tw h1 h2 (fcal_tw hA hB h _)]
lemma gib_tw {A X : Matrix n n ℂ} {B Y : Matrix m m ℂ} (hA : Herm A) (hB : Herm B) (h : W * A = B * W) (hX : W * X = Y * W) (β : ℝ) : HI.gib β B Y = HI.gib β A X := by
  unfold HI.gib; rw [pf_tw h1 h2 hA hB h]; congr 1; unfold gexp
  refine tr_tw h1 h2 ?_; rw [← Matrix.mul_assoc, fcal_tw hA hB h, Matrix.mul_assoc, hX, Matrix.mul_assoc]
end tw
/-- an additive constant -/
lemma gexp_shift {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : Herm H) (β c : ℝ) : gexp β (H + (c:ℂ) • 1) = (Real.exp (-β * c) : ℂ) • gexp β H := by
  have e : (c:ℂ) • (1 : Matrix n n ℂ) = diagonal fun _ => (c:ℂ) := by ext i j; by_cases h : i = j <;> simp [h, one_apply]
  have h1 : Herm ((c:ℂ) • (1 : Matrix n n ℂ)) := by rw [e]; exact herm_diag _
  rw [gexp_add hH h1 (by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul])]
  have : gexp β ((c:ℂ) • (1 : Matrix n n ℂ)) = (Real.exp (-β * c) : ℂ) • 1 := by
    unfold gexp; rw [e, fcal_diag]; ext i j; by_cases h : i = j <;> simp [h, one_apply]
  rw [this, mul_smul_comm, mul_one]
lemma pf_shift {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : Herm H) (β c : ℝ) : pf β (H + (c:ℂ) • 1) = Real.exp (-β * c) * pf β H := by
  unfold pf; rw [gexp_shift hH, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
lemma gib_shift {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : Herm H) (β c : ℝ) (O : Matrix n n ℂ) : HI.gib β (H + (c:ℂ) • 1) O = HI.gib β H O := by
  unfold HI.gib; rw [pf_shift hH, gexp_shift hH, smul_mul_assoc, trace_smul, smul_eq_mul, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

/-! ## `TieS` -/
/-- one layer of `M` is the rotated Hamiltonian of `D` on the torus of side `L`: `W` is real orthogonal, `c` the additive constant per site -/
structure LinkAt (D : Local) (L : ℕ) [NeZero L] (ε : ℝ) (l : FHG.Layer (FHG.tor L)) (c : ℝ) (W : Matrix (Fock L) l.ι ℝ) : Prop where
  u1 : (cxr W)ᴴ * cxr W = 1
  u2 : cxr W * (cxr W)ᴴ = 1
  H : cxr W * cx l.H = (Hhat D L ε + ((c * Nn L : ℝ) : ℂ) • 1) * cxr W
  Q : cxr W * cx l.Q = Qop L * cxr W
  S : cxr W * cx l.S = Sop L * cxr W
  b : ∀ x, cxr W * cx (l.b (vE L x)) = D.bF x * cxr W
  pi : ∀ x, cxr W * cx (l.pi (vE L x)) = D.qF x * cxr W
/-- **The operator link** between `D` and `M` -/
structure TieS (D : Local) (M : FHG.Model) (Ca : ℝ) : Prop where
  tau : M.τ = D.τ
  gap : M.g0 = D.g
  op : ∀ ε (L : ℕ) (_ : NeZero L), 0 < ε → Even L → 4 ≤ L → ∃ (c : ℝ) (W : Matrix (Fock L) (M.lay ε (FHG.tor L)).ι ℝ), |c| ≤ Ca * ε ∧ LinkAt D L ε (M.lay ε (FHG.tor L)) c W

namespace LinkAt
variable {D : Local} {L : ℕ} [NeZero L] {ε c : ℝ} {l : FHG.Layer (FHG.tor L)} {W : Matrix (Fock L) l.ι ℝ} (k : LinkAt D L ε l c W)
include k
lemma back {X : Matrix l.ι l.ι ℂ} {Y : FOp L} (h : cxr W * X = Y * cxr W) : X = (cxr W)ᴴ * Y * cxr W := by
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, k.u1, Matrix.one_mul]
lemma symm {X : Matrix l.ι l.ι ℝ} {Y : FOp L} (hY : Herm Y) (h : cxr W * cx X = Y * cxr W) : Xᵀ = X := by
  apply cx_inj; rw [cx_T, k.back h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [show Yᴴ = Y from hY]
lemma K0 (μ : ℝ) : cxr W * cx (l.K μ 0 0) = (Hmu D L ε μ + ((c * Nn L : ℝ) : ℂ) • 1) * cxr W := by
  have : l.K μ 0 0 = l.H - μ • l.Q := by unfold FHG.Layer.K; simp
  rw [this, cx_sub, cx_smul, Matrix.mul_sub, Matrix.mul_smul, k.H, k.Q]; unfold Hmu
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul _ (Qop L)]; abel
omit k in
lemma hermc (μ : ℝ) : Herm (Hmu D L ε μ + ((c * Nn L : ℝ) : ℂ) • 1) := by
  have h := Hmu_herm D L ε μ
  show (_ + _)ᴴ = _; rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, show (Hmu D L ε μ)ᴴ = _ from h]; congr 2; exact Complex.conj_ofReal _
lemma Ks (μ : ℝ) : (l.K μ 0 0)ᵀ = l.K μ 0 0 := k.symm (hermc μ) (k.K0 μ)
lemma trE_eq (β μ : ℝ) : FHG.trE β (l.K μ 0 0) = Real.exp (-β * (c * Nn L)) * pf β (Hmu D L ε μ) := by
  rw [trE_pf (k.Ks μ), ← pf_tw k.u1 k.u2 (herm_cx (k.Ks μ)) (hermc μ) (k.K0 μ), pf_shift (Hmu_herm D L ε μ)]
lemma gib_eq (β μ : ℝ) {X : Matrix l.ι l.ι ℝ} {Y : FOp L} (h : cxr W * cx X = Y * cxr W) : (FHG.gib β (l.K μ 0 0) X : ℂ) = HI.gib β (Hmu D L ε μ) Y := by
  rw [← gib_cx (k.Ks μ), ← gib_tw k.u1 k.u2 (herm_cx (k.Ks μ)) (hermc μ) (k.K0 μ) h, gib_shift (Hmu_herm D L ε μ)]
end LinkAt

theorem Tie_of {D : Local} {M : FHG.Model} {Ca : ℝ} (h : TieS D M Ca) : HR.Tie D M := by
  refine ⟨h.tau, h.gap, fun ε μ L nz h0 hev h4 => ?_⟩
  obtain ⟨c, W, -, k⟩ := h.op ε L nz h0 hev h4
  refine ⟨D.τ * (c * Nn L), fun J _ => ?_⟩
  rw [k.trE_eq, h.tau, ← mul_assoc, ← Real.exp_add, show D.τ * (c * Nn L) * J + -(D.τ * J) * (c * Nn L) = 0 by ring, Real.exp_zero, one_mul]
theorem TieN_of {D : Local} {M : FHG.Model} {Ca : ℝ} (τ0 : 0 ≤ D.τ) (h : TieS D M Ca) : TieN D M Ca := by
  refine ⟨h.tau, fun ε μ L nz h0 hev h4 hμ => ?_⟩
  obtain ⟨c, W, hc, k⟩ := h.op ε L nz h0 hev h4
  have hN := Nn_pos (L := L)
  refine ⟨D.τ * (c * Nn L), ?_, fun J _ => ?_⟩
  · rw [abs_mul, abs_mul, abs_of_nonneg τ0, abs_of_pos hN]
    calc D.τ * (|c| * Nn L) ≤ D.τ * (Ca * ε * Nn L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hN.le) τ0
      _ = _ := by ring
  · rw [k.trE_eq, h.tau, ← mul_assoc, ← Real.exp_add, show D.τ * (c * Nn L) * J + -(D.τ * J) * (c * Nn L) = 0 by ring, Real.exp_zero, one_mul]
end FH.HX
#print axioms FH.HX.Tie_of
#print axioms FH.HX.TieN_of
