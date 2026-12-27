/-
FH.PB_A16e: **Lemma A.5 (A16) with Remarks (a), (b), (c)**: the letters of FH.PA_Let, with their field factors, add up to the doubled generator, `A16_tilt_of : D.Good → FH.PA.A16_tilt D`. No axioms, no `sorry`.
-/
import FH.PB_A16d
import FH.PB_Basis
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PB
/-! ## sums over sum types -/
lemma hs_sum {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {f : α ⊕ β → M} {a b : M} (h1 : HasSum (fun x => f (.inl x)) a) (h2 : HasSum (fun x => f (.inr x)) b) : HasSum f (a + b) := by
  have k1 : HasSum (f ∘ ((↑) : Set.range (Sum.inl : α → α ⊕ β) → α ⊕ β)) a := (Equiv.ofInjective _ Sum.inl_injective).hasSum_iff.1 h1
  have k2 : HasSum (f ∘ ((↑) : Set.range (Sum.inr : β → α ⊕ β) → α ⊕ β)) b := (Equiv.ofInjective _ Sum.inr_injective).hasSum_iff.1 h2
  exact k1.add_isCompl Set.isCompl_range_inl_range_inr k2
/-! ## layers -/
section kr
variable {C : Type} [Fintype C] [DecidableEq C]
lemma k1_mul (A B : Matrix C C ℂ) : l1 (A * B) = l1 A * l1 B := by unfold l1; rw [← mul_kronecker_mul, one_mul]
lemma k2_mul (A B : Matrix C C ℂ) : l2 (A * B) = l2 A * l2 B := by unfold l2; rw [← mul_kronecker_mul, one_mul]
lemma k12 (A B : Matrix C C ℂ) : l1 A * l2 B = l2 B * l1 A := by unfold l1 l2; rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
/-- `two` as a linear map -/
def twoL : Matrix C C ℂ →ₗ[ℂ] Matrix (C × C) (C × C) ℂ where
  toFun := two
  map_add' A B := by unfold two l1 l2; rw [add_kronecker, kronecker_add]; abel
  map_smul' c A := by unfold two l1 l2; rw [smul_kronecker, kronecker_smul, smul_add]; rfl
lemma twoL_ap (A : Matrix C C ℂ) : twoL A = two A := rfl
/-- exchange: successes and failures of the other layer -/
lemma exch {P h : Matrix C C ℂ} (hP : P * P = P) (a : P * h = h) (b : h * P = h) :
    (1/2:ℂ) • (l1 h * (1 - l2 P) + l2 h * (1 - l1 P)) + (l1 P * l2 P) * ((1/2:ℂ) • two h) * (l1 P * l2 P) = (1/2:ℂ) • two h := by
  have e1 : (l1 P * l2 P) * l1 h * (l1 P * l2 P) = l1 h * l2 P := by
    calc _ = l1 P * (l2 P * l1 h) * (l1 P * l2 P) := by simp only [mul_assoc]
      _ = l1 P * l1 h * (l2 P * l1 P) * l2 P := by rw [← k12]; simp only [mul_assoc]
      _ = (l1 P * l1 h * l1 P) * (l2 P * l2 P) := by rw [← k12]; simp only [mul_assoc]
      _ = _ := by rw [← k1_mul, ← k1_mul, ← k2_mul, a, b, hP]
  have e2 : (l1 P * l2 P) * l2 h * (l1 P * l2 P) = l2 h * l1 P := by
    calc _ = l1 P * (l2 P * l2 h) * (l1 P * l2 P) := by simp only [mul_assoc]
      _ = l1 P * l2 h * (l1 P * l2 P) := by rw [← k2_mul, a]
      _ = l2 h * l1 P * (l1 P * l2 P) := by rw [k12]
      _ = l2 h * (l1 P * l1 P) * l2 P := by simp only [mul_assoc]
      _ = l2 h * (l2 P * l1 P) := by rw [← k1_mul, hP, mul_assoc, k12]
      _ = _ := by rw [← mul_assoc, ← k2_mul, b]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add]; congr 1; unfold two
  rw [mul_add, add_mul, e1, e2]; noncomm_ring
lemma split {n : Type*} [Fintype n] [DecidableEq n] {R T : Matrix n n ℂ} (hR : R * R = R) (c : T * R = R * T) : (1 - R) * T * (1 - R) + R * T * R = T := by
  have e : R * T * R = R * T := by rw [mul_assoc, c, ← mul_assoc, hR]
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, e, c]; abel
end kr
section comm
variable {D : Local} (hD : D.Good) (s : FHG.Shape)
include hD
lemma PP_sq (X : Finset s.V) : PP D s X * PP D s X = PP D s X := by
  unfold PP
  calc _ = l1 (D.PX X) * (l2 (D.PX X) * l1 (D.PX X)) * l2 (D.PX X) := by simp only [mul_assoc]
    _ = (l1 (D.PX X) * l1 (D.PX X)) * (l2 (D.PX X) * l2 (D.PX X)) := by rw [← k12]; simp only [mul_assoc]
    _ = _ := by rw [← k1_mul, ← k2_mul, PX_sq hD]
lemma PP1 {X : Finset s.V} {A : M1 s} (h : A * D.PX X = D.PX X * A) : l1 A * PP D s X = PP D s X * l1 A := by
  unfold PP; rw [← mul_assoc, ← k1_mul, h, k1_mul, mul_assoc, k12, mul_assoc]
lemma PP2 {X : Finset s.V} {A : M1 s} (h : A * D.PX X = D.PX X * A) : l2 A * PP D s X = PP D s X * l2 A := by
  unfold PP; rw [← mul_assoc, ← k12, mul_assoc, ← k2_mul, h, k2_mul, mul_assoc]
lemma bs_PX (x : s.V) (X : Finset s.V) : (D.bF x)ᴴ * D.PX X = D.PX X * ((D.bF x)ᴴ : M1 s) := by
  have := congrArg conjTranspose (b_PX hD x X)
  rw [conjTranspose_mul, conjTranspose_mul, PX_herm D X] at this; exact this.symm
lemma l1s (A : M1 s) : (l1 A)ᴴ = l1 Aᴴ := by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l2s (A : M1 s) : (l2 A)ᴴ = l2 Aᴴ := by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
lemma C_PP (x y : s.V) (X : Finset s.V) : Cxy D x y * PP D s X = PP D s X * Cxy D x y := by
  have t : ∀ {A B : M2 s}, A * PP D s X = PP D s X * A → B * PP D s X = PP D s X * B → (A * B) * PP D s X = PP D s X * (A * B) := fun a b => by rw [mul_assoc, b, ← mul_assoc, a, mul_assoc]
  unfold Cxy; rw [l1s hD, l2s hD, add_mul, mul_add, t (PP1 hD s (bs_PX hD s x X)) (PP2 hD s (b_PX hD y X)), t (PP2 hD s (bs_PX hD s x X)) (PP1 hD s (b_PX hD y X))]
lemma Cs_PP (x y : s.V) (X : Finset s.V) : (Cxy D x y)ᴴ * PP D s X = PP D s X * (Cxy D x y : M2 s)ᴴ := by
  have t : ∀ {A B : M2 s}, A * PP D s X = PP D s X * A → B * PP D s X = PP D s X * B → (A * B) * PP D s X = PP D s X * (A * B) := fun a b => by rw [mul_assoc, b, ← mul_assoc, a, mul_assoc]
  unfold Cxy; rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, l1s hD, l2s hD, add_mul, mul_add, t (PP2 hD s (bs_PX hD s y X)) (PP1 hD s (b_PX hD x X)), t (PP1 hD s (bs_PX hD s y X)) (PP2 hD s (b_PX hD x X))]
lemma Mb_P (e : Bd s) (ne : bfs e ≠ bsn e) : Mb s D e * D.PX (Xe s e) = Mb s D e ∧ D.PX (Xe s e) * Mb s D e = Mb s D e := by
  have c : Mb s D e * D.PX (Xe s e) = D.PX (Xe s e) * Mb s D e := by unfold Mb; rw [mul_assoc, b_PX hD, ← mul_assoc, bs_PX hD, mul_assoc]
  have h : Mb s D e * D.PX (Xe s e) = Mb s D e := by
    unfold Xe Mb; rw [P2g hD ne, ← mul_assoc, mul_assoc _ (D.bF (bfs e)), b_p hD, mul_assoc]
    have k : D.bF (bfs e) * D.pS (bsn e) = D.pS (bsn e) * (D.bF (bfs e) : M1 s) := emb_comm ne _ _
    have k2 : (D.bF (bsn e))ᴴ * D.pS (bsn e) = ((D.bF (bsn e))ᴴ : M1 s) := by have := congrArg conjTranspose (p_b hD (bsn e)); rwa [conjTranspose_mul, pS_star] at this
    rw [k, ← mul_assoc, k2]
  exact ⟨h, by rw [← c, h]⟩
end comm

/-! ## the site basis -/
section basis
variable {D : Local} (b : SBas D) (s : FHG.Shape)
/-- `sit` as a linear map -/
def sitL : M2 s →ₗ[ℂ] Matrix (s.V → b.Λ) (s.V → b.Λ) ℂ where
  toFun := sit b s
  map_add' A B := by unfold sit; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by unfold sit; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
lemma sitL_ap (A : M2 s) : sitL b s A = sit b s A := rfl
lemma emb_sum (x : s.V) (O : Matrix Loc Loc ℂ) (f : (s.V → Loc) → ℂ) (t : s.V → Loc) : ∑ u, f u * emb x O u t = ∑ c, f (Function.update t x c) * O c (t x) := by
  symm
  refine Finset.sum_of_injOn (fun c : Loc => Function.update t x c) (fun a _ b _ h => by have := congrFun h x; simpa using this) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun u _ hu => ?_) fun c _ => ?_
  · rw [emb_entry, if_neg, mul_zero]
    intro h; apply hu; refine ⟨u x, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    funext y; by_cases e : y = x
    · subst e; simp
    · simp [e, h y e]
  · rw [emb_entry, if_pos fun y hy => by simp [hy]]; simp
lemma l1_row {ι C : Type} [Fintype C] [DecidableEq C] (U : Matrix ι (C × C) ℂ) (A : Matrix C C ℂ) (α : ι) (p : C × C) : (U * l1 A) α p = ∑ u, U α (u, p.2) * A u p.1 := by
  rw [mul_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single p.2]
  · unfold l1; rw [kroneckerMap_apply, one_apply_eq, mul_one]
  · intro v _ h; unfold l1; rw [kroneckerMap_apply, one_apply_ne h, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma l2_row {ι C : Type} [Fintype C] [DecidableEq C] (U : Matrix ι (C × C) ℂ) (A : Matrix C C ℂ) (α : ι) (p : C × C) : (U * l2 A) α p = ∑ u, U α (p.1, u) * A u p.2 := by
  rw [mul_apply, Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single p.1]
  · unfold l2; rw [kroneckerMap_apply, one_apply_eq, one_mul]
  · intro v _ h; unfold l2; rw [kroneckerMap_apply, one_apply_ne h, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma Ks1 (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) (c : Loc) (h : pL c = pL (p.1 x)) : Ks s (Function.update p.1 x c, p.2) = Ks s p := by
  unfold PA.Ks; refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun z _ => ?_
  have : pL (Function.update p.1 x c y) = pL (p.1 y) := by
    by_cases e : y = x
    · subst e; simpa using h
    · simp [e]
  dsimp only; rw [this]
lemma Ks2 (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) (c : Loc) (h : pL c = pL (p.2 x)) : Ks s (p.1, Function.update p.2 x c) = Ks s p := by
  unfold PA.Ks; refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun z _ => ?_
  have : pL (Function.update p.2 x c z) = pL (p.2 z) := by
    by_cases e : z = x
    · subst e; simpa using h
    · simp [e]
  dsimp only; rw [this]
/-- rest of the product without the place `x` -/
def rs (α : s.V → b.Λ) (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) : ℂ := star (Ks s p) * ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (p.1 y, p.2 y))
lemma Um_rs (α : s.V → b.Λ) (x : s.V) (p) : Um b s α p = rs b s α x p * star (b.u (α x) (p.1 x, p.2 x)) := by
  unfold Um rs; rw [star_mul', star_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ x), mul_assoc]
/-- a sum of one-plaquette operators that is diagonal in the site basis -/
lemma Um_eig {O : Matrix Loc Loc ℂ} {lam : b.Λ → ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a = pL c)
    (he : ∀ i (p : Loc × Loc), ∑ c, (star (b.u i (c, p.2)) * O c p.1 + star (b.u i (p.1, c)) * O c p.2) = lam i * star (b.u i p)) (x : s.V) :
    Um b s * two (emb x O) = diagonal (fun α => lam (α x)) * Um b s := by
  ext α p
  unfold two; rw [Matrix.mul_add, Matrix.add_apply, l1_row, l2_row, diagonal_mul, emb_sum s x O (fun u => Um b s α (u, p.2)), emb_sum s x O (fun u => Um b s α (p.1, u)), ← Finset.sum_add_distrib, Um_rs b s α x p]
  calc _ = ∑ c, rs b s α x p * (star (b.u (α x) (c, p.2 x)) * O c (p.1 x) + star (b.u (α x) (p.1 x, c)) * O c (p.2 x)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_add]; congr 1
        · by_cases h : O c (p.1 x) = 0
          · rw [h]; ring
          · rw [Um_rs b s α x]; unfold rs; rw [Ks1 s x p c (hO _ _ h)]
            have : ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (Function.update p.1 x c y, p.2 y)) = ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (p.1 y, p.2 y)) :=
              Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
            dsimp only; rw [this, Function.update_self]; ring
        · by_cases h : O c (p.2 x) = 0
          · rw [h]; ring
          · rw [Um_rs b s α x]; unfold rs; rw [Ks2 s x p c (hO _ _ h)]
            have : ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (p.1 y, Function.update p.2 x c y)) = ∏ y ∈ Finset.univ.erase x, star (b.u (α y) (p.1 y, p.2 y)) :=
              Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
            dsimp only; rw [this, Function.update_self]; ring
    _ = _ := by rw [← Finset.mul_sum, he (α x) (p.1 x, p.2 x)]; ring
lemma nocc_eq (a : Loc) : pL a = nup a + ndn a := nocc_split a
/-- the on-site energy in the site basis -/
lemma Um_h (x : s.V) : Um b s * two (D.hx (ord s) x) = diagonal (fun α => (b.en (α x) : ℂ)) * Um b s := by
  rw [hx_emb]
  refine Um_eig b s (lam := fun i => (b.en i : ℂ)) (fun a c h => ?_) (fun i p => ?_) x
  · have := hr_cons (D := D) (a := a) (b := c) (by rw [hl_real] at h; exact_mod_cast h)
    rw [nocc_eq, nocc_eq, this.1, this.2]
  · have h := congrArg star (b.hen i p)
    rw [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal] at h
    rw [← Complex.star_def] at h
    rw [← h]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_add, star_mul', star_mul', hl_ent, hl_ent, hl_real, hl_real, hl_real, hl_real, hr_symm c, hr_symm c]
    simp only [Complex.star_def, Complex.conj_ofReal]; ring
/-- the count in the site basis -/
lemma Um_q (x : s.V) : Um b s * two (qq x) = diagonal (fun α => (b.q (α x) : ℂ)) * Um b s := by
  refine Um_eig b s (O := diagonal fun a : Loc => ((((nup a : ℝ) + ndn a) / 2 - 1 : ℝ) : ℂ)) (lam := fun i => (b.q i : ℂ)) (fun a c h => ?_) (fun i p => ?_) x
  · by_cases e : a = c
    · rw [e]
    · exact absurd (diagonal_apply_ne _ e) h
  · rw [Finset.sum_add_distrib]
    simp only [diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : b.u i p = 0
    · rw [show b.u i (p.1, p.2) = 0 from h]; simp
    · have h1 := b.hnu i p h; have h2 := b.hnd i p h
      have h1' : (nup p.1 + nup p.2 : ℝ) - 2 = b.nu' i := by exact_mod_cast h1
      have h2' : (ndn p.1 + ndn p.2 : ℝ) - 2 = b.nd' i := by exact_mod_cast h2
      show star (b.u i p) * _ + star (b.u i p) * _ = _
      rw [← mul_add, mul_comm]; congr 1; rw [← Complex.ofReal_add]; congr 1; unfold SBas.q; rw [← h1', ← h2']; ring
/-- the diagonal part -/
lemma Dg_sit (ε μ : ℝ) (y : FHG.Fld) : sit b s (two ((-(D.aStar * ε ^ 2)⁻¹ : ℂ) • (∑ x, D.hx (ord s) x) + ((μ + y.v / D.τ : ℝ) : ℂ) • QS s.V)) = Dg b ε μ s y := by
  have k : Um b s * two ((-(D.aStar * ε ^ 2)⁻¹ : ℂ) • (∑ x, D.hx (ord s) x) + ((μ + y.v / D.τ : ℝ) : ℂ) • QS s.V) = Dg b ε μ s y * Um b s := by
    unfold QS; rw [← twoL_ap, map_add, map_smul, map_smul, map_sum, map_sum, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_sum]
    simp only [twoL_ap, Um_h, Um_q]
    ext α p
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, diagonal_mul, Dg, smul_eq_mul, ← Finset.sum_mul]
    rw [← mul_assoc, ← mul_assoc, ← add_mul]; congr 1
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_eq_mul_inv]; ring
  unfold sit; rw [k, Matrix.mul_assoc, Um1, Matrix.mul_one]
end basis

/-! ## field factors -/
section fy
variable {D : Local} (d : ℕ) (y : FHG.Fld)
local notation "TT" => FHG.tor d
lemma dA_exp (l : List (At TT)) : Complex.exp ((y.b1 : ℂ) * (((l.map fun a => if a.1.1.2 = true then dA TT a else 0).sum : ℤ) : ℂ) + (y.b2 : ℂ) * (((l.map fun a => if a.1.1.2 = false then dA TT a else 0).sum : ℤ) : ℂ)) = (cl TT (tiltB TT y) l : ℂ) := by
  induction l with
  | nil => simp [cl]
  | cons a l ih =>
    rw [cl_cons, Complex.ofReal_mul, ← ih, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    unfold cc tiltB; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    cases a.1.1.2 <;> simp <;> ring
lemma fy_hops (l : Lt TT) (h0 : l.skew = false) (h1 : ∀ hor, l.dsp hor = (l.hops.map fun a => if a.1.1.2 = hor then dA TT a else 0).sum) : l.fy ![(y.b1 : ℂ), y.b2, y.v, y.s] = (cl TT (tiltB TT y) l.hops : ℂ) := by
  unfold Lt.fy; rw [h0, h1, h1, ← dA_exp]; simp
lemma fy_ex (e : Bd TT) (σ : Bool) : (Lt.fy (s := TT) ![(y.b1 : ℂ), y.b2, y.v, y.s] (.inr (.inr (.inr (.inl (e, σ)))))) = (Real.exp (if σ then tiltB TT y e else -tiltB TT y e) : ℂ) := by
  unfold Lt.fy Lt.dsp Lt.skew tiltB; dsimp only
  cases e.1.2 <;> cases σ <;> simp
lemma fy_cr (e : Bd TT) (σ : Bool) (h : e.1.2 = y.hor) : (Lt.fy (s := TT) ![(y.b1 : ℂ), y.b2, y.v, y.s] (.inr (.inr (.inr (.inr (.inl (e, σ))))))) = (Real.exp (if σ then bax y else -bax y) : ℂ) * y.s := by
  unfold Lt.fy Lt.dsp Lt.skew bax; dsimp only; rw [h]
  cases y.hor <;> cases σ <;> simp
end fy

/-! ## the sum of all letters -/
section final
variable {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 2000000 in
/-- **(A16) with Remarks (a), (b), (c)**, for every `ε > 0`, every side `d ≥ 4` and every real field: in finite volume nothing has to be small -/
theorem A16_all (b : SBas D) {ε : ℝ} (e0 : 0 < ε) (μ : ℝ) {d : ℕ} (hd : 4 ≤ d) (y : FHG.Fld) (g : ℝ) :
    HasSum (fun l : Lt (FHG.tor d) => ((if l.src = 0 then 1 else (g:ℂ)) * l.fy ![(y.b1 : ℂ), y.b2, y.v, y.s]) • sit b (FHG.tor d) (l.mat D ε y.hor))
      (sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g) - Dg b ε μ (FHG.tor d) y - Og b (FHG.tor d) y g) := by
  obtain ⟨z₁, z₂, h1, h2, h⟩ := layer_id hD hd (tiltB (FHG.tor d) y) e0
  -- finite groups of letters
  let F := fun l : Lt (FHG.tor d) => ((if l.src = 0 then 1 else (g:ℂ)) * l.fy ![(y.b1 : ℂ), y.b2, y.v, y.s]) • sit b (FHG.tor d) (l.mat D ε y.hor)
  have c1 : HasSum (fun a : At (FHG.tor d) => F (.inl a)) (∑ a, F (.inl a)) := hasSum_fintype _
  have c2 : HasSum (fun p : At (FHG.tor d) × At (FHG.tor d) => F (.inr (.inl p))) (∑ p : At (FHG.tor d) × At (FHG.tor d), F (.inr (.inl p))) := hasSum_fintype _
  have c3 : HasSum (fun e : Bd (FHG.tor d) => F (.inr (.inr (.inl e)))) (∑ e : Bd (FHG.tor d), F (.inr (.inr (.inl e)))) := hasSum_fintype _
  have c4 : HasSum (fun p : Bd (FHG.tor d) × Bool => F (.inr (.inr (.inr (.inl p))))) (∑ p : Bd (FHG.tor d) × Bool, F (.inr (.inr (.inr (.inl p))))) := hasSum_fintype _
  have c5 : HasSum (fun p : Bd (FHG.tor d) × Bool => F (.inr (.inr (.inr (.inr (.inl p)))))) (∑ p : Bd (FHG.tor d) × Bool, F (.inr (.inr (.inr (.inr (.inl p)))))) := hasSum_fintype _
  have c6 : HasSum (fun p : (FHG.tor d).V × Bool => F (.inr (.inr (.inr (.inr (.inr (.inl p))))))) (∑ p : (FHG.tor d).V × Bool, F (.inr (.inr (.inr (.inr (.inr (.inl p))))))) := hasSum_fintype _
  let Φ : M1 (FHG.tor d) →ₗ[ℂ] Matrix ((FHG.tor d).V → b.Λ) ((FHG.tor d).V → b.Λ) ℂ := (-(D.aStar * ε ^ 2)⁻¹ : ℂ) • (sitL b (FHG.tor d) ∘ₗ twoL)
  have cΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional _
  have fΦ : ∀ A, Φ A = (-(D.aStar * ε ^ 2)⁻¹ : ℂ) • sit b (FHG.tor d) (two A) := fun A => rfl
  have ss : ∀ (c : ℂ) (A : M2 (FHG.tor d)), sit b (FHG.tor d) (c • A) = c • sit b (FHG.tor d) A := fun c A => map_smul (sitL b (FHG.tor d)) c A
  have s0 : sit b (FHG.tor d) 0 = 0 := map_zero (sitL b (FHG.tor d))
  have t2 : ∀ (c : ℂ) (A : M1 (FHG.tor d)), two (c • A) = c • two A := fun c A => map_smul twoL c A
  have c7 : HasSum (fun p => F (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) (Φ z₁) := by
    have k := h1.map Φ cΦ
    convert k using 2 with p
    have f := fy_hops d y (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) rfl fun _ => rfl
    simp only [F]; rw [f]; simp only [Lt.mat, Lt.src, if_true, one_mul, Function.comp_apply, Lt.hops]
    split_ifs with h3
    · unfold G1; rw [fΦ, t2, ss, ss, smul_smul, smul_smul]; congr 1; push_cast; ring
    · rw [s0, smul_zero, map_zero]
  have c8 : HasSum (fun p => F (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))) (Φ z₂) := by
    have k := h2.map Φ cΦ
    convert k using 2 with p
    have f := fy_hops d y (.inr (.inr (.inr (.inr (.inr (.inr (.inr p))))))) rfl fun _ => rfl
    simp only [F]; rw [f]; simp only [Lt.mat, Lt.src, if_true, one_mul, Function.comp_apply, Lt.hops]
    split_ifs with h3
    · rw [s0, smul_zero, map_zero]
    · unfold G2; rw [fΦ, t2, ss, ss, smul_smul, smul_smul]; congr 1; push_cast; ring
  have tot := hs_sum (f := F) c1 (hs_sum c2 (hs_sum c3 (hs_sum c4 (hs_sum c5 (hs_sum c6 (hs_sum c7 c8))))))
  convert tot using 1
  -- the groups
  have k1 : ∑ a, F (.inl a) = sit b (FHG.tor d) (two (∑ a, ((-(D.aStar * ε)⁻¹ : ℂ) * cc (FHG.tor d) (tiltB (FHG.tor d) y) a) • (D.QX (XA (FHG.tor d) a) * Wh D (FHG.tor d) a * D.QX (XA (FHG.tor d) a)))) := by
    rw [← twoL_ap, ← sitL_ap, map_sum, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    have f := fy_hops d y (.inl a) rfl fun _ => rfl
    simp only [F]; rw [f]; simp only [Lt.mat, Lt.src, if_true, one_mul, Lt.hops, cl_cons, cl_nil, mul_one]
    rw [map_smul, map_smul, ss, smul_smul, mul_comm]; rfl
  have k2 : ∑ p : At (FHG.tor d) × At (FHG.tor d), F (.inr (.inl p)) = sit b (FHG.tor d) (two (∑ p : At (FHG.tor d) × At (FHG.tor d), ((-(D.aStar : ℂ)⁻¹) * cl (FHG.tor d) (tiltB (FHG.tor d) y) (p2 (FHG.tor d) p)) • (D.QX (A2h D (FHG.tor d) p.1 p.2).1 * (A2h D (FHG.tor d) p.1 p.2).2 * D.QX (A2h D (FHG.tor d) p.1 p.2).1))) := by
    rw [← twoL_ap, ← sitL_ap, map_sum, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    have f := fy_hops d y (.inr (.inl a)) rfl fun _ => rfl
    simp only [F]; rw [f]; simp only [Lt.mat, Lt.src, if_true, one_mul, Lt.hops]
    rw [map_smul, map_smul, ss, smul_smul, mul_comm]; rfl
  have k3 : ∑ e : Bd (FHG.tor d), F (.inr (.inr (.inl e))) = sit b (FHG.tor d) (two (∑ e, ((D.aStar : ℂ)⁻¹) • (D.QX (Xe (FHG.tor d) e) * phE (FHG.tor d) D e * D.QX (Xe (FHG.tor d) e)))) := by
    rw [← twoL_ap, ← sitL_ap, map_sum, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    have f := fy_hops d y (.inr (.inr (.inl a))) rfl fun _ => rfl
    simp only [F]; rw [f]; simp only [Lt.mat, Lt.src, if_true, one_mul, Lt.hops, cl_nil, Complex.ofReal_one, one_smul]
    rw [map_smul, map_smul, ss]; rfl
  let Me := fun e : Bd (FHG.tor d) => (Real.exp ((tiltB (FHG.tor d) y) e) : ℂ) • Mb (FHG.tor d) D e + (Real.exp (-(tiltB (FHG.tor d) y) e) : ℂ) • (Mb (FHG.tor d) D e)ᴴ
  let Sk := fun e : Bd (FHG.tor d) => (if e.1.2 = y.hor then (y.s : ℂ) • ((Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ) else 0 : M2 (FHG.tor d))
  have k4 : ∑ p : Bd (FHG.tor d) × Bool, F (.inr (.inr (.inr (.inl p)))) = sit b (FHG.tor d) (∑ e, ((1/2:ℂ) • two (Me e) - PP D (FHG.tor d) (Xe (FHG.tor d) e) * ((1/2:ℂ) • two (Me e)) * PP D (FHG.tor d) (Xe (FHG.tor d) e))) := by
    rw [← sitL_ap, map_sum, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [F, fy_ex, Lt.mat, Lt.src, if_true, one_mul, Bool.false_eq_true, if_false]
    obtain ⟨m1, m2⟩ := Mb_P hD (FHG.tor d) e (tor_ne hd e)
    have m3 : (Mb (FHG.tor d) D e)ᴴ * D.PX (Xe (FHG.tor d) e) = (Mb (FHG.tor d) D e)ᴴ ∧ D.PX (Xe (FHG.tor d) e) * (Mb (FHG.tor d) D e)ᴴ = (Mb (FHG.tor d) D e)ᴴ := by
      constructor
      · have := congrArg conjTranspose m2; rwa [conjTranspose_mul, PX_herm D] at this
      · have := congrArg conjTranspose m1; rwa [conjTranspose_mul, PX_herm D] at this
    have x1 := exch (PX_sq hD (Xe (FHG.tor d) e)) m2 m1
    have x2 := exch (PX_sq hD (Xe (FHG.tor d) e)) m3.2 m3.1
    have x1' := eq_sub_of_add_eq x1; have x2' := eq_sub_of_add_eq x2
    show (Real.exp ((tiltB (FHG.tor d) y) e) : ℂ) • sitL b (FHG.tor d) ((1/2:ℂ) • (l1 (Mb (FHG.tor d) D e) * (1 - l2 (D.PX (Xe (FHG.tor d) e))) + l2 (Mb (FHG.tor d) D e) * (1 - l1 (D.PX (Xe (FHG.tor d) e))))) + (Real.exp (-(tiltB (FHG.tor d) y) e) : ℂ) • sitL b (FHG.tor d) ((1/2:ℂ) • (l1 (Mb (FHG.tor d) D e)ᴴ * (1 - l2 (D.PX (Xe (FHG.tor d) e))) + l2 (Mb (FHG.tor d) D e)ᴴ * (1 - l1 (D.PX (Xe (FHG.tor d) e))))) = _
    rw [x1', x2', ← map_smul, ← map_smul, ← map_add]; congr 1
    simp only [Me]; rw [← twoL_ap (_ + _), map_add, map_smul, map_smul, twoL_ap, twoL_ap]; unfold PP
    simp only [smul_sub, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [smul_comm (1/2:ℂ) (Real.exp ((tiltB (FHG.tor d) y) e) : ℂ), smul_comm (1/2:ℂ) (Real.exp (-(tiltB (FHG.tor d) y) e) : ℂ), smul_comm (1/2:ℂ) (Real.exp ((tiltB (FHG.tor d) y) e) : ℂ), smul_comm (1/2:ℂ) (Real.exp (-(tiltB (FHG.tor d) y) e) : ℂ)]; abel
  have sp : ∀ (X : Finset (FHG.tor d).V) (T : M2 (FHG.tor d)), T * PP D (FHG.tor d) X = PP D (FHG.tor d) X * T → QQ' D (FHG.tor d) X * T * QQ' D (FHG.tor d) X = T - PP D (FHG.tor d) X * T * PP D (FHG.tor d) X := fun X T c => eq_sub_of_add_eq (split (PP_sq hD (FHG.tor d) X) c)
  have k5 : ∑ p : Bd (FHG.tor d) × Bool, F (.inr (.inr (.inr (.inr (.inl p))))) = sit b (FHG.tor d) (∑ e, (Sk e - PP D (FHG.tor d) (Xe (FHG.tor d) e) * Sk e * PP D (FHG.tor d) (Xe (FHG.tor d) e))) := by
    rw [← sitL_ap, map_sum, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [F, Lt.mat, Lt.src, if_true, one_mul, Bool.false_eq_true, if_false, Sk]
    by_cases hh : e.1.2 = y.hor
    · have f1 := fy_cr d y e true hh; have f2 := fy_cr d y e false hh
      rw [f1, f2]; simp only [if_pos hh, if_true, Bool.false_eq_true, if_false]
      rw [sp _ _ (C_PP hD (FHG.tor d) _ _ _), sp _ _ (by rw [neg_mul, mul_neg, Cs_PP hD])]
      rw [← sitL_ap, ← sitL_ap, ← map_smul, ← map_smul, ← map_add]; congr 1
      simp only [smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul, mul_neg, neg_mul, smul_neg, mul_comm (y.s : ℂ)]; abel
    · simp only [if_neg hh, s0, smul_zero, mul_zero, zero_mul, sub_zero, map_zero, add_zero]
  have k6 : ∑ p : (FHG.tor d).V × Bool, F (.inr (.inr (.inr (.inr (.inr (.inl p)))))) = sit b (FHG.tor d) ((g:ℂ) • ∑ x : (FHG.tor d).V, (two (D.bF x + (D.bF x)ᴴ) - PP D (FHG.tor d) {x} * two (D.bF x + (D.bF x)ᴴ) * PP D (FHG.tor d) {x})) := by
    rw [ss, ← sitL_ap, map_sum, Fintype.sum_prod_type, Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool]
    have f : ∀ σ : Bool, Lt.fy (s := FHG.tor d) ![(y.b1 : ℂ), y.b2, y.v, y.s] (.inr (.inr (.inr (.inr (.inr (.inl (x, σ))))))) = 1 := fun σ => by
      have := fy_hops d y (.inr (.inr (.inr (.inr (.inr (.inl (x, σ))))))) rfl fun _ => rfl
      rw [this]; simp [Lt.hops, cl]
    simp only [F, f, Lt.mat, Lt.src, if_true, Bool.false_eq_true, if_false, mul_one]
    have tw : ∀ A : M1 (FHG.tor d), A * D.PX {x} = D.PX {x} * A → two A * PP D (FHG.tor d) {x} = PP D (FHG.tor d) {x} * two A := fun A h => by unfold two; rw [add_mul, mul_add, PP1 hD (FHG.tor d) h, PP2 hD (FHG.tor d) h]
    rw [if_neg (by norm_num), if_neg (by norm_num), sp _ _ (tw _ (bs_PX hD (FHG.tor d) x _)), sp _ _ (tw _ (b_PX hD x _)), ← smul_add]; congr 1
    rw [← sitL_ap, ← sitL_ap, ← map_add]; congr 1
    rw [← twoL_ap (_ + _), map_add, twoL_ap, twoL_ap, mul_add, add_mul]; abel
  rw [k1, k2, k3, k4, k5, k6, fΦ, fΦ, ← Dg_sit]
  have og : Og b (FHG.tor d) y g = sit b (FHG.tor d) (∑ e : Bd (FHG.tor d), PP D (FHG.tor d) (Xe (FHG.tor d) e) * ((1/2:ℂ) • two (Me e) + Sk e) * PP D (FHG.tor d) (Xe (FHG.tor d) e) + (g:ℂ) • ∑ x : (FHG.tor d).V, PP D (FHG.tor d) {x} * two (D.bF x + (D.bF x)ᴴ) * PP D (FHG.tor d) {x}) := rfl
  rw [og]
  have gen : Gen D ε μ (FHG.tor d) y g = two (-gH D (ord (FHG.tor d)) bfs bsn (tiltB (FHG.tor d) y) ε + ((μ + y.v / D.τ : ℝ) : ℂ) • QS (FHG.tor d).V + (g:ℂ) • ∑ x : (FHG.tor d).V, (D.bF x + (D.bF x)ᴴ)) + ∑ e, Sk e := by
    unfold Gen P.KP P.HP SkP; congr 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Sk]; split_ifs
    · rfl
    · exact smul_zero _
  change _ = _ + (1/2:ℂ) • ∑ e, Me e + _ at h
  clear_value Me Sk
  rw [gen, h, ← ss, ← ss]
  simp only [← sitL_ap, ← map_sub, ← map_add]; congr 1
  simp only [← twoL_ap, map_add, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, add_mul, smul_add, smul_sub, Finset.smul_sum]
  abel
/-- **`FH.PA.A16_tilt` holds** (Lemma A.4 (A8), (A9), (A11), (A12) with Lemma A.5 (A16) and the Remarks) -/
theorem A16_tilt_of : A16_tilt D := fun b _ e0 _ μ _ hd _ y g _ _ _ => A16_all hD b e0 μ hd y g
end final
end FH.PB
#print axioms FH.PB.A16_tilt_of
