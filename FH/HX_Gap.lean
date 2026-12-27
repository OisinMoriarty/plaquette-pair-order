/-
FH.HX_Gap: one-plaquette facts on the torus: `h_x` is one local matrix at `x`, `h_x ≥ 0.018 q_x`, `R_X` inverts `∑ h_x` off `P_X` and `‖R_X‖ ≤ 1/0.018`
(Lemma A.3); the parity of one plaquette.
-/
import FH.HX_Al
import FH.HR_I3

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section G
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma opN_fcal {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖f (eE A hA i)‖ ≤ c) : opN (HI.fcal A f) ≤ c := by
  have iso : ∀ V : Matrix n n ℂ, Vᴴ * V = 1 → ∀ v, ‖act V v‖ = ‖v‖ := fun V hV v => by
    have : (inner ℂ (act V v) (act V v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, hV, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖act V v‖^2 = ‖v‖^2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this
  refine opN_le hc fun v => ?_
  rw [fcal_def hA, act_mul, act_mul, iso _ (eU_mul' _ _), ← iso _ (show (eU A hA)ᴴᴴ * (eU A hA)ᴴ = 1 by rw [conjTranspose_conjTranspose]; exact eU_mul _ _) v]
  generalize act (eU A hA)ᴴ v = w
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  rw [act_apply, Finset.sum_eq_single i, diagonal_apply_eq, norm_mul, mul_pow]
  · gcongr; exact h i
  · intro j _ hj; rw [diagonal_apply_ne _ hj.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma eE_form {A : Matrix n n ℂ} (hA : Herm A) (i : n) : (ev (eV A hA i) A).re = eE A hA i := by
  unfold ev; rw [eV_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, eV_norm]; simp
lemma sqrt_of {A : Matrix n n ℂ} (hA : Herm A) (h : ∀ v, 0 ≤ (ev v A).re) : ∃ B : Matrix n n ℂ, Bᴴ * B = A := by
  refine ⟨HI.fcal A fun t => ((Real.sqrt t : ℝ) : ℂ), ?_⟩
  rw [fcal_star hA, fcal_mul hA]
  nth_rewrite 2 [← fcal_id hA]; rw [fcal_def hA, fcal_def hA]; congr 3; funext i
  have : 0 ≤ eE A hA i := by rw [← eE_form]; exact h _
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt this]
lemma ev_self (v : Vec n) (B : Matrix n n ℂ) : (ev v (Bᴴ * B)).re = ‖act B v‖^2 := by
  unfold ev; rw [act_mul, ← inner_act_left, inner_self_eq_norm_sq_to_K]
  have : ((‖act B v‖ : ℝ) : ℂ)^2 = ((‖act B v‖^2 : ℝ) : ℂ) := by push_cast; rfl
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
lemma inv_alg {k P : Matrix n n ℂ} (hk : Herm k) (hP : Pᴴ = P) (kP : k * P = 0) {c : ℝ} (hc : 0 < c) (gap : ∀ v, c * ‖act (1 - P) v‖^2 ≤ (ev v k).re) :
    k * (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) = 1 - P ∧ (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) * k = 1 - P ∧ (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) * P = 0 ∧ P * (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) = 0 := by
  have z : ∀ v : Vec n, act (0 : Matrix n n ℂ) v = 0 := fun v => by have := act_smul (0:ℂ) (0 : Matrix n n ℂ) v; simpa using this
  let E := HI.fcal k fun t => if t = 0 then 1 else 0
  have kE : k * E = 0 := by
    have : k * E = HI.fcal k (fun t => (t:ℂ)) * E := by rw [fcal_id hk]
    rw [this, fcal_mul hk, fcal_def hk]
    have : (fun i => ((eE k hk i : ℝ) : ℂ) * (if eE k hk i = 0 then 1 else 0)) = fun _ => 0 := by
      funext i
      by_cases h : eE k hk i = 0
      · rw [h]; simp
      · rw [if_neg h, mul_zero]
    rw [this]; simp
  have QE : (1 - P) * E = 0 := by
    refine mat_ext fun v => ?_
    have g := gap (act E v)
    rw [show ev (act E v) k = 0 by unfold ev; rw [← act_mul, kE, z, inner_zero_right]] at g
    have g2 : ‖act (1 - P) (act E v)‖^2 ≤ 0 := by simp at g; nlinarith
    have : ‖act (1 - P) (act E v)‖ = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm g2 (sq_nonneg _))
    rw [act_mul, norm_eq_zero.mp this]; rw [z]
  have EP : E * P = P := by
    have := fcal_eig hk (fun t => if t = 0 then 1 else 0) (P) 0 (by rw [kP]; simp); simpa using this
  have Eh : Eᴴ = E := by
    show (HI.fcal _ _)ᴴ = _; rw [fcal_star hk]; congr 1; funext t; split_ifs <;> simp
  have PE : P * E = E := by have := QE; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
  have EeqP : E = P := by have := congrArg conjTranspose PE; rw [conjTranspose_mul, Eh, hP, EP] at this; exact this.symm
  have nz : (HI.fcal k fun t => if t = 0 then (0:ℂ) else 1) = (1 - P) := by
    rw [← EeqP]; show _ = 1 - HI.fcal _ _; rw [← fcal_one hk, fcal_def hk, fcal_def hk, fcal_def hk, ← sub_mul, ← mul_sub]; congr 2
    ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Matrix.sub_apply]; split_ifs <;> simp
    · simp [hij]
  have inv : ∀ t : ℝ, (t:ℂ) * ((t⁻¹:ℝ):ℂ) = if t = 0 then (0:ℂ) else 1 := fun t => by
    split_ifs with h
    · rw [h]; simp
    · rw [← Complex.ofReal_mul, mul_inv_cancel₀ h]; simp
  have RP : (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) * P = 0 := by
    have := fcal_eig hk (fun t => ((t⁻¹:ℝ):ℂ)) (P) 0 (by rw [kP]; simp); simpa using this
  have Rh : (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ))ᴴ = HI.fcal k fun t => ((t⁻¹:ℝ):ℂ) := by rw [fcal_star hk]; congr 1; funext t; simp
  refine ⟨?_, ?_, RP, ?_⟩
  · have : k * (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) = HI.fcal k (fun t => (t:ℂ)) * HI.fcal k fun t => ((t⁻¹:ℝ):ℂ) := by rw [fcal_id hk]
    rw [this, fcal_mul hk, ← nz]; congr 1; funext t; exact inv t
  · have : (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) * k = (HI.fcal k fun t => ((t⁻¹:ℝ):ℂ)) * HI.fcal k (fun t => (t:ℂ)) := by rw [fcal_id hk]
    rw [this, fcal_mul hk, ← nz]; congr 1; funext t; rw [mul_comm]; exact inv t
  · have := congrArg conjTranspose RP; rwa [conjTranspose_mul, Rh, hP, conjTranspose_zero] at this
end G

section H
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
lemma emb_pos {O : Matrix Loc Loc ℂ} (hO : Herm O) (h : ∀ w, 0 ≤ (ev w O).re) (x : S) (v : Vec (S → Loc)) : 0 ≤ (ev v (emb x O)).re := by
  obtain ⟨B, rfl⟩ := sqrt_of hO h
  rw [← emb_mul, ← emb_star, ev_self]; positivity
def hl0 : Matrix Loc Loc ℂ :=
  (-1:ℂ) • (∑ j : ZMod 4, ∑ σ : Bool, ((cLoc (j,σ))ᴴ * cLoc (j+1,σ) + ((cLoc (j,σ))ᴴ * cLoc (j+1,σ))ᴴ))
  + (2:ℂ) • ∑ j : ZMod 4, ((cLoc (j,true))ᴴ * cLoc (j,true)) * ((cLoc (j,false))ᴴ * cLoc (j,false))
lemma R_sum {ι : Type} (s : Finset ι) {O : ι → Matrix Loc Loc ℂ} {A : ι → S → Matrix (S → Loc) (S → Loc) ℂ} (h : ∀ i, R o false (O i) (A i)) :
    R o false (∑ i ∈ s, O i) (fun x => ∑ i ∈ s, A i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; have := (R.one (o := o)).smul 0; simpa using this
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih
lemma hop_R (m k : LMode) : R o false ((cLoc m)ᴴ * cLoc k) fun x => (cOp o x m)ᴴ * cOp o x k := (R.c m).star.mul (R.c k)
lemma hRaw_R : R o false hl0 (hRaw o) := by
  have h := ((R_sum (o := o) Finset.univ fun j : ZMod 4 => R_sum Finset.univ fun σ : Bool => (hop_R (o := o) (j,σ) (j+1,σ)).add (hop_R (j,σ) (j+1,σ)).star).smul (-1)).add
    ((R_sum (o := o) Finset.univ fun j : ZMod 4 => (hop_R (o := o) (j,true) (j,true)).mul (hop_R (j,false) (j,false))).smul 2)
  have e : hRaw o = fun x => (-1:ℂ) • (∑ j : ZMod 4, ∑ σ : Bool, ((cOp o x (j,σ))ᴴ * cOp o x (j+1,σ) + ((cOp o x (j,σ))ᴴ * cOp o x (j+1,σ))ᴴ)) + (2:ℂ) • ∑ j : ZMod 4, ((cOp o x (j,true))ᴴ * cOp o x (j,true)) * ((cOp o x (j,false))ᴴ * cOp o x (j,false)) := by
    funext x; unfold hRaw; rw [neg_one_smul]
  rw [e]; exact h
/-- `h_x` on one plaquette -/
def hl (D : Local) : Matrix Loc Loc ℂ := hl0 - (D.E2 : ℂ) • 1 - (D.muAt : ℂ) • diagonal fun s => ((nocc s : ℂ) - 2)
lemma emb_sub' (x : S) (A B : Matrix Loc Loc ℂ) : emb x (A - B) = emb x A - emb x B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, emb_add, emb_smul, neg_one_smul, ← sub_eq_add_neg]
lemma hx_emb (D : Local) (x : S) : D.hx o x = emb x (hl D) := by
  have h := (hRaw_R (o := o)).val x; simp only [JP, Bool.false_eq_true, if_false, one_mul] at h
  unfold Local.hx hl; rw [emb_sub', emb_sub', emb_smul, emb_smul, emb_one, h]
/-- a vector of one plaquette -/
def up1 (w : Vec Loc) : EuclideanSpace ℂ (Unit → Loc) := WithLp.toLp 2 fun s => w (s ())
def eU1 : (Unit → Loc) ≃ Loc := Equiv.funUnique Unit Loc
lemma emb_unit (O : Matrix Loc Loc ℂ) (s s' : Unit → Loc) : emb () O s s' = O (s ()) (s' ()) := by
  rw [emb_entry, if_pos]; intro y hy; exact absurd rfl hy
lemma act_up1 (O : Matrix Loc Loc ℂ) (w : Vec Loc) : act (emb () O) (up1 w) = up1 (act O w) := by
  ext s; rw [act_apply]; show _ = act O w (s ()); rw [act_apply, ← Equiv.sum_comp eU1]
  exact Finset.sum_congr rfl fun s' _ => by rw [emb_unit]; rfl
lemma inner_up1 (w w' : Vec Loc) : (inner ℂ (up1 w) (up1 w') : ℂ) = inner ℂ w w' := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp eU1]; rfl
def lv (v : Loc → ℝ) : Vec Loc := WithLp.toLp 2 fun s => (v s : ℂ)
lemma act_kb (a b : Loc → ℝ) (w : Vec Loc) : act (kb a b) w = (inner ℂ (lv b) w : ℂ) • lv a := by
  ext s; rw [act_apply, PiLp.smul_apply, PiLp.inner_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [RCLike.inner_apply]; show (a s * b t : ℂ) * w t = w t * conj (b t : ℂ) * a s; rw [Complex.conj_ofReal]; ring
variable {D : Local} (hD : D.Good)
lemma hl_herm : Herm (hl D) := by
  have := hx_herm D o1 (); rw [hx_emb] at this; unfold Herm at this ⊢; rw [emb_star] at this
  ext a b; have := congrFun (congrFun this fun _ => a) fun _ => b; rw [emb_unit, emb_unit] at this; exact this
include hD
lemma hl_v (a : Bool) : act (hl D) (lv (vv D a)) = 0 := by
  have key : ∀ (v : Loc → ℝ) (E : ℝ) (N : ℕ), act (hRaw o1 ()) (lift1 v) = (E : ℂ) • lift1 v → (∀ s, v s ≠ 0 → nocc s = N) → (E - D.E2 - D.muAt * (N - 2) = 0) → act (hl D) (lv v) = 0 := by
    intro v E N h1 h2 h3
    have h := (hRaw_R (o := o1)).val (); simp only [JP, Bool.false_eq_true, if_false, one_mul] at h
    rw [h] at h1
    have h4 : act hl0 (lv v) = (E:ℂ) • lv v := by
      have : act (emb () hl0) (up1 (lv v)) = (E:ℂ) • up1 (lv v) := h1
      rw [act_up1] at this; ext s; have := congrFun (congrArg (fun w : EuclideanSpace ℂ (Unit → Loc) => (w : (Unit → Loc) → ℂ)) this) fun _ => s
      exact this
    have h5 : act (diagonal fun s : Loc => ((nocc s : ℂ) - 2)) (lv v) = ((N:ℂ) - 2) • lv v := by
      ext s; rw [act_apply, Finset.sum_eq_single s, diagonal_apply_eq, PiLp.smul_apply, smul_eq_mul]
      · by_cases hz : v s = 0
        · show _ * ((v s : ℝ) : ℂ) = _ * ((v s : ℝ) : ℂ); rw [hz]; simp
        · rw [h2 s hz]
      · intro t _ ht; rw [diagonal_apply_ne _ ht.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold hl; rw [act_sub, act_sub, act_smul, act_smul, act_one, h4, h5, smul_smul, ← sub_smul, ← sub_smul]
    have : ((E:ℂ) - D.E2 - D.muAt * (N - 2)) = ((E - D.E2 - D.muAt * (N - 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, h3]; simp
  cases a
  · exact key D.v2 D.E2 2 hD.eig2 (fun s h => nocc2 hD h) (by push_cast; ring)
  · exact key D.v4 D.E4 4 hD.eig4 (fun s h => nocc4 hD h) (by unfold Local.muAt; push_cast; ring)
lemma inner_vv (a b : Bool) : (inner ℂ (lv (vv D a)) (lv (vv D b)) : ℂ) = if a = b then 1 else 0 := by
  have := ovl hD a b
  rw [PiLp.inner_apply]; show ∑ t, inner ℂ ((vv D a t : ℝ) : ℂ) ((vv D b t : ℝ) : ℂ) = _
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  rw [show (if a = b then (1:ℂ) else 0) = (((if a = b then (1:ℝ) else 0) : ℝ) : ℂ) by split_ifs <;> simp, ← this]; push_cast
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _
lemma act_ploc (w : Vec Loc) : act (kb D.v2 D.v2 + kb D.v4 D.v4) w = (inner ℂ (lv (vv D false)) w : ℂ) • lv (vv D false) + (inner ℂ (lv (vv D true)) w : ℂ) • lv (vv D true) := by
  rw [act_add, act_kb, act_kb]; rfl
/-- `h ≥ 0.018 q` on one plaquette -/
lemma hl_gap (w : Vec Loc) : 0 ≤ (ev w (hl D - ((0.018:ℝ):ℂ) • qloc D)).re := by
  set u := act (qloc D) w with hu
  set p := act (kb D.v2 D.v2 + kb D.v4 D.v4) w with hp
  have wu : w = u + p := by rw [hu, hp]; unfold qloc; rw [act_sub, act_one, sub_add_cancel]
  have hp0 : act (hl D) p = 0 := by
    rw [hp, act_ploc hD, act_vadd, act_vsmul, act_vsmul, hl_v hD, hl_v hD]; simp
  have orth : ∀ a, (inner ℂ (lv (vv D a)) u : ℂ) = 0 := fun a => by
    have : u = w - p := by rw [wu]; abel
    rw [this, inner_sub_right, hp, act_ploc hD, inner_add_right, inner_smul_right, inner_smul_right, inner_vv hD, inner_vv hD]
    cases a <;> simp
  have e1 : ev w (hl D) = ev u (hl D) := by
    unfold ev; rw [wu, act_vadd, hp0, add_zero, inner_add_left]
    have : (inner ℂ p (act (hl D) u) : ℂ) = 0 := by rw [← inner_act, show (hl D)ᴴ = hl D from hl_herm, hp0, inner_zero_left]
    rw [this, add_zero]
  have e2 : (ev w (qloc D)).re = ‖u‖^2 := by
    rw [← qloc_sq hD]; nth_rewrite 1 [← qloc_star (D := D)]; rw [ev_self]
  have g := hD.gap (up1 u) (by have := inner_up1 (lv (vv D false)) u; rw [orth] at this; exact this) (by have := inner_up1 (lv (vv D true)) u; rw [orth] at this; exact this)
  have e3 : ev (up1 u) (D.hx o1 ()) = ev u (hl D) := by unfold ev; rw [hx_emb, act_up1, inner_up1]
  have e4 : ‖up1 u‖^2 = ‖u‖^2 := by
    have := inner_up1 u u; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this; exact_mod_cast this
  rw [e3, e4] at g
  have : ev w (hl D - ((0.018:ℝ):ℂ) • qloc D) = ev w (hl D) - ((0.018:ℝ):ℂ) * ev w (qloc D) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
  rw [this, Complex.sub_re, Complex.re_ofReal_mul, e1, e2]; linarith
lemma qF_emb (x : S) : (D.qF x : Matrix (S → Loc) (S → Loc) ℂ) = emb x (qloc D) := by
  unfold Local.qF Local.pS qloc; rw [emb_sub', emb_one]
/-- `h_x ≥ 0.018 q_x` -/
lemma hx_gap (x : S) (v : Vec (S → Loc)) : 0.018 * (ev v (D.qF x)).re ≤ (ev v (D.hx o x)).re := by
  have h := emb_pos (hl_herm.sub ((show Herm (qloc D) from qloc_star).rsmul 0.018)) (hl_gap hD) x v
  rw [emb_sub', emb_smul, ← hx_emb (o := o), ← qF_emb hD] at h
  have : ev v (D.hx o x - ((0.018:ℝ):ℂ) • D.qF x) = ev v (D.hx o x) - ((0.018:ℝ):ℂ) * ev v (D.qF x) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
  rw [this, Complex.sub_re, Complex.re_ofReal_mul] at h; linarith
lemma hl_p : hl D * (kb D.v2 D.v2 + kb D.v4 D.v4) = 0 := by
  refine mat_ext fun w => ?_
  rw [act_mul, act_ploc hD, act_vadd, act_vsmul, act_vsmul, hl_v hD, hl_v hD]
  have := act_smul (0:ℂ) (0 : Matrix Loc Loc ℂ) w; simp at this; simp [this]
lemma hx_p (x : S) : D.hx o x * D.pS x = 0 := by
  rw [hx_emb]; unfold Local.pS; rw [emb_mul, hl_p hD, ← zero_smul ℂ (1 : Matrix Loc Loc ℂ), emb_smul, zero_smul]
/-- `k_X = ∑_{x∈X} h_x` -/
def kX (D : Local) (o : S → ℕ) (X : Finset S) : Matrix (S → Loc) (S → Loc) ℂ := ∑ x ∈ X, D.hx o x
omit hD in
lemma kX_herm (X : Finset S) : Herm (kX D o X) := by
  unfold kX Herm; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun x _ => hx_herm D o x
lemma PX_mem {x : S} {X : Finset S} (hx : x ∈ X) : D.pS x * D.PX X = (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  rw [← Finset.insert_erase hx, PX_ins hD (Finset.notMem_erase _ _), ← mul_assoc, pS_sq hD]
lemma kX_P (X : Finset S) : kX D o X * D.PX X = 0 := by
  unfold kX; rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun x hx => ?_
  rw [← PX_mem hD hx, ← mul_assoc, hx_p hD, zero_mul]
lemma P_kX (X : Finset S) : D.PX X * kX D o X = 0 := by
  have := congrArg conjTranspose (kX_P hD (o := o) X); rwa [conjTranspose_mul, show (kX D o X)ᴴ = _ from kX_herm X, show (D.PX X)ᴴ = D.PX X from PX_herm D X, conjTranspose_zero] at this
lemma kX_gap (X : Finset S) (v : Vec (S → Loc)) : 0.018 * ‖act (D.QX X) v‖^2 ≤ (ev v (kX D o X)).re := by
  unfold kX; rw [ev_sum, Complex.re_sum]
  refine (mul_le_mul_of_nonneg_left (QX_le hD X v) (by norm_num)).trans ?_
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hx_gap hD x v
/-- `‖R_X‖ ≤ 1/0.018` -/
lemma RX_le (X : Finset S) : opN (D.RX o X) ≤ 1 / 0.018 := by
  have hk := kX_herm (D := D) (o := o) X
  refine opN_fcal hk _ (by norm_num) fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hz : eE (kX D o X) hk i = 0
  · rw [hz]; norm_num
  · have hP : act (D.PX X) (eV _ hk i) = 0 := by
      have : (eE (kX D o X) hk i : ℂ) • act (D.PX X) (eV _ hk i) = 0 := by rw [← act_vsmul, ← eV_eig, ← act_mul, P_kX hD]; have := act_smul (0:ℂ) (0 : Matrix (S → Loc) (S → Loc) ℂ) (eV _ hk i); simpa using this
      exact (smul_eq_zero.mp this).resolve_left (by exact_mod_cast hz)
    have g := kX_gap hD (o := o) X (eV _ hk i)
    unfold Local.QX at g; rw [act_sub, act_one, hP, sub_zero, eV_norm, eE_form] at g
    have : 0.018 ≤ eE (kX D o X) hk i := by linarith
    rw [abs_of_pos (inv_pos.mpr (by linarith)), ← one_div]; exact one_div_le_one_div_of_le (by norm_num) this
lemma RX_alg (X : Finset S) : kX D o X * D.RX o X = D.QX X ∧ D.RX o X * kX D o X = D.QX X ∧ D.RX o X * D.PX X = 0 ∧ D.PX X * D.RX o X = 0 :=
  inv_alg (kX_herm X) (PX_herm D X) (kX_P hD X) (by norm_num : (0:ℝ) < 0.018) (kX_gap hD X)
#print axioms RX_alg
end H
end FH.HX
