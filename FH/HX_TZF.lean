/-
FH.HX_TZF: tensor tools: product vectors, one-factor operators, and two graphs that differ by the edges between tiles (Theorem G.4, open rectangles).
-/
import FH.HX_TZE

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section tens
variable {T n : Type} [Fintype T] [DecidableEq T] [Fintype n] [DecidableEq n]
/-- product vector -/
def pvc (φ : T → Vec n) : Vec (T → n) := WithLp.toLp 2 fun σ => ∏ t, φ t (σ t)
lemma pvc_act (A : T → Matrix n n ℂ) (φ : T → Vec n) : act (prodEmb A) (pvc φ) = pvc fun t => act (A t) (φ t) := by
  ext σ; rw [act_apply]; show ∑ τ : T → n, (∏ t, A t (σ t) (τ t)) * ∏ t, φ t (τ t) = ∏ t, act (A t) (φ t) (σ t)
  simp only [← Finset.prod_mul_distrib, act_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
lemma pvc_inner (φ φ' : T → Vec n) : (Inner.inner ℂ (pvc φ) (pvc φ') : ℂ) = ∏ t, Inner.inner ℂ (φ t) (φ' t) := by
  simp only [PiLp.inner_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [RCLike.inner_apply]; show (∏ t, φ' t (σ t)) * conj (∏ t, φ t (σ t)) = _
  rw [map_prod, ← Finset.prod_mul_distrib]
lemma pvc_ev (A : T → Matrix n n ℂ) (φ : T → Vec n) : ev (pvc φ) (prodEmb A) = ∏ t, ev (φ t) (A t) := by unfold ev; rw [pvc_act, pvc_inner]
lemma ev_1o {m : Type} [Fintype m] [DecidableEq m] (v : Vec m) : ev v (1 : Matrix m m ℂ) = ((‖v‖^2 : ℝ) : ℂ) := by unfold ev; rw [act_one, inner_self_eq_norm_sq_to_K]; push_cast; rfl
variable {ψ : Vec n} (h1 : ‖ψ‖ = 1)
include h1
lemma ev_1 : ev ψ (1 : Matrix n n ℂ) = 1 := by unfold ev; rw [act_one, inner_self_eq_norm_sq_to_K, h1]; simp
lemma pvc_n : ‖pvc fun _ : T => ψ‖ = 1 := by
  have h : ‖pvc fun _ : T => ψ‖^2 = 1 := by
    have e : ev (pvc fun _ : T => ψ) 1 = 1 := by rw [← prodEmb_one, pvc_ev, Finset.prod_eq_one]; exact fun _ _ => ev_1 h1
    have := ev_1o (pvc fun _ : T => ψ); rw [e] at this; exact_mod_cast this.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
lemma pvc_emb (t : T) (A : Matrix n n ℂ) : ev (pvc fun _ : T => ψ) (emb t A) = ev ψ A := by
  unfold emb; rw [pvc_ev, Finset.prod_eq_single t (fun u _ hu => by rw [if_neg hu, ev_1 h1]) (by simp), if_pos rfl]
lemma pvc_two {t t' : T} (h : t ≠ t') (A B : Matrix n n ℂ) : ev (pvc fun _ : T => ψ) (emb t A * emb t' B) = ev ψ A * ev ψ B := by
  unfold emb; rw [prodEmb_mul, pvc_ev, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), if_pos rfl, if_neg h, mul_one]; congr 1
  rw [Finset.prod_eq_single t' (fun u hu hu' => by rw [if_neg (Finset.ne_of_mem_erase hu), if_neg hu', mul_one, ev_1 h1]) (fun e => absurd (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩) e), if_neg h.symm, if_pos rfl, one_mul]
omit h1
lemma emb_pos' {O : Matrix n n ℂ} (hO : Herm O) (h : ∀ w, 0 ≤ (ev w O).re) (x : T) (v : Vec (T → n)) : 0 ≤ (ev v (emb x O)).re := by
  obtain ⟨B, rfl⟩ := sqrt_of hO h
  rw [← emb_mul, ← emb_star, ev_self]; positivity
lemma ev_add' (v : Vec n) (A B : Matrix n n ℂ) : ev v (A + B) = ev v A + ev v B := by unfold ev; rw [act_add, inner_add_right]
lemma ev_smul' (v : Vec n) (c : ℂ) (A : Matrix n n ℂ) : ev v (c • A) = c * ev v A := by unfold ev; rw [act_smul, inner_smul_right]
lemma ev_sum' {ι : Type*} (s : Finset ι) (v : Vec n) (A : ι → Matrix n n ℂ) : ev v (∑ i ∈ s, A i) = ∑ i ∈ s, ev v (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev, act]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add', ih]
lemma ev_1' (v : Vec n) : ev v (1 : Matrix n n ℂ) = ((‖v‖^2 : ℝ) : ℂ) := by unfold ev; rw [act_one, inner_self_eq_norm_sq_to_K]; push_cast; rfl
lemma emb_sb (x : T) (A B : Matrix n n ℂ) : emb x (A - B) = emb x A - emb x B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, emb_add, emb_smul, neg_one_smul, ← sub_eq_add_neg]
/-- the sum of one-factor operators is at least the sum of the minima -/
lemma emb_ge {A : Matrix n n ℂ} (hA : Herm A) (t : T) (v : Vec (T → n)) : gs A * ‖v‖^2 ≤ (ev v (emb t A)).re := by
  have h := emb_pos' (T := T) (O := A + (-(gs A):ℂ) • 1) (by unfold Herm; rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, show Aᴴ = A from hA, star_neg, Complex.star_def, Complex.conj_ofReal]) (fun w => by
    rw [ev_add', ev_smul', ev_1', Complex.add_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]; linarith [form_ge_gs A w]) t v
  rw [emb_add, emb_smul, emb_one, ev_add', ev_smul', ev_1', Complex.add_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h; linarith
lemma ev_opN (v : Vec n) (A : Matrix n n ℂ) : ‖ev v A‖ ≤ opN A * ‖v‖^2 := by
  have a := norm_inner_le_norm (𝕜 := ℂ) v (act A v); have b := norm_act_le A v
  unfold ev; refine a.trans ?_; rw [pow_two]; nlinarith [norm_nonneg v]
lemma opN_emb (t : T) (A : Matrix n n ℂ) : opN (emb t A : Matrix (T → n) (T → n) ℂ) ≤ opN A := by
  refine opN_le (opN_nonneg _) fun v => ?_
  have hp := emb_pos' (T := T) (O := ((opN A ^ 2 : ℝ) : ℂ) • 1 + (-1:ℂ) • (Aᴴ * A)) (by
      unfold Herm; rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Complex.star_def, Complex.conj_ofReal, star_neg, star_one]) (fun w => by
    rw [ev_add', ev_smul', ev_smul', ev_1', Complex.add_re, neg_one_mul, Complex.neg_re, ev_self, Complex.re_ofReal_mul, Complex.ofReal_re]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le A w) 2; rw [mul_pow] at this; linarith) t v
  rw [emb_add, emb_smul, emb_smul, emb_one, ← emb_mul, ← emb_star, ev_add', ev_smul', ev_smul', ev_1', Complex.add_re, neg_one_mul, Complex.neg_re, ev_self, Complex.re_ofReal_mul, Complex.ofReal_re] at hp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (opN_nonneg _) (norm_nonneg _)) two_ne_zero).mp (by rw [mul_pow]; linarith)
end tens

/-! ## Graph Hamiltonians of the pure model -/
section graph
def sm : Matrix Bool Bool ℂ := fun a b => if a = false ∧ b = true then 1 else 0
variable {S : Type} [Fintype S] [DecidableEq S]
def bg (x : S) : Matrix (S → Bool) (S → Bool) ℂ := emb x sm
def XX (x y : S) : Matrix (S → Bool) (S → Bool) ℂ := (bg x)ᴴ * bg y + (bg y)ᴴ * bg x
def HN (nb : S → Bool → Option S) : Matrix (S → Bool) (S → Bool) ℂ := (-(1/2:ℂ)) • ∑ p : S × Bool, match nb p.1 p.2 with | some y => XX p.1 y | none => 0
def nG (S : Type) [Fintype S] [DecidableEq S] : Matrix (S → Bool) (S → Bool) ℂ := ∑ x : S, (bg x)ᴴ * bg x
lemma sm_le : opN sm ≤ 1 := by
  refine opN_le zero_le_one fun v => ?_
  have a : ‖act sm v‖^2 ≤ ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
    have a1 : act sm v true = 0 := by rw [act_apply, Fintype.sum_bool]; simp [sm]
    have a2 : act sm v false = v true := by rw [act_apply, Fintype.sum_bool]; simp [sm]
    rw [a1, a2, norm_zero]; nlinarith [sq_nonneg ‖v false‖]
  rw [one_mul]; exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp a
lemma bg_le (x : S) : opN (bg x) ≤ 1 := (opN_emb x _).trans sm_le
lemma XX_le (x y : S) : opN (XX x y) ≤ 2 := by
  have k : ∀ u v : S, opN ((bg u)ᴴ * bg v) ≤ 1 := fun u v => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bg_le u)) (opN_nonneg _) (bg_le v))
  unfold XX; linarith [opN_add ((bg x)ᴴ * bg y) ((bg y)ᴴ * bg x), k x y, k y x]
lemma XX_h (x y : S) : (XX x y)ᴴ = XX x y := by unfold XX; rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
lemma HN_h (nb : S → Bool → Option S) : Herm (HN nb) := by
  unfold Herm HN; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    cases nb p.1 p.2 with
    | none => exact conjTranspose_zero
    | some y => exact XX_h _ _
/-- a vector with a definite charge has `⟨b_x⟩ = 0` -/
lemma bg_brk (x : S) : nG S * bg x - bg x * nG S = -bg x := by
  have k : ∀ z : S, (bg z)ᴴ * bg z * bg x - bg x * ((bg z)ᴴ * bg z) = if z = x then -bg x else 0 := fun z => by
    unfold bg; rw [emb_star, emb_mul]; split_ifs with h
    · subst h; rw [emb_mul, emb_mul, ← neg_one_smul ℂ, ← emb_smul, ← emb_sb]; congr 1
      ext a b; simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, Matrix.smul_apply, sm]; cases a <;> cases b <;> simp
    · rw [emb_comm h, sub_self]
  unfold nG; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; simp only [k]; simp
/-- the same edges on two site sets -/
def Tb (V : Type) (T : Type) : (T × V → Bool) ≃ (T → V → Bool) := Equiv.curry T V Bool
variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
lemma bg_T (t : T) (v : V) : (bg (t, v)) = (emb t (bg v) : Matrix (T → V → Bool) (T → V → Bool) ℂ).submatrix (Tb V T) (Tb V T) := by
  ext s s'; rw [submatrix_apply]; unfold bg; rw [emb_ap, emb_ap, emb_ap]
  have e : ∀ (s : T × V → Bool) t v, Tb V T s t v = s (t, v) := fun _ _ _ => rfl
  by_cases h : ∀ y : T × V, y ≠ (t, v) → s y = s' y
  · have k1 : ∀ u, u ≠ t → Tb V T s u = Tb V T s' u := fun u hu => funext fun w => h (u, w) fun e => hu (congrArg Prod.fst e)
    have k2 : ∀ w, w ≠ v → Tb V T s t w = Tb V T s' t w := fun w hw => h (t, w) fun e => hw (congrArg Prod.snd e)
    rw [if_pos h, if_pos k1, if_pos k2]; rfl
  · rw [if_neg h]
    by_cases h1 : ∀ u, u ≠ t → Tb V T s u = Tb V T s' u
    · rw [if_pos h1, if_neg]; intro h2; apply h; rintro ⟨u, w⟩ hy
      by_cases hu : u = t
      · subst hu; exact h2 w fun e => hy (by rw [e])
      · exact congrFun (h1 u hu) w
    · rw [if_neg h1]
/-- the two graphs: `nbB` on `T × V` has the edges of `nbV` in every tile; its other edges join different tiles -/
structure Tiled (nbV : V → Bool → Option V) (nbB : T × V → Bool → Option (T × V)) : Prop where
  h1 : ∀ t v j v', nbV v j = some v' → nbB (t, v) j = some (t, v')
  h2 : ∀ t v j, nbV v j = none → ∀ t' v', nbB (t, v) j = some (t', v') → t' ≠ t
/-- number of missing edges of a tile -/
def miss (nbV : V → Bool → Option V) : ℕ := (Finset.univ.filter fun p : V × Bool => nbV p.1 p.2 = none).card
variable {nbV : V → Bool → Option V} {nbB : T × V → Bool → Option (T × V)}
/-- the edges between tiles, on `T → V → Bool` -/
def cr (nbV : V → Bool → Option V) (nbB : T × V → Bool → Option (T × V)) (t : T) (p : V × Bool) : Matrix (T → V → Bool) (T → V → Bool) ℂ :=
  match nbV p.1 p.2, nbB (t, p.1) p.2 with
  | none, some y => (emb t (bg p.1))ᴴ * emb y.1 (bg y.2) + (emb y.1 (bg y.2))ᴴ * emb t (bg p.1)
  | _, _ => 0
def HB (nbV : V → Bool → Option V) (nbB : T × V → Bool → Option (T × V)) : Matrix (T → V → Bool) (T → V → Bool) ℂ :=
  ∑ t : T, emb t (HN nbV) + (-(1/2:ℂ)) • ∑ t : T, ∑ p : V × Bool, cr nbV nbB t p
lemma XX_T (t t' : T) (v v' : V) : XX (t, v) (t', v') = ((emb t (bg v))ᴴ * emb t' (bg v') + (emb t' (bg v'))ᴴ * emb t (bg v) : Matrix (T → V → Bool) (T → V → Bool) ℂ).submatrix (Tb V T) (Tb V T) := by
  unfold XX; rw [bg_T, bg_T, conjTranspose_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
theorem HB_eq (h : Tiled nbV nbB) : HN nbB = (HB nbV nbB).submatrix (Tb V T) (Tb V T) := by
  have a : HB nbV nbB = (-(1/2:ℂ)) • ∑ t : T, ∑ p : V × Bool, (emb t (match nbV p.1 p.2 with | some y => XX p.1 y | none => 0) + cr nbV nbB t p) := by
    have es : ∀ (t : T) {ι : Type} (s : Finset ι) (F : ι → Matrix (V → Bool) (V → Bool) ℂ), emb t (∑ i ∈ s, F i) = ∑ i ∈ s, emb t (F i) := fun t ι s F => by
      ext x y; rw [Matrix.sum_apply, emb_entry]; split_ifs with h
      · rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [emb_entry, if_pos h]
      · exact (Finset.sum_eq_zero fun i _ => by rw [emb_entry, if_neg h]).symm
    unfold HB HN; simp only [emb_smul, es, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  rw [a]
  have b : ∀ (M : T → V × Bool → Matrix (T → V → Bool) (T → V → Bool) ℂ), ((-(1/2:ℂ)) • ∑ t : T, ∑ p : V × Bool, M t p).submatrix (Tb V T) (Tb V T) = (-(1/2:ℂ)) • ∑ t : T, ∑ p : V × Bool, (M t p).submatrix (Tb V T) (Tb V T) := fun M => by
    ext x y; simp only [submatrix_apply, Matrix.smul_apply, Matrix.sum_apply]
  rw [b]; unfold HN; congr 1
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  unfold cr; dsimp only
  cases e : nbV v j with
  | some v' =>
    rw [h.h1 t v j v' e]; dsimp only; rw [add_zero, XX_T]; congr 1; unfold XX; rw [emb_add, ← emb_mul, ← emb_mul, emb_star, emb_star]
  | none =>
    have z : emb t (0 : Matrix (V → Bool) (V → Bool) ℂ) = 0 := by ext x y; rw [emb_entry]; simp
    cases e' : nbB (t, v) j with
    | some y => obtain ⟨t', v'⟩ := y; dsimp only; rw [z, zero_add, XX_T]
    | none => dsimp only; rw [z, zero_add]; rfl
lemma cr_le (t : T) (p : V × Bool) : opN (cr nbV nbB t p) ≤ if nbV p.1 p.2 = none then 2 else 0 := by
  have b1 : ∀ (t : T) (v : V), opN (emb t (bg v) : Matrix (T → V → Bool) (T → V → Bool) ℂ) ≤ 1 := fun t v => (opN_emb t _).trans (bg_le v)
  have k : ∀ t v t' v', opN ((emb t (bg v) : Matrix (T → V → Bool) (T → V → Bool) ℂ)ᴴ * emb t' (bg v')) ≤ 1 := fun t v t' v' => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (b1 _ _)) (opN_nonneg _) (b1 _ _))
  have z : opN (0 : Matrix (T → V → Bool) (T → V → Bool) ℂ) = 0 := opN_zero'
  unfold cr; cases e : nbV p.1 p.2 with
  | some v' => dsimp only; rw [z]; simp
  | none =>
    rw [if_pos rfl]; cases e' : nbB (t, p.1) p.2 with
    | some y => dsimp only; linarith [opN_add ((emb t (bg p.1) : Matrix (T → V → Bool) (T → V → Bool) ℂ)ᴴ * emb y.1 (bg y.2)) ((emb y.1 (bg y.2))ᴴ * emb t (bg p.1)), k t p.1 y.1 y.2, k y.1 y.2 t p.1]
    | none => dsimp only; rw [z]; norm_num
/-- lower bound by the tiles -/
theorem HB_ge (Φ : Vec (T → V → Bool)) : (Fintype.card T : ℝ) * (gs (HN nbV) - miss nbV) * ‖Φ‖^2 ≤ (ev Φ (HB nbV nbB)).re := by
  have p0 : 0 ≤ ‖Φ‖^2 := sq_nonneg _
  have a : ∀ t p, -((if nbV p.1 p.2 = none then 1 else 0) * ‖Φ‖^2) ≤ ((-(1/2:ℂ)) * ev Φ (cr nbV nbB t p)).re := fun t p => by
    have h1 := (ev_opN Φ (cr nbV nbB t p)).trans (mul_le_mul_of_nonneg_right (cr_le t p) p0)
    have h2 := Complex.abs_re_le_norm ((-(1/2:ℂ)) * ev Φ (cr nbV nbB t p))
    have h3 : ‖(-(1/2:ℂ)) * ev Φ (cr nbV nbB t p)‖ = 1/2 * ‖ev Φ (cr nbV nbB t p)‖ := by rw [norm_mul]; congr 1; norm_num
    rw [h3] at h2; have h4 := neg_abs_le ((-(1/2:ℂ)) * ev Φ (cr nbV nbB t p)).re
    split_ifs at h1 ⊢ <;> linarith
  unfold HB; rw [ev_add', ev_smul', ev_sum', ev_sum', Complex.add_re, Complex.re_sum, Finset.mul_sum, Complex.re_sum]
  have b1 : ∑ t : T, gs (HN nbV) * ‖Φ‖^2 ≤ ∑ t : T, (ev Φ (emb t (HN nbV))).re := Finset.sum_le_sum fun t _ => emb_ge (HN_h nbV) t Φ
  have b2 : ∑ t : T, -((miss nbV : ℝ) * ‖Φ‖^2) ≤ ∑ t : T, ((-(1/2:ℂ)) * ev Φ (∑ p, cr nbV nbB t p)).re := Finset.sum_le_sum fun t _ => by
    rw [ev_sum', Finset.mul_sum, Complex.re_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun p _ => a t p)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; congr 2; unfold miss; rw [Finset.card_filter]; push_cast; rfl
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at b1 b2
  linarith
/-- the product of a sector vector -/
theorem HB_pvc (h : Tiled nbV nbB) {ψ : Vec (V → Bool)} (h1 : ‖ψ‖ = 1) {y : ℝ} (hy : act (nG V) ψ = (y:ℂ) • ψ) :
    ev (pvc fun _ : T => ψ) (HB nbV nbB) = (Fintype.card T : ℂ) * ev ψ (HN nbV) := by
  have z : ∀ v : V, ev ψ (bg v) = 0 := fun v => by
    have b := congrArg (ev ψ) (bg_brk v)
    have nh : (nG V)ᴴ = nG V := by unfold nG; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have e1 : ev ψ (nG V * bg v) = (y:ℂ) * ev ψ (bg v) := by
      unfold ev; rw [act_mul, ← nh, ← inner_act_left, hy, inner_smul_left, Complex.conj_ofReal]
    have e2 : ev ψ (bg v * nG V) = (y:ℂ) * ev ψ (bg v) := by unfold ev; rw [act_mul, hy, act_vsmul, inner_smul_right]
    have e3 : ev ψ (nG V * bg v - bg v * nG V) = 0 := by rw [sub_eq_add_neg, ← neg_one_smul ℂ, ev_add', ev_smul', e1, e2]; ring
    rw [e3, ← neg_one_smul ℂ, ev_smul'] at b; have : -1 * ev ψ (bg v) = 0 := b.symm
    linear_combination -this
  have z' : ∀ v : V, ev ψ (bg v)ᴴ = 0 := fun v => by
    have : ev ψ (bg v)ᴴ = conj (ev ψ (bg v)) := by unfold ev; rw [inner_conj_symm, inner_act_left]
    rw [this, z, map_zero]
  have c0 : ∀ t p, ev (pvc fun _ : T => ψ) (cr nbV nbB t p) = 0 := fun t p => by
    have e0 : ev (pvc fun _ : T => ψ) (0 : Matrix (T → V → Bool) (T → V → Bool) ℂ) = 0 := by simp [ev, act]
    unfold cr; cases e : nbV p.1 p.2 with
    | some v' => exact e0
    | none => cases e' : nbB (t, p.1) p.2 with
      | none => exact e0
      | some y =>
        obtain ⟨t', v'⟩ := y; have ne := h.h2 t p.1 p.2 e t' v' e'
        dsimp only; rw [emb_star, emb_star, ev_add', pvc_two h1 (Ne.symm ne), pvc_two h1 ne, z, z', z, mul_zero, mul_zero, add_zero]
  unfold HB; rw [ev_add', ev_smul', ev_sum', ev_sum']
  simp only [ev_sum', c0, pvc_emb h1, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
end graph
end FH.HX.Pm
#print axioms FH.HX.Pm.HB_eq
#print axioms FH.HX.Pm.HB_ge
#print axioms FH.HX.Pm.HB_pvc
