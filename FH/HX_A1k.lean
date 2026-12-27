/-
FH.HX_A1k: two plaquettes: product vectors, the inverse of `h_x + h_y`, the action of `W_e` on products of even vectors, the exchange of the plaquettes.
-/
import FH.HX_A1j

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev
open scoped ComplexConjugate

abbrev Bq := Bool → Loc
/-- product vector -/
def tp (u v : Vec Loc) : Vec Bq := WithLp.toLp 2 fun s => u (s false) * v (s true)
/-- exchange of the two plaquettes, without sign -/
def sw : Vec Bq →ₗ[ℂ] Vec Bq where
  toFun v := WithLp.toLp 2 fun s => v fun x => s (!x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma sw_ap (v : Vec Bq) (s : Bq) : sw v s = v fun x => s (!x) := rfl
lemma sw_tp (u v : Vec Loc) : sw (tp u v) = tp v u := by ext s; exact mul_comm _ _
lemma tp_smul (c d : ℂ) (u v : Vec Loc) : tp (c • u) (d • v) = (c * d) • tp u v := by ext s; show (c * u _) * (d * v _) = (c * d) * (u _ * v _); ring
def peq : Bq ≃ Loc × Loc := ⟨fun s => (s false, s true), fun p x => if x then p.2 else p.1, fun s => by funext x; cases x <;> rfl, fun p => rfl⟩
def fl : Bq ≃ Bq := ⟨fun s x => s (!x), fun s x => s (!x), fun s => by funext x; simp, fun s => by funext x; simp⟩
lemma inner_tp (u v u' v' : Vec Loc) : (inner ℂ (tp u v) (tp u' v') : ℂ) = inner ℂ u u' * inner ℂ v v' := by
  rw [PiLp.inner_apply, ← peq.symm.sum_comp, Fintype.sum_prod_type, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply]; show (u' a * v' b) * conj (u a * v b) = _; rw [map_mul]; ring
lemma inner_sw (v w : Vec Bq) : (inner ℂ (sw v) (sw w) : ℂ) = inner ℂ v w := by
  have e : ∀ (v : Vec Bq) i, sw v (fl i) = v i := fun v i => by
    show v _ = v i; congr 1; funext x; show i (!(!x)) = _; rw [Bool.not_not]
  rw [PiLp.inner_apply, PiLp.inner_apply, ← fl.sum_comp]; exact Finset.sum_congr rfl fun i _ => by rw [e, e]
lemma norm_tp (u v : Vec Loc) : ‖tp u v‖ = ‖u‖ * ‖v‖ := by
  have h := inner_tp u v u v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tp u v‖^2 = (‖u‖ * ‖v‖)^2 := by rw [mul_pow]; exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h'
/-- one-site operators on vectors -/
lemma act_emb (x : Bool) (O : Matrix Loc Loc ℂ) (v : Vec Bq) (s : Bq) : act (emb x O) v s = ∑ t, O (s x) t * v (Function.update s x t) := by
  rw [act_apply]
  refine (Finset.sum_of_injOn (Function.update s x) (fun a _ b _ e => by have := congrFun e x; simpa using this) (fun _ _ => Finset.mem_univ _) ?_ ?_).symm
  · intro s' _ hs
    rw [emb_entry, if_neg, zero_mul]
    intro h; refine hs ⟨s' x, Finset.mem_univ _, ?_⟩
    funext y; by_cases e : y = x
    · subst e; rw [Function.update_self]
    · rw [Function.update_of_ne e, h y e]
  · intro t _; rw [emb_entry, if_pos (fun y hy => by rw [Function.update_of_ne hy]), Function.update_self]
lemma act_f (O : Matrix Loc Loc ℂ) (u v : Vec Loc) : act (emb false O) (tp u v) = tp (act O u) v := by
  ext s; rw [act_emb]; show _ = act O u (s false) * v (s true); rw [act_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by show O _ t * (u (Function.update s false t false) * v (Function.update s false t true)) = _; rw [Function.update_self, Function.update_of_ne (by decide)]; ring
lemma act_t (O : Matrix Loc Loc ℂ) (u v : Vec Loc) : act (emb true O) (tp u v) = tp u (act O v) := by
  ext s; rw [act_emb]; show _ = u (s false) * act O v (s true); rw [act_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by show O _ t * (u (Function.update s true t false) * v (Function.update s true t true)) = _; rw [Function.update_self, Function.update_of_ne (by decide)]; ring
lemma act_sw (x : Bool) (O : Matrix Loc Loc ℂ) (v : Vec Bq) : act (emb x O) (sw v) = sw (act (emb (!x) O) v) := by
  ext s; rw [act_emb, sw_ap, act_emb]; refine Finset.sum_congr rfl fun t _ => ?_
  show O (s x) t * v (fun y => Function.update s x t (!y)) = O (s (!(!x))) t * v (Function.update (fun x => s (!x)) (!x) t)
  have e : (fun y => Function.update s x t (!y)) = Function.update (fun x => s (!x)) (!x) t := by
    funext y; by_cases e : y = !x
    · subst e; rw [Function.update_self, Bool.not_not, Function.update_self]
    · have : (!y) ≠ x := fun h => e (by rw [← h]; simp)
      rw [Function.update_of_ne e, Function.update_of_ne this]
  rw [e, Bool.not_not]

/-! ## `W_e` on products of even vectors -/
def Pi : Matrix Loc Loc ℂ := diagonal fun s => sgn (nocc s)
lemma c_f (m : LMode) : cOp Local.o2 false m = emb false (cLoc m) := by
  unfold cOp; rw [show (diagonal fun s : Bq => ∏ y, if Local.o2 y < Local.o2 false then sgn (nocc (s y)) else 1) = 1 by
    rw [← diagonal_one]; congr 1; funext s; exact Finset.prod_eq_one fun y _ => by rw [if_neg]; cases y <;> decide, one_mul]
lemma c_t (m : LMode) : cOp Local.o2 true m = emb false Pi * emb true (cLoc m) := by
  unfold cOp; congr 1; ext s s'
  have e : (fun s : Bq => ∏ y, if Local.o2 y < Local.o2 true then sgn (nocc (s y)) else 1) = fun s => sgn (nocc (s false)) := by
    funext s; rw [Fintype.prod_bool, if_neg (by decide), if_pos (by decide), one_mul]
  rw [emb_entry, e]
  by_cases h : s = s'
  · subst h; rw [diagonal_apply_eq, if_pos (fun _ _ => rfl)]; unfold Pi; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]; split_ifs with h1
    · unfold Pi; rw [diagonal_apply_ne]; intro e; exact h (by funext y; cases y; exact e; exact h1 true (by simp))
    · rfl
lemma Pi_star : Piᴴ = Pi := by
  unfold Pi; rw [diagonal_conjTranspose]; congr 1; funext s; show star (sgn _) = _; unfold sgn; simp
/-- even vectors -/
def Ev (u : Vec Loc) : Prop := act Pi u = u
lemma nocc_upd {s : Loc} {m : LMode} (h : s m = true) : nocc s = nocc (Function.update s m false) + 1 := by
  unfold nocc
  have : (Finset.univ.filter fun k => s k = true) = insert m (Finset.univ.filter fun k => Function.update s m false k = true) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases e : k = m
    · subst e; simp [h]
    · simp [e]
  rw [this, Finset.card_insert_of_notMem (by simp)]
lemma Pi_c (m : LMode) : Pi * cLoc m = -(cLoc m * Pi) := by
  ext s s'; unfold Pi; rw [diagonal_mul, Matrix.neg_apply, mul_diagonal]; unfold cLoc
  split_ifs with h
  · rw [h.2, nocc_upd h.1]; unfold sgn; rw [pow_succ]; ring
  · simp
lemma Pi_cd (m : LMode) : Pi * (cLoc m)ᴴ = -((cLoc m)ᴴ * Pi) := by
  have := congrArg conjTranspose (Pi_c m); rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, Pi_star] at this
  rw [this, neg_neg]
lemma act_neg' {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (v : Vec n) : act (-A) v = - act A v := by rw [← neg_one_smul ℂ A, act_smul, neg_one_smul]
lemma od_c {u : Vec Loc} (h : Ev u) (m : LMode) : act Pi (act (cLoc m) u) = - act (cLoc m) u := by rw [← act_mul, Pi_c, act_neg', act_mul, h]
lemma od_cd {u : Vec Loc} (h : Ev u) (m : LMode) : act Pi (act (cLoc m)ᴴ u) = - act (cLoc m)ᴴ u := by rw [← act_mul, Pi_cd, act_neg', act_mul, h]
lemma tp_neg (u v : Vec Loc) : tp (-u) v = - tp u v := by ext s; exact neg_mul _ _
/-- one hopping term -/
def hq (i j : LMode) (u v : Vec Loc) : Vec Bq := tp (act (cLoc i)ᴴ u) (act (cLoc j) v) - tp (act (cLoc i) u) (act (cLoc j)ᴴ v)
lemma hop_tp {u : Vec Loc} (h : Ev u) (v : Vec Loc) (i j : LMode) :
    act ((cOp Local.o2 false i)ᴴ * cOp Local.o2 true j + ((cOp Local.o2 false i)ᴴ * cOp Local.o2 true j)ᴴ) (tp u v) = hq i j u v := by
  rw [act_add, conjTranspose_mul, conjTranspose_conjTranspose, act_mul, act_mul, c_f, c_t, conjTranspose_mul, emb_star, emb_star, emb_star, Pi_star, act_mul, act_mul,
    act_t, act_f, act_f, act_f, act_f, act_t, show act Pi u = u from h, od_c h, tp_neg, ← sub_eq_add_neg]; rfl
lemma W_tp {u : Vec Loc} (h : Ev u) (v : Vec Loc) (r : ℝ) : act (Wop Local.o2 r false true) (tp u v) = -∑ i, ∑ j, ∑ σ : Bool, (Tm r i j : ℂ) • hq (i,σ) (j,σ) u v := by
  unfold Wop; rw [act_neg', act_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_; rw [act_sum]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [act_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [act_smul, hop_tp h]
lemma Tm_symm (r : ℝ) (i j : ZMod 4) : Tm r i j = Tm r j i := by
  unfold Tm; rw [if_congr ((by decide : ∀ i j : ZMod 4, (j = i + 2) ↔ (i = j + 2)) i j) rfl rfl, if_congr (eq_comm : j = i ↔ i = j) rfl rfl]
/-- exchange of the plaquettes in `W|ab⟩` -/
lemma W_sw {u v : Vec Loc} (h : Ev u) (h' : Ev v) (r : ℝ) : sw (act (Wop Local.o2 r false true) (tp u v)) = - act (Wop Local.o2 r false true) (tp v u) := by
  rw [W_tp h, W_tp h', map_neg, map_sum, ← Finset.sum_neg_distrib]
  conv_rhs => rw [neg_neg, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, Tm_symm r j i, ← smul_neg]; congr 1
  unfold hq; rw [map_sub, sw_tp, sw_tp, neg_sub]
end FH.HX
#print axioms FH.HX.W_sw
