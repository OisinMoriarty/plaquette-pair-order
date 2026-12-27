/-
FH.HX_A1o: the entries `SecOrd` of FH.A_Model and `Local.vEnt` of FH.I_Model agree.
-/
import FH.HX_A1m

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

def ix (x : Bool) : Fin 2 := if x then 1 else 0
def jx (i : Fin 2) : Bool := i == 1
lemma jx_ix (x : Bool) : jx (ix x) = x := by cases x <;> rfl
lemma ix_jx (i : Fin 2) : ix (jx i) = i := by revert i; decide
def jS : (Fin 2 → Loc) ≃ Bq := ⟨fun s x => s (ix x), fun s i => s (jx i), fun s => by funext i; show s _ = _; rw [ix_jx], fun s => by funext x; show s _ = _; rw [jx_ix]⟩
abbrev M2 := Finset (Fin 2 × LMode)
def cf2 : M2 ≃ Bq := cfg.trans jS
/-- transport of operators -/
def t2 (A : Matrix Bq Bq ℂ) : FH.A.Op (Fin 2 × LMode) := A.submatrix cf2 cf2
lemma t2_mul (A B) : t2 (A * B) = t2 A * t2 B := (submatrix_mul_equiv _ _ _ cf2 _).symm
lemma t2_star (A) : t2 Aᴴ = (t2 A)ᴴ := rfl
lemma t2_add (A B) : t2 (A + B) = t2 A + t2 B := rfl
lemma t2_sub (A B) : t2 (A - B) = t2 A - t2 B := rfl
lemma t2_neg (A) : t2 (-A) = -t2 A := rfl
lemma t2_smul (c : ℂ) (A) : t2 (c • A) = c • t2 A := rfl
lemma t2_one : t2 1 = 1 := submatrix_one_equiv cf2
lemma t2_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix Bq Bq ℂ) : t2 (∑ i ∈ s, A i) = ∑ i ∈ s, t2 (A i) := by ext a b; simp [t2, Matrix.sum_apply]
lemma jS_st (s' : Fin 2 → Loc) (x : Bool) (m : LMode) : jS (st s' (ix x) m false) = st (jS s') x m false := by
  funext y; show st s' (ix x) m false (ix y) = _; unfold st
  by_cases h : y = x
  · subst h; rw [Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne h, Function.update_of_ne (fun a => h (by rw [← jx_ix y, a, jx_ix]))]; rfl
lemma jS_ap (s : Fin 2 → Loc) (x : Bool) : jS s x = s (ix x) := rfl
lemma jS_sig (s : Fin 2 → Loc) (x : Bool) (m : LMode) : sig Local.o2 (jS s) x m = sig Fin.val s (ix x) m := by
  have a1 : (1 : Fin 2).val = 1 := rfl
  have a0 : (0 : Fin 2).val = 0 := rfl
  unfold sig; rw [Fintype.prod_bool, Fin.prod_univ_two, jS_ap, jS_ap, jS_ap]
  congr 1; rw [mul_comm]
  cases x <;> simp [ix, Local.o2]
lemma jS_c (x : Bool) (m : LMode) (s s' : Fin 2 → Loc) : cOp Local.o2 x m (jS s) (jS s') = cOp Fin.val (ix x) m s s' := by
  rw [cOp_sig, cOp_sig, jS_sig, ← jS_st]; exact if_congr (and_congr Iff.rfl jS.injective.eq_iff) rfl rfl
lemma t2_tr (A : Matrix Bq Bq ℂ) : t2 A = tr (A.submatrix jS jS) := by ext T U; unfold t2 tr cf2; rw [submatrix_apply, submatrix_apply, submatrix_apply, Equiv.trans_apply, Equiv.trans_apply]
lemma t2_c (x : Bool) (m : LMode) : t2 (cOp Local.o2 x m) = FH.A.cc FH.A.l2 (ix x) m.1 m.2 := by
  have h := tr_c (S := Fin 2) Fin.val Fin.val_injective (ix x) m
  have e : (cOp Local.o2 x m).submatrix jS jS = cOp Fin.val (ix x) m := by ext s s'; rw [submatrix_apply, jS_c]
  rw [t2_tr, e, h]; rfl
lemma t2_h (x : Bool) : t2 (hRaw Local.o2 x) = FH.A.hraw FH.A.l2 (ix x) := by
  unfold hRaw FH.A.hraw FH.A.nn
  rw [t2_add, t2_neg, t2_smul, t2_sum, t2_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [t2_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [t2_add, t2_star, t2_mul, t2_star, t2_c, t2_c, conjTranspose_mul, conjTranspose_conjTranspose]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [t2_mul, t2_mul, t2_mul, t2_star, t2_star, t2_c, t2_c]
lemma t2_W (r : ℝ) : t2 (Wop Local.o2 r false true) = FH.A.WW FH.A.l2 r 0 1 := by
  have e : ∀ F : ZMod 4 → ZMod 4 → Bool → FH.A.Op (Fin 2 × LMode), ∑ i, ∑ j, ∑ σ, F i j σ = ∑ σ, ∑ i, ∑ j, F i j σ := by
    intro F
    rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  unfold Wop FH.A.WW
  rw [t2_neg, t2_sum]; congr 1
  simp only [t2_sum]
  rw [e]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [t2_smul, t2_add, t2_star, t2_mul, t2_star, t2_c, t2_c, conjTranspose_mul, conjTranspose_conjTranspose]; rfl
lemma dg_emb (x : Bool) (g : Loc → ℂ) : (emb x (diagonal g) : Matrix Bq Bq ℂ) = diagonal fun s => g (s x) := by
  refine mat_ext fun v => ?_; ext s; rw [act_emb, act_dg, Finset.sum_eq_single (s x), diagonal_apply_eq, Function.update_eq_self]
  · intro t _ ht; rw [diagonal_apply_ne _ ht.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma t2_N (x : Bool) : t2 (diagonal fun s : Bq => ((nocc (s x) : ℂ) - 2)) = FH.A.Ntot FH.A.l2 (ix x) - (2:ℂ) • (1 : FH.A.Op (Fin 2 × FH.A.I1)) := by
  have h : (diagonal fun s : Bq => ((nocc (s x) : ℂ) - 2)) = (∑ j : ZMod 4, (cOp Local.o2 x (j,true))ᴴ * cOp Local.o2 x (j,true) + ∑ j : ZMod 4, (cOp Local.o2 x (j,false))ᴴ * cOp Local.o2 x (j,false)) - (2:ℂ) • 1 := by
    simp only [num_diag]
    have sm : ∀ F : ZMod 4 → Bq → ℂ, ∑ j, diagonal (F j) = diagonal fun s => ∑ j, F j s := fun F => by
      ext s t; rw [Matrix.sum_apply]; by_cases h : s = t
      · subst h; simp only [diagonal_apply_eq]
      · simp only [diagonal_apply_ne _ h, Finset.sum_const_zero]
    rw [sm, sm, diagonal_add]; ext s t; by_cases h : s = t
    · subst h; rw [diagonal_apply_eq, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, nocc_ud]
      unfold nup ndn; rw [Finset.card_filter, Finset.card_filter]; push_cast; simp
    · simp [h]
  rw [h, t2_sub, t2_add, t2_sum, t2_sum, t2_smul, t2_one]; unfold FH.A.Ntot FH.A.NN FH.A.nn
  simp only [t2_mul, t2_star, t2_c]
  rfl
def tb (z : M2 → ℂ) : Vec Bq := WithLp.toLp 2 fun s => z (cf2.symm s)
lemma act_eqv {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (e : Y ≃ X) (A : Matrix X X ℂ) (z : Y → ℂ) :
    act A (WithLp.toLp 2 fun s => z (e.symm s)) = WithLp.toLp 2 fun s => (A.submatrix e e *ᵥ z) (e.symm s) := by
  ext s; rw [act_apply]
  show _ = ∑ T, A (e (e.symm s)) (e T) * z T
  rw [Equiv.apply_symm_apply, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun T _ => by simp
lemma act_tb (A : Matrix Bq Bq ℂ) (z : M2 → ℂ) : act A (tb z) = tb (t2 A *ᵥ z) := act_eqv cf2 A z
lemma inner_tb (a b : M2 → ℂ) : (inner ℂ (tb a) (tb b) : ℂ) = star a ⬝ᵥ b := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp cf2]
  exact Finset.sum_congr rfl fun T _ => by simp [tb, RCLike.inner_apply, mul_comm]

section
variable (d : FH.A.Loc) (τ' r v0 f Js ds : ℝ)
lemma t2_A : t2 (A2p (mkD d τ' r v0 f Js ds)) = FH.A.hh FH.A.l2 d 0 + FH.A.hh FH.A.l2 d 1 := by
  unfold A2p Local.hx FH.A.hh
  rw [dg_emb, dg_emb, t2_add, t2_sub, t2_sub, t2_sub, t2_sub, t2_h, t2_h, t2_smul, t2_smul, t2_smul, t2_one, t2_N, t2_N]; rfl
/-- the sign of `|ab⟩` -/
def sgn2 (a b : Bool) : ℝ := (if a then τ' else 1) * (if b then τ' else 1)
lemma tb_two (a b : Bool) : tp (lvv (mkD d τ' r v0 f Js ds) a) (lvv (mkD d τ' r v0 f Js ds) b) = ((sgn2 τ' a b : ℝ):ℂ) • tb (FH.A.two d a b) := by
  have at0 : ∀ (s : Bq) (x : Bool), FH.A.at' FH.A.l2 (ix x) (cf2.symm s) = cfg.symm fun _ => s x := fun s x => by
    ext ⟨⟨⟩, m⟩
    unfold FH.A.at'; rw [Finset.mem_filter]
    have h1 : ((ix x, m) ∈ cf2.symm s) ↔ s x m = true := by
      have : (ix x, m) ∈ cfg.symm (jS.symm s) ↔ (jS.symm s) (ix x) m = true := by show _ ∈ Finset.univ.filter _ ↔ _; rw [Finset.mem_filter]; simp
      refine this.trans ?_; show s (jx (ix x)) m = true ↔ _; rw [jx_ix]
    have h2 : (((), m) ∈ cfg.symm fun _ : Unit => s x) ↔ s x m = true := by show _ ∈ Finset.univ.filter _ ↔ _; rw [Finset.mem_filter]; simp
    rw [h2]; exact ⟨fun h => h1.mp h.2, fun h => ⟨Finset.mem_univ _, h1.mpr h⟩⟩
  ext s
  show ((vv (mkD d τ' r v0 f Js ds) a (s false) : ℝ):ℂ) * ((vv (mkD d τ' r v0 f Js ds) b (s true) : ℝ):ℂ) = ((sgn2 τ' a b : ℝ):ℂ) * (d.v a (FH.A.at' FH.A.l2 (ix false) (cf2.symm s)) * d.v b (FH.A.at' FH.A.l2 (ix true) (cf2.symm s)))
  rw [at0, at0]
  have v : ∀ (c : Bool) (t : Loc), vv (mkD d τ' r v0 f Js ds) c t = (if c then τ' else 1) * d.φ c (cfg.symm fun _ => t) := fun c t => by cases c; exact (one_mul _).symm; rfl
  rw [v, v]; unfold sgn2 FH.A.Loc.v; push_cast; ring
/-- diagonal entries do not depend on the sign -/
theorem sec_vEnt {σ : ℝ} (hO : One (mkD d τ' r v0 f Js ds) σ) (ht : τ' = 1 ∨ τ' = -1) {a b : Bool} {v : ℝ} (h : FH.A.SecOrd d r a b a b v) : (mkD d τ' r v0 f Js ds).vEnt a b a b = (v : ℂ) := by
  obtain ⟨z, h1, h2⟩ := h
  have hb : bv (mkD d τ' r v0 f Js ds) a b = ((sgn2 τ' a b : ℝ):ℂ) • tb (FH.A.WW FH.A.l2 r 0 1 *ᵥ FH.A.two d a b) := by
    unfold bv; rw [tb_two, act_vsmul, act_tb]; congr 2; exact congrArg (· *ᵥ _) (t2_W r)
  have hz : act (A2p (mkD d τ' r v0 f Js ds)) (((sgn2 τ' a b : ℝ):ℂ) • tb z) = bv (mkD d τ' r v0 f Js ds) a b := by
    rw [act_vsmul, act_tb, t2_A, h1, hb]
  have s2 : sgn2 τ' a b * sgn2 τ' a b = 1 := by unfold sgn2; rcases ht with rfl | rfl <;> cases a <;> cases b <;> norm_num
  rw [vEnt_of_sol hO hz, hb, inner_smul_left, inner_smul_right, inner_tb, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, s2, h2]; simp
end
end FH.HX
#print axioms FH.HX.sec_vEnt
