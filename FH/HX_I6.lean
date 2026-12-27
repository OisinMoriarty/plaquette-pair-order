/-
FH.HX_I6: Lemma I.6 (half filling and the field inequality) proved: `I_6_proof : I_6`.
The minimiser over fields is taken in the finite set of fields with values in the range of `f`, which reflections do not leave;
so the continuity and coercivity argument of the text is not needed.
-/
import FH.HX_Glue

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## the cuts of the torus -/
section Tor
variable {L : ℕ} [NeZero L]
lemma v_neg {u : ZMod L} : (-1 - u).val = L - 1 - u.val := by
  have h1 : u.val < L := ZMod.val_lt u
  have h2 : ((L - 1 - u.val : ℕ) : ZMod L) = -1 - u := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
lemma v_succ {u : ZMod L} (h : u.val + 1 < L) : (u + 1).val = u.val + 1 := by
  have h2 : ((u.val + 1 : ℕ) : ZMod L) = u + 1 := by push_cast; simp
  rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt h]
/-- coordinate `j` replaced -/
def up (j : Bool) (x : Site L) (k : ZMod L) : Site L := if j then (x.1, k) else (k, x.2)
lemma co_up (j x) (k : ZMod L) : co (up j x k) j = k := by cases j <;> rfl
lemma up_up (j x) (k k' : ZMod L) : up j (up j x k) k' = up j x k' := by cases j <;> rfl
lemma up_co (j) (x : Site L) : up j x (co x j) = x := by cases j <;> rfl
lemma up_e (j) (x : Site L) (k : ZMod L) : up j x k + e1 L j = up j x (k + 1) := by cases j <;> simp [up, e1]
lemma add_e (j) (x : Site L) : x + e1 L j = up j x (co x j + 1) := by cases j <;> exact Prod.ext (by simp [up, e1, co]) (by simp [up, e1, co])
lemma sub_e (j) (x : Site L) : x - e1 L j = up j x (co x j - 1) := by cases j <;> exact Prod.ext (by simp [up, e1, co]) (by simp [up, e1, co])
lemma up_e' (j) (x : Site L) (k : ZMod L) : up j x k + e1 L (!j) = up j (x + e1 L (!j)) k := by cases j <;> simp [up, e1]
lemma co_e' (j) (x : Site L) : co (x + e1 L (!j)) j = co x j := by cases j <;> simp [co, e1]
variable (j : Bool) (a : ZMod L)
def HP (x : Site L) : Prop := (co x j - a).val < L / 2
instance : DecidablePred (HP (L := L) j a) := fun x => by unfold HP; infer_instance
def th (x : Site L) : Site L := up j x (a + (-1 - (co x j - a)))
lemma th_th (x : Site L) : th j a (th j a x) = x := by
  unfold th; rw [up_up, co_up, show a + (-1 - (a + (-1 - (co x j - a)) - a)) = co x j by ring, up_co]
variable {a}
lemma HP_th (hL : Even L) (x : Site L) : HP j a (th j a x) ↔ ¬ HP j a x := by
  unfold HP th; rw [co_up, show a + (-1 - (co x j - a)) - a = -1 - (co x j - a) by ring, v_neg]
  have := ZMod.val_lt (co x j - a); obtain ⟨m, hm⟩ := hL; omega
lemma HP_e' (x : Site L) : HP j a (x + e1 L (!j)) ↔ HP j a x := by unfold HP; rw [co_e']
lemma th_e' (x : Site L) : th j a (x + e1 L (!j)) = th j a x + e1 L (!j) := by unfold th; rw [co_e', up_e']
lemma th_e (x : Site L) : th j a (x + e1 L j) + e1 L j = th j a x := by
  unfold th; rw [up_e, add_e, co_up, up_up]; congr 1; ring
lemma cross {x : Site L} (hL : Even L) (h4 : 4 ≤ L) (h : HP j a x) (h' : ¬ HP j a (x + e1 L j)) : th j a x = x + e1 L j := by
  have hu := ZMod.val_lt (co x j - a)
  obtain ⟨m, hm⟩ := hL
  unfold HP at h h'; rw [add_e, co_up, show co x j + 1 - a = (co x j - a) + 1 by ring, v_succ (by omega)] at h'
  unfold th; rw [add_e]; congr 1
  have : -1 - (co x j - a) = (co x j - a) + 1 := ZMod.val_injective _ (by rw [v_neg, v_succ (by omega)]; omega)
  rw [this]; ring
lemma cross' {x : Site L} (hL : Even L) (h4 : 4 ≤ L) (h : ¬ HP j a x) (h' : HP j a (x + e1 L j)) : th j a x = x + e1 L j := by
  have hu := ZMod.val_lt (co x j - a)
  obtain ⟨m, hm⟩ := hL
  unfold HP at h h'; rw [add_e, co_up, show co x j + 1 - a = (co x j - a) + 1 by ring] at h'
  have hv : (co x j - a).val = L - 1 := by
    by_contra hc; rw [v_succ (by omega)] at h'; omega
  unfold th; rw [add_e]; congr 1
  have : -1 - (co x j - a) = 0 := ZMod.val_injective _ (by rw [v_neg, hv, ZMod.val_zero]; omega)
  rw [this]; linear_combination this
variable (a)
abbrev Hf := {x : Site L // HP j a x}
def rE (hL : Even L) : Hf (L := L) j a ⊕ Hf (L := L) j a ≃ Site L where
  toFun := Sum.elim (fun h => h.1) fun h => th j a h.1
  invFun x := if h : HP j a x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨th j a x, (HP_th j hL x).mpr h⟩
  left_inv s := by
    rcases s with ⟨x, h⟩ | ⟨x, h⟩
    · simp [h]
    · have h' : ¬ HP j a (th j a x) := (HP_th j hL x).not.mpr (not_not.mpr h)
      simp [h', th_th]
  right_inv x := by
    by_cases h : HP j a x
    · simp [h]
    · simp [h, th_th]
def tcut (hL : Even L) : Cut (Site L) (Hf (L := L) j a) where
  r := rE j a hL
  n x y := ∑ i : Bool, if y.1 = x.1 + e1 L i then 1 else 0
  w x := (if th j a x.1 = x.1 + e1 L j then 1 else 0) + if th j a x.1 = x.1 - e1 L j then 1 else 0
lemma one_y {M : Type*} [AddCommMonoid M] (z : Site L) (F : Site L → M) :
    ∑ y : Hf (L := L) j a, (if y.1 = z then F y.1 else 0) = if HP j a z then F z else 0 := by
  by_cases h : HP j a z
  · rw [if_pos h, Finset.sum_eq_single ⟨z, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  · rw [if_neg h]; exact Finset.sum_eq_zero fun y _ => if_neg fun e => h (by rw [← e]; exact y.2)
/-- every edge is on one side, or joins a site to its mirror image -/
theorem tot_eq {M : Type*} [AddCommMonoid M] (hL : Even L) (h4 : 4 ≤ L) (φ : Site L → Site L → M) (hφ : ∀ x y, φ x y = φ y x) :
    ∑ e : Link L, φ e.fst e.snd = (tcut j a hL).tot φ := by
  have split : ∀ F : Site L → M, ∑ x, F x = ∑ h : Hf (L := L) j a, F h.1 + ∑ h : Hf (L := L) j a, F (th j a h.1) := fun F => by
    rw [← Equiv.sum_comp (rE j a hL) F, Fintype.sum_sum_type]; rfl
  have L0 : ∑ e : Link L, φ e.fst e.snd = ∑ i : Bool, ∑ x : Site L, φ x (x + e1 L i) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have R0 : (tcut j a hL).tot φ = ∑ i : Bool, ∑ x : Hf (L := L) j a, ∑ y : Hf (L := L) j a, (if y.1 = x.1 + e1 L i then φ x.1 y.1 + φ (th j a x.1) (th j a y.1) else 0)
      + ∑ x : Hf (L := L) j a, ((if th j a x.1 = x.1 + e1 L j then φ x.1 (th j a x.1) else 0) + if th j a x.1 = x.1 - e1 L j then φ x.1 (th j a x.1) else 0) := by
    unfold Cut.tot
    congr 1
    · symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      symm; show (∑ i : Bool, if y.1 = x.1 + e1 L i then 1 else 0) • _ = _
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [one_smul]; rfl
      · rw [zero_smul]
    · refine Finset.sum_congr rfl fun x _ => ?_
      show ((if th j a x.1 = x.1 + e1 L j then 1 else 0) + if th j a x.1 = x.1 - e1 L j then 1 else 0) • φ x.1 (th j a x.1) = _
      rw [add_smul]; split_ifs <;> simp
  have two : ∀ (g : Bool → M), ∑ i, g i = g j + g (!j) := fun g => by rw [Fintype.sum_bool]; cases j <;> simp [add_comm]
  rw [L0, R0, two, two]
  have inner' : ∀ i (x : Hf (L := L) j a), ∑ y : Hf (L := L) j a, (if y.1 = x.1 + e1 L i then φ x.1 y.1 + φ (th j a x.1) (th j a y.1) else 0) =
      if HP j a (x.1 + e1 L i) then φ x.1 (x.1 + e1 L i) + φ (th j a x.1) (th j a (x.1 + e1 L i)) else 0 := fun i x =>
    one_y j a _ fun y => φ x.1 y + φ (th j a x.1) (th j a y)
  simp only [inner']
  have e2 : ∑ x : Site L, φ x (x + e1 L !j) = ∑ x : Hf (L := L) j a, if HP j a (x.1 + e1 L !j) then φ x.1 (x.1 + e1 L !j) + φ (th j a x.1) (th j a (x.1 + e1 L !j)) else 0 := by
    rw [split, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [if_pos ((HP_e' j x.1).mpr x.2), th_e']
  have e1' : ∑ x : Site L, φ x (x + e1 L j) = ∑ x : Hf (L := L) j a, (if HP j a (x.1 + e1 L j) then φ x.1 (x.1 + e1 L j) + φ (th j a x.1) (th j a (x.1 + e1 L j)) else 0)
      + ∑ x : Hf (L := L) j a, ((if th j a x.1 = x.1 + e1 L j then φ x.1 (th j a x.1) else 0) + if th j a x.1 = x.1 - e1 L j then φ x.1 (th j a x.1) else 0) := by
    -- all sites, by the two membership questions
    have pt : ∀ x : Site L, φ x (x + e1 L j) = (if HP j a x then (if HP j a (x + e1 L j) then φ x (x + e1 L j) else 0) else 0)
        + (if HP j a x then (if th j a x = x + e1 L j then φ x (th j a x) else 0) else 0)
        + (if ¬ HP j a x ∧ ¬ HP j a (x + e1 L j) then φ x (x + e1 L j) else 0) + (if ¬ HP j a x ∧ HP j a (x + e1 L j) then φ x (x + e1 L j) else 0) := by
      intro x
      by_cases h : HP j a x <;> by_cases h' : HP j a (x + e1 L j)
      · have : th j a x ≠ x + e1 L j := fun e => by rw [← e, HP_th j hL] at h'; exact h' h
        simp [h, h', this]
      · have := cross j hL h4 h h'; simp [h, h', this]
      · simp [h, h']
      · simp [h, h']
    have sub : ∀ F : Site L → M, ∑ x : Site L, (if HP j a x then F x else 0) = ∑ x : Hf (L := L) j a, F x.1 := fun F => by
      rw [split]; have : ∑ h : Hf (L := L) j a, (if HP j a (th j a h.1) then F (th j a h.1) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => if_neg ((HP_th j hL _).not.mpr (not_not.mpr x.2))
      rw [this, add_zero]; exact Finset.sum_congr rfl fun x _ => if_pos x.2
    let R : Site L ≃ Site L := ⟨fun x => th j a (x + e1 L j), fun x => th j a x - e1 L j, fun x => by simp only [th_th, add_sub_cancel_right], fun x => by simp only [sub_add_cancel, th_th]⟩
    have Rv : ∀ x, R x = th j a (x + e1 L j) := fun x => rfl
    have c3 : ∑ x : Site L, (if ¬ HP j a x ∧ ¬ HP j a (x + e1 L j) then φ x (x + e1 L j) else 0) = ∑ x : Hf (L := L) j a, if HP j a (x.1 + e1 L j) then φ (th j a x.1) (th j a (x.1 + e1 L j)) else 0 := by
      rw [← sub fun x => if HP j a (x + e1 L j) then φ (th j a x) (th j a (x + e1 L j)) else 0, ← Equiv.sum_comp R (fun x : Site L => if ¬ HP j a x ∧ ¬ HP j a (x + e1 L j) then φ x (x + e1 L j) else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Rv, th_e, HP_th j hL, not_not]; rw [hφ (th j a (x + e1 L j))]
      by_cases h : HP j a x <;> by_cases h' : HP j a (x + e1 L j) <;> simp [h, h']
    have c4 : ∑ x : Site L, (if ¬ HP j a x ∧ HP j a (x + e1 L j) then φ x (x + e1 L j) else 0) = ∑ x : Hf (L := L) j a, if th j a x.1 = x.1 - e1 L j then φ x.1 (th j a x.1) else 0 := by
      rw [← sub fun x => if th j a x = x - e1 L j then φ x (th j a x) else 0, ← Equiv.sum_comp (Equiv.addRight (e1 L j)) (fun x : Site L => if HP j a x then (if th j a x = x - e1 L j then φ x (th j a x) else 0) else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      by_cases h : HP j a x <;> by_cases h' : HP j a (x + e1 L j)
      · have : th j a (x + e1 L j) ≠ x := fun e => by have := (HP_th j hL (x + e1 L j)).mp (by rw [e]; exact h); exact this h'
        simp [h, h', this]
      · simp [h, h']
      · have : th j a (x + e1 L j) = x := by rw [← cross' j hL h4 h h', th_th]
        simp only [h, h', this, not_false_eq_true, and_self, if_true]; exact hφ _ _
      · simp [h, h']
    rw [Finset.sum_congr rfl fun x _ => pt x]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, c3, c4, sub fun x => if HP j a (x + e1 L j) then φ x (x + e1 L j) else 0,
      sub fun x => if th j a x = x + e1 L j then φ x (th j a x) else 0]
    have : ∀ x : Hf (L := L) j a, (if HP j a (x.1 + e1 L j) then φ x.1 (x.1 + e1 L j) + φ (th j a x.1) (th j a (x.1 + e1 L j)) else 0)
        = (if HP j a (x.1 + e1 L j) then φ x.1 (x.1 + e1 L j) else 0) + if HP j a (x.1 + e1 L j) then φ (th j a x.1) (th j a (x.1 + e1 L j)) else 0 := fun x => by split_ifs <;> simp
    simp only [this, Finset.sum_add_distrib]; abel
  rw [e1', e2]; abel
/-- every edge is cut by some seam -/
lemma cut_edge (hL : Even L) (h4 : 4 ≤ L) (x : Site L) : ∃ (a : ZMod L) (h : Hf (L := L) j a), (tcut j a hL).l h = x ∧ (tcut j a hL).m h = x + e1 L j ∧ 1 ≤ (tcut j a hL).w h := by
  set u : ZMod L := ((L / 2 - 1 : ℕ) : ZMod L)
  have hu : u.val = L / 2 - 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h1 : co x j - (co x j - u) = u := by ring
  have hx : HP j (co x j - u) x := by unfold HP; rw [h1, hu]; omega
  have hx' : ¬ HP j (co x j - u) (x + e1 L j) := by
    unfold HP; rw [add_e, co_up, show co x j + 1 - (co x j - u) = u + 1 by ring, v_succ (by omega), hu]; omega
  have hc := cross j hL h4 hx hx'
  refine ⟨co x j - u, ⟨x, hx⟩, rfl, hc, ?_⟩
  show 1 ≤ (if th j (co x j - u) x = x + e1 L j then 1 else 0) + _
  rw [if_pos hc]; omega
end Tor

/-! ## the torus Hamiltonian -/
section Ham
variable {L : ℕ} [NeZero L]
lemma s1_S (x : Site L) : s1 L x = S1 x := by
  unfold s1 S1 bS; rw [emb_star']; ext s s'
  rw [Matrix.smul_apply, Matrix.add_apply, emb_ap, emb_ap, emb_ap]
  by_cases hy : ∀ y, y ≠ x → s y = s' y
  · simp only [if_pos hy]; cases h1 : s x <;> cases h2 : s' x <;> simp [σ1, conjTranspose_apply]
  · simp only [if_neg hy]; simp
lemma s2_S (x : Site L) : s2 L x = S2 x := by
  unfold s2 S2 bS; rw [emb_star']; ext s s'
  rw [Matrix.smul_apply, Matrix.sub_apply, emb_ap, emb_ap, emb_ap]
  by_cases hy : ∀ y, y ≠ x → s y = s' y
  · simp only [if_pos hy]; cases h1 : s x <;> cases h2 : s' x <;> simp [σ2, conjTranspose_apply]
  · simp only [if_neg hy]; simp
lemma bS_S (x : Site L) : bS L x = S1 x - Complex.I • S2 x := by
  rw [← s1_S, ← s2_S]; unfold s1 s2; rw [smul_smul, smul_add, smul_sub, show Complex.I * (Complex.I / 2) = -(1/2) by rw [← mul_div_assoc, Complex.I_mul_I]; ring]
  module
lemma bSs_S (x : Site L) : (bS L x)ᴴ = S1 x + Complex.I • S2 x := by
  rw [bS_S, conjTranspose_sub, conjTranspose_smul, show (S1 x)ᴴ = S1 x from S1h x, show (S2 x)ᴴ = S2 x from S2h x]
  simp
lemma pair_S (x y : Site L) (h : x ≠ y) : (bS L x)ᴴ * bS L y + (bS L y)ᴴ * bS L x = (2:ℂ) • (S1 x * S1 y + S2 x * S2 y) := by
  have c1 : S1 y * S2 x = S2 x * S1 y := emb_cm h.symm _ _
  have c2 : S1 x * S2 y = S2 y * S1 x := emb_cm h _ _
  rw [bSs_S, bSs_S, bS_S, bS_S]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, smul_add]
  rw [S1c y x, S2c y x, c1, c2]
  module
lemma HX_S (hL : 4 ≤ L) : HX L = ∑ e : Link L, (-(S1 e.fst * S1 e.snd) - S2 e.fst * S2 e.snd) := by
  unfold HX Exch; rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : e.fst ≠ e.snd := by
    intro h; have h0 : e1 L e.2 = 0 := by simpa [Link.fst, Link.snd] using h
    haveI : Fact (1 < L) := ⟨by omega⟩
    cases h2 : e.2 <;> rw [h2] at h0 <;> simp [e1] at h0
  rw [pair_S _ _ hne, smul_smul]; norm_num; abel
/-- summation by parts on the torus -/
lemma lapl_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Site L → ℝ) (G : Site L → M) :
    ∑ x, lapl f x • G x = ∑ e : Link L, (f e.fst - f e.snd) • (G e.fst - G e.snd) := by
  have R : ∑ e : Link L, (f e.fst - f e.snd) • (G e.fst - G e.snd) = ∑ j : Bool, ∑ x : Site L, (f x - f (x + e1 L j)) • (G x - G (x + e1 L j)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have Lh : ∑ x, lapl f x • G x = ∑ j : Bool, ∑ x : Site L, ((f x - f (x + e1 L j)) + (f x - f (x - e1 L j))) • G x := by
    unfold lapl; simp only [Finset.sum_smul]; rw [Finset.sum_comm]
  rw [R, Lh]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ x : Site L, (f x - f (x - e1 L j)) • G x = ∑ x : Site L, (f (x + e1 L j) - f x) • G (x + e1 L j) := by
    rw [← Equiv.sum_comp (Equiv.addRight (e1 L j)) (fun x : Site L => (f x - f (x - e1 L j)) • G x)]; simp
  simp only [add_smul, Finset.sum_add_distrib]; rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  module
/-- `H(f)` of the text -/
def HH (f : Site L → ℝ) : SOp L := HX L - ∑ x, (lapl f x : ℂ) • s1 L x + ((1/2 * ∑ x, lapl f x * f x : ℝ) : ℂ) • 1
lemma HH_eq (hL : 4 ≤ L) (f : Site L → ℝ) : HH f = ∑ e : Link L, hh f e.fst e.snd := by
  unfold HH hh; rw [HX_S hL]
  have h1 : ∑ x, (lapl f x : ℂ) • s1 L x = ∑ e : Link L, ((f e.fst - f e.snd : ℝ) : ℂ) • (S1 e.fst - S1 e.snd) := by
    have := lapl_sum f (fun x => s1 L x)
    simp only [s1_S, ← Complex.coe_smul] at this ⊢; exact this
  have h2 : ∑ x, lapl f x * f x = ∑ e : Link L, (f e.fst - f e.snd)^2 := by
    have := lapl_sum f f; simp only [smul_eq_mul] at this; rw [this]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1, h2, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
lemma HH_cut (hE : Even L) (hL : 4 ≤ L) (j a) (f : Site L → ℝ) : HH f = (tcut j a hE).HF f := by
  rw [HH_eq hL]; exact tot_eq j a hE hL _ (hh_symm f)
lemma HH_const (c : ℝ) : HH (L := L) (fun _ => c) = HX L := by
  have : ∀ x : Site L, lapl (fun _ => c) x = 0 := fun x => by simp [lapl]
  unfold HH; simp [this]
lemma HX_h : Herm (HX L) := by
  unfold HX Exch Herm
  rw [conjTranspose_neg, conjTranspose_smul, conjTranspose_sum]; congr 2
  · simp
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
lemma HH_h (f : Site L → ℝ) : Herm (HH f) := by
  refine ((HX_h).sub (Herm.sum _ fun x => Herm.rsmul ?_ _)).add (herm_one.rsmul _)
  rw [s1_S]; exact S1h x
/-- number of edges on which `f` is not constant -/
def une (f : Site L → ℝ) : ℕ := ∑ e : Link L, if f e.fst ≠ f e.snd then 1 else 0
lemma const_of (f : Site L → ℝ) (h : ∀ e : Link L, f e.fst = f e.snd) : f = fun _ => f 0 := by
  have g1 : ∀ (k : ℕ) (x : Site L), f (x + (k : ZMod L) • ((1:ZMod L), (0:ZMod L))) = f x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => 
      intro x; have := h (x + (k : ZMod L) • ((1:ZMod L), (0:ZMod L)), false)
      rw [← ih x]; simp only [Link.fst, Link.snd, e1, Bool.false_eq_true, if_false] at this
      rw [this]; congr 1; ext <;> simp [add_assoc]
  have g2 : ∀ (k : ℕ) (x : Site L), f (x + (k : ZMod L) • ((0:ZMod L), (1:ZMod L))) = f x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => 
      intro x; have := h (x + (k : ZMod L) • ((0:ZMod L), (1:ZMod L)), true)
      rw [← ih x]; simp only [Link.fst, Link.snd, e1, if_true] at this
      rw [this]; congr 1; ext <;> simp [add_assoc]
  funext x
  have h1 := g1 x.1.val 0; have h2 := g2 x.2.val (0 + (x.1.val : ZMod L) • ((1:ZMod L), (0:ZMod L)))
  rw [← h1, ← h2]; congr 1; ext <;> simp

/-- (I15) for the torus -/
theorem step (hE : Even L) (hL : 4 ≤ L) (j a) (f : Site L → ℝ) : (gs (HH ((tcut j a hE).fl f)) + gs (HH ((tcut j a hE).fm f))) / 2 ≤ gs (HH f) := by
  obtain ⟨ψ, h1, h2⟩ := gs_att (HH_h f)
  obtain ⟨φ, χ, a1, a2, a3, -⟩ := (tcut j a hE).refl ψ h1
  have := a3 f; rw [← HH_cut hE hL, ← HH_cut hE hL, ← HH_cut hE hL, h2] at this
  have b1 := gs_le (HH ((tcut j a hE).fl f)) φ a1
  have b2 := gs_le (HH ((tcut j a hE).fm f)) χ a2
  linarith
lemma une_cut (hE : Even L) (hL : 4 ≤ L) (j a) (f : Site L → ℝ) :
    une ((tcut j a hE).fl f) + une ((tcut j a hE).fm f) + 2 * ∑ h, (tcut j a hE).w h * (if f ((tcut j a hE).l h) ≠ f ((tcut j a hE).m h) then 1 else 0) = 2 * une f := by
  unfold une
  rw [tot_eq j a hE hL (fun x y => if f x ≠ f y then 1 else 0) (fun x y => by simp only [ne_comm]),
    tot_eq j a hE hL (fun x y => if (tcut j a hE).fl f x ≠ (tcut j a hE).fl f y then 1 else 0) (fun x y => by simp only [ne_comm]),
    tot_eq j a hE hL (fun x y => if (tcut j a hE).fm f x ≠ (tcut j a hE).fm f y then 1 else 0) (fun x y => by simp only [ne_comm])]
  unfold Cut.tot
  simp only [Cut.fl_l, Cut.fl_m, Cut.fm_l, Cut.fm_m, ne_eq, not_true_eq_false, if_false, smul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_zero]
  have ar : ∀ A B C D : ℕ, A + B = 2 * C → A + B + 2 * D = 2 * (C + D) := by intros; omega
  apply ar; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
/-- `𝓔(f) ≥ E_X` -/
theorem gauss_dom (hE : Even L) (hL : 4 ≤ L) (f : Site L → ℝ) : EX L ≤ gs (HH f) := by
  classical
  let F := Site L → Set.range f
  let E : F → ℝ := fun g => gs (HH fun x => (g x : ℝ))
  let f0 : F := fun x => ⟨f x, x, rfl⟩
  haveI : Finite F := Pi.finite
  haveI : Fintype F := Fintype.ofFinite F
  obtain ⟨g1, -, hg1⟩ := Finset.exists_min_image (Finset.univ : Finset F) E ⟨f0, Finset.mem_univ _⟩
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun g : F => E g = E g1) (fun g => une fun x => (g x : ℝ)) ⟨g1, by simp⟩
  have hEg : E g = E g1 := (Finset.mem_filter.mp hg).2
  have hc : ∀ e : Link L, (g e.fst : ℝ) = g e.snd := by
    by_contra hcon; push_neg at hcon; obtain ⟨⟨x, j⟩, hne⟩ := hcon
    obtain ⟨a, h, h1, h2, h3⟩ := cut_edge j hE hL x
    set q := tcut j a hE with hq
    let gl : F := fun z => Sum.elim (fun h => g (q.l h)) (fun h => g (q.l h)) (q.r.symm z)
    let gm : F := fun z => Sum.elim (fun h => g (q.m h)) (fun h => g (q.m h)) (q.r.symm z)
    have el : (fun x => (gl x : ℝ)) = q.fl fun x => (g x : ℝ) := by funext z; simp only [gl, Cut.fl]; rcases q.r.symm z with _ | _ <;> rfl
    have em : (fun x => (gm x : ℝ)) = q.fm fun x => (g x : ℝ) := by funext z; simp only [gm, Cut.fm]; rcases q.r.symm z with _ | _ <;> rfl
    have st := step hE hL j a fun x => (g x : ℝ)
    rw [← el, ← em] at st
    have m1 : E g1 ≤ E gl := hg1 gl (Finset.mem_univ _)
    have m2 : E g1 ≤ E gm := hg1 gm (Finset.mem_univ _)
    have st' : (E gl + E gm) / 2 ≤ E g := st
    have n1 := hmin gl (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith)
    have n2 := hmin gm (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith)
    have cn := une_cut hE hL j a fun x => (g x : ℝ)
    rw [← hq, ← el, ← em] at cn
    have pos : 1 ≤ ∑ h, q.w h * (if (g (q.l h) : ℝ) ≠ g (q.m h) then 1 else 0) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun h => q.w h * (if (g (q.l h) : ℝ) ≠ g (q.m h) then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h))
      show 1 ≤ q.w h * _
      rw [h1, h2, if_pos (show (g x : ℝ) ≠ g (x + e1 L j) from hne), mul_one]; exact h3
    omega
  have hE0 : E g = EX L := by
    show gs (HH fun x => (g x : ℝ)) = _
    rw [const_of (fun x => (g x : ℝ)) hc, HH_const]; rfl
  have : E g1 ≤ E f0 := hg1 f0 (Finset.mem_univ _)
  rw [← hE0, hEg]; exact this

lemma ev_one {n : Type*} [Fintype n] [DecidableEq n] (v : Vec n) : ev v 1 = ((‖v‖^2 : ℝ) : ℂ) := by
  unfold ev; rw [act_one, inner_self_eq_norm_sq_to_K]; push_cast; rfl
theorem field1 (hE : Even L) (hL : 4 ≤ L) (g f : Site L → ℝ) (h : ∀ x, lapl f x = g x) (v : Vec (Spin L)) :
    (EX L - (1/2) * ∑ x, g x * f x) * ‖v‖^2 ≤ (ev v (HX L - ∑ x, (g x : ℂ) • s1 L x)).re := by
  have h1 := form_ge_gs (HH f) v
  have h2 := mul_le_mul_of_nonneg_right (gauss_dom hE hL f) (sq_nonneg ‖v‖)
  unfold HH at h1; simp only [h] at h1
  rw [ev_add, ev_smul, ev_one, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
  have h3 : gs (HX L - ∑ x, (g x : ℂ) • s1 L x + ((1/2 * ∑ x, g x * f x : ℝ) : ℂ) • 1) = gs (HH f) := by unfold HH; simp only [h]
  rw [h3] at h1; nlinarith

/-! ## half filling -/
lemma HX_nS : HX L * nS L = nS L * HX L := by
  rw [nS_diag]; ext s s'
  rw [mul_diagonal, diagonal_mul]
  by_cases h : HX L s s' = 0
  · simp [h]
  have : occ s = occ s' := by
    by_contra hne; apply h
    unfold HX Exch; rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_zero, smul_zero, neg_zero]
    intro e _
    have oc : ∀ (s : Spin L) x, s x = true → occ s = occ (Function.update s x false) + 1 := by
      intro s x hx; unfold occ
      have : Finset.univ.filter (fun y => s y = true) = insert x (Finset.univ.filter fun y => Function.update s x false y = true) := by
        ext y; by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hy, Function.update_of_ne]
      rw [this, Finset.card_insert_of_notMem (by simp)]
    have key : ∀ x y : Site L, ((bS L x)ᴴ * bS L y) s s' = 0 := by
      intro x y; rw [mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
      by_contra hn
      have n1 := left_ne_zero_of_mul hn; have n2 := right_ne_zero_of_mul hn
      rw [conjTranspose_apply, star_ne_zero] at n1
      obtain ⟨a1, a2⟩ := emb_ne n1; obtain ⟨b1, b2⟩ := emb_ne n2
      have a3 : t x = false ∧ s x = true := by by_contra hh; rw [if_neg hh] at a1; exact a1 rfl
      have b3 : t y = false ∧ s' y = true := by by_contra hh; rw [if_neg hh] at b1; exact b1 rfl
      have t1 : t = Function.update s x false := by
        funext z; by_cases hz : z = x
        · subst hz; rw [Function.update_self]; exact a3.1
        · rw [Function.update_of_ne hz]; exact a2 z hz
      have t2 : t = Function.update s' y false := by
        funext z; by_cases hz : z = y
        · subst hz; rw [Function.update_self]; exact b3.1
        · rw [Function.update_of_ne hz]; exact b2 z hz
      exact hne (by rw [oc s x a3.2, oc s' y b3.2, ← t1, ← t2])
    rw [Matrix.add_apply, key, key, add_zero]
  rw [this, mul_comm]
lemma eig_of {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : Herm H) {v : Vec n} (h1 : ‖v‖ = 1) (h2 : (ev v H).re ≤ gs H) : act H v = (gs H : ℂ) • v := by
  have hs := act_sym (hH.sub (herm_one.rsmul (gs H)))
  have fm : ∀ x, (inner ℂ (toEuclideanLin (H - (gs H : ℂ) • 1) x) x : ℂ).re = (ev x H).re - gs H * ‖x‖^2 := fun x => by
    rw [hs x x]; show (ev x (H - (gs H : ℂ) • 1)).re = _
    rw [Cut.ev_sub', ev_smul, ev_one, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have := eq_zero_of_form_zero _ hs (fun x => by rw [fm]; linarith [form_ge_gs H x]) v (by
    rw [fm, h1]; have := gs_le H v h1; linarith)
  have h3 : act (H - (gs H : ℂ) • 1) v = 0 := this
  rw [act_sub, act_smul, act_one] at h3; exact sub_eq_zero.mp h3
theorem half (hE : Even L) (hL : 4 ≤ L) : ∃ v : Vec (Spin L), ‖v‖ = 1 ∧ act (HX L) v = (EX L : ℂ) • v ∧ ∀ s, v s ≠ 0 → 2 * occ s = L^2 := by
  have cf : CF ({HX L, nS L} : Set (SOp L)) := by
    have hn : Herm (nS L) := by rw [nS_diag]; exact herm_diag _
    constructor
    · rintro A (rfl | rfl) B (rfl | rfl)
      · rfl
      · exact HX_nS
      · exact HX_nS.symm
      · rfl
    · rintro A (rfl | rfl)
      · exact Or.inl HX_h
      · exact Or.inr hn
  let W : Submodule ℂ (Vec (Spin L)) := LinearMap.ker (toEuclideanLin (HX L) - (EX L : ℂ) • LinearMap.id)
  have mW : ∀ v, v ∈ W ↔ act (HX L) v = (EX L : ℂ) • v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have hW : W ≠ ⊥ := by
    obtain ⟨v, h1, h2⟩ := gs_att (HX_h (L := L))
    intro h; have : v ∈ W := (mW v).mpr (eig_of HX_h h1 h2.le)
    rw [h, Submodule.mem_bot] at this; rw [this, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨ψ, hψW, hψ1, hJ⟩ := joint_eig cf _ W le_rfl hW (by
    rintro A (rfl | rfl) v hv
    · rw [mW] at hv ⊢; rw [hv, act_vsmul, hv]
    · rw [mW] at hv ⊢; rw [← act_mul, HX_nS, act_mul, hv, act_vsmul])
  obtain ⟨z, hz⟩ := hJ (nS L) (Or.inr rfl)
  have hocc : ∀ s, ψ s ≠ 0 → ((occ s : ℝ) : ℂ) = z := by
    intro s hs; have := congrArg (fun w : Vec (Spin L) => w s) hz
    simp only [nS_diag, act_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, PiLp.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hs this
  set q := tcut (L := L) false 0 hE
  obtain ⟨φ, χ, a1, a2, a3, a4⟩ := q.refl ψ hψ1
  have hE0 : (ev ψ (HX L)).re = EX L := by
    unfold ev; rw [(mW ψ).mp hψW, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]; simp
  have hφ : (ev φ (HX L)).re ≤ gs (HX L) := by
    have h := a3 fun _ => (0:ℝ)
    have f1 : q.fl (fun _ => (0:ℝ)) = fun _ => 0 := by funext z; simp only [Cut.fl]; rcases q.r.symm z with _ | _ <;> rfl
    have f2 : q.fm (fun _ => (0:ℝ)) = fun _ => 0 := by funext z; simp only [Cut.fm]; rcases q.r.symm z with _ | _ <;> rfl
    rw [f1, f2, ← HH_cut hE hL, HH_const, hE0] at h
    have := gs_le (HX L) χ a2; unfold EX at h; linarith
  refine ⟨φ, a1, eig_of HX_h a1 hφ, ?_⟩
  -- the count on one half
  let k : (Hf (L := L) false 0 → Bool) → ℕ := fun s => ∑ h, if s h then 1 else 0
  have occ_gl : ∀ s t, occ (q.gl (s, t)) + k t = k s + Fintype.card (Hf (L := L) false 0) := by
    intro s t
    have : occ (q.gl (s, t)) = ∑ z, if q.gl (s, t) z = true then 1 else 0 := by unfold occ; rw [Finset.card_filter]
    rw [this, ← Equiv.sum_comp q.r (fun z => if q.gl (s, t) z = true then 1 else 0), Fintype.sum_sum_type]
    have e1 : ∀ h, q.gl (s, t) (q.r (Sum.inl h)) = s h := fun h => q.gl_l _ h
    have e2 : ∀ h, q.gl (s, t) (q.r (Sum.inr h)) = !t h := fun h => q.gl_m _ h
    simp only [e1, e2, k]
    rw [add_assoc, ← Finset.sum_add_distrib, Fintype.card_eq_sum_ones]; congr 1
    exact Finset.sum_congr rfl fun h _ => by cases t h <;> simp
  have cm := a4 (diagonal fun s => (k s : ℂ)) (by
    ext s s'; rw [mul_diagonal, diagonal_mul]
    by_cases h : (q.mt ψ * (q.mt ψ)ᴴ) s s' = 0
    · simp [h]
    rw [mul_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have n1 := left_ne_zero_of_mul ht; have n2 := right_ne_zero_of_mul ht
    rw [conjTranspose_apply, star_ne_zero] at n2
    have o1 := hocc _ n1; have o2 := hocc _ n2
    have o3 : occ (q.gl (s, t)) = occ (q.gl (s', t)) := by have := o1.trans o2.symm; exact_mod_cast this
    have := occ_gl s t; have := occ_gl s' t
    rw [show k s = k s' by omega, mul_comm])
  have card : 2 * Fintype.card (Hf (L := L) false 0) = L^2 := by
    have := Fintype.card_congr q.r; rw [Fintype.card_sum, Fintype.card_prod, ZMod.card] at this; rw [two_mul, this]; ring
  intro s hs
  obtain ⟨⟨u, v⟩, rfl⟩ := q.glE.surjective s
  have h0 : q.mt φ u v ≠ 0 := hs
  have := congrFun (congrFun cm u) v
  rw [mul_diagonal, diagonal_mul, mul_comm] at this
  have h1 : (k v : ℂ) = k u := mul_right_cancel₀ h0 this
  have h2 : k v = k u := by exact_mod_cast h1
  have := occ_gl u v
  show 2 * occ (q.gl (u, v)) = _
  omega

/-! ## rotation about axis 3 -/
theorem I_6_proof : I_6 := by
  intro L nz hE hL
  refine ⟨half hE hL, fun g f hg hf v => ⟨field1 hE hL g f hf v, ?_⟩⟩
  -- `D = i^{occ}` turns `S¹` into `±S²`
  let D : SOp L := diagonal fun s => Complex.I ^ occ s
  have hD : Dᴴ * D = 1 := by
    rw [show Dᴴ = diagonal fun s => star (Complex.I ^ occ s) from diagonal_conjTranspose _, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext s
    rw [star_pow, ← mul_pow]; simp
  have dn : ∀ w : Vec (Spin L), ‖act D w‖^2 = ‖w‖^2 := fun w => by
    have : (inner ℂ (act D w) (act D w) : ℂ) = inner ℂ w w := by rw [inner_act_left, ← act_mul, hD, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this; exact_mod_cast this
  have ent : ∀ (M : SOp L) s s', (Dᴴ * M * D) s s' = star (Complex.I ^ occ s) * M s s' * Complex.I ^ occ s' := fun M s s' => by
    rw [show Dᴴ = diagonal fun s => star (Complex.I ^ occ s) from diagonal_conjTranspose _, mul_diagonal, diagonal_mul]
  have e1 : Dᴴ * HX L * D = HX L := by
    have : HX L * D = D * HX L := by
      have h := HX_nS (L := L); rw [nS_diag] at h
      ext s s'; have h' := congrFun (congrFun h s) s'
      rw [mul_diagonal, diagonal_mul] at h' ⊢
      by_cases h0 : HX L s s' = 0
      · simp [h0]
      rw [mul_comm] at h'; have : occ s' = occ s := by have := mul_right_cancel₀ h0 h'; exact_mod_cast this
      rw [this, mul_comm]
    rw [mul_assoc, this, ← mul_assoc, hD, one_mul]
  have oc : ∀ (s s' : Spin L) x, s' x = true → s x = false → (∀ y, y ≠ x → s y = s' y) → occ s' = occ s + 1 := by
    intro s s' x hx h0 hy; unfold occ
    have : Finset.univ.filter (fun y => s' y = true) = insert x (Finset.univ.filter fun y => s y = true) := by
      ext y; by_cases hh : y = x
      · subst hh; simp [hx]
      · simp [hh, hy y hh]
    rw [this, Finset.card_insert_of_notMem (by simp [h0])]
  have e2 : ∀ x, Dᴴ * s1 L x * D = s2 L x := by
    intro x; rw [s1_S, s2_S]; ext s s'; rw [ent]; unfold S1 S2; rw [emb_ap, emb_ap]
    split_ifs with h
    · cases h1 : s x <;> cases h2 : s' x
      · simp [σ1, σ2]
      · rw [oc s s' x h2 h1 h, pow_succ]
        have : star (Complex.I ^ occ s) * Complex.I ^ occ s = 1 := by rw [star_pow, ← mul_pow]; simp
        simp only [σ1, σ2, Bool.false_eq_true, if_false, if_true]
        linear_combination (Complex.I / 2) * this
      · rw [oc s' s x h1 h2 fun y hy => (h y hy).symm, pow_succ]
        have : star (Complex.I ^ occ s') * Complex.I ^ occ s' = 1 := by rw [star_pow, ← mul_pow]; simp
        have hI : star Complex.I = -Complex.I := Complex.conj_I
        simp only [σ1, σ2, Bool.true_eq_false, if_false, star_mul', hI, Bool.false_eq_true]
        linear_combination (-Complex.I / 2) * this
      · simp [σ1, σ2]
    · simp
  have h := field1 hE hL g f hf (act D v)
  rw [dn] at h
  have e3 : ev (act D v) (HX L - ∑ x, (g x : ℂ) • s1 L x) = ev v (HX L - ∑ x, (g x : ℂ) • s2 L x) := by
    unfold ev; rw [inner_act_left, ← act_mul, ← act_mul]; congr 2
    rw [mul_sub, sub_mul, e1, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [mul_smul_comm, smul_mul_assoc, e2]
  rw [e3] at h; exact h
end Ham
#print axioms I_6_proof
end FH.HX
