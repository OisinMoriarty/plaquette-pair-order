/-
FH.HX_A1e: the operators of Lemma A.1 (`h^raw`, `W_e`, `D_x`) as expressions in the modes.
-/
import FH.HX_A1b

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR
namespace OE
/-- `-(c†_a c_b + c†_b c_a)` -/
def hp (a b : ℕ) : OE := sm (-1) (ad (ml (cr a) (an b)) (ml (cr b) (an a)))
def dn (a b : ℕ) : OE := ml (ml (cr a) (an a)) (ml (cr b) (an b))
def ad4 (a b c d : OE) : OE := ad (ad a b) (ad c d)
/-- `h^raw` on the plaquette whose first mode is `o` -/
def hO (o : ℕ) : OE := ad (ad (ad4 (hp o (o+2)) (hp (o+2) (o+4)) (hp (o+4) (o+6)) (hp (o+6) o)) (ad4 (hp (o+1) (o+3)) (hp (o+3) (o+5)) (hp (o+5) (o+7)) (hp (o+7) (o+1))))
  (sm 2 (ad4 (dn o (o+1)) (dn (o+2) (o+3)) (dn (o+4) (o+5)) (dn (o+6) (o+7))))
/-- `∑_i c_i` and `c_0 - c_2`, `c_1 - c_3` on the modes `o, o+2, o+4, o+6` -/
def sa (o : ℕ) : OE := ad4 (an o) (an (o+2)) (an (o+4)) (an (o+6))
def sc (o : ℕ) : OE := ad4 (cr o) (cr (o+2)) (cr (o+4)) (cr (o+6))
def da (o : ℕ) : OE := ad (an o) (sm (-1) (an (o+4)))
def dc (o : ℕ) : OE := ad (cr o) (sm (-1) (cr (o+4)))
/-- `4 W` at `r = 0` -/
def W0 : OE := sm (-1) (ad4 (ml (sc 0) (sa 8)) (ml (sc 8) (sa 0)) (ml (sc 1) (sa 9)) (ml (sc 9) (sa 1)))
/-- derivative of `W` in `r/√8` -/
def W1 : OE := ad (ad4 (ml (dc 0) (da 8)) (ml (dc 8) (da 0)) (ml (dc 1) (da 9)) (ml (dc 9) (da 1)))
  (ad4 (ml (dc 2) (da 10)) (ml (dc 10) (da 2)) (ml (dc 3) (da 11)) (ml (dc 11) (da 3)))
def H2 : OE := ad (hO 0) (hO 8)
/-- `D_x` -/
def dp (a b : ℕ) : OE := ad (ml (an a) (an (b+1))) (sm (-1) (ml (an (a+1)) (an b)))
def Dp : OE := ad4 (dp 0 2) (sm (-1) (dp 2 4)) (dp 4 6) (sm (-1) (dp 6 0))
section
variable {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) (dc : ℕ → S × LMode)
lemma den_an (k) : (an k).den o dc = cOp o (dc k).1 (dc k).2 := Eq.trans (Eq.refl _) (Eq.refl _)
lemma den_cr (k) : (cr k).den o dc = (cOp o (dc k).1 (dc k).2)ᴴ := Eq.trans (Eq.refl _) (Eq.refl _)
lemma den_ad (a b) : (ad a b).den o dc = a.den o dc + b.den o dc := Eq.trans (Eq.refl _) (Eq.refl _)
lemma den_ml (a b) : (ml a b).den o dc = a.den o dc * b.den o dc := Eq.trans (Eq.refl _) (Eq.refl _)
lemma den_sm (z a) : (sm z a).den o dc = (z:ℂ) • a.den o dc := Eq.trans (Eq.refl _) (Eq.refl _)
end
end OE
open OE
lemma s4 {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
lemma ok_hO : (hO 0).ok 8 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ok_H2 : H2.ok 16 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ok_W0 : W0.ok 16 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ok_W1 : W1.ok 16 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma ok_Dp : Dp.ok 8 := by
  repeat' apply And.intro
  all_goals (show (_:ℕ) < _; decide)
lemma D1 : dc1 0 = ((),(0,true)) ∧ dc1 1 = ((),(0,false)) ∧ dc1 2 = ((),(1,true)) ∧ dc1 3 = ((),(1,false)) ∧ dc1 4 = ((),(2,true)) ∧ dc1 5 = ((),(2,false)) ∧ dc1 6 = ((),(3,true)) ∧ dc1 7 = ((),(3,false)) := by decide
lemma D2 : (dc2 0 = (false,(0,true)) ∧ dc2 1 = (false,(0,false)) ∧ dc2 2 = (false,(1,true)) ∧ dc2 3 = (false,(1,false)) ∧ dc2 4 = (false,(2,true)) ∧ dc2 5 = (false,(2,false)) ∧ dc2 6 = (false,(3,true)) ∧ dc2 7 = (false,(3,false))) ∧
  dc2 8 = (true,(0,true)) ∧ dc2 9 = (true,(0,false)) ∧ dc2 10 = (true,(1,true)) ∧ dc2 11 = (true,(1,false)) ∧ dc2 12 = (true,(2,true)) ∧ dc2 13 = (true,(2,false)) ∧ dc2 14 = (true,(3,true)) ∧ dc2 15 = (true,(3,false)) := by decide
lemma z4 : ((0:ZMod 4)+1 = 1 ∧ (1:ZMod 4)+1 = 2 ∧ (2:ZMod 4)+1 = 3 ∧ (3:ZMod 4)+1 = 0) := by decide
/-- `h^raw` as an expression, for any order -/
lemma hO_gen {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) (dc : ℕ → S × LMode) (q : ℕ) (x : S)
    (h : dc (q+0) = (x,(0,true)) ∧ dc (q+1) = (x,(0,false)) ∧ dc (q+2) = (x,(1,true)) ∧ dc (q+3) = (x,(1,false)) ∧ dc (q+4) = (x,(2,true)) ∧ dc (q+5) = (x,(2,false)) ∧ dc (q+6) = (x,(3,true)) ∧ dc (q+7) = (x,(3,false))) :
    (hO q).den o dc = hRaw o x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  rw [add_zero] at h0
  unfold hRaw hO ad4 hp dn
  simp only [den_an, den_cr, den_ad, den_ml, den_sm, h0, h1, h2, h3, h4, h5, h6, h7, s4, z4, Fintype.sum_bool, conjTranspose_mul, conjTranspose_conjTranspose]
  push_cast
  module
lemma den_hO : (hO 0).den o1 dc1 = hRaw o1 () := hO_gen _ _ _ _ (by decide)
lemma den_H2 : H2.den Local.o2 dc2 = hRaw Local.o2 false + hRaw Local.o2 true := by
  unfold H2; rw [den_ad, hO_gen _ _ 0 false (by decide), hO_gen _ _ 8 true (by decide)]
lemma den_Dp : Dp.den o1 dc1 = Dop o1 () := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := D1
  unfold Dop Dp ad4 dp
  simp only [den_an, den_ad, den_ml, den_sm, h0, h1, h2, h3, h4, h5, h6, h7, s4, z4]
  rw [show sgn (0:ZMod 4).val = 1 by simp [sgn], show sgn (1:ZMod 4).val = -1 by simp [sgn, show (1:ZMod 4).val = 1 by decide], show sgn (2:ZMod 4).val = 1 by simp [sgn, show (2:ZMod 4).val = 2 by decide], show sgn (3:ZMod 4).val = -1 by rw [show (3:ZMod 4).val = 3 by decide]; norm_num [sgn]]
  push_cast
  module
lemma T4 {n : Type} [Fintype n] [DecidableEq n] (r : ℝ) (X Y : ZMod 4 → Matrix n n ℂ) : ∑ i, ∑ j, (Tm r i j : ℂ) • (X i * Y j) =
    (1/4:ℂ) • ((X 0 + X 1 + X 2 + X 3) * (Y 0 + Y 1 + Y 2 + Y 3)) - ((r / Real.sqrt 8 : ℝ):ℂ) • ((X 0 - X 2) * (Y 0 - Y 2) + (X 1 - X 3) * (Y 1 - Y 3)) := by
  have e : ∀ i j : ZMod 4, (Tm r i j : ℂ) = 1/4 + ((r / Real.sqrt 8 : ℝ):ℂ) * ((if j = i + 2 then 1 else 0) - (if j = i then 1 else 0)) := fun i j => by unfold Tm; push_cast; split_ifs <;> simp
  simp only [e, s4]
  generalize ((r / Real.sqrt 8 : ℝ):ℂ) = l
  simp only [show (0:ZMod 4)+2 = 2 by decide, show (1:ZMod 4)+2 = 3 by decide, show (2:ZMod 4)+2 = 0 by decide, show (3:ZMod 4)+2 = 1 by decide,
    show ((0:ZMod 4) = 1) = False by decide, show ((0:ZMod 4) = 2) = False by decide, show ((0:ZMod 4) = 3) = False by decide,
    show ((1:ZMod 4) = 0) = False by decide, show ((1:ZMod 4) = 2) = False by decide, show ((1:ZMod 4) = 3) = False by decide,
    show ((2:ZMod 4) = 0) = False by decide, show ((2:ZMod 4) = 1) = False by decide, show ((2:ZMod 4) = 3) = False by decide,
    show ((3:ZMod 4) = 0) = False by decide, show ((3:ZMod 4) = 1) = False by decide, show ((3:ZMod 4) = 2) = False by decide, if_true, if_false,
    mul_add, add_mul, mul_sub, sub_mul]
  module
lemma Wop_e (r : ℝ) : Wop Local.o2 r false true = -(∑ σ : Bool, ((∑ i, ∑ j, (Tm r i j : ℂ) • ((cOp Local.o2 false (i,σ))ᴴ * cOp Local.o2 true (j,σ))) + ∑ i, ∑ j, (Tm r i j : ℂ) • ((cOp Local.o2 true (i,σ))ᴴ * cOp Local.o2 false (j,σ)))) := by
  have sy : ∀ i j : ZMod 4, Tm r i j = Tm r j i := fun i j => by
    unfold Tm; rw [if_congr ((by decide : ∀ i j : ZMod 4, (j = i + 2) ↔ (i = j + 2)) i j) rfl rfl, if_congr (eq_comm : j = i ↔ i = j) rfl rfl]
  have key : ∀ F : ZMod 4 → ZMod 4 → Bool → Matrix (Bool → Loc) (Bool → Loc) ℂ, ∑ i, ∑ j, ∑ σ, F i j σ = ∑ σ, ∑ i, ∑ j, F i j σ := by
    intro F
    rw [Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  unfold Wop; rw [key, neg_inj]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, smul_add, Finset.sum_add_distrib]
  rw [add_right_inj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sy]

lemma W_alg {M : Type} [AddCommGroup M] [Module ℂ M] (l : ℂ) (a b c d e f g h i j k m : M) :
    -((1/4:ℂ) • a - l • (e + f) + ((1/4:ℂ) • b - l • (g + h)) + ((1/4:ℂ) • c - l • (i + j) + ((1/4:ℂ) • d - l • (k + m)))) =
    (1/4:ℂ) • (-(a + b + (c + d))) + l • (e + g + (i + k) + (f + h + (j + m))) := by module
lemma sa_0 : (sa 0).den Local.o2 dc2 = (cOp Local.o2 false (0,true)) + (cOp Local.o2 false (1,true)) + (cOp Local.o2 false (2,true)) + (cOp Local.o2 false (3,true)) := by
  unfold sa ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 0 = (false,(0,true)) by decide, show dc2 2 = (false,(1,true)) by decide, show dc2 4 = (false,(2,true)) by decide, show dc2 6 = (false,(3,true)) by decide]; rw [← add_assoc]
lemma sc_0 : (sc 0).den Local.o2 dc2 = (cOp Local.o2 false (0,true))ᴴ + (cOp Local.o2 false (1,true))ᴴ + (cOp Local.o2 false (2,true))ᴴ + (cOp Local.o2 false (3,true))ᴴ := by
  unfold sc ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 0 = (false,(0,true)) by decide, show dc2 2 = (false,(1,true)) by decide, show dc2 4 = (false,(2,true)) by decide, show dc2 6 = (false,(3,true)) by decide]; rw [← add_assoc]
lemma sa_1 : (sa 1).den Local.o2 dc2 = (cOp Local.o2 false (0,false)) + (cOp Local.o2 false (1,false)) + (cOp Local.o2 false (2,false)) + (cOp Local.o2 false (3,false)) := by
  unfold sa ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 1 = (false,(0,false)) by decide, show dc2 3 = (false,(1,false)) by decide, show dc2 5 = (false,(2,false)) by decide, show dc2 7 = (false,(3,false)) by decide]; rw [← add_assoc]
lemma sc_1 : (sc 1).den Local.o2 dc2 = (cOp Local.o2 false (0,false))ᴴ + (cOp Local.o2 false (1,false))ᴴ + (cOp Local.o2 false (2,false))ᴴ + (cOp Local.o2 false (3,false))ᴴ := by
  unfold sc ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 1 = (false,(0,false)) by decide, show dc2 3 = (false,(1,false)) by decide, show dc2 5 = (false,(2,false)) by decide, show dc2 7 = (false,(3,false)) by decide]; rw [← add_assoc]
lemma sa_8 : (sa 8).den Local.o2 dc2 = (cOp Local.o2 true (0,true)) + (cOp Local.o2 true (1,true)) + (cOp Local.o2 true (2,true)) + (cOp Local.o2 true (3,true)) := by
  unfold sa ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 8 = (true,(0,true)) by decide, show dc2 10 = (true,(1,true)) by decide, show dc2 12 = (true,(2,true)) by decide, show dc2 14 = (true,(3,true)) by decide]; rw [← add_assoc]
lemma sc_8 : (sc 8).den Local.o2 dc2 = (cOp Local.o2 true (0,true))ᴴ + (cOp Local.o2 true (1,true))ᴴ + (cOp Local.o2 true (2,true))ᴴ + (cOp Local.o2 true (3,true))ᴴ := by
  unfold sc ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 8 = (true,(0,true)) by decide, show dc2 10 = (true,(1,true)) by decide, show dc2 12 = (true,(2,true)) by decide, show dc2 14 = (true,(3,true)) by decide]; rw [← add_assoc]
lemma sa_9 : (sa 9).den Local.o2 dc2 = (cOp Local.o2 true (0,false)) + (cOp Local.o2 true (1,false)) + (cOp Local.o2 true (2,false)) + (cOp Local.o2 true (3,false)) := by
  unfold sa ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 9 = (true,(0,false)) by decide, show dc2 11 = (true,(1,false)) by decide, show dc2 13 = (true,(2,false)) by decide, show dc2 15 = (true,(3,false)) by decide]; rw [← add_assoc]
lemma sc_9 : (sc 9).den Local.o2 dc2 = (cOp Local.o2 true (0,false))ᴴ + (cOp Local.o2 true (1,false))ᴴ + (cOp Local.o2 true (2,false))ᴴ + (cOp Local.o2 true (3,false))ᴴ := by
  unfold sc ad4; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, show dc2 9 = (true,(0,false)) by decide, show dc2 11 = (true,(1,false)) by decide, show dc2 13 = (true,(2,false)) by decide, show dc2 15 = (true,(3,false)) by decide]; rw [← add_assoc]
lemma da_0 : (da 0).den Local.o2 dc2 = (cOp Local.o2 false (0,true)) - (cOp Local.o2 false (2,true)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 0 = (false,(0,true)) by decide, show dc2 4 = (false,(2,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_0 : (dc 0).den Local.o2 dc2 = (cOp Local.o2 false (0,true))ᴴ - (cOp Local.o2 false (2,true))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 0 = (false,(0,true)) by decide, show dc2 4 = (false,(2,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_1 : (da 1).den Local.o2 dc2 = (cOp Local.o2 false (0,false)) - (cOp Local.o2 false (2,false)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 1 = (false,(0,false)) by decide, show dc2 5 = (false,(2,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_1 : (dc 1).den Local.o2 dc2 = (cOp Local.o2 false (0,false))ᴴ - (cOp Local.o2 false (2,false))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 1 = (false,(0,false)) by decide, show dc2 5 = (false,(2,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_2 : (da 2).den Local.o2 dc2 = (cOp Local.o2 false (1,true)) - (cOp Local.o2 false (3,true)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 2 = (false,(1,true)) by decide, show dc2 6 = (false,(3,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_2 : (dc 2).den Local.o2 dc2 = (cOp Local.o2 false (1,true))ᴴ - (cOp Local.o2 false (3,true))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 2 = (false,(1,true)) by decide, show dc2 6 = (false,(3,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_3 : (da 3).den Local.o2 dc2 = (cOp Local.o2 false (1,false)) - (cOp Local.o2 false (3,false)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 3 = (false,(1,false)) by decide, show dc2 7 = (false,(3,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_3 : (dc 3).den Local.o2 dc2 = (cOp Local.o2 false (1,false))ᴴ - (cOp Local.o2 false (3,false))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 3 = (false,(1,false)) by decide, show dc2 7 = (false,(3,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_8 : (da 8).den Local.o2 dc2 = (cOp Local.o2 true (0,true)) - (cOp Local.o2 true (2,true)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 8 = (true,(0,true)) by decide, show dc2 12 = (true,(2,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_8 : (dc 8).den Local.o2 dc2 = (cOp Local.o2 true (0,true))ᴴ - (cOp Local.o2 true (2,true))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 8 = (true,(0,true)) by decide, show dc2 12 = (true,(2,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_9 : (da 9).den Local.o2 dc2 = (cOp Local.o2 true (0,false)) - (cOp Local.o2 true (2,false)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 9 = (true,(0,false)) by decide, show dc2 13 = (true,(2,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_9 : (dc 9).den Local.o2 dc2 = (cOp Local.o2 true (0,false))ᴴ - (cOp Local.o2 true (2,false))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 9 = (true,(0,false)) by decide, show dc2 13 = (true,(2,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_10 : (da 10).den Local.o2 dc2 = (cOp Local.o2 true (1,true)) - (cOp Local.o2 true (3,true)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 10 = (true,(1,true)) by decide, show dc2 14 = (true,(3,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_10 : (dc 10).den Local.o2 dc2 = (cOp Local.o2 true (1,true))ᴴ - (cOp Local.o2 true (3,true))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 10 = (true,(1,true)) by decide, show dc2 14 = (true,(3,true)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma da_11 : (da 11).den Local.o2 dc2 = (cOp Local.o2 true (1,false)) - (cOp Local.o2 true (3,false)) := by
  unfold da; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 11 = (true,(1,false)) by decide, show dc2 15 = (true,(3,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma dc_11 : (dc 11).den Local.o2 dc2 = (cOp Local.o2 true (1,false))ᴴ - (cOp Local.o2 true (3,false))ᴴ := by
  unfold dc; simp only [Nat.zero_add, Nat.reduceAdd, den_ad, den_an, den_cr, den_sm, show dc2 11 = (true,(1,false)) by decide, show dc2 15 = (true,(3,false)) by decide]; rw [sub_eq_add_neg, Int.cast_neg, Int.cast_one, neg_one_smul]
lemma W0_den : W0.den Local.o2 dc2 = ((-1:ℤ):ℂ) • (((sc 0).den Local.o2 dc2 * (sa 8).den Local.o2 dc2 + (sc 8).den Local.o2 dc2 * (sa 0).den Local.o2 dc2) +
  ((sc 1).den Local.o2 dc2 * (sa 9).den Local.o2 dc2 + (sc 9).den Local.o2 dc2 * (sa 1).den Local.o2 dc2)) := by unfold W0 ad4; rw [den_sm, den_ad, den_ad, den_ad, den_ml, den_ml, den_ml, den_ml]
lemma W1_den : W1.den Local.o2 dc2 = (((dc 0).den Local.o2 dc2 * (da 8).den Local.o2 dc2 + (dc 8).den Local.o2 dc2 * (da 0).den Local.o2 dc2) +
  ((dc 1).den Local.o2 dc2 * (da 9).den Local.o2 dc2 + (dc 9).den Local.o2 dc2 * (da 1).den Local.o2 dc2)) + (((dc 2).den Local.o2 dc2 * (da 10).den Local.o2 dc2 + (dc 10).den Local.o2 dc2 * (da 2).den Local.o2 dc2) +
  ((dc 3).den Local.o2 dc2 * (da 11).den Local.o2 dc2 + (dc 11).den Local.o2 dc2 * (da 3).den Local.o2 dc2)) := by unfold W1 ad4; rw [den_ad, den_ad, den_ad, den_ad, den_ad, den_ad, den_ad, den_ml, den_ml, den_ml, den_ml, den_ml, den_ml, den_ml, den_ml]
lemma den_W (r : ℝ) : Wop Local.o2 r false true = (1/4:ℂ) • W0.den Local.o2 dc2 + ((r / Real.sqrt 8 : ℝ):ℂ) • W1.den Local.o2 dc2 := by
  rw [Wop_e, Fintype.sum_bool, T4, T4, T4, T4, W0_den, W1_den, Int.cast_neg, Int.cast_one, neg_one_smul]
  rw [sa_0, sa_1, sa_8, sa_9, sc_0, sc_1, sc_8, sc_9, da_0, da_1, da_2, da_3, da_8, da_9, da_10, da_11, dc_0, dc_1, dc_2, dc_3, dc_8, dc_9, dc_10, dc_11]
  exact W_alg _ _ _ _ _ _ _ _ _ _ _ _ _
end FH.HX
#print axioms FH.HX.den_W
#print axioms FH.HX.den_H2
#print axioms FH.HX.den_Dp
