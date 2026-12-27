/-
  A temporal first difference costs only the two end layers of a rectangular sum.
-/
import FH.SH_QVariation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}


def back (f : Sheet) := slide (-Z) f - f

theorem back_roll (f : Sheet) (b : ℕ) :
    roll Z b (back f) = slide (-Z) f - slide (b•Z) (slide (-Z) f) := by
  have e : back f = - diff Z (slide (-Z) f) := by
    rw [back,diff_eval,slide_slide,add_neg_cancel,slide_zero,neg_sub]
  rw [e,map_neg,roll_diff,neg_sub]

theorem Variation.ends (h : Variation μ f M) (d a b : ℕ) :
    Variation μ (roll X d (plate a b (back f))) (d*(a*(M+M))) := by
  rw [plate,back_roll]
  exact (((h.tr _).sub ((h.tr _).tr _)).interval Y a).interval X d

theorem Energy.cost (h : Energy μ S f V C) (hc : C ≤ K) : Energy μ S f V K :=
  fun x => (h x).cost hc

theorem Small.shift (h : Small μ S f r A B σ) (z : Pos) :
    Small μ S (slide z f) r A B σ := by
  intro n hn hr d a b hd ha hb x
  simp only [plate,←slide_roll,slide_apply,add_assoc]
  exact h n hn hr d a b hd ha hb (x+z)

theorem Small.cost (h : Small μ S f r A B σ) (hu : A ≤ U) (hv : B ≤ V) :
    Small μ S f r U V σ := fun n hn hr d a b hd ha hb =>
  (h n hn hr d a b hd ha hb).cost (mul_le_mul_of_nonneg_left
    (add_le_add hu (mul_le_mul_of_nonneg_right hv (by positivity))) (by positivity))

theorem Small.time (h : Small μ S f r A B σ) (hs : 0 ≤ σ) (hv : Variation μ g M) :
    Small μ S (f+back g) r (2*A) (2*B+16*M) σ := by
  intro n hn hr d a b hd ha hb
  simp only [plate,map_add]
  have t := (h n hn hr d a b hd ha hb).plus (by positivity) (hv.ends d a b)
  refine t.cost ?_
  have hd' : (d:ℝ) ≤ 2*n := by exact_mod_cast hd
  have ha' : (a:ℝ) ≤ 2*n := by exact_mod_cast ha
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hm := hv.price
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hd' ha' (by positivity) (by positivity)) hm
  have h₂ := mul_le_mul_of_nonneg_right (Real.one_le_rpow hn' hs)
    (show 0 ≤ (n:ℝ)^2 * M by positivity)
  have he : (n:ℝ)^3 * (n:ℝ)^(σ-1) = n^2 * (n:ℝ)^σ := by
    rw [Real.rpow_sub_one hp.ne'];field_simp
  unfold Patch.rate
  linarith only [h₁,h₂,congrArg (fun x : ℝ => x*M) he]

#print axioms Variation.ends
#print axioms Small.time
end FH.QG.SH.MF.Tr
