/-
Choosing a dilation scale with a controlled number of timestamps in its outer interval.
-/
import FH.DT_Tent
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
open Classical

def seed (H n : ℕ) : ℝ := ((2*((n:ℝ)+1))^H)⁻¹
def rad (H n l : ℕ) : ℝ := ((2:ℝ)^H)^l * seed H n
def Amp (C : ℝ) (H : ℕ) : Prop := 4 * (2 * Real.exp C)^2 ≤ (2:ℝ)^H
variable {n H l p : ℕ} {a s C : ℝ} {rev : Bool} {ts : Fin n → ℝ}

theorem seed_pos (H n : ℕ) : 0 < seed H n := by unfold seed; positivity

theorem Amp.one (hC : 0 ≤ C) (ha : Amp C H) : 1 < (2:ℝ)^H := by
  have e := Real.one_le_exp hC
  exact lt_of_lt_of_le (by nlinarith) ha

theorem rad_le (hl : 2^l ≤ n) : rad H n (l+1) ≤ 1 := by
  have e : (2:ℝ)^l ≤ n := by exact_mod_cast hl
  rw [rad,seed,← pow_mul,mul_comm H,pow_mul,pow_succ,mul_inv_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem rad_step (H n l : ℕ) : rad H n (l+1) = 2^H * rad H n l := by
  rw [rad,rad,pow_succ',mul_assoc]

theorem seed_le (H n l : ℕ) : seed H n ≤ rad H n l := by
  exact le_mul_of_one_le_left (seed_pos _ _).le (one_le_pow₀ (one_le_pow₀ (by norm_num)))

theorem pick {B : ℕ → ℕ} (h : 1 ≤ B 0) (b : ∀ l, B l ≤ n) :
    ∃ l < n, 2^l ≤ n ∧ B (l+1) ≤ 2 * B l := by
  by_contra! h'
  have u : ∀ l ≤ n, 2^l ≤ B l := by
    intro l
    induction l with
    | zero => intro _; simpa using h
    | succ l ih =>
      intro hl
      have v := ih (by omega)
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul_left _ v) (h' l (by omega) (v.trans (b l))).le
  exact (Nat.lt_two_pow_self (n := n)).not_ge ((u n le_rfl).trans (b n))

def Good (H n l : ℕ) (s : ℝ) : Prop := seed H n ≤ rad H n l ∧ Width s (rad H n l) (rad H n (l+1))

theorem scale (hC : 0 ≤ C) (ha : Amp C H) (s0 : 0 < s) (ss : s < seed H n)
    (h : 1 ≤ (box rev a s ts).card) :
    ∃ l ∈ Finset.range n, Good H n l s ∧
      (box rev a (rad H n (l+1)) ts).card ≤ 2 * (box rev a (rad H n l) ts).card := by
  let B := fun l => (box rev a (rad H n l) ts).card
  have u : 1 ≤ B 0 := by
    refine h.trans (Finset.card_le_card fun i hi => ?_)
    rw [mem_box] at hi ⊢
    exact ⟨hi.1,hi.2.trans_le (ss.le.trans (seed_le H n 0))⟩
  have v : ∀ l, B l ≤ n := fun l => (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  obtain ⟨l,hl,e,k⟩ := pick u v
  have sd := seed_le H n l
  refine ⟨l,Finset.mem_range.2 hl,⟨sd,⟨s0,ss.trans_le sd,?_,rad_le e⟩⟩,k⟩
  rw [rad_step]
  exact lt_mul_of_one_lt_left ((seed_pos H n).trans_le sd) (ha.one hC)

end Alter
end FH.DT
#print axioms FH.DT.Alter.scale
