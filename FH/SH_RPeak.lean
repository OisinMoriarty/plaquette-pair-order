/-
  The tangential energy is weighted more than the full anchor
  energy. Retaining the same raw faces permits better control of
  tangential corrections. A strict decrease of the set can happen
  at most six times along a branch.
-/
import FH.SH_RTerminal
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
variable {f : Face} {s y m : ℝ} {J : Finset Face}

def peak (I : Finset Face) (u : Face → ℝ) :=
  univ.sup' ⟨Face.tlo,mem_univ _⟩ (fun f => if f ∈ I then 0 else |u f|)
def axes (I : Finset Face) := I ∪ univ.filter fun f => f.opp ∈ I
def tan (I : Finset Face) (u : Face → ℝ) := peak (axes I) u
def energy (I : Finset Face) (u : Face → ℝ) := peak I u ^ 2 + 100 * tan I u ^ 2
def scale (I : Finset Face) : ℝ := 10000000 ^ I.card
def high : ℝ := 10000000 ^ 6
def weight : ℝ := 10000000 * high
def kinetic (s : ℝ) (I : Finset Face) (u : Face → ℝ) := scale I * energy I u * s^3

theorem peak_nn (I : Finset Face) (u : Face → ℝ) : 0 ≤ peak I u := by
  unfold peak
  refine le_trans ?_ (le_sup' _ (mem_univ Face.tlo))
  split <;> simp

theorem le_peak (u : Face → ℝ) (hf : f ∉ I) : |u f| ≤ peak I u := by
  have he := le_sup' (fun f => if f ∈ I then (0:ℝ) else |u f|) (mem_univ f)
  rwa [if_neg hf] at he

theorem peak_le (hm : 0 ≤ m) (hu : ∀ f ∉ I, |u f| ≤ m) : peak I u ≤ m := by
  refine sup'_le _ _ fun f _ => ?_
  split
  · exact hm
  next hf => exact hu f hf

theorem axes_iff : f ∉ axes I ↔ f ∉ I ∧ f.opp ∉ I := by simp [axes]

theorem tan_nn (I : Finset Face) (u : Face → ℝ) : 0 ≤ tan I u := peak_nn _ _

theorem le_tan (u : Face → ℝ) (hf : f ∉ I) (hg : f.opp ∉ I) : |u f| ≤ tan I u :=
  le_peak u (axes_iff.2 ⟨hf,hg⟩)

theorem tan_le (hm : 0 ≤ m) (hu : ∀ f ∉ I, f.opp ∉ I → |u f| ≤ m) : tan I u ≤ m :=
  peak_le hm fun f hf => hu f (axes_iff.1 hf).1 (axes_iff.1 hf).2

theorem tan_peak (I : Finset Face) (u : Face → ℝ) : tan I u ≤ peak I u :=
  tan_le (peak_nn I u) fun _ hf _ => le_peak _ hf

theorem energy_nn (I : Finset Face) (u : Face → ℝ) : 0 ≤ energy I u := by unfold energy; positivity
theorem scale_one (I : Finset Face) : 1 ≤ scale I := one_le_pow₀ (by norm_num)
theorem scale_high (I : Finset Face) : scale I ≤ high :=
  pow_le_pow_right₀ (by norm_num) ((card_le_univ I).trans (by decide))
theorem high_one : 1 ≤ high := one_le_pow₀ (by norm_num)
theorem weight_nn : 0 ≤ weight := by unfold weight high;positivity
theorem scale_strict (hj : J ⊆ I) (hne : J ≠ I) :
    10000000 * scale J ≤ scale I := by
  have hc := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hj,hne⟩)
  unfold scale
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) hc

theorem kinetic_nn (hs : 0 ≤ s) (I : Finset Face) (u : Face → ℝ) : 0 ≤ kinetic s I u :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (scale_one I)) (energy_nn I u)) (pow_nonneg hs 3)

theorem kinetic_reg (hs : 0 ≤ s) (u : Face → ℝ) :
    peak ∅ u ^ 2 * s^3 ≤ kinetic s ∅ u := by
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs 3)
  exact (le_add_of_nonneg_right (show 0 ≤ 100 * tan ∅ u ^ 2 by positivity)).trans
    (le_mul_of_one_le_left (energy_nn ∅ u) (scale_one ∅))

theorem kinetic_root {t m : ℝ} (hs : 0 ≤ s)
    (ht : ∀ f ∉ I, f.opp ∉ I → |u f| ≤ t) (hm : ∀ f ∉ I, f.opp ∈ I → |u f| ≤ m) :
    kinetic s I u ≤ 101 * high * (t^2*s^3 + m^2*s^3) := by
  have hp : peak I u ≤ max |t| |m| := by
    refine peak_le ((abs_nonneg _).trans (le_max_left _ _)) fun f hf => ?_
    by_cases h : f.opp ∈ I
    · exact (hm _ hf h).trans ((le_abs_self _).trans (le_max_right _ _))
    exact (ht _ hf h).trans ((le_abs_self _).trans (le_max_left _ _))
  have hp2 : peak I u ^ 2 ≤ t^2 + m^2 := by
    have hh := pow_le_pow_left₀ (peak_nn I u) hp 2
    rcases le_total |t| |m| with h|h
    · rw [max_eq_right h,sq_abs] at hh;linarith only [hh,sq_nonneg t]
    rw [max_eq_left h,sq_abs] at hh;linarith only [hh,sq_nonneg m]
  have he : energy I u ≤ 101 * (t^2+m^2) := by
    unfold energy
    linarith only [hp2,pow_le_pow_left₀ (tan_nn I u) (tan_peak I u) 2]
  unfold kinetic
  rw [← add_mul,← mul_assoc, mul_comm (101:ℝ) high, mul_assoc high]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (scale_high I) he (energy_nn _ _) (zero_le_one.trans high_one)) (pow_nonneg hs 3)

#print axioms kinetic_root
end FH.QG.SH.R
