/-
Summing the exact scale differences. No regularity loss or logarithm in the coefficient of the bulk term.
-/
import FH.DT_Stencil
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

namespace Mesh
open Classical
variable {M : Type} [AddCommGroup M] [Fintype M]
variable {f g : M → ℝ} {a b c : M} {n p q j N : ℕ} {r k l u v t : ℝ}


variable {h : M → ℝ}

theorem combine (a b c : M) (f : M → ℝ) :
    f - mid a (mid b (mid c f)) =
      (2⁻¹:ℝ) • (delta a f + mid a (delta b f) + mid a (mid b (delta c f))) := by
  ext
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mid,shift,delta]
  ring

theorem jump (hd : Closed a b c f g h)
    (hf : Pack a b c f n u) (hg : Pack a b c g n u) (hh : Pack a b c h n u)
    (hn : 0 < n) (hu : 0 ≤ u) (hp : (p:ℝ) ≤ 2*r) (hq : (q:ℝ) ≤ 2*r) (nr : (n:ℝ) ≤ r) :
    Pay (smooth a b c n (band b p (band c q f)) -
      smooth a b c (n+n) (band b p (band c q f))) (12*r*n) (24*r*n*u) := by
  have z := normal hd hg hh hn hu hp hq nr
  have x := (tangent hf hn hu hq nr p).mid (n • a)
  have y := ((tangent hf.bc hn hu hp nr q).mid (n • b)).mid (n • a)
  rw [smooth_bc a c b,band_comm c q b] at y
  rw [smooth_double,combine]
  have v := ((z.add x).add y).smul (show 0 ≤ (2⁻¹:ℝ) by norm_num)
  exact v.mono (le_of_eq (by ring)) (le_of_eq (by ring))

def total (U : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, 2^i * U i

theorem layers (hd : Closed a b c f g h) {U : ℕ → ℝ}
    (hp : (p:ℝ) ≤ 2*r) (hq : (q:ℝ) ≤ 2*r) (nr : (2:ℝ)^N ≤ r)
    (bnd : ∀ i < N, 0 ≤ U i ∧ Pack a b c f (2^i) (U i) ∧
      Pack a b c g (2^i) (U i) ∧ Pack a b c h (2^i) (U i)) :
    Pay (band b p (band c q f) - smooth a b c (2^N) (band b p (band c q f)))
      (12*r*((2:ℝ)^N-1)) (24*r*total U N) := by
  induction N with
  | zero =>
    rw [pow_zero,smooth_one,sub_self]
    exact Pay.zero _ _ (by simp) (by simp [total])
  | succ N ih =>
    have z := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (Nat.le_succ N)
    have t := z.trans nr
    have x := ih t (fun i hi => bnd i (Nat.lt_succ_of_lt hi))
    obtain ⟨hu,hf,hg,hh⟩ := bnd N (Nat.lt_succ_self _)
    have y := jump hd hf hg hh (by positivity) hu hp hq (by exact_mod_cast t)
    have s := x.add y
    rw [sub_add_sub_cancel,← mul_two,← pow_succ] at s
    exact s.mono (le_of_eq (by push_cast; rw [pow_succ]; ring))
      (le_of_eq (by unfold total; push_cast; rw [Finset.sum_range_succ]; ring))

theorem trace_level (hd : Closed a b c f g h) {U : ℕ → ℝ}
    (hp : (p:ℝ) ≤ 2*r) (hq : (q:ℝ) ≤ 2*r) (nr : (2:ℝ)^N ≤ r) (rn : r ≤ 2*(2:ℝ)^N)
    (bnd : ∀ i ≤ N, 0 ≤ U i ∧ Pack a b c f (2^i) (U i) ∧
      Pack a b c g (2^i) (U i) ∧ Pack a b c h (2^i) (U i)) :
    r * gauge (band b p (band c q f)) (r^2) ≤ 312*total U (N+1) := by
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) nr
  have x := layers hd hp hq nr (U:=U) (fun i hi => bnd i hi.le)
  obtain ⟨hu,hf,_⟩ := bnd N le_rfl
  have pp : p ≤ 4*2^N := by exact_mod_cast (show (p:ℝ) ≤ 4*2^N by linarith)
  have qq : q ≤ 4*2^N := by exact_mod_cast (show (q:ℝ) ≤ 4*2^N by linarith)
  have y := terminal hf (by positivity) hu pp qq (by exact_mod_cast nr)
  have s := x.add y
  rw [sub_add_cancel] at s
  have z : Pay (band b p (band c q f)) (13*r^2) (24*r*total U (N+1)) := by
    refine s.mono ?_ ?_
    · push_cast
      nlinarith
    · unfold total
      rw [Finset.sum_range_succ]
      push_cast
      linarith [mul_nonneg (show 0 ≤ r*2^N by positivity) hu]
  have b := z.bound (by positivity) (show (1:ℝ) ≤ 13 by norm_num) le_rfl
  apply le_of_mul_le_mul_left _ r0
  linarith

end Mesh
end FH.DT
#print axioms FH.DT.Mesh.trace_level

