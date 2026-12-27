/-
Checkerboard projection for the actual zero-field open kernel. Arbitrary lateral actions may be present.
-/
import FH.DT_Transfer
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

namespace Transfer
open Classical FH.F4
variable {X : Type} [Fintype X] [DecidableEq X] {M N T : Op X} {a b c : ℝ} {f g : Eu X}

open Probe
variable {P : Params} {Q : Box} {π : List Timed} {Ψ : History → ℝ} {E : Finset Site} {K Λ : ℝ}

def raw (P : Params) (Ψ : History → ℝ) (Q : Box) (π : List Timed) : Op (XR Q.sites) :=
  fun σ ρ => kernel P 0 0 Ψ Q (exw Q.sites σ) (exw Q.sites ρ) π

def select (S : Finset X) (M : Op X) : Op X := fun x y => if x ∈ S then M x y else 0

theorem few_rows (S : Finset X) (k : (S.card:ℝ) ≤ Real.exp b)
    (h : ∀ x ∈ S, ∑ y, M x y ≤ er (Real.exp a)) : Bound (select S M) (b+a) := by
  apply by_sum
  have u : ∑ x, ∑ y, select S M x y = ∑ x ∈ S, ∑ y, M x y := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (f:=fun x => ∑ y, select S M x y)
      (fun x _ hx => by simp [select,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [select,hx]
  rw [u,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal k) _

theorem checker (P : Params) (ht : Q.len ≤ span P.τ)
    (hs : E ⊆ Q.sites)
    (hp : ∀ q ∈ π, Q.t0 ≤ q.t ∧ q.t ≤ Q.t1 ∧ ∀ u ∈ q.us, u.x ∈ E)
    (hK : ∀ h, Ψ h ≤ K) :
    Bound (select (choices Q.sites) (raw P Ψ Q π)) (4 + (K + fee P Q.sites E * Q.len)) := by
  apply few_rows
  · have h : ((choices Q.sites).card:ℝ) ≤ 4 := by exact_mod_cast few Q
    linarith [Real.add_one_le_exp 4]
  · exact fun x hx => kernel_row P (Finset.mem_filter.1 hx).2 ht hs hp hK

theorem small_box {Φ : Potential} (h : ∀ w, Φ ∅ w = 0) (ht : Q.len < 1) (H : History) :
    PhiOn Φ Q .open_ H = 0 := by
  unfold PhiOn PhiOpen
  refine (tsum_congr (g:=fun _ => (0:ℝ)) fun Y => ?_).trans tsum_zero
  split_ifs with p
  · rcases Finset.eq_empty_or_nonempty Y with rfl|⟨z,hz⟩
    · exact h H
    have k := (p z hz).2
    have h0 := (k (show (z.2:ℝ) ∈ cellTime z.2 from ⟨le_rfl,by linarith⟩)).1
    have b := Q.hlen
    have h1 := (k (show (z.2:ℝ)+(Q.len+1)/2 ∈ cellTime z.2 from
      ⟨by linarith,by linarith⟩)).2
    unfold Box.t1 at h1
    linarith
  · rfl

theorem open_checker (P : Params) {Φ : Potential} (h : ∀ w, Φ ∅ w = 0) (ht : Q.len ≤ span P.τ)
    (hs : E ⊆ Q.sites)
    (hp : ∀ q ∈ π, Q.t0 ≤ q.t ∧ q.t ≤ Q.t1 ∧ ∀ u ∈ q.us, u.x ∈ E) :
    Bound (select (choices Q.sites) (raw P (PhiOn Φ Q .open_) Q π)) (4 + fee P Q.sites E * Q.len) := by
  have z : Q.len < 1 := lt_of_le_of_lt (ht.trans (span_small P)) (by norm_num)
  simpa only [zero_add] using checker P (Ψ:=PhiOn Φ Q .open_) ht hs hp
    (fun H => (small_box h z H).le)

end Transfer
end FH.DT
#print axioms FH.DT.Transfer.open_checker

