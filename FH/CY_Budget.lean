/-
Every eligible allowance can be paid once from the finite per-cell book budget.
-/
import FH.CY_Allowance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.PB FH.BR FH.R6
open FH.R5 (Ok5 TC TCl)
open FH.R6.CN (ThU StartS)
variable {M : PM} {g R₀ B C₅ : ℝ} {j n : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M g} {L : Label M g} {D : Domain M} {c : Cst}
  {Q : M.Cb} {a : M.Pt} {ω : M.Hist} {G : ML M}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
local notation "RR" => c.Rj R₀ j

variable (v : Single D B mG Ki ok agree c C₅ R₀ j y U F)
include v

theorem Single.atCell (z : M.Cell) (T : Finset F.ι)
    (k : ∀ i ∈ T, z ∈ (F.lab i).S) : ∑ i ∈ T, (F.lab i).book c.c₀ ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (v.st.B z T k)
  exact le_mul_of_one_le_right (v.book i).1 (Real.one_le_exp_iff.mpr
    (mul_nonneg (R6.CN.lam0 v.hc v.th.h1 j) (Nat.cast_nonneg _)))

theorem Single.bookBudget (T : Finset F.ι) :
    ∑ i ∈ T, (F.lab i).book c.c₀ ≤ Fintype.card M.Cell := by
  choose z hz using fun i => (v.st.lab i).1.conn.1
  rw [← Finset.sum_fiberwise_of_maps_to (s:=T) (t:=Finset.univ) (g:=z)
    (fun i _ => Finset.mem_univ _)]
  refine (Finset.sum_le_sum fun x _ => v.atCell x _ ?_).trans ?_
  · intro i k
    rw [←(Finset.mem_filter.mp k).2]
    exact hz i
  simp

theorem Single.budget :
    Summable (fun l : Eligible F (2^j) => (F.lab l.1).A) ∧
      ∑' l : Eligible F (2^j), (F.lab l.1).A ≤ B := by
  have h : ∀ T : Finset (Eligible F (2^j)), ∑ l ∈ T, (F.lab l.1).A ≤ B := by
    intro T
    refine (Finset.sum_le_sum fun l _ => v.charge l.2).trans ?_
    rw [←Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans v.cap.sum
    have p := v.bookBudget (T.image Subtype.val)
    rwa [Finset.sum_image (fun i _ i' _ e => Subtype.ext e)] at p
  have k := summable_of_sum_le (f:=fun l : Eligible F (2^j) => (F.lab l.1).A)
    (fun i => (v.st.lab i.1).1.A0) h
  exact ⟨k,k.tsum_le_of_sum_le h⟩

#print axioms Single.budget
end FH.CY
