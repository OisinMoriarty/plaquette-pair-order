/-
Passing from reduced to full site states at a single primitive insertion.
-/
import FH.CY_ZEntry
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC FH.PB FH.AR
variable {d : ℕ} [NeZero d] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {i : Fin ω.1.1} {x : Sl d}
local notation "𝐘" => Ysy b ε hor d

def install (ω : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) (a : Sl d → b.Λ)
    (x : Sl d) : b.Λ :=
  if x ∈ (Ysy b ε hor d).X (ω.1.2.1 i).1 then a x
  else (stk ω.1.2.1 ω.1.2.2 i x).getD (b.lab .e)

def fromS (ω : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) :=
  install ω i (ω.1.2.1 i).2.1

def intoS (ω : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) :=
  install ω i (ω.1.2.1 i).2.2

omit [NeZero d] in
theorem reduced_states (hw : Valid true ω) (i : Fin ω.1.1) :
    onX b d (𝐘.X (ω.1.2.1 i).1) (intoS ω i) = (ω.1.2.1 i).2.2 ∧
    onX b d (𝐘.X (ω.1.2.1 i).1) (fromS ω i) = (ω.1.2.1 i).2.1 := by
  constructor <;> funext x <;> dsimp only [onX,intoS,fromS,install] <;>
    by_cases hx : x ∈ 𝐘.X (ω.1.2.1 i).1
  · rw [if_pos hx,if_pos hx]
  · rw [if_neg hx];exact (hw.off i x hx).2.symm
  · rw [if_pos hx,if_pos hx]
  · rw [if_neg hx];exact (hw.off i x hx).1.symm

omit [NeZero d] in
theorem sign_full (ω : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) :
    sig19 b ε hor d (𝐘.X (ω.1.2.1 i).1) (intoS ω i) (fromS ω i) = sgnv ω i := by
  unfold sig19 sgnv
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold intoS fromS install
  rw [if_pos hx,if_pos hx]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [if_neg (Finset.mem_filter.mp hz).2.1]
  cases stk ω.1.2.1 ω.1.2.2 i z
  · exact 𝐘.hpar _ 𝐘.he
  rfl

theorem full_entry (hD : D.Good) (hw : Valid true ω) (i : Fin ω.1.1) :
    sit b (FHG.tor d) ((ω.1.2.1 i).1.mat D ε hor) (intoS ω i) (fromS ω i) =
    AR.sg (sgnv ω i) * sit b (FHG.tor d) ((ω.1.2.1 i).1.mat D ε hor)
      (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1 := by
  have h : ∀ x, x ∉ 𝐘.X (ω.1.2.1 i).1 → intoS ω i x = fromS ω i x :=
    fun x hx => by unfold intoS fromS install;rw [if_neg hx,if_neg hx]
  erw [A6S_of hD b ε hor d,if_pos h,sign_full,(reduced_states hw i).1,(reduced_states hw i).2]

#print axioms full_entry
end FH.CY.GT
