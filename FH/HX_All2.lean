/-
FH.HX_All2: Theorem 0.1 from three inputs: Lemma A.1 (good local data), the two inputs of Part H (`HInput`: H.T1 and the trial bound
at one slope), and Lemma I.15.  I.1 (`I_1'`), I.3, I.6 - I.10, I.13, I.14 are theorems.
-/
import FH.HX_All
import FH.HX_I1
noncomputable section
namespace FH.HX
open FH.HI FH.HR
/-- what is left of `Left` -/
def LeftH (D : Local) : Prop := ∃ CT c Cβ Ctr εH : ℝ, 0 ≤ CT ∧ 0 < c ∧ 0 ≤ Ctr ∧ 0 < εH ∧ HInput D CT Ctr c Cβ εH
theorem left_of {D : Local} (hD : D.Good) (h : LeftH D) : Left D := by
  obtain ⟨CT, c, Cβ, Ctr, εH, a1, a2, a3, a4, hH⟩ := h
  obtain ⟨C1, ε1, b1, b2, h1⟩ := I_1_proof hD
  obtain ⟨C3, ε3, c1, c2, h3⟩ := I_3_proof hD b1 a3 b2 h1 (I_6a_of I_6_proof)
  obtain ⟨C0, d0, h14⟩ := I_14_proof hD
  exact ⟨CT, c, Cβ, C1, ε1, a1, a2, b1, b2, h1, Ctr, εH, a3, a4, hH, 3 * C3, ε3, C0 + 200 * C3, min ε3 1, by positivity, c2, by positivity, lt_min c2 one_pos,
    I_13_proof hD c1 h3, h14 c1 h3⟩
theorem Theorem_0_1_from_v2 (hA1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r) (h : ∀ D : Local, D.Good → LeftH D) (h15 : I_15) : FH.A.Theorem_0_1 :=
  Theorem_0_1_from_v1 hA1 (fun D hD => left_of hD (h D hD)) h15
#print axioms Theorem_0_1_from_v2
end FH.HX
