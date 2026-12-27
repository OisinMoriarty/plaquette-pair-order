import FH.CT_Fit
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Axis
variable {A : Axis d L} {B : Axis e L}


def Band (A : Axis d L) (t : ℝ) : Prop := A.o ≤ t ∧ t ≤ (A.o:ℝ)+L+1
def Broad (A : Axis d L) (t : ℝ) : Prop := (A.o:ℝ)-2*L ≤ t ∧ t ≤ (A.o:ℝ)+3*L+1

lemma bounds (A : Axis d L) :
    (16:ℝ) ≤ L ∧ 4*(L:ℝ) ≤ A.o ∧ (A.o:ℝ)+5*L ≤ d := by
  exact_mod_cast And.intro A.big (And.intro A.lo A.hi)

lemma Band.broad {t : ℝ} (h : A.Band t) : A.Broad t := by
  have := A.bounds
  unfold Band at h; unfold Broad; constructor <;> linarith

lemma Band.slide {t : ℝ} (h : A.Band t) (B : Axis e L) : B.Band (t+A.off B) := by
  unfold Band at *
  simp only [off,Int.cast_sub]; constructor <;> linarith

lemma Pad.broad {i : Fin d} (h : A.Pad i.val) {t : ℝ}
    (g : i.val ≤ t ∧ t ≤ (i.val:ℝ)+1) : A.Broad t := by
  unfold Broad
  refine ⟨le_trans ?_ g.1,g.2.trans ?_⟩
  · exact_mod_cast h.1
  · exact add_le_add_right (show (i.val:ℝ) ≤ _ from by exact_mod_cast h.2) (1:ℝ)

lemma Core.band {i : Fin d} (h : A.Core i.val) {t : ℝ}
    (g : i.val ≤ t ∧ t ≤ (i.val:ℝ)+1) : A.Band t :=
  ⟨le_trans (by exact_mod_cast h.1) g.1, g.2.trans (add_le_add_right (show (i.val:ℝ) ≤ _ from by exact_mod_cast h.2) (1:ℝ))⟩

lemma cdf_eq {x : ℝ} (hd : 0 < d) (h : |x| < d / 2) : cdf d x = x := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  have r : round (x / d) = 0 := by
    rw [round_eq_zero_iff,Set.mem_Ico,le_div_iff₀ p,div_lt_iff₀ p]
    obtain ⟨a,b⟩ := abs_lt.1 h
    constructor <;> linarith
  simp [cdf,r]

lemma diff {x t : ℝ} (p : A.Broad x) (q : A.Band t) : cdf d (x-t) = x-t := by
  have := A.bounds
  unfold Broad at p; unfold Band at q
  apply cdf_eq (NeZero.pos d)
  rw [abs_lt]; constructor <;> linarith

lemma small {x t : ℝ} (p : 0 ≤ x ∧ x ≤ d) (q : A.Band t)
    (r : |cdf d (x-t)| ≤ L+1) : |x-t| ≤ L+1 := by
  have := A.bounds
  unfold Band at q
  apply CN.cdf_small (NeZero.pos d) r
  rw [abs_lt]; constructor <;> linarith

end Axis
#print axioms Axis.small
end FH.CT
