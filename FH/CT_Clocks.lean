import FH.CT_Safe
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
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


def start (A : Tile d J L) : ℝ := A.t.o- (1:ℝ)
def finish (A : Tile d J L) : ℝ := A.t.o + (L:ℝ)+1

lemma endpts (A : Tile d J L) : 0 < A.start ∧ A.start < A.finish ∧ A.finish < J := by
  have := A.t.bounds
  unfold start finish
  exact ⟨by linarith,by linarith,by linarith⟩

lemma delta (A : Tile d J L) (B : Tile e K L) :
    A.start + A.t.off B.t = B.start ∧ A.finish + A.t.off B.t = B.finish := by
  unfold start finish Axis.off
  push_cast; constructor <;> ring

lemma time_cut (x : Pl d) {t : ℝ} (h : 0 < t) (g : t < J) :
    (let i := (cellR (x,t) : RC d J).1.2
     (i.val:ℝ) ≤ t ∧ t ≤ (i.val:ℝ)+1) := by
  have x : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr h.le
  have y : ⌊t⌋ < J := Int.floor_lt.mpr (by exact_mod_cast g)
  have c := Int.floor_le t
  have z := Int.lt_floor_add_one t
  simp only [cellR]
  split
  next m =>
    have q : (⌊t⌋:ℝ) = t := by simpa [m] using (Int.floor_add_fract t)
    have l : (0:ℤ) < ⌊t⌋ := by exact_mod_cast (show (0:ℝ) < ⌊t⌋ by linarith)
    have v : ((tj J (⌊t⌋-1)).val:ℝ) = (⌊t⌋:ℝ)-1 := by
      exact_mod_cast Gate.tj_exact (l:=⌊t⌋-1) (J:=J) (by omega) (by omega)
    dsimp only; constructor <;> linarith
  next =>
    have v : ((tj J ⌊t⌋).val:ℝ) = (⌊t⌋:ℝ) := by exact_mod_cast Gate.cut_fin h.le g
    dsimp only; constructor <;> linarith

lemma cell {x : Pl d} {t : ℝ} (h : 0 < t) (g : t < J) (u : cellR (x,t) ∈ A.W) :
    A.Focus x ∧ A.t.Band t := by
  have v := mem.1 u
  have e : (cellR (x,t) : RC d J).1.1 = x := by unfold cellR; split <;> rfl
  refine ⟨e ▸ (show A.Focus (cellR (x,t) : RC d J).1.1 from ⟨v.1,v.2.1⟩),v.2.2.band ?_⟩
  exact time_cut x h g

end Tile
#print axioms Tile.cell
end FH.CT
