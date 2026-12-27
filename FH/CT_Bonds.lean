import FH.CT_Gate
import FH.PC_Gam
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

open FH.PB

def link (x : Pl d) (k : Bool) : Bd (FHG.tor d) :=
  ⟨(x,k),by cases k <;> simp [FHG.Shape.nb,FHG.tor] <;> split <;> rfl⟩

lemma link_eq (b : Bd (FHG.tor d)) : CT.link (d:=d) (bfs b) b.1.2 = b := rfl

lemma tj_plain (x : Fin d) : PA.tj d x.val = x := by
  apply Fin.ext
  change ((x.val:ℤ) % d).toNat = x.val
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

lemma step_true (x : Pl d) : bsn (CT.link x true) = tp d ((x.1.val:ℤ)+1,x.2.val) := by
  change _ = (PA.tj d ((x.1.val:ℤ)+1), PA.tj d x.2.val)
  rw [tj_plain]
  apply Prod.ext
  · apply Fin.ext
    rw [PB.tj_val d]
    unfold bsn CT.link
    by_cases q : x.1.val+1 < d
    · simp [FHG.Shape.nb,FHG.tor,q,q.ne]
    · have e : x.1.val+1 = d := by omega
      simp [FHG.Shape.nb,FHG.tor,e]
  · unfold bsn CT.link
    by_cases q : x.1.val+1 < d <;> simp [FHG.Shape.nb,FHG.tor,q]

lemma step_false (x : Pl d) : bsn (CT.link x false) = tp d (x.1.val,(x.2.val:ℤ)+1) := by
  change _ = (PA.tj d x.1.val, PA.tj d ((x.2.val:ℤ)+1))
  rw [tj_plain]
  apply Prod.ext
  · unfold bsn CT.link
    by_cases q : x.2.val+1 < d <;> simp [FHG.Shape.nb,FHG.tor,q]
  · apply Fin.ext
    rw [PB.tj_val d]
    unfold bsn CT.link
    by_cases q : x.2.val+1 < d
    · simp [FHG.Shape.nb,FHG.tor,q,q.ne]
    · have e : x.2.val+1 = d := by omega
      simp [FHG.Shape.nb,FHG.tor,e]

lemma step_axis (x : Pl d) (j : Fin J) (i : Fin 2) :
    (nxt (x,j) i.castSucc).1 = bsn (CT.link x (decide (i = 0))) := by
  fin_cases i
  · exact (step_true x).symm
  · exact (step_false x).symm

#print axioms step_axis
end FH.CT
