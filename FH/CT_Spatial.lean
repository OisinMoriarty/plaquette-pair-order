import FH.CT_Sites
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


lemma push_next (B : Axis e L) {i : Fin d} (h : A.Pad i.val) :
    tj e ((A.push B i).val + 1) = A.push B (tj d (i.val + 1)) := by
  have := h.range
  rw [cast B h,push,Gate.tj_exact (by omega) (by omega)]
  congr 1; omega

lemma xy_next (B : Axis e L) {x : Pl d} (hx : x ∈ A.sites) (q : Bool) :
    bsn (CT.link (A.xy B x) q) = A.xy B (bsn (CT.link x q)) := by
  cases q with
  | true =>
    rw [step_true,step_true]
    change (tj e ((A.push B x.1).val + 1),tj e (A.push B x.2).val) =
      (A.push B (tj d (x.1.val+1)),A.push B (tj d x.2.val))
    rw [push_next B (site.1 hx).1,tj_plain,tj_plain]
  | false =>
    rw [step_false,step_false]
    change (tj e (A.push B x.1).val,tj e ((A.push B x.2).val + 1)) =
      (A.push B (tj d x.1.val),A.push B (tj d (x.2.val+1)))
    rw [push_next B (site.1 hx).2,tj_plain,tj_plain]

def route (A : Axis d L) (B : Axis e L) : Route (FHG.tor d) (FHG.tor e) where
  fr := spatial (d:=d) (e:=e) A B
  link b := CT.link (A.xy B (bfs b)) b.1.2
  axis _ := rfl
  start _ := rfl
  finish b hb := xy_next (d:=d) (e:=e) (x:=bfs b) (A:=A) B (hb (Finset.mem_insert_self _ _)) b.1.2

end Axis
#print axioms Axis.route
end FH.CT
