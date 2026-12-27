/-
FH.E9_Link. F.21 and the uniform interior exponent at the exact interface used by F.22.
-/
import FH.T22_Join
import FH.E9_Gain
import FH.Fp21_Item
noncomputable section
namespace FH.T22
theorem of_edges [FHGR.U.Item3] {D : FH.HI.Local} (hD : D.Good) (pref)
    (ed : AllEdges D pref) : Item D pref :=
  join hD pref (fun _ hf ht _ hc _ hp st cq Cq =>
    FH.Fp21.use_item hD pref hf ht hc hp st cq Cq) ed FHE.Interior.gain
#print axioms of_edges
end FH.T22
