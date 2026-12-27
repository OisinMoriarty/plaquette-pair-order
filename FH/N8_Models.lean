/-
FH.N8_Models. The actual pressure model supplies the bare comparison
on every open rectangle. There is no separate hypothesis on a sequence.
-/
import FH.F8_Pure
import FH.N8_Standard
noncomputable section
namespace FH.N8
open FH FH.HX FH.HX.Pm FH.P FH.T.U
open FHG (InI Fix3)
variable [FHGR.U.Item3] {D : FH.HI.Local} {F : Fix3} {Cs ps : ℝ}

theorem pure_model (hD : D.Good) (pref) (hf : FHGR.U.Adm3 F)
    (ht : F.X.P₀.τ = D.τ) (st : StdAt (modelP D pref) Cs ps) : PureBound F.X.P₀.τ ps := by
  have hM := modelP_Ok hD pref
  have hs := SubE_of_G1 (modelP_TieS D pref) (G_1_modelP hD pref)
  obtain ⟨_,cp,_,_,t⟩ := FH.F8.model_pok hD pref
  obtain ⟨u,h⟩ := t F hf.ok ht
  refine pure_of_std (cp := cp) hM hs hf ht st ⟨u, fun q hq m hm => ?_⟩
  have hc := hM.pos.2.2.2.2
  have he := hq.e0.1
  have hi : InI (modelP D pref) F q 1 0 := by unfold InI; rw [abs_zero]; positivity
  exact (h q hq 1 0 m le_rfl hi hm).tie

#print axioms pure_model
end FH.N8
