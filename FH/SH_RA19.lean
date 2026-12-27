/-
  Degenerate and inhabited states both satisfy the fixed-k form of A.
  In the R8 definitions support is a field of StateOk.
-/
import FH.SH_AClose
import FH.DX_D17
noncomputable section
namespace FH.QG.SH
open FH
variable {P₀ : Params} {c : DConst} {Pal : Palette}

theorem op_a19 (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N) :
    OpA_19 P₀ c Pal := by
  obtain ⟨C',hC',cA,hcA,h⟩ := op_a (c := c) hfit hnum
  refine ⟨C',hC',cA,hcA,fun k hk Cm hCm => ?_⟩
  obtain ⟨C'',O,w₀,hC'',hO,h⟩ := h k hk Cm hCm
  exact ⟨C'',O,w₀,hC'',hO,fun S hS => h S hS hS.supp⟩

theorem op_a1 (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N) :
    DR.OpA1 P₀ c Pal := by
  by_cases h : ∃ S, StateOk P₀ c S
  · obtain ⟨S,hS⟩ := h
    have hk : KOk P₀ c c.k₀ := by unfold KOk; rw [← hS.same.B]; exact hS.d1.k0
    exact DR.opA1_of (op_a19 hfit hnum) hk
  · exact ⟨1,one_pos,1,one_pos,fun _ _ => ⟨0,0,0,fun S hS => absurd ⟨S,hS⟩ h⟩⟩

#print axioms op_a19
#print axioms op_a1
end FH.QG.SH
