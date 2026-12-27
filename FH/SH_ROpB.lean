/-
  Operation B from the palette size and fixed smallness constants.
  The one-cell estimate follows by direct induction, with the same
  regular cost coefficient for every admissible value of k.
-/
import FH.SH_RDirect
import FH.SH_BConstruct
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

theorem op_b_direct (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024) :
    OpBS A G14 P₀ c Pal :=
  OpB_raw (O := fun _ _ _ => True) (C₁ := R.mainC) (Cρ := R.rhoC P₀)
    (fun _ _ _ _ => trivial) one_pos
    (fun k _ => raw_direct (c := c.kk k) hfit hnum hc ht) (shell_dat hfit hnum)

theorem op_b19 (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024) :
    FH.X.OpB A G14 P₀ c Pal := by
  intro CH Mv
  obtain ⟨CB,hCB,h⟩ := op_b_direct (A := A) (G14 := G14) hfit hnum hc ht CH Mv
  refine ⟨CB,hCB,fun k₀ hk₀ κ hκ ε hε K => ?_⟩
  obtain ⟨d₀, ε₁, hε₁, ω, hω, h⟩ := h k₀ hk₀ κ hκ ε hε K
  exact ⟨d₀,ε₁,hε₁,ω,hω,fun k h2 hK S D m a hs =>
    h k h2 hK S D m a hs hs.ok.supp⟩

#print axioms op_b_direct
#print axioms op_b19
end FH.QG.SH
