import FH.CT_Bonds
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


lemma spatial {x : Pl d} {y : Pl d} (hx : x ∈ a.xy.fr.X)
    (hy : y ∈ a.xy.fr.X) {i : Bool} (hxy : bsn (CT.link x i) = y) :
    bsn (CT.link (d:=e) (a.xy.fr.u x) i) = a.xy.fr.u y := by
  have es : Xe _ (CT.link x i) ⊆ a.xy.fr.X :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.2 (hxy.symm ▸ hy))
  have m := a.xy.finish _ es
  have t : a.xy.link (CT.link x i) = CT.link (d:=e) (a.xy.fr.u x) i :=
    Subtype.ext (Prod.ext (a.xy.start _) (a.xy.axis _))
  rw [t,hxy] at m
  exact m

lemma side {x : Pl d} {y : Pl d} (hx : x ∈ a.xy.fr.X)
    (hy : y ∈ a.xy.fr.X) {i : Fin 2} {j : Fin J}
    (hxy : (nxt (x,j) i.castSucc).1 = y) (l : Fin K) :
    (nxt (d:=e) (a.xy.fr.u x,l) i.castSucc).1 = a.xy.fr.u y := by
  rw [step_axis] at hxy ⊢
  exact spatial hx hy hxy

lemma time_next {j : Fin J} (hj : j ∈ a.clk.X)
    (hl : tj J (j.val+1) ∈ a.clk.X) :
    tj K ((a.clk.u j).val+1) = a.clk.u (tj J (j.val+1)) := by
  have e₁ := a.time _ hj
  have e₂ := a.time _ hl
  have e₃ := (a.int _ hj).2
  have e₄ := (a.int' _ (a.clk.forth _ hj)).2
  rw [PB.tj_val,if_neg e₃.ne] at e₂
  apply Fin.ext
  rw [PB.tj_val,if_neg e₄.ne]
  omega

theorem next_eq {z : Sl d × Fin J} {i : Fin 3} (hz : z ∈ a.nodes.X)
    (hn : nxt (d:=d) z i ∈ a.nodes.X) :
    nxt (d:=e) (a.nodes.u z) i = a.nodes.u (nxt (d:=d) z i) := by
  obtain ⟨x,hx⟩ := a.mem.1 hz
  obtain ⟨y,hy⟩ := a.mem.1 hn
  fin_cases i
  · exact Prod.ext (side x y (i:=0) (j:=z.2) rfl _) rfl
  · exact Prod.ext (side x y (i:=1) (j:=z.2) rfl _) rfl
  · exact Prod.ext rfl (time_next hx hy)

end Gate

#print axioms Gate.next_eq
end FH.CT
