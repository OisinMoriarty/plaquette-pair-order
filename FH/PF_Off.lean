/-
FH.PF_Off: **equal exterior records: same path and markers off the cube**, for `pmC` (`offC`; "the remaining functions are functions of the exterior record", Step 3 of Theorem C.5). No axioms, no `sorry`.
-/
import FH.R6_LocR
import FH.R6_Cut
open MeasureTheory FH.C FH.PA FH.PB FH.R6
set_option linter.all false
noncomputable section
namespace FH.PF
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
theorem offC (P : Params) (hor : Bool) (Q : (pmC d J P hor).Cb) (ω ω' : (pmC d J P hor).Hist) (G G' : ML (pmC d J P hor)) (h : (pmC d J P hor).ext Q ω G = (pmC d J P hor).ext Q ω' G') (X : Finset (RC d J)) (hX : Disjoint X (cls' (d := d) (J := J) Q.1)) :
    Same (pmC d J P hor) agB X (ω, G) (ω', G') := by
  classical
  have h' : extC Q.1 ω.1 G = extC Q.1 ω'.1 G' := h
  have s := ext_same h'
  have hl := cb_len Q
  have nc : ∀ {z}, z ∈ X → z ∉ cls' (d := d) (J := J) Q.1 := fun hz => Finset.disjoint_left.1 hX hz
  refine ⟨⟨fun x t h0 h1 hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have hn : ¬ (inS Q.1 x ∧ inT Q.1 J t) := fun q => nc hx (FH.R5.cell_in h0 h1 q.1 q.2)
    refine ⟨(ext_vl hl ω.2 ω'.2 s h0.le ((Exp_iff Q.1 hl x h0 h1).1 hn)).1, fun a ⟨u, hu, hux⟩ => s.act _ fun q => hn ⟨hux ▸ q.2 u hu, q.1⟩⟩
  · exact s.wd x fun q => nc hx (cell_cl le_rfl dpos q.1 (le_of_lt q.2))
  · have e : (G.filter fun z => ¬ 0 < dep Q.1 z.cell) = G'.filter fun z => ¬ 0 < dep Q.1 z.cell := congrArg (fun e : ExB d J => e.2.2.2) h'
    have e2 := congrArg (fun F : Finset (MkB d J) => F.filter fun z => z.cell ∈ X) e
    simp only [Finset.filter_filter] at e2
    have e3 : ∀ G : Finset (MkB d J), (G.filter fun z => ¬ 0 < dep Q.1 z.cell ∧ z.cell ∈ X) = G.filter fun z => z.cell ∈ X := fun G =>
      Finset.filter_congr fun z _ => ⟨fun h => h.2, fun hz => ⟨fun q => nc hz (dep_cls q), hz⟩⟩
    rw [e3, e3] at e2; convert e2 using 2
end FH.PF
#print axioms FH.PF.offC
