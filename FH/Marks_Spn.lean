/-
A per-edge estimate on all distinct cells read by the starting marks.
No assumption about generic times or about a positive-measure choice of labels.
-/
import FH.Marks_Cover
import FH.R6_PmC
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Prim
open FH.R6 Classical
variable {d J : ℕ} [NeZero d] [NeZero J]

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}

variable {P : Params} {g κ : ℝ} {X : Finset (RC d J)} {G : Finset (MkB d J)}

theorem spn_covered (hs : Spn (F0B b ε P hor d J κ g) X G)
    {z : MkB d J} (hz : z ∈ G) : Covered G z.cell := by
  obtain ⟨I,h,_,rfl⟩ := hs
  obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨w,G',s,y,hy⟩ := (h p hp).2
  have he : (if cfg b ε hor d J p.1.1 p.2.1 then
      f0 b ε P hor d J κ p.1.1 w.1 p.2.1 y else 0) ≠ 0 := hy
  have hc : cfg b ε hor d J p.1.1 p.2.1 := by
    by_contra h
    exact he (if_neg h)
  obtain ⟨a,ha,hb⟩ := covered (χ:=(orient p.2).2) hc hz
  obtain ⟨haf,hah⟩ := Finset.mem_filter.mp ha
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,haf⟩,hah⟩,hb⟩

theorem spn_card (hs : Spn (famC (F0B b ε P hor d J κ g)) X G) :
    (G.image MkB.cell).card ≤ 20 * (pmC d J P hor).kE G := by
  have hsub : G.image MkB.cell ⊆ (heads G).biUnion fun a => band a.cell := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr (spn_covered (b:=b) (ε:=ε) (P:=P) (hor:=hor)
      (κ:=κ) (g:=g) hs hz)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _a ∈ heads G, 20 := Finset.sum_le_sum fun a _ => band_card a.cell
    _ = 20 * (heads G).card := by simp [mul_comm]
    _ = _ := rfl

theorem spn_no_edges (hs : Spn (famC (F0B b ε P hor d J κ g)) X G) :
    (pmC d J P hor).kE G = 0 ↔ G = ∅ := by
  constructor
  · intro h
    have hc := spn_card hs
    rw [h,mul_zero,Nat.le_zero,Finset.card_eq_zero,Finset.image_eq_empty] at hc
    exact hc
  · intro h
    subst G
    change (heads (∅ : Finset (MkB d J))).card = 0
    simp [heads]

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.spn_card
#print axioms FH.RiskH.Prim.spn_no_edges

