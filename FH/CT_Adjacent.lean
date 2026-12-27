import FH.CT_Touches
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

def Focus (A : Tile d J L) (x : Pl d) : Prop := A.s.Core x.1.val ∧ A.s.Core x.2.val

lemma Focus.site {x : Pl d} (h : A.Focus x) : x ∈ A.s.sites := Axis.site.2 ⟨h.1.wide,h.2.wide⟩

lemma pad_pair {C : Axis d L} (i : Fin d)
    (h : C.Core i.val ∨ C.Core (tj d (i.val+1)).val) :
    C.Pad i.val ∧ C.Pad (tj d (i.val+1)).val := by
  rcases h with h|h
  · exact ⟨h.wide,at_next h⟩
  · have m : i.val+1 < d := by
      by_contra! n
      have e : (i.val:ℤ)+1 = d := by omega
      have p := h.wide.range
      rw [e] at p
      simp [PA.tj] at p
    have u := h.wide
    have p : C.Pad i.val := by
      rw [Gate.tj_exact (by omega) (by omega)] at h
      have := C.big
      unfold Axis.Core at h; unfold Axis.Pad; omega
    exact ⟨p,u⟩

lemma close_pair {x : Site} (hx : x ∈ (FHG.tbox d 1).sites) (b : Bool)
    (h : A.Focus (tp d x) ∨ A.Focus (tp d (nbr x b))) :
    tp d x ∈ A.s.sites ∧ tp d (nbr x b) ∈ A.s.sites := by
  rw [← unp_tp hx,tp_unp] at h ⊢
  generalize tp d x = y at *
  cases b
  · change A.Focus y ∨ A.Focus (tj d y.1.val,tj d (y.2.val+1)) at h
    change y ∈ _ ∧ (tj d y.1.val,tj d (y.2.val+1)) ∈ _
    rw [tj_plain] at h ⊢
    have g := pad_pair (C:=A.s) y.2 (h.imp And.right And.right)
    have u : A.s.Pad y.1.val := h.elim (fun v => v.1.wide) (fun v => v.1.wide)
    exact ⟨Axis.site.2 ⟨u,g.1⟩,Axis.site.2 ⟨u,g.2⟩⟩
  · change A.Focus y ∨ A.Focus (tj d (y.1.val+1),tj d y.2.val) at h
    change y ∈ _ ∧ (tj d (y.1.val+1),tj d y.2.val) ∈ _
    rw [tj_plain] at h ⊢
    have g := pad_pair (C:=A.s) y.1 (h.imp And.left And.left)
    have u : A.s.Pad y.2.val := h.elim (fun v => v.2.wide) (fun v => v.2.wide)
    exact ⟨Axis.site.2 ⟨g.1,u⟩,Axis.site.2 ⟨g.2,u⟩⟩

end Tile
#print axioms Tile.close_pair
end FH.CT
