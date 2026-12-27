import FH.CT_Slot
import FH.CT_Hop
import FH.CT_Spec
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

/-- The only input about a spatial identification needed to transport the one-layer
operators. The rectangular matrix can carry arbitrary fermion ordering signs. -/
structure Lift (a : Frame S T) (o : S → ℕ) (o' : T → ℕ)
    (R : Matrix (S → Loc) (T → Loc) ℂ) : Prop where
  hop : ∀ x ∈ a.X, ∀ y ∈ a.X, ∀ i j, IT R ((cOp o x i)ᴴ * cOp o y j)
    ((cOp o' (a.u x) i)ᴴ * cOp o' (a.u y) j)
  emb : ∀ x ∈ a.X, ∀ O, EvL O → IT R (HI.emb x O) (HI.emb (a.u x) O)

namespace Lift
variable {a : Frame S T} {o : S → ℕ} {o' : T → ℕ}
    {R : Matrix (S → Loc) (T → Loc) ℂ}

theorem ordered (hD : D.Good) (h : a.Ordered o o') :
    Lift a o o' (a.R D) := by
  have c : ∀ x ∈ a.X, ∀ i, IT (a.R D) (cOp o x i) (cOp o' (a.u x) i) :=
    fun x hx i => (Frame.JW_it h hD hx).mul (Frame.emb_it hx (cLoc i))
  exact ⟨fun x hx y hy i j => (c _ hx i).star.mul (c _ hy j),
    fun _ hx O _ => Frame.emb_it hx O⟩

variable (h : Lift a o o' R) (hD : D.Good)
include h
theorem raw {x : S} (hx : x ∈ a.X) : IT R (hRaw o x) (hRaw o' (a.u x)) := by
  unfold hRaw
  apply IT.add
  · apply IT.neg
    refine IT.sum fun j _ => IT.sum fun σ _ => IT.add (h.hop _ hx _ hx _ _) ?_
    exact (h.hop _ hx _ hx _ _).star
  · apply IT.smul
    exact IT.sum fun _ _ => (h.hop _ hx _ hx _ _).mul (h.hop _ hx _ hx _ _)

theorem hx {x : S} (hx : x ∈ a.X) : IT R (D.hx o x) (D.hx o' (a.u x)) :=
  ((h.raw hx).sub (IT.one.smul _)).sub ((h.emb _ hx _ (ev_diag _)).smul _)

theorem RX {X : Finset S} (hs : X ⊆ a.X) :
    IT R (D.RX o X) (D.RX o' (X.image a.u)) := by
  unfold Local.RX
  apply IT.fc _ (Herm.sum _ fun x => hx_herm _ _ x) (Herm.sum _ fun x => hx_herm _ _ x)
  rw [Finset.sum_image (a.inj.mono (show (X : Set S) ⊆ a.X from hs))]
  exact IT.sum fun x hx => h.hx (hs hx)

include hD
theorem PX {X : Finset S} (hs : X ⊆ a.X) :
    IT R (D.PX X) (D.PX (X.image a.u)) := by
  induction X using Finset.induction_on with
  | empty => rw [Finset.image_empty,PX_emp,PX_emp]; exact IT.one
  | insert x X hx ih =>
    obtain ⟨hx',hs'⟩ := Finset.insert_subset_iff.1 hs
    have nx : a.u x ∉ X.image a.u := by
      intro hz
      obtain ⟨y,hy,e⟩ := Finset.mem_image.1 hz
      exact hx (a.inj (hs' hy) hx' e ▸ hy)
    rw [PX_ins hD hx,Finset.image_insert,PX_ins hD nx]
    exact (h.emb x hx' _ (ev_p hD)).mul (ih hs')

theorem QX {X : Finset S} (hs : X ⊆ a.X) :
    IT R (D.QX X) (D.QX (X.image a.u)) := IT.one.sub (h.PX hD hs)
end Lift

#print axioms Lift.ordered
#print axioms Lift.RX
#print axioms Lift.PX
end FH.CT
