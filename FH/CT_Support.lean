import FH.CT_Route
import FH.CT_Lift
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Route

variable {s t : FHG.Shape} {a : Frame s.V t.V}
    {R : Matrix (s.V → Loc) (t.V → Loc) ℂ} {b : SBas D}
    {p : (s.V → Loc) × (s.V → Loc)} {q : (t.V → Loc) × (t.V → Loc)}
    {α β : s.V → b.Λ} {α' β' : t.V → b.Λ}

variable {r : Route s t}

structure Carries (r : Route s t) (R : Matrix (s.V → Loc) (t.V → Loc) ℂ)
    (A : As s) (B : As t) : Prop where
  sub : A.1 ⊆ r.fr.X
  img : B.1 = A.1.image r.fr.u
  op : IT R A.2 B.2

variable {A C : As s} {B E : As t}

theorem Carries.bracket (h : Carries r R A B) (g : Carries r R C E) :
    Carries r R (br s A C) (br t B E) := by
  have dis : Disjoint B.1 E.1 ↔ Disjoint A.1 C.1 := by
    rw [h.img,g.img,Finset.disjoint_left,Finset.disjoint_left]
    constructor
    · exact fun d x hx hx' => d (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hx')
    · intro d z ha hc
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y,hy,e⟩ := Finset.mem_image.1 hc
      exact d hx (r.fr.inj (g.sub hy) (h.sub hx) e ▸ hy)
  unfold br
  refine ⟨Finset.union_subset h.sub g.sub, by rw [Finset.image_union,h.img,g.img],?_⟩
  dsimp only
  simp only [dis]
  split
  · exact IT.zero
  · exact (h.op.mul g.op).sub (g.op.mul h.op)

theorem Carries.fold {ι κ : Type} (f : ι → κ) (M : ι → As s) (N : κ → As t) (L : List ι)
    (h : Carries r R A B) (g : ∀ p ∈ L, Carries r R (M p) (N (f p))) :
    Carries r R (L.foldl (fun C p => br s (M p) C) A)
      ((L.map f).foldl (fun C p => br t (N p) C) B) := by
  induction L generalizing A B with
  | nil => exact h
  | cons p l ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    exact ih ((g _ List.mem_cons_self).bracket h) fun q hq => g q (List.mem_cons_of_mem _ hq)

variable (hD : D.Good) (h : Lift r.fr (ord s) (ord t) R)
include hD h
theorem Carries.SX (g : Carries r R A B) :
    IT R (D.SX (ord s) A.1 A.2) (D.SX (ord t) B.1 B.2) := by
  rw [g.img]
  have m := h.RX (D := D) g.sub
  have n := h.PX hD g.sub
  exact ((m.mul g.op).mul n).sub ((n.mul g.op).mul m)

theorem Carries.off (g : Carries r R A B) :
    IT R (D.offX A.1 A.2) (D.offX B.1 B.2) := by
  rw [g.img]
  have m := h.PX hD g.sub
  have n := h.QX hD g.sub
  exact ((m.mul g.op).mul n).add ((n.mul g.op).mul m)
end Route

#print axioms Route.Carries.fold
#print axioms Route.Carries.SX
end FH.CT
