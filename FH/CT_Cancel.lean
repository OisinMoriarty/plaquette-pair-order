import FH.CT_Units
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


lemma xy_back (B : Tile e K L) {x : Pl d} (h : x ∈ A.s.sites) :
    B.s.xy A.s (A.s.xy B.s x) = x :=
  (A.s.spatial B.s).vu _ h

lemma anchor_back (B : Tile e K L) {x : Site} (hx : x ∈ (FHG.tbox d 1).sites)
    (h : tp d x ∈ A.s.sites) : B.anchor A (A.anchor B x) = x := by
  rw [anchor,anchor,tp_unp,xy_back B h,unp_tp hx]

lemma Safe.carry_back (B : Tile e K L) {x : EvT d} (h : A.Safe (.inl x)) :
    B.carry A (A.carry B x) = x := by
  rcases x with ⟨x,hx⟩
  have ok := evo_mem.1 hx
  apply Subtype.ext
  cases x with
  | pin x m p =>
    have g : tp d x ∈ A.s.sites := h (_,m,p) List.mem_cons_self
    simp only [carry,bear,anchor_back B ok.1 g]
  | move x b m n p q =>
    have g : tp d x ∈ A.s.sites := h (_,m,p) List.mem_cons_self
    simp only [carry,bear,anchor_back B ok.1 g]

lemma Safe.act_back (B : Tile e K L) {a : Ac d} (h : A.Safe a) :
    B.act A (A.act B a) = a := by
  cases a with
  | inl x => rw [act,act,h.carry_back]
  | inr p =>
    rw [act,act,List.map_map]
    have u : p.1.map (B.single A ∘ A.single B) = p.1.map id :=
      List.map_congr_left fun _ hx => Prod.ext (xy_back B (h _ hx)) rfl
    rw [u,List.map_id]

lemma tick_back (B : Tile e K L) {x : ℝ × Ac d} (h : A.Safe x.2) :
    B.tick A (A.tick B x) = x := by
  simp [tick,h.act_back B,Axis.off_neg A.t B.t]

lemma amp (A : Tile d J L) (B : Tile e K L) (P : Params) (g : ℝ) (a : Ac d) :
    am P g (A.act B a) = am P g a := by
  rcases a with ⟨_|_,_⟩|_ <;> rfl

lemma tilt (A : Tile d J L) (B : Tile e K L) (hor : Bool) (y : C.Fld) (a : Ac d) :
    ta hor y (A.act B a) = ta hor y a := by
  rcases a with ⟨_|_,_⟩|_ <;> rfl

end Tile
#print axioms Tile.Safe.act_back
end FH.CT
