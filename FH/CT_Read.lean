import FH.CT_Evolution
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

variable {X Y : Finset (RC d J)} {η : Hs d} {η' : Hs e}
    {x : Pl d} {t : ℝ} {a : Ac d}


lemma point_in {t : ℝ} (h : A.t.Band t) : A.start < t ∧ t ≤ A.finish :=
  ⟨by unfold start; linarith [h.1],h.2⟩

lemma point_dom {t : ℝ} (h : A.t.Band t) : 0 < t ∧ t < J :=
  ⟨A.endpts.1.trans (point_in h).1,(point_in h).2.trans_lt A.endpts.2.2⟩

lemma point_map (B : Tile e K L) (x : Pl d) (h : A.t.Band t) :
    (A.gate B).phi (cellR (x,t)) = cellR (A.s.xy B.s x,t+A.t.off B.t) := by
  have h1 : (1:ℝ) ≤ t := by have := A.t.bounds; linarith [h.1]
  exact (A.spare B).point _ (Int.le_floor.2 (by exact_mod_cast h1))
    (Int.floor_lt.2 (by exact_mod_cast (point_dom h).2))

def Read (A : Tile d J L) (B : Tile e K L) (X : Finset (RC d J)) (η : Hs d) (η' : Hs e) :=
  ∀ x t, 0 < t → t < (J:ℝ) → cellR (x,t) ∈ X →
    vl η x t = vl η' (A.s.xy B.s x) (t+A.t.off B.t) ∧ ∀ a : Ac d,
    At a x → (t,a) ∈ acs η → A.Safe a ∧ A.tick B (t,a) ∈ acs η'

structure Rel (A : Tile d J L) (B : Tile e K L) (X : Finset (RC d J))
    (η : Hs d) (η' : Hs e) : Prop where
  sub : X ⊆ A.W
  fwd : A.Read B X η η'
  rev : B.Read A (X.image (A.gate B).phi) η' η

lemma Read.mono (h : A.Read B X η η') (s : Y ⊆ X) : A.Read B Y η η' :=
  fun x t p q m => h x t p q (s m)

lemma Rel.mono (h : A.Rel B X η η') (s : Y ⊆ X) : A.Rel B Y η η' :=
  ⟨s.trans h.sub,h.fwd.mono s,h.rev.mono (Finset.image_subset_image s)⟩

lemma Rel.symm (h : A.Rel B X η η') :
    B.Rel A (X.image (A.gate B).phi) η' η :=
  ⟨img_sub B h.sub,h.rev,by rw [img_back B h.sub]; exact h.fwd⟩

lemma Read.probe (h : A.Read B X η η') : (A.gate B).Probe X η η' := by
  intro x t p q m _ _
  refine ⟨(h x t p q m).1,?_⟩
  rintro ⟨i,rfl,u,w⟩
  have y := at_iff.2 w
  obtain ⟨g,r⟩ := (h x _ p q m).2 _ y (at_acs.2 ⟨i,rfl,rfl⟩)
  obtain ⟨j,u₁,u₂⟩ := at_acs.1 r
  refine ⟨j,u₁,?_,?_⟩
  · rw [u₂,marker,u]
  · rw [u₂]; exact at_iff.1 (g.touched B y)

end Tile
#print axioms Tile.Read.probe
end FH.CT
