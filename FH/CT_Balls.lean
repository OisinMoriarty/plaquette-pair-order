import FH.CT_Limit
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


lemma in_ball {x : RC d J} {p : Point} {r : ℝ} :
    x ∈ Bl p r ↔ dP d J (pos x) p ≤ r+1/2 :=
  ⟨fun m => (Finset.mem_filter.1 m).2,fun m => Finset.mem_filter.2 ⟨Finset.mem_univ _,m⟩⟩

lemma ball_eq (B : Tile e K L) {p : Point} {r : ℝ} (h : A.Inside p)
    (u : r+1/2 ≤ L+1) : Bl (A.trans B p) r = (Bl p r).image (A.gate B).phi := by
  ext x
  constructor
  · intro m
    have h' := slide B h
    have g := near h' ((in_ball.1 m).trans u)
    refine Finset.mem_image.2 ⟨_,in_ball.2 ?_,undo A g⟩
    have z := dist_eq A g h'
    rw [undo_pt] at z
    rw [z]; exact in_ball.1 m
  · intro m
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 m
    have v := in_ball.1 hy
    exact in_ball.2 ((dist_eq B (near h (v.trans u)) h).le.trans v)

lemma balls (B : Tile e K L) {p : Point} {r : ℝ} (h : A.Inside p) (u : Bl p r ⊆ A.W) :
    Bl (A.trans B p) r = (Bl p r).image (A.gate B).phi :=
  ball_eq B h (ball_lim h u).le

lemma ball_back {p : Point} {r : ℝ} (h : A.Inside p) (u : Bl (A.trans B p) r ⊆ B.W) :
    Bl p r ⊆ A.W := by
  have e := balls A (slide B h) u
  rw [undo_pt] at e
  rw [e]
  exact Finset.image_subset_iff.2 fun _ m => puts A (u m)

end Tile
#print axioms Tile.ball_back
end FH.CT
