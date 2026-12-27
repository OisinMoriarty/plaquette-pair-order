/-
The local isomorphism of the actual path models between two tiles.
-/
import FH.CT_Wall
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6 FH.CN
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}
variable {Q Q' : Box} {X Y : Finset (RC d J)}
open Classical

def Marked (A : Tile d J L) (B : Tile e K L) (X : Finset (RC d J)) (G : Finset (MkB d J))
    (G' : Finset (MkB e K)) : Prop := ∀ z ∈ G, z.cell ∈ X → See G' ((A.gate B).tok (token z))

structure HR (A : Tile d J L) (B : Tile e K L) (X : Finset (RC d J))
    (p : HB d J × Finset (MkB d J)) (p' : HB e K × Finset (MkB e K)) : Prop where
  rel : A.Rel B X p.1.1 p'.1.1
  fwd : A.Marked B X p.2 p'.2
  rev : B.Marked A (X.image (A.gate B).phi) p'.2 p.2

variable {p : HB d J × Finset (MkB d J)} {p' : HB e K × Finset (MkB e K)}

lemma HR.mono (h : A.HR B Y p p') (s : X ⊆ Y) : A.HR B X p p' :=
  ⟨h.rel.mono s,fun z m u => h.fwd z m (s u),fun z m u => h.rev z m (Finset.image_subset_image s u)⟩

lemma HR.symm (h : A.HR B X p p') : B.HR A (X.image (A.gate B).phi) p' p := by
  refine ⟨h.rel.symm,h.rev,?_⟩
  rw [img_back B h.rel.sub]; exact h.fwd

lemma HR.has (h : A.HR B X p p') :
    (∃ z ∈ p.2, z.cell ∈ X) ↔ ∃ z ∈ p'.2, z.cell ∈ X.image (A.gate B).phi := by
  constructor
  · rintro ⟨z,m,u⟩
    obtain ⟨y,hy,q⟩ := h.fwd z m u
    have c : y.cell = (A.gate B).phi z.cell := congrArg Prod.fst q
    exact ⟨y,hy,by rw [c]; exact Finset.mem_image_of_mem _ u⟩
  · rintro ⟨z,m,u⟩
    obtain ⟨y,hy,q⟩ := h.rev z m u
    have c : y.cell = (B.gate A).phi z.cell := congrArg Prod.fst q
    obtain ⟨x,hx,r⟩ := Finset.mem_image.1 u
    refine ⟨y,hy,?_⟩
    rw [c,← r]
    have := undo B (mem.1 (h.rel.sub hx)).wide
    rwa [this]

lemma edge {z : MkB d J} {y : MkB e K} (h : token y = (A.gate B).tok (token z)) : y.isEd = z.isEd := by
  have r : role y = (role z).slide (A.gate B).k := congrArg Prod.snd h
  cases z <;> cases y <;> first | rfl | (simp [role,Role.slide] at r)

lemma plain (q : A.CR B Q Q') (h : A.HR B (cls' Q) p p')
    (u : plB Q (extC Q p.1.1 p.2)) : plB Q' (extC Q' p'.1.1 p'.2) := by
  intro z hz ed c
  obtain ⟨m,n⟩ := Finset.mem_filter.1 hz
  have c₀ := c
  rw [q.cell.2] at c
  obtain ⟨y,hy,r⟩ := h.rev z m c
  have cc : y.cell = (B.gate A).phi z.cell := congrArg Prod.fst r
  have iy : y.cell ∈ cls' Q := by
    rw [cc,q.symm.cell.2]; exact Finset.mem_image_of_mem _ c₀
  refine u y (Finset.mem_filter.2 ⟨hy,?_⟩) ((edge r).trans ed) iy
  have k := q.symm.1.depth A (mem.1 (q.symm.cell.1 c₀)).wide
  rw [← q.symm.2.2] at k
  rw [cc,k]; exact n

lemma admits (P : Params) (g : ℝ) (q : A.CR B Q Q') (h : A.HR B (cls' Q) p p') :
    adC P g Q (extC Q p.1.1 p.2) ↔ adC P g Q' (extC Q' p'.1.1 p'.2) := by
  have w := wall_admitted (P:=P) (H:=FHG.Hof g) h.rel q (Finset.Subset.refl _) p.2 p'.2
  have hs : B.HR A (cls' Q') p' p := by rw [q.cell.2]; exact h.symm
  constructor
  · rintro ⟨_,a,b⟩; exact ⟨Rok_ext _ _ _,plain q h a,w.1 b⟩
  · rintro ⟨_,a,b⟩; exact ⟨Rok_ext _ _ _,plain q.symm hs a,w.2 b⟩

/-- **the chart**: all clauses of LocI -/
def iso (A : Tile d J L) (B : Tile e K L) (P : Params) (hor : Bool) {g R₁ R₂ : ℝ} (h₃ : 3000 ≤ R₁)
    (h : 200*R₂ ≤ min (d:ℝ) J) (h' : 200*R₂ ≤ min (e:ℝ) K) :
    LocI (pmC d J P hor) (pmC e K P hor) g R₁ R₂ where
  W := A.W
  W' := B.W
  φ := (A.gate B).phi
  inj := inj A B
  img := (congrArg (fun i => @Finset.image _ _ i (A.gate B).phi A.W) (Subsingleton.elim _ _)).trans (img A B)
  AR := A.AR B
  HR := A.HR B
  MR := A.MR B
  CR Q Q' := A.CR B Q.1 Q'.1
  HRm _ _ _ _ s u := HR.mono u s
  has X p p' _ u := by
    refine (HR.has u).trans ?_
    exact iff_of_eq (congrArg (fun S => ∃ z ∈ p'.2, z.cell ∈ S)
      (congrArg (fun i => @Finset.image _ _ i (A.gate B).phi X) (Subsingleton.elim _ _)))
  B1 := by
    rintro a _ ρ ⟨i,rfl⟩ u
    exact (balls B i u).trans (congrArg (fun j => @Finset.image _ _ j (A.gate B).phi _) (Subsingleton.elim _ _))
  B2 := by
    rintro a _ ρ ⟨i,rfl⟩ u
    exact ball_back i u
  bary X s n := ⟨bary_inside s n,
    (congrArg (fun j => baryC (@Finset.image _ _ j (A.gate B).phi X)) (Subsingleton.elim _ _)).trans (bary_map B s n)⟩
  M0 := MR.empty A B
  Mu G G' H H' a b := by
    have := MR.union a b
    convert this
  cc Q Q' q := ⟨q.cell.1,q.cell.2.trans
    (congrArg (fun i => @Finset.image _ _ i (A.gate B).phi _) (Subsingleton.elim _ _))⟩
  nT _ _ _ := rfl
  tr a a' R i r₁ r₂ s n := trials P hor i (h₃.trans r₁) ((by linarith : 200*R ≤ 200*R₂).trans h)
    ((by linarith : 200*R ≤ 200*R₂).trans h') s n
  adm Q Q' p p' q u := admits P g q u
  wi Q Q' p p' y q u := field_eq u.rel q (Finset.Subset.refl _) p.1.2 p'.1.2 P hor y
  ker Q Q' X p p' G G' q s _ u m hG F F' hF :=
    kernel u.rel q s m hG P g p.2 p'.2 fun γ γ' r =>
      hF γ γ' ⟨r,fun z hz _ => m.send z hz,fun z hz _ => m.back z hz⟩
end Tile
#print axioms Tile.iso
end FH.CT
