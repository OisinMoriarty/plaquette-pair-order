/-
The primitive labels correspond under the chart between two tiles. The window
condition on the markers comes from `F0B_inside` on both sides.
-/
import FH.CT_Isom
import FH.CT_Family
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6 FH.CN FH.C
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}
variable {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params} {κ g R₁ R₂ : ℝ}
local notation "F₁" => F0B b ε P hor d J κ g
local notation "F₂" => F0B b ε P hor e K κ g
variable (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J) (h' : 200*R₂ ≤ min (e:ℝ) K)

/-- corresponding primitive labels -/
def Lab (A : Tile d J L) (B : Tile e K L) (Z : (F₁).ι) (Z' : (F₂).ι) : Prop :=
  SZr d J Z.val ⊆ A.W ∧ Z'.val = Z.val.image (A.gate B).nodes.u

lemma is_cov {S : Finset (Sl d × Fin J)} (B : Tile e K L) (u : SZr d J S ⊆ A.W) : (A.gate B).Covers S :=
  fun _ hc => cov B (u hc)

lemma pair (hD : D.Good) : BRel (A.Lab (b:=b) (ε:=ε) (hor:=hor) (P:=P) (κ:=κ) (g:=g) B)
    (fun Z => SZr d J Z.val ⊆ A.W) (fun Z' => SZr e K Z'.val ⊆ B.W) := by
  constructor
  · intro Z u
    obtain ⟨Z',q⟩ := Gate.makeLabel hD Z (is_cov B u)
    exact ⟨Z',u,q⟩
  · intro Z' u
    have c : (A.gate B).rev.Covers Z'.val := by rw [gate_rev]; exact is_cov A u
    obtain ⟨Z,q⟩ := Gate.makeLabel hD Z' c
    refine ⟨Z,?_,?_⟩
    · rw [q,Gate.sz_img c,gate_rev]
      exact img_sub A u
    · rw [q,← show (A.gate B).rev.rev = A.gate B from (A.gate B).rev_rev]
      simpa using (Gate.rtn c.sub).symm
  · intro Z U V p q
    exact Subtype.ext (p.2.trans q.2.symm)
  · intro Z U V p q
    apply Subtype.ext
    rw [← Gate.rtn (is_cov B p.1).sub,← Gate.rtn (is_cov B q.1).sub,← p.2,← q.2]

set_option maxHeartbeats 800000 in
theorem labels (hD : D.Good) (Z : (F₁).ι) (Z' : (F₂).ι) (v : A.Lab B Z Z') :
    LR (A.iso B P hor (g:=g) h₃ h h') ((famC (F₁)).lab Z) ((famC (F₂)).lab Z') := by
  rcases Z with ⟨U,m⟩
  rcases Z' with ⟨U',m'⟩
  have hx := is_cov B v.1
  have hA : U' = U.image (A.gate B).nodes.u := v.2
  subst U'
  have im : SZr e K (U.image (A.gate B).nodes.u) = (SZr d J U).image (A.gate B).phi := Gate.sz_img hx
  refine ⟨v.1,?_,?_,(Gate.card hx.sub).symm,F0B_inside b ε P hor d J κ g _,?_⟩
  · refine im.trans ?_
    exact congrArg (fun i => @Finset.image _ _ i (A.gate B).phi _) (Subsingleton.elim _ _)
  · obtain ⟨x,mx⟩ := m.1
    exact ⟨(x,none),Gate.node_mem.2 mx⟩
  · refine ⟨(A.gate B).link b ε hor U,Equiv.refl Empty,Gate.TrC_link hD hx.sub m.2.2.1 m.2.2.2,
        fun k => Empty.elim k,?_⟩
    intro θ θ' l
    have mm := Gate.link.marks l (spare A B) hx
    have mb := mm.2
    rw [gate_rev] at mb
    refine ⟨⟨mm.1,mb,fun z hz => v.1 (F0B_inside b ε P hor d J κ g ⟨U,m⟩ θ z hz),fun z hz => ?_⟩,?_⟩
    · have := F0B_inside b ε P hor e K κ g ⟨_,m'⟩ θ' z hz
      have w : z.cell ∈ SZr e K (U.image (A.gate B).nodes.u) := this
      rw [im] at w
      exact img_sub B v.1 w
    intro s s' _ p p' hp y
    have r : A.Rel B (SZr d J U) p.1.1 p'.1.1 := hp.rel
    have r' := r.rev.probe
    rw [← gate_rev A B] at r'
    exact Gate.link.value l P κ y r.fwd.probe (by rw [im]; exact r')

theorem family (hD : D.Good) :
    FR (A.iso B P hor (g:=g) h₃ h h') (famC (F₁)) (famC (F₂))
      (A.Lab (b:=b) (ε:=ε) (hor:=hor) (P:=P) (κ:=κ) (g:=g) B) :=
  ⟨pair hD,labels h₃ h h' hD⟩

end Tile
#print axioms Tile.family
end FH.CT
