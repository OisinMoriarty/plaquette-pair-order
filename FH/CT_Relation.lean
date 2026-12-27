import FH.CT_Fzero
import FH.R6_PmC
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

open FH.CN FH.C
variable {R₀ R : ℝ}
local notation "F₁" => F0B b ε P hor d J κ g
local notation "F₂" => F0B b ε P hor e K κ g
local notation "M₁" => pmC d J P hor
local notation "M₂" => pmC e K P hor
variable {I : LocI (pmC d J P hor) (pmC e K P hor) g R₀ R}


structure Compatible (a : Gate d J e K) (I : LocI (M₁) (M₂) g R₀ R) : Prop where
  space : a.Spare
  cov : ∀ c ∈ I.W, c.1 ∈ a.nodes.X
  map : I.φ = a.phi
  mark : ∀ G G', a.MR G G' → I.MR G G'
  probe : ∀ S, S ⊆ I.W → ∀ p p', I.HR S p p' →
    a.Probe S p.1.1 p'.1.1 ∧ a.rev.Probe (S.image a.phi) p'.1.1 p.1.1

def Rel (a : Gate d J e K) (I : LocI (M₁) (M₂) g R₀ R)
    (Z : (F₁).ι) (Z' : (F₂).ι) : Prop :=
  SZr d J Z.val ⊆ I.W ∧ Z'.val = Z.val.image a.nodes.u

namespace Compatible

variable (u : a.Compatible I)
include u

lemma is_cov {S : Finset (Sl d × Fin J)} (h : SZr d J S ⊆ I.W) : a.Covers S :=
  fun c hc => u.cov c (h hc)

lemma cover_image : I.W' = I.W.image a.phi := by
  rw [← I.img,u.map]
  exact congrArg (fun i => @Finset.image _ _ i a.phi _) (Subsingleton.elim _ _)

lemma is_cov' {S : Finset (Sl e × Fin K)} (h : SZr e K S ⊆ I.W') : a.rev.Covers S := by
  intro c hc
  have m := h hc
  rw [u.cover_image] at m
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 m
  rw [a.nodes_rev]
  exact a.nodes.forth _ (u.cov _ hx)

lemma pair (hD : D.Good) :
    BRel (a.Rel (b:=b) (ε:=ε) (κ:=κ) I)
      (fun Z => (SZr d J Z.val) ⊆ I.W) (fun Z' => (SZr e K Z'.val) ⊆ I.W') := by
  constructor
  · intro Z h
    obtain ⟨Z',e₁⟩ := makeLabel hD Z (u.is_cov h)
    exact ⟨Z',h,e₁⟩
  · intro Z' h
    have c := u.is_cov' h
    obtain ⟨Z,e₁⟩ := makeLabel hD Z' c
    refine ⟨Z,?_,?_⟩
    · rw [e₁,sz_img c]
      apply Finset.image_subset_iff.2
      intro x hx
      have m := h hx
      rw [u.cover_image] at m
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 m
      rwa [cell_back (u.cov _ hy)]
    · rw [e₁,← show a.rev.rev = a from a.rev_rev]
      simpa using (rtn c.sub).symm
  · intro Z U V p q
    exact Subtype.ext (p.2.trans q.2.symm)
  · intro Z U V p q
    apply Subtype.ext
    rw [← rtn (u.is_cov p.1).sub,← rtn (u.is_cov q.1).sub,← p.2,← q.2]

end Compatible
end Gate
#print axioms Gate.Compatible.pair
end FH.CT
