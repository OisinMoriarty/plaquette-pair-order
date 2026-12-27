import FH.CT_Relation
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


namespace Compatible
variable (u : a.Compatible I)
include u

set_option maxHeartbeats 600000 in
theorem labels (hD : D.Good) (Z : (F₁).ι) (Z' : (F₂).ι) (v : a.Rel I Z Z') :
    LR I ((famC (F₁)).lab Z) ((famC (F₂)).lab Z') := by
  rcases Z with ⟨A,m⟩
  rcases Z' with ⟨A',m'⟩
  have hx := u.is_cov v.1
  have hA : A' = A.image a.nodes.u := v.2
  subst A'
  refine ⟨v.1,?_,?_,(card hx.sub).symm,F0B_inside b ε P hor d J κ g _,?_⟩
  · rw [u.map]
    refine (sz_img hx).trans ?_
    exact congrArg (fun i => @Finset.image _ _ i a.phi _) (Subsingleton.elim _ _)
  · obtain ⟨x,mx⟩ := m.1
    exact ⟨(x,none),node_mem.2 mx⟩
  · refine ⟨a.link b ε hor A,Equiv.refl Empty,TrC_link hD hx.sub m.2.2.1 m.2.2.2,
        fun k => Empty.elim k,?_⟩
    intro θ θ' h
    refine ⟨u.mark _ _ (link.marks h u.space hx),?_⟩
    intro s s' _ p p' hp y
    obtain ⟨r,l⟩ := u.probe _ v.1 p p' hp
    exact link.value h P κ y r (by rw [sz_img hx]; exact l)

theorem family (hD : D.Good) :
    FR I (famC (F₁)) (famC (F₂)) (a.Rel I) :=
  ⟨u.pair hD,u.labels hD⟩

end Compatible
end Gate
#print axioms Gate.Compatible.family
end FH.CT
