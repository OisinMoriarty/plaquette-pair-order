import FH.CT_Foot
import FH.PE_Msr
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


def area (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) (Z : Finset (Sl d × Fin J)) :
    Set (Ysy b ε hor d).Ω :=
  {p | (Valid true p ∧ foot 1 J p = Z) ∧ p.2 ∈ Simp p.1.1 J}

theorem area_m : MeasurableSet (area b ε hor d J Z) :=
  (FH.PC.foot_meas J Z).inter (MeasurableSpace.measurableSet_iInf.2 fun c => simp_meas c.1 J)

lemma area_ref :
    PC.refZ b ε hor d J Z = ((Y₁).ref J).restrict (area b ε hor d J Z) := by
  unfold PC.refZ
  rw [mul_one]
  apply Measure.restrict_congr_set
  filter_upwards [PC.ref_simp (Y₁) J] with ω hw
  exact propext ⟨fun a => ⟨a,hw⟩,fun a => a.1⟩

lemma area_ae :
    ∀ᵐ ω ∂(PC.refZ b ε hor d J Z), ω ∈ area b ε hor d J Z :=
  by rw [area_ref]; exact ae_restrict_mem area_m

lemma room (hD : D.Good) (hz : Z ⊆ a.nodes.X) (h : ω ∈ area b ε hor d J Z) :
    Room a b ε hor ω := ⟨hD,h.1.1,h.2, h.1.2 ▸ hz⟩

lemma mem_moved (hD : D.Good) (hz : Z ⊆ a.nodes.X) (h : ω ∈ area b ε hor d J Z) :
    a.move b ε hor ω ∈ area b ε hor e K (Z.image a.nodes.u) := by
  have c := room hD hz h
  exact ⟨⟨c.valid,by rw [c.foot_image,h.1.2]⟩,c.simplex⟩

theorem image_area (hD : D.Good) (hz : Z ⊆ a.nodes.X) :
    a.move b ε hor '' area b ε hor d J Z = area b ε hor e K (Z.image a.nodes.u) := by
  ext ω'
  constructor
  · rintro ⟨ω,w,rfl⟩
    exact mem_moved hD hz w
  · intro hw
    have hs : Z.image a.nodes.u ⊆ a.rev.nodes.X := by
      rw [a.nodes_rev]
      exact Finset.image_subset_iff.2 fun _ h => a.nodes.forth _ (hz h)
    have g := room hD hs hw
    refine ⟨a.rev.move b ε hor ω',?_,by simpa using g.round_trip⟩
    have m := mem_moved hD hs hw
    rw [a.nodes_rev,Finset.image_image,show Z.image (a.nodes.rev.u ∘ a.nodes.u) = Z from
      (Finset.image_congr (g:=id) fun _ hx => a.nodes.vu _ (hz hx)).trans Finset.image_id] at m
    exact m

end Gate

#print axioms Gate.image_area
#print axioms Gate.area_ref
end FH.CT
