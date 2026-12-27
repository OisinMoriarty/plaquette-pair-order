import FH.CT_Area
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


theorem slice (hD : D.Good) (hz : Z ⊆ a.nodes.X) (c : (Y₁).Disc)
    (B : Set (Fin c.1 → ℝ)) (hB : MeasurableSet B)
    (hp : ∀ u ∈ B, (⟨c,u⟩ : (Y₁).Ω) ∈ area b ε hor d J Z) :
    (Y₂).ref K ((fun u => a.move b ε hor ⟨c,u⟩) '' B) = volume B ∧
    MeasurableSet ((fun u => a.move b ε hor ⟨c,u⟩) '' B) := by
  let g : Fin c.1 → ℝ := fun _ => a.k
  let f := MeasurableEquiv.addRight g
  have h := f.measurableEmbedding
  have m := h.measurableSet_image.2 hB
  have im := PE.ref_im (Y:=Y₂) K (a.disc b ε hor c) (f '' B) m (by
    rintro _ ⟨u,hu,rfl⟩
    exact (room hD hz (hp u hu)).simplex)
  have v : volume (f '' B) = volume B := by
    calc _ = volume (f ⁻¹' (f '' B)) := (measure_preimage_add_right volume g _).symm
         _ = _ := by rw [Set.preimage_image_eq _ f.injective]
  erw [Set.image_image] at im
  exact ⟨im.1.trans v,im.2⟩

theorem map_ref (hD : D.Good) (hz : Z ⊆ a.nodes.X) :
    (PC.refZ b ε hor d J Z).map (a.move b ε hor) =
    PC.refZ b ε hor e K (Z.image a.nodes.u) := by
  ext E hE
  have hf := a.move_meas b ε hor
  rw [area_ref, area_ref, Measure.map_apply hf hE, Measure.restrict_apply (hf hE),
    Measure.restrict_apply hE, PC.ref_ap (Y₁) _ _ ((hf hE).inter area_m)]
  let B : ∀ c : (Y₁).Disc, Set (Fin c.1 → ℝ) := fun c =>
    Sigma.mk (β:=fun c : (Y₁).Disc => Fin c.1 → ℝ) c ⁻¹'
      ((a.move b ε hor) ⁻¹' E ∩ area b ε hor d J Z)
  have m : ∀ c, MeasurableSet (B c) := fun c => PC.mk_me _ c ((hf hE).inter area_m)
  have k := fun c => slice hD hz c (B c) (m c) (fun _ hu => hu.2)
  let A := fun c => (fun u => a.move b ε hor ⟨c,u⟩) '' B c
  have g : ∀ c, (volume.restrict (Simp c.1 J)) (B c) = (Y₂).ref K (A c) := by
    intro c
    rw [(k c).1,Measure.restrict_apply (m c),Set.inter_eq_left.2 (show B c ⊆ _ from fun _ hu => hu.2.2)]
  refine (tsum_congr g).trans ?_
  rw [← measure_iUnion (fun i j ne => ?_) (fun c => (k c).2)]
  · congr 1
    ext y
    rw [Set.mem_iUnion,← image_area hD hz]
    constructor
    · rintro ⟨c,u,hu,rfl⟩
      exact ⟨hu.1,_,hu.2,rfl⟩
    · rintro ⟨hE,⟨c,u⟩,ha,rfl⟩
      exact ⟨c,u,⟨hE,ha⟩,rfl⟩
  · apply Set.disjoint_left.2
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    have eq := congrArg (a.rev.move b ε hor) e
    dsimp only at eq
    rw [(room hD hz hv.2).round_trip,(room hD hz hu.2).round_trip] at eq
    exact ne (congrArg Sigma.fst eq.symm)

end Gate

#print axioms Gate.map_ref
end FH.CT
