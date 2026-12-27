/-
Projection is injective on small supports and unique when a common root cell is fixed.
-/
import FH.CY_QProj
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

theorem Tiny.restore (hX : Tiny d J X) (hY : Tiny d J Y)
    (h₁ : z ∈ X) (h₂ : z ∈ Y) (hx : x ∈ X) (hy : y ∈ Y)
    (he : reduceCell d J x = reduceCell d J y) : x = y := by
  obtain ⟨⟨a,b⟩,c⟩ := cell_mod.mp he
  obtain ⟨x₁,x₂,x₃⟩ := FH.CN.crd hx h₁
  obtain ⟨y₁,y₂,y₃⟩ := FH.CN.crd hy h₂
  rw [abs_le] at x₁ x₂ x₃ y₁ y₂ y₃
  have hs := hX.2
  have ht := hY.2
  exact Prod.ext (Prod.ext
    (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs a (by omega))).symm
    (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs b (by omega))).symm)
    (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs c (by omega))).symm

theorem Tiny.card (hX : Tiny d J X) : (projection d J X).card = X.card :=
  Finset.card_image_iff.mpr fun _ hx _ hy he => hX.restore hX hx hx hx hy he

theorem Tiny.sub (hX : Tiny d J X) (hY : Tiny d J Y)
    (h₁ : z ∈ X) (h₂ : z ∈ Y)
    (he : projection d J X = projection d J Y) : X ⊆ Y := by
  intro x hx
  have hu : reduceCell d J x ∈ projection d J Y := he ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hu
  rw [hX.restore hY h₁ h₂ hx hy hxy.symm]
  exact hy

theorem Tiny.unique (hX : Tiny d J X) (hY : Tiny d J Y)
    (h₁ : z ∈ X) (h₂ : z ∈ Y)
    (he : projection d J X = projection d J Y) : X = Y :=
  Finset.Subset.antisymm (hX.sub hY h₁ h₂ he) (hY.sub hX h₂ h₁ he.symm)

omit [NeZero d] [NeZero J] in
theorem Tiny.translate (hX : Tiny d J X) (a : Site) (j : ℤ) :
    Tiny d J (shiftCells a j X) := by
  have h : cdiam (shiftCells a j X) = cdiam X := by
    unfold cdiam shiftCells
    rw [Finset.sup_image]
    refine Finset.sup_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl fun z' _ => by simp [cdist]
  exact ⟨hX.1.image _,h.symm ▸ hX.2⟩

theorem Tight.represent (h : Tight d J T) (hz : reduceCell d J z ∈ T) :
    ∃ X, Tiny d J X ∧ z ∈ X ∧ projection d J X = T := by
  obtain ⟨X,hX,rfl⟩ := h
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨a,b⟩,c⟩ := cell_mod.mp he
  let v := z.1-x.1
  let j := z.2-x.2
  refine ⟨_,hX.translate v j, Finset.mem_image.mpr ⟨x,hx,?_⟩,?_⟩
  · simp [v,j]
  rw [projection,shiftCells,Finset.image_image]
  exact Finset.image_congr fun w _ => cell_mod.mpr ⟨⟨by simpa [v] using a,
    by simpa [v] using b⟩,by simpa [j] using c⟩ |>.symm

#print axioms Tight.represent
end FH.CY.GT
