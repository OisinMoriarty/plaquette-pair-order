/-
Regrouping the torus partition by projected supports.
-/
import FH.CY_QMass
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

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

theorem fibre_mass (hf : ∀ T, f T ≠ 0 → Tight d J T) (T : Finset (Pl d × Fin J)) :
    HasSum (fun X => if projection d J X = T then kap d J (tcells d J) X * f T else 0)
      (f T) := by
  by_cases h : f T = 0
  · simpa [h] using (hasSum_zero (β:=Finset Cell) (α:=ℝ))
  simpa only [ite_mul,zero_mul,one_mul] using (hf T h).mass.mul_right (f T)

theorem mass_sum (hf : ∀ T, f T ≠ 0 → Tight d J T) :
    HasSum (fun X => kap d J (tcells d J) X * f (projection d J X)) (∑ T, f T) := by
  have h := hasSum_sum (s:=Finset.univ) fun T _ => fibre_mass hf T
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using h

omit [NeZero d] [NeZero J] in
theorem phi_series (Φ : FHG.MPot) (H : FHG.THist) :
    energy Φ H = ∑' X, kap H.d H.J (tcells H.d H.J) X *
      Φ X H.lift (FHG.liftM H.d H.J H.G.marks) := by
  unfold energy FHG.PhiT
  refine tsum_congr fun X => ?_
  rw [kap,ite_mul,zero_mul]
  rfl

def OpenCell (d J : ℕ) (X : Finset Cell) := kap d J (tcells d J) X ≠ 0

omit [NeZero d] [NeZero J] in
theorem OpenCell.tiny (h : OpenCell d J X) : Tiny d J X := by
  obtain ⟨hl,_,_,hx⟩ := FH.R4.kap_mem h
  exact ⟨⟨_,hx⟩,hl⟩

theorem phi_eq (f : Finset (Pl d × Fin J) → ℝ)
    (hf : ∀ T, f T ≠ 0 → Tight d J T)
    (a : Finset Cell → ℝ) (ha : ∀ X, OpenCell d J X → a X = f (projection d J X)) :
    (∑' X, kap d J (tcells d J) X * a X) = ∑ T, f T := by
  refine Eq.trans ?_ (mass_sum hf).tsum_eq
  refine tsum_congr fun X => ?_
  by_cases h : kap d J (tcells d J) X = 0
  · simp [h]
  rw [ha X h]

#print axioms phi_eq
end FH.CY.GT
