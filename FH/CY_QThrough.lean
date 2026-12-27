/-
Absolute through-cell sums for the source path potential, using only the per-site bound C17.
-/
import FH.CY_QStar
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

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}
  {U : Pot (pmC d J P hor)} {ω : HB d J} {G : Finset (MkB d J)} {Y₀ : Fld}

theorem class_sum_bound (D : Finset (Finset (Pl d × Fin J))) (hD : ∀ T ∈ D, v ∈ T)
    (b : U.ι → ℝ) (hb : ∀ a, 0 ≤ b a) (hs : Summable b)
    (he : ∀ a, v ∈ hul (d:=d) (J:=J) (U.sup a) → ‖U.val a ω G Y₀‖ ≤ b a) :
    ∑ T ∈ D, |classValue U ω G Y₀ T| ≤ ∑' a, b a := by
  let s (a : U.ι) := hul (d:=d) (J:=J) (U.sup a)
  let f (T : Finset (Pl d × Fin J)) (a : U.ι) := if s a = T then b a else 0
  have hf (T : Finset (Pl d × Fin J)) : Summable (f T) :=
    Summable.of_nonneg_of_le (fun a => by unfold f;split <;> simp [hb])
      (fun a => by unfold f;split <;> simp [hb]) hs
  have ht (T : Finset (Pl d × Fin J)) (hT : T ∈ D) :
      |classValue U ω G Y₀ T| ≤ ∑' a, f T a := by
    rw [← Real.norm_eq_abs,classValue]
    refine tsum_of_norm_bounded (hf T).hasSum ?_
    intro a
    unfold f s
    split
    · rename_i h
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (he a (h.symm ▸ hD T hT))
    rw [norm_zero]
  refine (Finset.sum_le_sum ht).trans ?_
  rw [← Summable.tsum_finsetSum (fun T _ => hf T)]
  refine Summable.tsum_le_tsum ?_ (summable_sum fun T _ => hf T) hs
  intro a
  simp only [f,Finset.sum_ite_eq]
  split <;> simp [hb]

theorem source_through (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i U)
    (hp : PotOkC agB c R₀ i U) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (hR : 28672*c.C4 ≤ R₀) (ω : HB d J) (G : Finset (MkB d J))
    (z : Cell) (D : Finset (Finset Cell)) (hz : ∀ X ∈ D, z ∈ X)
    (ho : ∀ X ∈ D, OpenCell d J X) :
    ∑ X ∈ D, |classValue U ω G Y₀ (projection d J X)| ≤ 1/2048 := by
  obtain ⟨b,hb,hs,he,hb'⟩ := class_guard hc h1 hU hp hy (reduceCell d J z) ω G
  have hD : ∀ T ∈ D.image (projection d J), reduceCell d J z ∈ T := by
    intro T ht
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image_of_mem _ (hz _ hx)
  have ht := class_sum_bound _ hD b hb hs he
  rw [Finset.sum_image] at ht
  · refine ht.trans (hb'.trans ?_)
    have r : 0 < R₀ := by linarith
    field_simp
    linarith
  exact fun X hX Y hY e => (ho X hX).tiny.unique (ho Y hY).tiny (hz _ hX) (hz _ hY) e

#print axioms source_through
end FH.CY.GT
