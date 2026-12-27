/-
The normalization in PhiT counts each small projected support exactly once.
-/
import FH.CY_QAnchor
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

def rootPay (d J : ℕ) [NeZero d] [NeZero J] (T : Finset (Pl d × Fin J))
    (z : Cell) (X : Finset Cell) : ℝ :=
  if Tiny d J X ∧ projection d J X = T ∧ z ∈ X then 1/T.card else 0

theorem Tight.pay (h : Tight d J T) (z : Cell) :
    HasSum (rootPay d J T z) (if reduceCell d J z ∈ T then 1/(T.card:ℝ) else 0) := by
  by_cases hz : reduceCell d J z ∈ T
  · obtain ⟨Y,hY,hy,he⟩ := h.represent hz
    have hu : ∀ X ≠ Y, rootPay d J T z X = 0 := by
      intro X hn
      exact if_neg fun he' => hn (he'.1.unique hY he'.2.2 hy (he'.2.1.trans he.symm))
    rw [if_pos hz,← show rootPay d J T z Y = 1/(T.card:ℝ) from if_pos ⟨hY,he,hy⟩]
    exact hasSum_single Y hu
  have hu : rootPay d J T z = fun _ => 0 := by
    funext X
    unfold rootPay
    apply if_neg
    rintro ⟨_,rfl,hz'⟩
    exact hz (Finset.mem_image_of_mem _ hz')
  rw [if_neg hz,hu]
  exact hasSum_zero

theorem center_sum (f : Pl d × Fin J → ℝ) :
    ∑ z ∈ tcells d J, f (reduceCell d J z) = ∑ v, f v := by
  refine Finset.sum_bij (fun z _ => reduceCell d J z)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun z _ => rfl)
  · intro x hx y hy he
    dsimp only at he
    rw [← restored hx,← restored hy,he]
  exact fun v _ => ⟨_,in_center v,center_reduced v⟩

theorem Tight.nonempty (h : Tight d J T) : T.Nonempty := by
  obtain ⟨X,hX,rfl⟩ := h
  exact hX.1.image _

theorem root_share (T : Finset (Pl d × Fin J)) (X : Finset Cell) :
    ∑ z ∈ tcells d J, rootPay d J T z X =
      if projection d J X = T then kap d J (tcells d J) X else 0 := by
  by_cases h : projection d J X = T
  · rw [if_pos h]
    by_cases hx : Tiny d J X
    · unfold kap
      have h' := hx
      unfold Tiny at h'
      rw [if_pos h']
      simp only [rootPay,hx,h,true_and,← Finset.sum_filter]
      rw [Finset.sum_const,nsmul_eq_mul,Finset.filter_mem_eq_inter,Finset.inter_comm,← h,hx.card]
      ring
    have h' := hx
    unfold Tiny at h'
    rw [kap,if_neg h']
    simp [rootPay,hx]
  simp [rootPay,h]

theorem Tight.mass (h : Tight d J T) :
    HasSum (fun X => if projection d J X = T then kap d J (tcells d J) X else 0) (1:ℝ) := by
  have hm := hasSum_sum (s:=tcells d J) fun z _ => h.pay z
  have hs := center_sum (d:=d) (J:=J) (fun v => if v ∈ T then 1/(T.card:ℝ) else 0)
  have hp : (T.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.nonempty.card_pos.ne'
  simp only [root_share] at hm
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at hs
  rw [one_div,mul_inv_cancel₀ hp] at hs
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,one_div] at hm
  rwa [hs] at hm

#print axioms Tight.mass
end FH.CY.GT
