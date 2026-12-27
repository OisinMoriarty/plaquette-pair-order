/-
  The sum over all translated rectangular readings at a fixed scale, including arbitrary shifts of the initial finite set.
-/
import FH.SH_QResidue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

theorem work_meas (D : Board ι) (H : Observer) (o : Fin 3) : RealFM (D.work H o) := by
  intro n ev
  unfold Board.work gain hfun
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  have hm := (H.intJ o (D.R j) n ev).norm.div_const (D.V j)
  simpa only [Real.norm_eq_abs] using (hm.pow_const 2).min hm.norm

theorem one_color (h : H.Tests μ o A C L t) (he : Strong A ε)
    (hn : 0 < n) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n)
    (hw : ∀ p, 8*(n:ℝ)^3/n^2 + C*wide (brick p d a b hb) t^2 + (2*n+1) ≤ K)
    (S : Finset Pos) (x j : Pos) :
    Paid μ (fun fl => ∑ p ∈ S with color n p = j,
      gain (8*(n:ℝ)^3) (H.J o (brick (p+x) d a b hb) fl))
      ((L + (S.filter fun p => color n p = j).card*(K+1)+1)/(ε/2)) := by
  let D : Board Pos := ⟨S.filter (fun p => color n p = j),fun p => brick (p+x) d a b hb,
    fun _ => 8*(n:ℝ)^3,fun _ _ => by positivity,fun _ _ => brick_small _ _ hd ha hu⟩
  have hh : D.valid D.I := ⟨Finset.Subset.refl _,color_disjoint hb hd ha hu S x j⟩
  have hp := he.pos
  exact Paid.of_meas (work_meas D H o) (by positivity) (D.fixed h he hl hn hh hk fun i _ => hw (i+x))

theorem every_color (h : H.Tests μ o A C L t) (he : Strong A ε)
    (hn : 0 < n) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n)
    (hw : ∀ p, 8*(n:ℝ)^3/n^2 + C*wide (brick p d a b hb) t^2 + (2*n+1) ≤ K)
    (S : Finset Pos) (x : Pos) :
    Paid μ (fun fl => ∑ p ∈ S, gain (8*(n:ℝ)^3) (H.J o (brick (p+x) d a b hb) fl))
      ((8*(n:ℝ)^3*(L+1)+S.card*(K+1))/(ε/2)) := by
  have hm (p : Pos) (_ : p ∈ S) := color_ok hn p
  have h₁ := Paid.sum (colors n) fun j _ => one_color h he hn hl hk hb hd ha hu hw S x j
  refine h₁.mono (fun fl _ => (Finset.sum_fiberwise_of_maps_to hm _).symm.le) (le_of_eq ?_)
  have e : ∑ j ∈ colors n, ((S.filter fun p => color n p = j).card:ℝ) = S.card := by
    simpa using Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  rw [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,e]
  simp only [Finset.sum_const,nsmul_eq_mul,colors_card]
  ring

#print axioms every_color
end FH.QG.SH.MF.Tr
