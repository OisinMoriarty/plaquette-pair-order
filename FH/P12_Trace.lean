/- Sum the deterministic decomposition with distinct bills for edge, broad, mismatch and qualifying terms. -/
import FH.P12_Award
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Thin

theorem trace (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3) (B τ₀ : ℝ)
    (hB : 1 ≤ B) (hl : Local μ S (field H o) P (2^R.m) R.a R.b)
    (he : Bill μ S (R.test (field H o))
      (R.edge (field H o) P (R.stop (field H o) B)) (R.r^2/8) (R.r^2*K))
    (hc : Bill μ S (R.test (field H o))
      (broad R (field H o) (R.stop (field H o) B)) (R.r^2/4) (R.r^2*C))
    (hm : Paid μ (fun fl => ∑ p ∈ S, |mismatch R H o (R.stop (field H o) B fl p) fl p|)
      (R.r^2*M))
    (ha : Paid μ (fun fl => ∑ p ∈ S, award R hb H o B τ₀ fl p) U) :
    Paid μ (R.total (field H o) S) (4*(K+C+M+(S.card*τ₀^2+U))) := by
  let F := field H o
  let d := R.stop F B
  have hr := R.pos
  have hu := ((Paid.const μ (by positivity : 0 ≤ (S.card:ℝ)*τ₀^2)).add ha).mul (sq_nonneg R.r)
  have hq := (((Paid.add he hc).add hm).add hu).mul (by positivity : 0 ≤ 4/R.r^2)
  refine hq.mono ?_ (le_of_eq (by field_simp))
  intro fl hf
  have hcst : (S.card:ℝ)*τ₀^2 = ∑ _p ∈ S, τ₀^2 := by rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_iff_right₀ (show 0 < R.r^2/4 by positivity)).mp
  rw [←mul_assoc,show R.r^2/4*(4/R.r^2) = 1 by field_simp,one_mul,
    hcst,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    Finset.mul_sum,←Finset.sum_add_distrib,Patch.total,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hraw : |R.raw F fl p| ≤ |R.edge F P d fl p| + |R.center F d fl p| := by
    rw [R.decompose (d:=d) hl hf hp (R.stop_le F B fl p)]
    exact abs_add_le _ _
  exact absorb hraw (R.test_le F fl p) (R.test_eq F fl p) (R.test_sq F fl p)
    (add_nonneg (sq_nonneg _) (award_nn _ _)) (choose R hb H o B τ₀ hB fl p)

end Thin
#print axioms Thin.trace
end FH.QG.SH.MF.Tr
