/-
  A weighted absolute-current bound with a quadratic error. It is subadditive even when the weights depend on the whole history.
-/
import FH.SH_TDiff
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

def Bill (μ : Mean) (S : Finset Pos) (e f : Sheet) (δ C : ℝ) : Prop :=
  Paid μ (fun fl => ∑ p ∈ S, (|e fl p| * |f fl p| - δ * (e fl p)^2)) C

namespace Bill
variable {B' : ℝ}

theorem price (h : Bill μ S e f δ C) : 0 ≤ C := Paid.nn h

theorem bound (h : Bill μ S e f δ C) (hd : δ ≤ ε) (hc : C ≤ K) :
    Bill μ S e f ε K :=
  Paid.mono h (fun _ _ => Finset.sum_le_sum fun _ _ =>
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hd (sq_nonneg _))) hc

theorem smaller (h : Bill μ S e f δ C) (hg : ∀ fl, μ.live fl → ∀ p ∈ S, |g fl p| ≤ |f fl p|) :
    Bill μ S e g δ C :=
  Paid.shrink h fun fl hf => Finset.sum_le_sum fun p hp =>
    sub_le_sub (mul_le_mul_of_nonneg_left (hg fl hf p hp) (abs_nonneg _)) le_rfl

theorem zero : Bill μ S e 0 0 0 := by
  unfold Bill
  simpa using Paid.const μ (le_refl 0)

theorem add (h : Bill μ S e f α A) (k : Bill μ S e g β B) :
    Bill μ S e (f+g) (α+β) (A+B) := by
  refine (Paid.add h k).shrink fun fl _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le (f fl p) (g fl p)) (abs_nonneg (e fl p))]

theorem neg (h : Bill μ S e f δ C) : Bill μ S e (-f) δ C :=
  h.smaller (by intros; simp)

theorem sub (h : Bill μ S e f α A) (k : Bill μ S e g β B) :
    Bill μ S e (f-g) (α+β) (A+B) := by
  rw [sub_eq_add_neg];exact h.add k.neg

theorem mul (h : Bill μ S e f δ C) (ha : 0 ≤ α) :
    Bill μ S e (α • f) (α*δ) (α*C) := by
  refine (Paid.mul h ha).shrink fun fl _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha]
  exact le_of_eq (by ring)

theorem sum (I : Finset ι) {f : ι → Sheet} {δ C : ι → ℝ}
    (h : ∀ i ∈ I, Bill μ S e (f i) (δ i) (C i)) :
    Bill μ S e (∑ i ∈ I, f i) (∑ i ∈ I, δ i) (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (μ:=μ) (S:=S) (e:=e))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem interval {f : ℕ → Sheet}
    (h : ∀ i < n, Bill μ S e (f i) δ C) :
    Bill μ S e (∑ i ∈ Finset.range n, f i) (n*δ) (n*C) := by
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    sum (Finset.range n) (f:=f) (δ:=fun _ => δ) (C:=fun _ => C) fun i hi => h i (Finset.mem_range.mp hi)

theorem avg {f : ℕ → Sheet} (hn : 0 < n)
    (h : ∀ i < n, Bill μ S e (f i) δ C) :
    Bill μ S e ((n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i) δ C := by
  have h' := (interval h).mul (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rwa [inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0),inv_mul_cancel_left₀
    (by positivity : (n:ℝ) ≠ 0)] at h'

end Bill

#print axioms Bill.sum
#print axioms Bill.avg
end FH.QG.SH.MF.Tr
