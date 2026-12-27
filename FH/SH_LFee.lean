/-
  The threshold for paying the whole angular, area and list charge from a qualifying current.
-/
import FH.SH_LPanel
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

variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ}

namespace Thin

theorem bill (hb : 0 < R.b) (hk : k ≤ R.m) (hn : 0 < n) (hr : R.r ≤ n)
    (hs : 0 ≤ σ) (hc : 0 ≤ C) (ht : 0 ≤ t) (hw : t ≤ 256*n) (o : Fin 3) (p : Pos) :
    cost R k / (n:ℝ)^2 + C*(n:ℝ)^σ*wide (slab o p k R.a R.b hb) t^2 ≤ per C σ n := by
  have hr' := R.pos
  have h₀ := R.valid k hk
  have hd : 2^k ≤ 2*n := by exact_mod_cast (show ((2^k:ℕ):ℝ) ≤ 2*n by linarith)
  have ha : R.a ≤ 2*n := by exact_mod_cast (show (R.a:ℝ) ≤ 2*n by linarith [R.left])
  have hu : R.b ≤ 2*n := by exact_mod_cast (show (R.b:ℝ) ≤ 2*n by linarith [R.right])
  have h₁ := mul_le_mul_of_nonneg_left (slab_wide o p k hb hd ha hu ht hw)
    (show 0 ≤ C*(n:ℝ)^σ by positivity)
  have h₂ : cost R k / (n:ℝ)^2 ≤ n := by
    rw [div_le_iff₀ (by positivity),cost]
    push_cast at h₀
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hr'.le hr 2) (by positivity) (by positivity)
  unfold per
  linarith only [h₁,h₂,mono_n hn hs,Nat.cast_nonneg (α:=ℝ) n]

structure Size (R : Patch) (S : Finset Pos) (n : ℕ) (C σ ε K B τ₀ : ℝ) : Prop where
  npos : 0 < n
  wide : R.r ≤ n
  short : (n:ℝ) ≤ 2*R.r
  entropy : (S.card:ℝ)*R.stages.card*(2*n+1) ≤ Real.exp K
  threshold : per C σ n + K ≤ ε/128 * R.r^2 * (B*τ₀)

structure Prize (H : Observer) (R : Patch) (hb : 0 < R.b) (o : Fin 3)
    (fl : FreeList) (p : Pos) (k : ℕ) (x B τ₀ : ℝ) : Prop where
  last : k ≤ R.m
  pos : 0 ≤ x
  paid : 2^k * min x 1 ≤ B
  full : B ≤ 2*2^k*min x 1
  active : τ₀ ≤ x
  current : cost R k * x ≤ 4*|vessel H R hb o fl p k|

variable {hb : 0 < R.b} {x₀ : ℝ}

theorem Prize.gain_le (h : Prize H R hb o fl p k x₀ B τ₀) :
    cost R k * hfun x₀ ≤ 16 * gainAt H R hb o fl p k :=
  paid_gain h.pos (cost_pos _ _) h.current

theorem Prize.price (h : Prize H R hb o fl p k x₀ B τ₀)
    (hl : Size R S n C σ ε K B τ₀) (he : 0 < ε) (hs : 0 ≤ σ) (hc : 0 ≤ C)
    (ht : 0 ≤ t) (hw : t ≤ 256*n) :
    cost R k/(n:ℝ)^2 + C*(n:ℝ)^σ*wide (slab o p k R.a R.b hb) t^2 + K ≤
      ε/4 * gainAt H R hb o fl p k := by
  have hB := le_trans (show 0 ≤ 2^k * min x₀ 1 from
    mul_nonneg (by positivity) (le_min h.pos zero_le_one)) h.paid
  have h₁ := mul_le_mul_of_nonneg_right h.full h.pos
  have h₂ : R.r^2 * (B * τ₀) ≤ 2 * (cost R k * hfun x₀) := by
    rw [cost,h_eq h.pos]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h.active hB).trans h₁)
      (sq_nonneg R.r)).trans_eq (by ring)
  refine ((add_le_add_right (bill hb h.last hl.npos hl.wide hs hc ht hw o p) K).trans
    hl.threshold).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ he.le,mul_le_mul_of_nonneg_left h.gain_le he.le]

end Thin

#print axioms Thin.Prize.price
end FH.QG.SH.MF.Tr
