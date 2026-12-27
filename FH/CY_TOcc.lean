/-
Integrating the directed clock recovers the exact occupation on every site of the base.
-/
import FH.CY_TSite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

def deltaQ (Q : Box) (J : ℕ) (a : ℝ × Ac d) (x : Pl d) : ℝ :=
  if inT Q J a.1 then R6.dA a.2 x else 0

def insideT (Q : Box) (J : ℕ) (ω : Hs d) (x : Pl d) :=
  ∫ t in (0:ℝ)..J, if inS Q x ∧ inT Q J t then ((vl ω x t).n:ℝ) else 0

def arcLength (Q : Box) (J : ℕ) := ∫ t in (0:ℝ)..J, gateT Q J t

omit [NeZero d] in
theorem clocks_ae (ω : Hs d) : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, ω.2 i ≠ t := by
  refine ae_all_iff.mpr (fun i => ?_)
  simp [ae_iff,eq_comm]

theorem InTrial.occ (r : InTrial Q e G ω) (l : Q.len < J) (p : inS Q x) :
    insideT Q J ω x = arcLength Q J * (e.1 x).n +
      ∑ i, spanT Q J (ω.2 i) * deltaQ Q J (ω.2 i,ω.1.2.2 i) x := by
  let v := fun i => deltaQ Q J (ω.2 i,ω.1.2.2 i) x
  have m : IntervalIntegrable (fun t => ∑ i, tick Q J (ω.2 i) t * v i) volume 0 J := by
    convert (IntervalIntegrable.sum Finset.univ
      fun i _ => (tick_int Q J (ω.2 i)).mul_const (v i)) using 1
    funext t
    simp only [Finset.sum_apply]
  change _ = arcLength Q J * (e.1 x).n + ∑ i, spanT Q J (ω.2 i) * v i
  unfold arcLength
  rw [← tick_integral,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add ((gate_int Q J).mul_const _) m]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_before J,clocks_ae ω] with t ht ci
  rw [Set.uIoc_of_le (Nat.cast_nonneg J)]
  intro h
  simpa only [p,true_and,v,deltaQ,dnx_eq] using r.atTime l p h.1 (lt_of_le_of_ne h.2 ht) ci

theorem occ_sum (Q : Box) (J : ℕ) [NeZero J] (ω : Hs d) :
    ocR J ω (fun x t => inS Q x ∧ inT Q J t) =
      ∑ x ∈ bs Q d, insideT Q J ω x := by
  have q : ocR J ω (fun x t => inS Q x ∧ inT Q J t) = ∑ x, insideT Q J ω x := by
    unfold ocR insideT
    refine Finset.sum_congr rfl fun x _ => intervalIntegral.integral_congr ?_
    intro t _
    dsimp only
    split_ifs <;> rfl
  rw [q]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ h => ?_
  have k : ¬ inS Q x := fun p => h (mem_bs.mpr p)
  simp [insideT,k]

#print axioms InTrial.occ
end FH.CY
