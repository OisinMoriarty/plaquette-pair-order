/-
Weighted and time-ordered telescoping for marked steps on a trial.
-/
import FH.CY_TEntry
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

open FH.AR
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

theorem weighted (hD : D₀.Good) (p : Enters V.1 Z)
    (f : cfg b ε hor d J Z u) (w : Entries b ε hor d u) (h : quiet u) (v : Fin 3 → ℝ) :
    ∑ i, drift u v i =
      ∑ i, ∑ x ∈ object u i, lifted V.1 v x * unitStep u i x := by
  have e : ∀ i, drift u v i = ∑ x, lifted V.1 v x * letterStep u i x :=
    fun i => lift_matrix hD (s:=tor d) (h i) ((on_base V v).sub (vertex p f i).2) (w i)
  rw [Finset.sum_congr rfl fun i _ => e i]
  have a : ∀ i, ∑ x ∈ object u i, lifted V.1 v x * unitStep u i x =
      ∑ x, lifted V.1 v x * (letterStep u i x - (held u (i+1) x - held u i x)) := by
    intro i
    simp_rw [←unit_change hD f.1, mul_ite, mul_zero]
    simp only [Finset.sum_ite_mem,Finset.univ_inter]
    exact Finset.sum_congr (by ext z;simp) fun _ _ => rfl
  rw [Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => a i]
  simp_rw [mul_sub (lifted _ _ _) (letterStep _ _ _), Finset.sum_sub_distrib]
  rw [eq_sub_iff_add_eq,add_eq_left,Finset.sum_comm]
  exact Finset.sum_eq_zero fun x _ => by rw [←Finset.mul_sum,no_loss f.1,mul_zero]

theorem prefix_sum {n : ℕ} (A : ℕ → ℝ) {a : Fin n → ℝ} (k : StrictMono a) (s : ℝ) :
    ∑ i, (if a i ≤ s then (1:ℝ) else 0) * (A (i+1)-A i) = A (Nt a s) - A 0 := by
  have m : Nt a s ≤ n := by
    unfold Nt
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have eq : ∀ i : Fin n, (if a i ≤ s then (1:ℝ) else 0) * (A (i+1)-A i) =
      if (i:ℕ) < Nt a s then A (i+1)-A i else 0 := by
    intro i
    simp [lt_Nt k,ite_mul]
  rw [Finset.sum_congr rfl fun i _ => eq i,
    Fin.sum_univ_eq_sum_range (fun i => if i < Nt a s then A (i+1)-A i else 0) n,
    ←Finset.sum_filter]
  have c : (Finset.range n).filter (· < Nt a s) = Finset.range (Nt a s) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le m,h⟩⟩
  rw [c,Finset.sum_range_sub]

omit [NeZero J] in
theorem partial_total (hD : D₀.Good) (f : Valid true u) (w : Entries b ε hor d u)
    (h : quiet u) (k : StrictMono u.2) (s : ℝ) :
    ∑ i, (if u.2 i ≤ s then (1:ℝ) else 0)*total u i =
      ∑ x, held u 0 x - ∑ x, held u (Nt u.2 s) x := by
  simp_rw [unit_total hD f w h,mul_neg,Finset.sum_neg_distrib]
  rw [prefix_sum (fun i => ∑ x, held u i x) k,neg_sub]

omit [NeZero J] in
theorem zero_total (hD : D₀.Good) (f : Valid true u) (w : Entries b ε hor d u) (h : quiet u) :
    ∑ i, total u i = 0 := by
  simp_rw [unit_total hD f w h,Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_eq_zero (fun x _ => no_loss f x),neg_zero]

#print axioms weighted
#print axioms partial_total
end FH.CY
