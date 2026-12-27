/-
Charge a support meeting a defect at the ordinary incidence norm. Everywhere else use the small clean-history cost.
-/
import FH.C13_Clean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

def hits (T X : Finset Cell) : Prop := ∃ z ∈ T, z ∈ X

def load (T : Finset Cell) (B : Finset Cell → ℝ) (X : Finset Cell) : ℝ :=
  if hits T X then B X else 0

theorem LocalBound.hit {B : Finset Cell → ℝ} (h : LocalBound ε B) (T : Finset Cell) :
    Summable (load T B) ∧ (∑' X, load T B X) ≤ (T.card:ℝ)*ε := by
  have e : load T B = fun X => if ∃ z ∈ T, z ∈ X then B X else 0 := by
    funext X
    by_cases h : hits T X
    · rw [load,if_pos h,if_pos (show ∃ z ∈ T, z ∈ X from h)]
    rw [load,if_neg h,if_neg (show ¬∃ z ∈ T, z ∈ X from h)]
  rw [e]
  exact supp_sum' h.1 h.2 T

theorem LocalBound.load_nn {B : Finset Cell → ℝ} (h : LocalBound ε B)
    (T X : Finset Cell) : 0 ≤ load T B X := by
  unfold load;split;exact h.1 X;exact le_rfl

theorem LocalBound.sum {B C : Finset Cell → ℝ} (h : LocalBound ε B) (k : LocalBound δ C) :
    LocalBound (ε+δ) (fun X => B X + C X) := by
  refine ⟨fun X => add_nonneg (h.1 X) (k.1 X),fun z S p => ?_⟩
  rw [Finset.sum_add_distrib]
  exact add_le_add (h.2 z S p) (k.2 z S p)

theorem LocalBound.of_weighted {B : Finset Cell → ℝ} (hB : ∀ X, 0 ≤ B X)
    (h : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X:ℝ)) ^ 6 * B X ≤ ε) : LocalBound ε B := by
  refine ⟨hB,fun z S p => le_trans ?_ (h z S p)⟩
  exact Finset.sum_le_sum fun X _ => le_mul_of_one_le_left (hB X)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

theorem load_le {B : Finset Cell → ℝ} {p : Finset Cell → Prop} {f : Finset Cell → ℝ}
    (h : LocalBound ε B) (bound : ∀ X, |f X| ≤ B X)
    (meet : ∀ X, p X → f X ≠ 0 → hits T X) (X : Finset Cell) :
    |if p X then f X else 0| ≤ load T B X := by
  by_cases hp : p X
  · by_cases hz : f X = 0
    · simpa only [if_pos hp,hz,abs_zero] using h.load_nn T X
    rw [if_pos hp,load,if_pos (meet X hp hz)];exact bound X
  rw [if_neg hp,abs_zero]
  exact h.load_nn T X

theorem load_sum {B : Finset Cell → ℝ} {p : Finset Cell → Prop} {f : Finset Cell → ℝ}
    (h : LocalBound ε B) (bound : ∀ X, |f X| ≤ B X)
    (meet : ∀ X, p X → f X ≠ 0 → hits T X) :
    Summable (fun X => if p X then f X else 0) :=
  Summable.of_norm_bounded (h.hit T).1 (by simp only [Real.norm_eq_abs];exact load_le h bound meet)

theorem comparison {A B C : Finset Cell → ℝ} {p : Finset Cell → Prop} {f g : Finset Cell → ℝ}
    {U : Finset Cell} (hA : LocalBound ε A) (hB : LocalBound ε B) (hC : LocalBound δ C)
    (ha : ∀ X, |f X| ≤ A X) (hb : ∀ X, |g X| ≤ B X)
    (meet : ∀ X, p X → f X ≠ 0 ∨ g X ≠ 0 → hits U X)
    (ok : ∀ X, p X → ¬ hits T X → |f X - g X| ≤ C X) :
    |(∑' X, if p X then f X else 0) - (∑' X, if p X then g X else 0)| ≤
      (T.card:ℝ)*(ε+ε) + (U.card:ℝ)*δ := by
  have e := hA.sum hB
  have s := load_sum hA ha (fun X hp hf => meet X hp (.inl hf))
  have t := load_sum hB hb (fun X hp hg => meet X hp (.inr hg))
  have r := e.hit T
  have j := hC.hit U
  rw [←s.tsum_sub t,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (s.sub t).norm).trans ?_
  refine ((s.sub t).norm.tsum_le_tsum ?_ (r.1.add j.1)).trans ?_
  · intro X
    simp only [Real.norm_eq_abs]
    by_cases hp : p X
    · rw [if_pos hp,if_pos hp]
      by_cases hx : hits T X
      · refine le_add_of_le_of_nonneg ?_ (hC.load_nn U X)
        rw [load,if_pos hx];exact (abs_sub _ _).trans (add_le_add (ha X) (hb X))
      refine le_add_of_nonneg_of_le (e.load_nn T X) ?_
      by_cases hy : hits U X
      · rw [load,if_pos hy];exact ok X hp hx
      have hf : f X = 0 := by_contra fun z => hy (meet X hp (.inl z))
      have hg : g X = 0 := by_contra fun z => hy (meet X hp (.inr z))
      rw [hf,hg,sub_self,abs_zero];exact hC.load_nn U X
    rw [if_neg hp,if_neg hp,sub_self,abs_zero]
    exact add_nonneg (e.load_nn T X) (hC.load_nn U X)
  rw [r.1.tsum_add j.1]
  exact add_le_add r.2 j.2

#print axioms comparison
end FH.C13
