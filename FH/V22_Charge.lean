/- Exact premium balance, with retained trial probabilities evaluated only on supported paths. -/
import FH.V22_Trials
import FH.SH_ISplit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

theorem fee_split (t : ℝ) (w : Wit) :
    fee w = er (Real.exp (premium (dropped t w))) * fee (trimmed t w) := by
  have e : premium w.Fl = premium (trimmed t w).Fl + premium (dropped t w) := by
    unfold premium trimmed dropped
    dsimp only
    rw [←List.sum_append,←List.map_append]
    exact ((List.filter_append_perm (keepTrial t) w.Fl).map _).sum_eq.symm
  unfold fee
  rw [expo]
  congr 2
  unfold premium at e ⊢
  dsimp only [trimmed] at e ⊢
  linarith

theorem votes_drop (rk : RankRule) (c : Case) (w : Wit) (t : ℝ) (fl : FreeList)
    (a : ∀ f ∈ w.Fl, f.r ≤ t^2 →
      f.prob rk c.P c.H (w.h fl) = f.prob rk c.P H' (w.h fl)) :
    votes rk c w c.H fl ≤ votes rk c (trimmed t w) H' fl := by
  have v (l : List Flag) (hl : l ⊆ w.Fl) :
      (l.map fun f => f.prob rk c.P c.H (w.h fl)).prod ≤
      ((l.filter (keepTrial t)).map fun f => f.prob rk c.P H' (w.h fl)).prod := by
    induction l with
    | nil => exact le_rfl
    | cons f l ih =>
      have ht := ih (List.subset_cons_of_subset _ (List.Subset.refl _ ) |>.trans hl)
      by_cases y : keepTrial t f
      · rw [List.filter_cons_of_pos y,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
          a _ (hl (by simp)) (of_decide_eq_true y)]
        exact mul_le_mul_left' ht _
      rw [List.filter_cons_of_neg y,List.map_cons,List.prod_cons]
      exact (mul_le_of_le_one_left' (FH.U.prob_le_oneF rk c.P c.H f _)).trans ht
  exact v _ (List.Subset.refl _)

#print axioms fee_split
#print axioms votes_drop
end FH.V22
