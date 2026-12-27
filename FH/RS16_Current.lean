/-
The full displacement is additive. Exterior and seam action counts bound the extra spatial field term.
-/
import FH.RS16_Amplitude
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} {H H' : History}

theorem horizontal (P : Params) (β : Fin 3 → ℝ) (Q : Box) (ev : Fin n → FreeEvent) :
    β 0 * current P Q ev 0 0 + β 1 * current P Q ev 0 1 = ∑ i, mvE β (ev i) := by
  have e := cur_eq P Q β ev 0
  rw [Fin.sum_univ_three, show current P Q ev 0 2 = 0 - P.ν*Q.vol from rfl] at e
  exact add_right_cancel e

theorem disp_sum (β : Fin 3 → ℝ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    ∑ i, mvE β (ev i) = ((ms ts ev).map fun x => mvE β x.2).sum := by
  unfold ms;rw [Multiset.map_map];rfl

theorem disp_split (β : Fin 3 → ℝ)
    (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    (∑ i, mvE β (be i)) =
      (∑ i, mvE β (ev i)) + ((∑ i, mvE β (ce i)) +
        ((∑ i, mvE β (oe i)) + ∑ i, mvE β (se i))) := by
  rw [disp_sum β bt,disp_sum β ts,disp_sum β ct,disp_sum β ot,disp_sum β st,j,allEv]
  simp only [Multiset.map_add,Multiset.sum_add]

theorem disp_lower (hb : FHG.n3 β ≤ 1) (ev : Fin n → FreeEvent) :
    -(2*(n:ℝ)) ≤ ∑ i, mvE β (ev i) := by
  rw [show -(2*(n:ℝ)) = ∑ _ : Fin n, (-2:ℝ) by simp;ring]
  refine Finset.sum_le_sum fun i _ => (abs_le.mp ?_).1
  cases ev i with
  | pin => simp [mvE]
  | move x h a b a' b' =>
    rw [mvE,abs_mul]
    have u : |if h then β 0 else β 1| ≤ 1 := by split <;> exact (abs_le_n3 _ _).trans hb
    have v : |((a.n-a'.n : ℤ):ℝ)| ≤ 2 := by cases a <;> cases a' <;> norm_num [Letter.n]
    exact (mul_le_mul u v (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem Complete.spatial (c : Complete Q d ts ev ct ce ot oe st se w v)
    (hb : FHG.n3 β ≤ 1) (j : ms bt be = allEv ts ev ct ce ot oe st se)
    (bg : Budget D Cq Ce (List.ofFn ts)) :
    (∑ i, mvE β (ev i)) + (∑ i, mvE β (ce i)) ≤
    (∑ i, mvE β (be i)) + 10*(Ce*D^2+(d:ℝ)^2) := by
  rw [disp_split β j]
  have a : (n:ℝ) ≤ Ce*D^2 := by simpa using bg.size
  have u : (l:ℝ) ≤ 5*n := by exact_mod_cast c.sideLen
  have y := c.seamLen
  rw [grid_card] at y
  have b : (k:ℝ) ≤ 5*(d:ℝ)^2 := by exact_mod_cast y
  linarith [disp_lower hb oe,disp_lower hb se]

#print axioms Complete.spatial
end FH.RS16
