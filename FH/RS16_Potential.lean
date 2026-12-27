/-
Compare the open potential of a restricted history with the open potential of the full square.
-/
import FH.RS16_Cells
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

def bare (Z : FHG.MPot) : Potential := fun X H => Z X H []

theorem Frame.potential (f : Frame Q d) (hZ : FHG.PotOkM ε₀ Z)
    (h : ∀ X, Str Q X → AgreeOn X H H') :
    PhiOpen (bare Z) Q H' ≤ FHG.PhiOnM Z (tbox d d) .open_ [] H + 3074 * (d:ℝ)^2 := by
  obtain ⟨B,p,r⟩ := hZ.norm
  have b : ∀ X, 0 ≤ B X := fun X => (abs_nonneg _).trans (p X H [])
  let L := tcells d d \ deep Q
  obtain ⟨s,t⟩ := supp_sum b r L
  change FHG.PhiOnM Z Q .open_ [] H' ≤ _
  rw [← sub_le_iff_le_add',phi_eq,phi_eq]
  rw [← (sl_sum hZ Q .open_ _ _).tsum_sub (sl_sum hZ (tbox d d) .open_ _ _)]
  apply le_trans _ (show (∑' X, 2 * (if ∃ z ∈ L, z ∈ X then B X else 0)) ≤ 3074 * (d:ℝ)^2 by
    rw [tsum_mul_left]
    have u : (L.card:ℝ)*ε₀ ≤ 1537 * (d:ℝ)^2 :=
      (mul_le_of_le_one_right (by positivity) hZ.small).trans f.surface
    linarith)
  refine Summable.tsum_le_tsum ?_
    ((sl_sum hZ Q .open_ _ _).sub (sl_sum hZ (tbox d d) .open_ _ _)) (s.mul_left 2)
  intro X
  by_cases hz : ∃ z ∈ L, z ∈ X
  · rw [if_pos hz]
    have v := le_trans (le_abs_self _) (p X H' [])
    have u := (abs_le.mp (p X H [])).1
    have w := b X
    dsimp only [hs,FH.HX.Cu.mk]
    split_ifs <;> linarith
  rw [if_neg hz]
  by_cases hx : sl (tbox d d) .open_ X
  · have st := f.shadow hx hz
    rw [if_pos hx,if_pos (show sl Q .open_ X from st.inside)]
    dsimp only [hs,FH.HX.Cu.mk]
    rw [hZ.reads X H H' [] [] (h X st) rfl]
    simp
  rw [if_neg hx,if_neg (show ¬sl Q .open_ X from fun hh => hx (f.inside hh))]
  simp

#print axioms Frame.potential
end FH.RS16
