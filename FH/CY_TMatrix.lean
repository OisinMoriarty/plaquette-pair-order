/-
Conjugating to a site basis preserves the lifted up-count identity.
-/
import FH.CY_TLetters
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.P FH.R6 Matrix
open scoped Matrix
variable {D₀ : Local} {s : FHG.Shape} {X Y : Finset s.V}
  {A B : M1 s} {U V : M2 s} {L : s.V → ℝ} {x y z : ℝ}
  {v : Fin 3 → ℝ}

variable {b : SBas D₀} {β α : s.V → b.Λ} {ε : ℝ} {hor : Bool}

theorem site_moment {p : (s.V → Loc) × (s.V → Loc)}
    (h : Um b s α p ≠ 0) (z : s.V) :
    (b.nu' (α z) : ℝ) = nup (p.1 z) + nup (p.2 z) - (2:ℝ) := by
  have h1 : b.u (α z) (p.1 z, p.2 z) ≠ 0 :=
    fun k => h (by unfold Um; rw [Finset.prod_eq_zero (Finset.mem_univ z) k,mul_zero,star_zero])
  exact_mod_cast (b.hnu _ _ h1).symm

theorem lift_matrix (hD : D₀.Good) {l : Lt s} (h : l.src = 0)
    (k : Gate s L v (l.X D₀)) (g : sit b s (l.mat D₀ ε hor) β α ≠ 0) :
    disp v l = ∑ z, L z * ((b.nu' (β z) : ℝ) - b.nu' (α z)) := by
  unfold sit at g
  rw [mul_apply] at g
  obtain ⟨q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero g
  have e := left_ne_zero_of_mul hq
  rw [mul_apply] at e
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  have g0 : Um b s α q ≠ 0 :=
    fun c => right_ne_zero_of_mul hq (by rw [conjTranspose_apply,c,star_zero])
  have g1 : Um b s β p ≠ 0 := left_ne_zero_of_mul hp
  rw [← letter_move hD ε hor l h k p q (right_ne_zero_of_mul hp)]
  unfold doubled moment
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [site_moment g1,site_moment g0];ring

#print axioms lift_matrix
end FH.CY
