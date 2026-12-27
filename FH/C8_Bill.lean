/-
Price a wall using a fixed nonnegative expression independent of every new crossing time. Only tiles whose normal points towards the core contribute to the trace term.
-/
import FH.C8_Energy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {M C₅ : ℝ} {p : Box × Tile}


def hit (P : Params) (V : Box) (k : ℕ) (u : N3) :=
  (allTiles P.B (sub V k u)).filter (fun T => Touch k u T.f)

def expenses (P : Params) (V : Box) (k : ℕ) (u : N3) (a : ℝ) (v : V3_D) (r : Record) :=
  ∑ T ∈ hit P V k u, charge P a v r (pair V k u T)

def reserve (P : Params) (V : Box) (k : ℕ) (u : N3) (a M : ℝ) (v : V3_D) (r : Record) :=
  2 * expenses P V k u a v r + 24 * (a^2 * M^2) * size V k ^ 3

theorem hit_mem (g : Mesh P c Q V k) (ht : T ∈ hit P V k u) :
    pair V k u T ∈ coreTiles P V k := by
  obtain ⟨ha,h⟩ := mem_filter.mp ht
  exact h.core (by have := g.toFit.num;omega) ha rfl

theorem reserve_nn (g : Mesh P c Q V k) (u : N3) (a M : ℝ) (v : V3_D) (r : Record) :
    0 ≤ reserve P V k u a M v r := by
  have h : 0 ≤ size V k := le_trans (by positivity) g.bs
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ ht =>
    charge_nn g _ _ _ (hit_mem g ht))) (by positivity)

theorem Shared.sum (d : Shared P V k u w r f) (g : Mesh P c Q V k) (a : ℝ)
    (hv : Real.sqrt (V3_D.sq v) ≤ M) :
    rawSum P P.h₀ (sub V k u) w {f} ≤ reserve P V k u a M v r := by
  let C := sub V k u
  let F := (allTiles P.B C).filter (fun T => T.f ∈ ({f} : Finset Face) ∧ ¬Bad P P.h₀ C w T)
  have hs : F ⊆ hit P V k u := by
    intro T ht
    obtain ⟨hm,hf,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hm,(mem_singleton.mp hf).symm ▸ d.touch⟩
  have he : ∑ T ∈ F, charge P a v r (pair V k u T) ≤ expenses P V k u a v r :=
    sum_le_sum_of_subset_of_nonneg hs fun _ ht _ => charge_nn g _ _ _ (hit_mem g ht)
  have s0 : 0 ≤ C.s := le_trans (by positivity) g.bs
  have cube : ∑ T ∈ F, T.width C ^ 3 ≤ 12 * C.s ^ 3 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (sum_cube _ s0)
    intro T _ _
    unfold Tile.width; positivity
  calc
    _ ≤ ∑ T ∈ F, (2 * charge P a v r (pair V k u T) + (2 * (a^2 * M^2)) * T.width C ^ 3) := by
      refine sum_le_sum fun T ht => ?_
      obtain ⟨hm,hf,hb⟩ := mem_filter.mp ht
      have ht' := hit_mem g (hs ht)
      have tf := mem_singleton.mp hf
      have h := quadratic g.d1 (core_pos g ht') hv (mt (d.bad T hm tf).mpr hb) a
      rw [d.fl _ hm tf,neg_sq];exact h
    _ ≤ 2 * expenses P V k u a v r + 2 * (a^2*M^2) * (12 * C.s ^ 3) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      gcongr
    _ = _ := by unfold reserve;change 2 * _ + _ = 2 * _ + 24 * (a^2*M^2) * C.s ^ 3;ring
end FH.C8
#print axioms FH.C8.Shared.sum
