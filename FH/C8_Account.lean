/-
No reuse of the trace budget across distinct contacts. The coefficient multiplying the final cost is chosen before the grid depth.
-/
import FH.C8_Bill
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


theorem expenses_le (g : Mesh P c Q V k) (hr : X.CoreRec P a ω v V k hk r) :
    ∑ i : Jx k, expenses P V k (ix _ i) a v r ≤ ω * (a^2 * V.s^3) := by
  let U : Finset (Σ _ : Jx k, Tile) := univ.sigma fun i => hit P V k (ix _ i)
  let enc := fun b : Σ _ : Jx k, Tile => pair V k (ix _ b.1) b.2
  have inj : Set.InjOn enc U := by
    rintro ⟨i,T⟩ h1 ⟨j,T'⟩ h2 he
    obtain ⟨h3,h4⟩ := pair_injective g
      (mem_filter.mp (mem_sigma.mp h1).2).2 (mem_filter.mp (mem_sigma.mp h2).2).2 he
    have e : i = j := ix_inj _ h3
    change T = T' at h4
    rw [e,h4]
  have sub : U.image enc ⊆ coreTiles P V k :=
    image_subset_iff.mpr fun b hm => hit_mem g (mem_sigma.mp hm).2
  have f : ∑ b ∈ U.image enc, charge P a v r b ≤ ∑ p ∈ coreTiles P V k, charge P a v r p :=
    sum_le_sum_of_subset_of_nonneg sub fun _ h _ => charge_nn g a v r h
  rw [sum_image inj] at f
  unfold U at f
  rw [sum_sigma] at f
  exact f.trans hr.2.2.2.trace

def c5Cost (M : ℝ) := 288 * M ^ 2 + 2

theorem reserve_le (g : Mesh P c Q V k) (hr : X.CoreRec P a ω v V k hk r)
    (hω : 0 ≤ ω) (hc : c5Cost M ≤ C₅) :
    ∑ i : Jx k, reserve P V k (ix _ i) a M v r ≤ C₅ * (ω + 1/2^k) * (a^2 * V.s^3) := by
  have s0 : 0 ≤ V.s := le_trans zero_le_one g.toFit.vpos
  have m0 : 0 ≤ size V k := le_trans (by positivity) g.bs
  have hN : (Fintype.card (Jx k) : ℝ) ≤ 12 * (4:ℝ)^k := by exact_mod_cast g.toFit.count
  simp only [reserve,sum_add_distrib]
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (expenses_le g hr) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 24 * (a^2*M^2) * size V k ^ 3))) ?_
  have eq : 12 * (4:ℝ)^k * (24 * (a^2 * M^2) * size V k ^ 3) =
      288 * M^2 * (1/2^k) * (a^2*V.s^3) := by
    rw [show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num,size]
    field_simp
    ring
  rw [eq,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_add]
  unfold c5Cost at hc
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hω)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end FH.C8
#print axioms FH.C8.reserve_le
