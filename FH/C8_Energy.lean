/-
A charge for each visited tile. The total on good tiles is controlled by the quadratic branch of the trace and by the elementary geometric sum.
-/
import FH.C8_Bad
import FH.SH_Sum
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
variable {M : ℝ} {p : Box × Tile}

theorem sum_cube (B : ℕ) (hs : 0 ≤ W.s) :
    ∑ T ∈ allTiles B W, T.width W ^ 3 ≤ 12 * W.s ^ 3 := by
  have h := sum_allTiles_le (B:=B) (Q:=W) (fun j => (W.s / 2^j)^3) (fun _ => by positivity)
  refine h.trans ?_
  have e (j : ℕ) : 6 * (4:ℝ)^j * (W.s / 2^j)^3 = 6 * W.s^3 * ((1:ℝ)/2)^j := by
    rw [div_pow,div_pow,one_pow,show (4:ℝ)^j = (2^j)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
    field_simp
  simp only [e,← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (QG.SH.geom2 (lastLevel B W.s + 1)) (pow_nonneg hs 3)]

def charge (P : Params) (a : ℝ) (v : V3_D) (r : Record) (p : Box × Tile) : ℝ :=
  p.2.width p.1 ^ 3 * hfun (flux P p.1 r p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v)

theorem charge_nn (g : Mesh P c Q V k) (a : ℝ) (v : V3_D) (r : Record)
    (hp : p ∈ coreTiles P V k) : 0 ≤ charge P a v r p :=
  mul_nonneg (pow_nonneg (core_pos g hp).le _) (hfun_nonneg _)

theorem quadratic (d1 : D1 P c) (ht : 0 < p.2.width p.1)
    (hv : Real.sqrt (V3_D.sq v) ≤ M) (hb : ¬ Bad P P.h₀ p.1 r p.2) (a : ℝ) :
    flux P p.1 r p.2 ^ 2 / p.2.width p.1 ≤
      2 * charge P a v r p + (2 * (a^2 * M^2)) * p.2.width p.1 ^ 3 := by
  let t := p.2.width p.1
  let x := flux P p.1 r p.2 / t ^ 2
  let y := a * p.2.f.dot v
  have t0 : 0 < t := ht
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_div,abs_of_pos (sq_pos_of_pos t0),div_le_iff₀ (sq_pos_of_pos t0)]
    exact (flux_le_of_good hb).trans (mul_le_mul_of_nonneg_right (by linarith [d1.h0le]) (sq_nonneg _))
  have hy : y ^ 2 ≤ a ^ 2 * M^2 := by
    rw [show y = a * p.2.f.dot v from rfl,mul_pow,← sq_abs (p.2.f.dot v)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((FH.abs_dot_le ..).trans hv) 2) (sq_nonneg _)
  have hd := hfun_add (x-y) y
  rw [sub_add_cancel,hfun_small hx] at hd
  have hq : x^2 ≤ 2 * hfun (x-y) + 2*(a^2*M^2) := by linarith [(hfun_le_sq y).trans hy]
  have e : flux P p.1 r p.2 ^ 2 / p.2.width p.1 = x^2 * t^3 := by
    change flux P p.1 r p.2 ^ 2 / t = (flux P p.1 r p.2 / t ^ 2)^2 * t^3
    field_simp
  rw [e]
  change x^2 * t^3 ≤ 2 * (t^3 * hfun (x-y)) + (2 * (a^2 * M^2)) * t^3
  exact (mul_le_mul_of_nonneg_right hq (pow_nonneg t0.le _)).trans (le_of_eq (by ring))

end FH.C8
#print axioms FH.C8.quadratic
