/- Marked pressure for arbitrary disjoint rectangles with a single negative activity field. -/
import FH.I17_Blocks
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {p M V : ℝ} {y : Ev} {ℓ : List Ev}
open FH.T

set_option maxHeartbeats 500000 in
theorem optimize (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) (hb : 0 < Cb)
    (t : Boxes ι) (hz : ∀ i ∈ t.I, t.z i = 0)
    (hv : Ceiling (damp c.P G t.b (cover t) p M) V) (v : 0 ≤ V)
    (hc' : cycle c.P V + Real.exp (-M) * (4224 * c.P.τ) ≤ c.P.p)
    (hr : w < c.r₀) (hw : (mesh 0:ℝ) ≤ w) (hq : Large Q w) (hs : w ≤ s) :
    Bound rk c G (damp c.P G t.b (cover t) p M) Q s
      (t.price c.P (2*FH.QG.SH.MF.quad X Cb C₀ K) (2 * surfaceC X C₀ K)
        (chargesC X Cs ps C₀ K V * collar X.σ) w Q) := by
  obtain ⟨n,hn,hl⟩ := mesh_chosen hw
  have hp := zero_lt_one.trans_le (mesh_one n)
  have hV : Large Q (mesh n) := ⟨hn.trans hq.1,hn.trans hq.2.1,hn.trans hq.2.2⟩
  have ha := (quad_pos h.ok hb h.c0 h.k1).le
  have h₃ := (chargesC_pos h.ok h.c0 h.k1 hc ps v).le
  let f := t.profile X.σ (fits c.P G hz)
  have h1 := panel_cut f h.paper (damp_add (cover_meas t)) (damp_meas (cover_meas t)) ha h₃ hV
    (hn.trans hs) (blocks h hc hb t hz hv v hc' hr n hn)
  refine h1.mono ((f.initial h.ok.x.g11.1.le Q n).trans ?_)
  rw [h.toll_eq]
  unfold Profile.expense Boxes.price
  rw [show c.P.σ = X.σ from h.same.2.2.1]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · change FH.QG.SH.MF.quad X Cb C₀ K * t.energy Q ≤ _
    linarith only [mul_le_mul_of_nonneg_left (t.energy_le Q) ha]
  · have h2 := mul_le_mul_of_nonneg_right
      (twice hp hn hl (show 0 ≤ X.σ from h.ok.x.g11.1.le)) (volume_nn Q)
    rw [wt (hp.trans_le hn)]
    change surfaceC X C₀ K * (scale X.σ n * Q.vol) ≤ _
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left h2 (surfaceC_pos h.ok h.c0 h.k1).le]
  · exact (mul_le_mul_of_nonneg_left (t.total_le (fits c.P G hz) h.ok.x.g11.1 Q hn)
      h₃).trans_eq (by ring!)

#print axioms optimize
end FH.I17
