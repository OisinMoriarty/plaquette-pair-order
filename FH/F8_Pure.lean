/-
The pressure comparison needed for the small leaves of F.4, for modelP.
Test the pure-model estimate on arbitrarily large even tori tiled by the
given open rectangle. The slope window is taken at the parent scale.
-/
import FH.F4_Press
import FH.HX_SF
import FH.HX_TZP
import FH.HX_TZH
import FH.P_Tie
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FH.HI FH.HR FH.HX FH.HX.Pm FH.F4 FH.P
open FHG (Fix3 Model Par Thr InI prm Sub)

theorem rect_le {a b L A B : ℕ} [NeZero L] (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ra : A*a = L) (rb : B*b = L) (pa : 2 ≤ A) (pb : 2 ≤ B)
    (h4 : 4 ≤ L) (ev : Even L) (μ : ℝ) :
    -FHG.minE (Hr (oS a b)) / (a * (b:ℝ)) + μ/2 ≤ gL L μ := by
  have a0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have b0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have l0 : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ar : (A:ℝ) * a = L := by exact_mod_cast ra
  have br : (B:ℝ) * b = L := by exact_mod_cast rb
  have pr : (A:ℝ) * B = (L:ℝ)^2 / ((a:ℝ) * b) := by
    rw [eq_div_iff (by positivity)]
    calc _ = (A:ℝ) * a * (B * (b:ℝ)) := by ring
      _ = _ := by rw [ar, br, pow_two]
  have t := tor_tile ra rb pa pb (by omega)
  rw [pr] at t
  have x := eX_half ev h4 μ
  unfold gL Nn
  unfold Nn at x
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = -(((L:ℝ)^2 / (a * (b:ℝ))) * FHG.minE (Hr (oS a b)) - μ / 2 * (L:ℝ)^2) := by ring
    _ ≤ _ := by linarith

theorem rect_tie {M : Model} {F : Fix3} {q : Par} {μ m C Cs : ℝ}
    (hC : 0 ≤ C) (he : 0 < q.ε₀) (he' : q.ε ≤ q.ε₀) (hm : |μ| ≤ Cs * q.ε₀)
    (H : ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L →
      |FHG.pinf M q.ε μ - gL L μ| ≤ C * q.ε + C * (L:ℝ)⁻¹) :
    PTie (prm M F q μ m) (2 * F.X.P₀.τ * (2*C+Cs/2)) := by
  intro a b ha hb
  obtain ⟨n, A, B, -, -, pa, pb, ra, rb, h4, ev, hl⟩ := large_period ha hb 1 q.ε₀⁻¹
  haveI : NeZero (b₀ * n) := ⟨by omega⟩
  have hi : ((b₀*n:ℕ):ℝ)⁻¹ ≤ q.ε₀ := by
    rw [Nat.cast_mul, inv_le_comm₀ (by exact_mod_cast (show 0 < b₀*n by omega)) he]
    exact hl
  have u := (abs_le.mp (H _ inferInstance ev h4)).1
  have y := rect_le ha hb ra rb pa pb h4 ev μ
  have t : -FHG.minE (Hr (oS a b)) / (a * (b:ℝ)) ≤ FHG.pinf M q.ε μ + (2*C+Cs/2)*q.ε₀ := by
    linarith only [u,y,(abs_le.mp hm).1,mul_le_mul_of_nonneg_left he' hC,mul_le_mul_of_nonneg_left hi hC]
  have a0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have b0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have τ := F.X.P₀.hτ
  rw [div_le_iff₀ (by positivity)] at t
  change -(2 * F.X.P₀.τ * _) ≤ (2 * F.X.P₀.τ * _ + _ * q.ε₀) * _
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 2*F.X.P₀.τ by positivity)]

theorem eps_small {q : Par} {F : Fix3} {t : Thr} (hF : F.Ok) (h : q.Ok F t) : q.ε ≤ q.ε₀ := by
  have e := h.e0.1
  have p : q.ε₀ ≤ 1 := by nlinarith [h.e0.2.2,h.Df.2]
  have a : 1 ≤ 4 * F.A := by
    unfold FHG.Fix3.A
    rw [← mul_div_assoc, le_div_iff₀ hF.gpos]
    linarith [hF.glt]
  calc q.ε ≤ q.ε₀ ^ (4 * F.A) := h.e.2.1
    _ ≤ q.ε₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge e p a
    _ = q.ε₀ := Real.rpow_one _

theorem model_pok {D : Local} (hD : D.Good) (pref) :
    ∃ Cs cp : ℝ, 0 ≤ Cs ∧ 0 ≤ cp ∧ ∀ F : Fix3, F.Ok → F.X.P₀.τ = D.τ →
      ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ R μ m, 1 ≤ R → InI (modelP D pref) F q R μ →
        Sub (modelP D pref) q.ε μ m → POk (prm (modelP D pref) F q μ m) D.τ Cs cp := by
  have g1 := G_1_modelP hD pref
  have ht := modelP_TieS D pref
  obtain ⟨_,_,_,_,em,near⟩ := near_of_TieS hD le_rfl ht g1 G_4_proof
  obtain ⟨Cs,hCs,_,_,st⟩ := FH.T.stdN_of (modelP_Ok hD pref) em near
  obtain ⟨C,e,hC,he,H⟩ := near_L hD hD.τpos le_rfl (TieN_of hD.τpos.le ht) (G1v_of g1)
  have τ := hD.τpos
  refine ⟨Cs, 2 * D.τ * (2*C+Cs/2), hCs.le, by positivity, fun F hF hτ => ?_⟩
  obtain ⟨t,st⟩ := st F hF hτ
  refine ⟨t.sup ⟨Cs,fun _ _ _ _ => 0,e,he⟩, fun q hq R μ m hR hμ hm => ?_⟩
  obtain ⟨u,v,-⟩ := st q hq.left R μ m hR hμ hm
  have ce : Cs ≤ q.Df := hq.right.Df.1
  have h1 : |μ| ≤ 1 := u.trans (by nlinarith [hq.e0.1,hq.e0.2.2])
  refine ⟨hτ,hq.e0.1.le,u,v,?_⟩
  rw [← hτ]
  exact rect_tie hC hq.e0.1 (eps_small hF hq) u (H _ hq.e.1 hq.right.e.2.2.2 μ h1)
end FH.F8
#print axioms FH.F8.model_pok
