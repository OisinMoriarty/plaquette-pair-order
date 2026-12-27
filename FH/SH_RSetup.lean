/-
  The grain reserve and the absolute anchor bound come from D1.
  All constants used in the regular-box cost precede the choice of
  k and the separation exponent.
-/
import FH.SH_RReady
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

variable {s Csep ζ Ha : ℝ} {P₀ : Params} {S : State}

def anchorScale (P : Params) (h Ha : ℝ) := Ha + h + ((P.B:ℝ)^2)⁻¹

theorem Ready.enough (R : Ready Pal P Csep s) :
    slotWidth Csep s ≤ Pal.gap ∧
    4 * slotWidth Csep s * (A.budget P.B * s^5 + 1) ≤ Pal.len := by
  have hp := R.pos
  have hs := R.s1
  have hw := R.slot
  have h1 : 1 / Pal.gap ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have h2 : 4 * (A.budget P.B + 1) / Pal.len ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  rw [div_le_iff₀ Pal.hgap] at h1
  rw [div_le_iff₀ Pal.hlen] at h2
  have h3 : slotWidth Csep s ≤ 1 / s^6 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hs
      (show -(max Csep 0 + 2 + 4) ≤ (-6:ℝ) by linarith [le_max_right Csep 0])
    rw [Real.rpow_neg hp.le 6] at hh
    norm_num at hh
    rw [slotWidth,A.width,one_div,neg_add_rev,neg_add_rev]
    exact hh
  have h4 := one_le_pow₀ hs (n := 5)
  refine ⟨h3.trans ?_, ?_⟩
  · have he : s ≤ s^6 := le_self_pow₀ hs (by norm_num)
    exact (one_div_le_one_div_of_le hp he).trans ((div_le_iff₀ hp).2 (by linarith))
  have hB : 0 ≤ A.budget P.B := by unfold A.budget; positivity
  have hδ : 0 < slotWidth Csep s := A.width_pos _ hp
  calc
    _ ≤ 4 * (1 / s^6) * ((A.budget P.B + 1) * s^5) := by gcongr; linarith
    _ = 4 * (A.budget P.B + 1) / s := by field_simp
    _ ≤ Pal.len := (div_le_iff₀ hp).2 (by linarith)

theorem Ready.setup (R : Ready Pal P Csep Q.s) (hd : D1 P c) (he : ExpOk P)
    (hfit : Pal.Fits P.B) (hnum : 2 * (P.B^2 + 16) ≤ Pal.N)
    (hc : A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    (hh : 0 < h) (hh2 : h ≤ 2 * P.h₀) (hHa0 : 0 ≤ Ha)
    (hHa : Ha ≤ c.hstar / (2 * max c.Cra 1))
    (hz : ζ = P.ζ ∨ ζ = 1 - 14 * P.σ) (ho : CapOrd P.B Q lam) (hq : CondQ P Q lam) :
    Setup Pal P c Q lam h (slotWidth Csep Q.s) (anchorScale P h Ha) (Q.s ^ ζ) := by
  have hk : KOk P c c.k₀ := hd.k0
  have hb : 0 < (P.B:ℝ) := by linarith [B8 hd]
  have ha : 0 ≤ anchorScale P h Ha := by unfold anchorScale;positivity
  have hs : A.large * anchorScale P h Ha ≤ c.hstar := by
    refine (mul_le_mul_of_nonneg_right hc ha).trans (anchors_ok hd hh2 ?_)
    rw [max_eq_left hd.Cra1,le_div_iff₀ (by linarith [hd.Cra1])] at hHa
    linarith
  refine ⟨hd,hk,hfit,hnum,hh,?_,?_,hs.trans ht,hs,R.big he hz,(R.clock_width he.σpos).1,
    R.enough.1,R.enough.2,ho,hq,?_⟩
  · exact (le_add_of_nonneg_left hHa0).trans (le_add_of_nonneg_right (by positivity))
  · unfold anchorScale
    rw [add_mul,inv_mul_cancel₀ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  · nlinarith only [ht,hd.hh,hd.Cra1,hd.h0pos]

#print axioms Ready.setup
end FH.QG.SH.R
