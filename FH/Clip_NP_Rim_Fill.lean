/-
Compare the actual unnormalized conditional integrals. The observations use
only positive-depth records. Only the prefix energies incur a boundary cost.
-/
import FH.Clip_NP_Rim_Cost
import FH.Clip_NP_Rim_Pair
import FH.Rim_Wall
import FH.Clip_NP_Glass_Simple
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Rim
open FH.RiskH.Rim
open Lens FH.RiskH.Lens FH.RiskH.General
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {a' : Ret s.g d J} {Q : Box} {D X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

variable {G₁ : Finset (MkB d J)}

abbrev ef (z : ℝ) := er (Real.exp z)

theorem ef_add (z w : ℝ) : ef (z+w) = ef z * ef w := by
  unfold ef er
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos z).le]

theorem ef_le {z w : ℝ} (h : z ≤ w) : ef z ≤ ef w :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem observed_le (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (h : Watch V W)
    (H : Related V.1 D a.1 a'.1) (G : Finset (MkB d J)) :
    observed s k hor V G W a ≤ ef (D.card / 80) * observed s k hor V G W a' := by
  unfold observed
  rw [h.reads a.1 a'.1 H.1,← mul_assoc]
  exact mul_le_mul_right' ((ef_le (charge hv hp hor prev H.2 V G)).trans_eq
    (ef_add _ _)) _

theorem fill_le (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (h : Watch V W)
    (hl : Clear J V.1 Set.univ)
    (hG : ∀ z ∈ G, 0 < dep V.1 z.cell) (H : FH.RiskH.Rim.Face V.1 D a.1 a'.1)
    (G₁ : Finset (MkB d J)) :
    fill s k hor V G W (extC V.1 a.1.1 G₁) ≤
      ef (D.card / 80) * fill s k hor V G W (extC V.1 a'.1.1 G₁) := by
  let M := μ s.P s.g V.1 G (extC V.1 a.1.1 G₁)
  let f (x : Ret s.g d J) := draw V.1 G (extC V.1 x.1.1 G₁) a
  have mf (x) : Measurable (f x) := draw_m _ _ _ _
  have e0 : M.map (f a) = cond s.P s.g V.1 G G₁ a :=
    map_draw V.1 G a (Rok_ext V.1 a.1 G₁) (Fine.ext a.2 V.1 G₁)
  have e1 : M.map (f a') = cond s.P s.g V.1 G G₁ a' :=
    redraw (a:=a) (a':=a') s.P s.g (cb_len V) hl hG H G₁ G₁ a
  have hf := measured hv hp hor prev h G
  rw [retained,retained,← e0,← e1,lintegral_map hf (mf a),lintegral_map hf (mf a'),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [draws (a:=a) (a':=a') s.P s.g (cb_len V) hl hG H G₁ G₁ a a] with z hz
  exact observed_le (a:=f a z) (a':=f a' z) hv hp hor prev h hz G

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.fill_le
