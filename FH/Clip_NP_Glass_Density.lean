/-
The original exponential weight restricted to simple free histories has
a measurable, uniformly bounded version continuous for the present tests.
-/
import FH.Clip_NP_Glass_Watch
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

abbrev volumeCap (d J : ℕ) [NeZero d] [NeZero J] (Q : Box) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (cls' (d:=d) (J:=J) Q).card)

def observed (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (G : Finset (MkB d J))
    (W : HB d J → ℝ≥0∞) (w : Ret s.g d J) := Marked.dens s k hor V G w.1 * W w.1

variable (hv : s.Valid) (hp : s.Period k d J) (hor : Bool) (prev : ∀ i < k, General.Good s i)
    (h : Watch V W)
include hv hp prev h

theorem measured (G : Finset (MkB d J)) : Measurable (observed s k hor V G W) := by
  have p := prior hv hp hor false prev
  have hm : Measurable fun ω : Ret s.g d J => (pot0 s d J hor k).on (cls' V.1) 0 ω G := by
    unfold Pot.on
    apply meas_tsum
    intro a
    split_ifs
    · exact measurable_const
    · exact (p.pot a).2.2.2.2.2.2 G 0
  exact ((Real.measurable_exp.comp (Complex.measurable_re.comp hm)).ennreal_ofReal).mul
    (h.meas.comp measurable_subtype_coe)

theorem bounded (G : Finset (MkB d J)) (w : Ret s.g d J) :
    observed s k hor V G W w ≤ volumeCap d J V.1 := by
  have p := prior hv hp hor false prev
  have c := CN.thin_ok hv.hc hv.hA
  have q := on_bd c hv.h1 (thresholds hv).1.h2 p.c17 p.pot (cls' V.1)
    ((norm_zero : ‖(0:Fld)‖ = 0).trans_le (del0 c hv.h1 _).le) w G
  refine le_trans (mul_le_of_le_one_right' (h.bd w.1)) ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans q))

theorem limit (G : Finset (MkB d J)) (hc : (Tail Y)ᶜ.Countable)
    (u : Refine V.1 Finset.univ Y a b) :
    Tendsto (fun m => observed s k hor V G W (b m)) atTop
      (𝓝 (observed s k hor V G W a)) := by
  unfold Refine at u
  have c : Continuous (fun z : ℂ => ENNReal.ofReal (Real.exp z.re)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp Complex.continuous_re)
  have t : Tendsto (fun n => Marked.dens s k hor V G (b n).1) atTop
      (𝓝 (Marked.dens s k hor V G a.1)) :=
    (c.tendsto _).comp (energy hv hp hor prev hc (a:=a) (b:=b)
      (u.mono fun _ k => k.2) (cls' V.1) G)
  refine (ENNReal.Tendsto.mul_const (b:=W a.1) t
    (.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (h.bd _)))).congr' (u.mono fun m hm => ?_)
  simp only [observed,h.reads a.1 (b m).1 hm.1]
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.limit
