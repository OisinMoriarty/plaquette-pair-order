/-
  The vertical current against a bounded measurable field, with centering at the reference density.
-/
import FH.SH_WRectangles
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

abbrev Vec := Fin 3 → ℝ
abbrev Subfield := Site → ℝ → Vec

structure UnitField (β : Subfield) : Prop where
  unit : ∀ x t, n3 (β x t) ≤ 1
  meas : ∀ x i, Measurable fun t => β x t i

theorem UnitField.point (h : UnitField β) (x : Site) (t : ℝ) (i : Fin 3) :
    |β x t i| ≤ 1 := (BR.abs_le_n3 _ _).trans (h.unit x t)

def wire (P : Params) (β : Subfield) (x : Site) (t : ℝ) (a : Word) (l : List Timed) :=
  β x t 2 * (((wordAt a l t x).n:ℝ) - P.ν)

def totalWire (P : Params) (β : Subfield) (R : Finset Site) (a : Word) (l : List Timed) (t : ℝ) :=
  ∑ x ∈ R, wire P β x t a l

def vertical (P : Params) (β : Subfield) (Q : Box) (a : Word) (l : List Timed) :=
  ∫ t in Q.t0..Q.t1, totalWire P β Q.sites a l t

theorem vertical_set (P : Params) (β : Subfield) (Q : Box) (a : Word) (l : List Timed) :
    vertical P β Q a l = ∫ t in Set.Ioo Q.t0 Q.t1, totalWire P β Q.sites a l t := by
  unfold vertical
  rw [intervalIntegral.integral_of_le (by unfold Box.t1; linarith [Q.hlen]), integral_Ioc_eq_integral_Ioo]

theorem UnitField.wire_bound (h : UnitField β) (P : Params) (a : Word) (l : List Timed)
    (x : Site) (t : ℝ) : |wire P β x t a l| ≤ 2 + |P.ν| := by
  unfold wire
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (h.point x t 2)).trans
    ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
  cases wordAt a l t x <;> norm_num [Letter.n]

theorem UnitField.total_bound (h : UnitField β) (P : Params) (a : Word) (l : List Timed)
    (R : Finset Site) (t : ℝ) : ‖totalWire P β R a l t‖ ≤ R.card * (2 + |P.ν|) := by
  rw [Real.norm_eq_abs,totalWire]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun x _ =>
    h.wire_bound P a l x t)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem UnitField.total_int (h : UnitField β) (P : Params) (a : Word) (l : List Timed)
    (R : Finset Site) (x y : ℝ) :
    IntegrableOn (totalWire P β R a l) (Set.Ioo x y) := by
  have hm : Measurable (totalWire P β R a l) := by
    unfold totalWire wire
    refine Finset.measurable_sum _ fun z _ => (h.meas z 2).mul (Measurable.sub ?_ measurable_const)
    simpa [count] using word_meas a l {z}
  exact Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable
    (Eventually.of_forall (h.total_bound P a l R))

theorem UnitField.vertical_bound (h : UnitField β) (P : Params) (Q : Box) (a : Word) (l : List Timed) :
    |vertical P β Q a l| ≤ (2+|P.ν|) * Q.vol := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=Q.t0) (b:=Q.t1)
    (C:=Q.sites.card * (2+|P.ν|)) (f:=totalWire P β Q.sites a l)
    (fun t _ => h.total_bound P a l Q.sites t)
  rw [Real.norm_eq_abs,FH.F4.card_sites,show |Q.t1-Q.t0| = Q.len by
    unfold Box.t1;rw [add_sub_cancel_left,abs_of_pos Q.hlen]] at he
  exact he.trans_eq (by unfold Box.vol;ring)

#print axioms UnitField.vertical_bound
#print axioms UnitField.total_int
end FH.QG.SH.MF
