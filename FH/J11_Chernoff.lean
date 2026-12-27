/- A one-sided first moment estimate suffices even for unbounded
   spatial currents. -/
import FH.J11_Function
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FH.J9 (hist Meas)
variable {t y A : ℝ}

lemma score_smul (P : Params) (B : Box) (lam : Record) (t : ℝ) (h : V3_D) (ℓ : List Ev) :
    score P B lam (t • h) ℓ = t * score P B lam h ℓ := by
  have e (L : List Ev) : spatial (t • h) L = t * spatial h L := by
    unfold spatial
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add]
      cases y.2 <;> simp [mvE,mul_assoc,ite_mul,mul_ite]
  rw [score,score,e,Pi.smul_apply,smul_eq_mul]; ring

lemma scalar (A0 : 0 ≤ A) (co : 1 ≤ t*A) (x y : ℝ) :
    er (x-y) ≤ er A + (er A * er (Real.exp (-(t*(y+A))))) * er (Real.exp (t*x)) := by
  rw [mul_assoc,er_exp,← ENNReal.ofReal_mul A0,← ENNReal.ofReal_add A0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases lo : x-y ≤ A
  · exact lo.trans (le_add_of_nonneg_right (by positivity))
  · have u := Real.add_one_le_exp (-(t*(y+A)) + t*x)
    linarith only [mul_le_mul_of_nonneg_left u A0,
      mul_le_mul_of_nonneg_right co (show 0 ≤ x-y-A by linarith),A0]

def one (P : Params) (B : Box) (lam : Record) (h : V3_D) (y : ℝ) (ℓ : List Ev) :=
  er (score P B lam h ℓ - y)

lemma one_meas (P : Params) (B : Box) (lam : Record) (h : V3_D) (y : ℝ) :
    Meas (one P B lam h y) :=
  fun _ ev => ((score_meas P B lam h ev).sub_const y).ennreal_ofReal

lemma chernoff (hs : FH.KQ.Sup S Φ)
    (A0 : 0 ≤ A) (co : 1 ≤ t*A)
    (mg : mgf S b (t • h) Q B lam ≤
      er (Real.exp (t*(y+A))) * Zfree S b .open_ Q lam) :
    hist S b Q lam (one S.P B lam h y) ≤ er (2*A) * Zfree S b .open_ Q lam := by
  let e := t*(y+A)
  let C := er A * er (Real.exp (-e))
  let f := fun l => er (Real.exp (score S.P B lam (t • h) l))
  have fin : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (hist_mono (g := fun l => er A + C * f l) ?_).trans ?_
  · intro l; dsimp only [f]; rw [score_smul]; exact scalar A0 co _ _
  rw [hist_add hs (f := fun _ => er A) (fun _ _ => measurable_const),
    hist_const,hist_mul fin]
  have h' : hist S b Q lam f ≤ er (Real.exp e) * Zfree S b .open_ Q lam := mg
  refine (add_le_add le_rfl (mul_le_mul_left' h' C)).trans_eq ?_
  unfold C
  rw [← mul_assoc,mul_assoc (er A) _ (er (Real.exp e)),er_exp,neg_add_cancel,
    Real.exp_zero,ENNReal.ofReal_one,mul_one,← add_mul,← ENNReal.ofReal_add A0 A0,two_mul]

end FH.J11
#print axioms FH.J11.chernoff
