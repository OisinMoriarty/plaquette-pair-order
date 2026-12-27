/-
Absorb a possibly signed local field into the open pressure at twice the tilt and an untilted moment.
-/
import FH.DT_FreePressure
import FH.DT_Reweight
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}

theorem twice (b : V3_D) (ℓ : List Ev) (occ : ℝ) :
    Partition.tilt P ((2:ℝ) • b) ℓ Q occ = 2 * Partition.tilt P b ℓ Q occ := by
  have h : (ℓ.map fun y => mvE ((2:ℝ) • b) y.2).sum =
             2 * (ℓ.map fun y => mvE b y.2).sum := by
    induction ℓ with
    | nil => simp
    | cons y ℓ ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      congr 1
      cases y.2 with
      | move x h s t s' t' => cases h <;> simp [mvE, mul_assoc]
      | pin => simp [mvE]
  simp only [Partition.tilt,h,Pi.smul_apply,smul_eq_mul]
  ring

theorem young (Y A x : ℝ) {η : ℝ} (hη : 0 < η) :
    Real.exp Y * x ≤ (2/η) * (A * Real.exp Y +
      Real.exp (-A) * (Real.exp (2 * Y) + Real.exp (η * x))) := by
  have h1 := Real.add_one_le_exp (η * x / 2 - A)
  have h2 : Real.exp Y * Real.exp (η * x / 2 - A) ≤
      Real.exp (-A) * (Real.exp (2*Y) + Real.exp (η*x)) := by
    rw [← Real.exp_add, show Y+(η*x/2-A) = -A+(Y+η*x/2) by ring, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total Y (η*x/2) with h | h
    · exact (Real.exp_le_exp.mpr (show Y+η*x/2 ≤ η*x by linarith)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (show Y+η*x/2 ≤ 2*Y by linarith)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos Y).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hη]
  linarith [Real.exp_pos Y]

theorem young' (Y x : ℝ) {η A : ℝ} (hη : 0 < η) (hA : 0 ≤ A) :
    er (Real.exp Y) * er x ≤ er (2/η) * (er A * er (Real.exp Y) +
      er (Real.exp (-A)) * (er (Real.exp (2 * Y)) + er (Real.exp (η * x)))) := by
  have h := ENNReal.ofReal_le_ofReal (young Y A x hη)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity : 0 ≤ 2/η),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] at h
  exact h


def basic (z : State) (b : V3_D) (Q : Box) (lam : Record) : Raw :=
  fun _ ts ev => weight z.P 0 b (PhiOn z.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev

theorem basic_meas (hs : FH.KQ.Sup z Φ) : ∀ n ev, Measurable fun ts => basic z b Q lam n ts ev := by
  intro n ev
  unfold basic
  rw [hs.1]
  exact FH.P.weight_meas hs.2.toPotOkM z.P 0 b Q .open_ lam.wlo lam.whi lam.timed ev

theorem basic_tilt :
    basic z 0 Q lam n ts ev *
      er (Real.exp (Partition.tilt z.P b (lst ts ev) Q (occupation Q lam.wlo
        (chron (lam.timed ++ (lst ts ev).map FH.HX.Cu.tmE))))) = basic z b Q lam n ts ev := by
  unfold basic
  rw [weight_wL, weight_wL]
  exact Partition.tilted

theorem tilted_point {A : ℝ} (hr : 0 < net τ) (hA : 0 ≤ A) :
    functional z b Q lam (fun ℓ => er (F ℓ)) n ts ev ≤
      er (2/net τ) * (er A * basic z b Q lam n ts ev +
        er (Real.exp (-A)) * (basic z ((2:ℝ) • b) Q lam n ts ev +
        functional z 0 Q lam (moment τ F) n ts ev)) := by
  change basic z b Q lam n ts ev * er (F (lst ts ev)) ≤ _ * (_ * _ + _ * (_ +
    basic z 0 Q lam n ts ev * er (Real.exp (net τ * F (lst ts ev)))))
  rw [← basic_tilt (b := b), ← basic_tilt (b := (2:ℝ) • b), twice]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (young' _ _ hr hA) (zero_le _)).trans ?_
  exact le_of_eq (by ring)


def val (Q : Box) (W : Raw) := J Q.t0 Q.t1 (FH.HX.Sh.up W)
def ism (W : Raw) := ∀ n ev, Measurable fun ts => W n ts ev

variable {W W' : Raw}

theorem val_add (h : ism W) :
    val Q (fun n ts ev => W n ts ev + W' n ts ev) = val Q W + val Q W' := by
  unfold val
  rw [J_up, J_up, J_up, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun ev => lintegral_add_left (h n ev) _

theorem val_mul (h : ism W) (c : ℝ≥0∞) :
    val Q (fun n ts ev => c * W n ts ev) = c * val Q W := by
  unfold val
  rw [J_up, J_up, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun ev => lintegral_const_mul _ (h n ev)

theorem ism.mul (h : ism W) (c : ℝ≥0∞) : ism (fun n ts ev => c * W n ts ev) :=
  fun n ev => measurable_const.mul (h n ev)

theorem ism.add (h : ism W) (h' : ism W') : ism (fun n ts ev => W n ts ev + W' n ts ev) :=
  fun n ev => (h n ev).add (h' n ev)

theorem val_mono (h : ∀ n ts ev, W n ts ev ≤ W' n ts ev) : val Q W ≤ val Q W' := by
  unfold val
  rw [J_up, J_up]
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => h n ts ev

theorem val_basic : val Q (basic z b Q lam) = Zfree z b .open_ Q lam := by
  rw [val,J_up]
  rfl

theorem tilted_bound {A : ℝ} (hs : FH.KQ.Sup z Φ) (f : Seen F) (hr : 0 < net τ) (hA : 0 ≤ A) :
    expected z b Q lam (fun ℓ => er (F ℓ)) ≤ er (2/net τ) *
      (er A * Zfree z b .open_ Q lam + er (Real.exp (-A)) *
        (Zfree z ((2:ℝ) • b) .open_ Q lam + expected z 0 Q lam (moment τ F))) := by
  have hb : ism (basic z b Q lam) := basic_meas hs
  have hd : ism (basic z ((2:ℝ) • b) Q lam) := basic_meas hs
  have hw : ism (functional z 0 Q lam (moment τ F)) := seen_moment hs f
  have ha := hb.mul (er A)
  have hl := hd.add hw
  have hx := ha.add (hl.mul (er (Real.exp (-A))))
  change val Q _ ≤ _ * (_ * _ + _ * (_ + val Q (functional z 0 Q lam (moment τ F))))
  rw [← val_basic, ← val_basic, ← val_mul hb, ← val_add hd, ← val_mul hl,
      ← val_add ha, ← val_mul hx]
  exact val_mono fun _ _ _ => tilted_point hr hA

end Free
end FH.DT
#print axioms FH.DT.Free.tilted_bound

