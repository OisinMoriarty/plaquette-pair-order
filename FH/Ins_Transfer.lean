/-
FH.Ins_Transfer. Transfer an arbitrary nonnegative functional to the paid sublist sum. Flag rewards are retained.
-/
import FH.Ins_Choose
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.DR
open FH.HX.Sh (fib_append)
variable {ℓ M : List Ev}

variable {g : ℝ} {b : Fin 3 → ℝ} {Φ : MPot} {ext : ExtM}

open FH.HX.Sh (ms up_eq up_meas MM J J_mul J_le Sx ms_list ms_nodup)
variable {c : Case} {w : Wit}

open FH.HX.Sh (Sx_meas ne_ae' ind_t ind_f)
open FH.J17 (Legal coupon coupon_mm takeFlag forget flag_eq choose_flag)
variable {B r : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

theorem fold (c : Case) (w : Wit) (f : FreeList → ℝ≥0∞) :
    integral c w f = coeff c w w.G *
      kernelF c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks)
        w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) f := by
  have a : coeff c w w.G ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BP.E_ne _)
  rw [integral,kernelF,← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left];refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ a]
  refine lintegral_congr fun ts => ?_
  rw [mul_assoc]
  rfl

theorem flags (hg : 0 ≤ c.g) (rk : RankRule) (w : Wit) (f : FreeList → ℝ≥0∞) :
    Zw rk c.P c.g w.b c.Φ w.ext w.Q w.wall w.G c.H w.Fl f ≤
      BP.E (reward w.Fl) * integral c w f := by
  rw [fold,coeff_eq hg,mul_assoc (BP.E (-price _ _)),← mul_assoc,← BP.E_add,add_comm,Zw,ZG]
  apply mul_le_mul_left'
  apply mul_le_mul_left'
  unfold kernelF
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => ?_
  exact mul_le_mul_left' (BP.priced_le rk c.P c.H w.Q w.wall w.G w.Fl f ⟨n,ts,ev⟩) _

theorem transfer (h : Valid rk c w Λ B) (p : ∀ n ev, Measurable fun ts => W n ts ev)
    (hf : Selects w.Q f W) :
    Zw rk c.P c.g w.b c.Φ w.ext w.Q w.wall w.G c.H w.Fl f ≤
    BP.E (reward w.Fl+B) * sumW w.Q (rate c.P Λ) W := by
  rw [BP.E_add,mul_assoc]
  exact (flags h.hg _ _ _).trans (mul_le_mul_left' (choose h p hf) _)
#print axioms transfer
end FH.Ins
