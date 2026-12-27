/-
FH.Ins_Total. The lifted measure with graph charges is exactly the empty-flag partition function, also for zero activity.
-/
import FH.Ins_Sort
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

def coeff (c : Case) (w : Wit) (G : Graph) :=
  er (c.g ^ nSrc w.Q G) * BP.E (gain w.Q G w.b)

def total (c : Case) (w : Wit) (G : Graph) (M : Multiset Ev) :=
  coeff c w G * FH.HX.Sh.up (base c w G) M

theorem total_mm (hm : U.MeasOk rk) (pf : U.PotOkM c.P.ε₀ c.Φ) (w : Wit) (G : Graph) :
    MM (total c w G) := fun n ev => measurable_const.mul (mm hm pf w G n ev)

theorem coeff_eq (hg : 0 ≤ c.g) (w : Wit) (G : Graph) :
    coeff c w G = BP.E (-price w.Q G) *
      er (c.g ^ nSrc w.Q G * Real.exp (edgeX w.Q 1 G fun _ => w.b)) := by
  rw [coeff,gain,sub_eq_add_neg,BP.E_add,ENNReal.ofReal_mul (pow_nonneg hg _)]
  unfold BP.E
  ac_rfl

def blank (rk : RankRule) (c : Case) (w : Wit) (G : Graph) :=
  Zw rk c.P c.g w.b c.Φ w.ext w.Q w.wall G c.H [] (fun _ => 1)

theorem total_eq (hm : U.MeasOk rk) (pf : U.PotOkM c.P.ε₀ c.Φ) (hg : 0 ≤ c.g)
    (w : Wit) (G : Graph) :
    J w.Q.t0 w.Q.t1 (total c w G) = blank rk c w G := by
  unfold total
  rw [J_mul (mm hm pf w G),J_up,coeff_eq hg,blank,Zw,ZG,kernelF]
  simp only [List.map_nil,List.sum_nil,add_zero,List.prod_nil,mul_one,mul_assoc]
  rfl

theorem coeff_bound (he : ∀ i, Interior w.Q (ts i) (ev i)) (ht : StrictMono ts)
    (hΛ : 0 ≤ Λ) (hb : n3 w.b ≤ 1) :
    coeff c w w.G ≤ BP.E ((3*Λ+72)*n) * coeff c w (join w.G (inserted ts ev Λ)) := by
  rw [coeff,coeff,src_ins,mul_left_comm,← BP.E_add,add_comm]
  exact mul_le_mul' le_rfl (BP.E_le (gain_ins he ht hΛ hb))
#print axioms total_eq
#print axioms coeff_bound
end FH.Ins
